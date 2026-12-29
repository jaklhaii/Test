# language: Python 3.11, file: marble_bot.py
# v16: full per-level flow that actually consumes turns and registers score
#   For each level 1..80:
#     1) sync-data entry  → server decrements turnBuy (turn consumed)
#     2) level-win        → win recorded for that level
#     3) add_score        → score submitted for that level
#     4) sync-data post   → save state
#   distribute_total sum = 60,000,000 exactly (no cap)
#   Leaderboard before/after to verify score increase
# Deps: pip install python-telegram-bot aiohttp requests

import asyncio
import base64
import gzip
import hashlib
import hmac
import json
import os
import re
import secrets as _secrets
import socket
import string
import tempfile
import time
from pathlib import Path
from urllib.parse import urlparse, parse_qs

import aiohttp
import requests
from telegram import Update, InlineKeyboardButton, InlineKeyboardMarkup
from telegram.ext import (Application, CommandHandler, MessageHandler,
                          CallbackQueryHandler, ContextTypes, filters)

BOT_VERSION = "v16"
API_BASE = "https://game-marble-api.jarvis.com.vn"
GATEWAY = "https://game-marble-gateway.jarvis.com.vn"
GAME_HOST = "https://game-marble.jarvis.com.vn"
BUILD_DIR = f"{GAME_HOST}/Build"
BUILD_VER = "2026122401"
BOT_TOKEN = os.environ.get("TG_BOT_TOKEN", "9103312746:AAFlhLAKBERTUJbGRGdWM85eOSOGToiclDM")
PHONE = os.environ.get("MJ_PHONE", "09660377241")
USERNAME_RAW = os.environ.get("MJ_USERNAME", "Mîñ Khâñt")
DEFAULT_TOTAL = int(os.environ.get("MJ_TOTAL", "60000000"))
MAX_LEVEL = 80
DEFAULT_EVENT_ID = 121
SECRET_OFFSET = 29008093
SECRET_LEN = 78
CACHE_FILE = Path.home() / ".marble_secret.json"
SECRET: str | None = None
TIMEOUT = aiohttp.ClientTimeout(total=30, connect=10, sock_read=20)
user_state: dict[int, dict] = {}


def get_state(uid: int) -> dict:
    return user_state.setdefault(uid, {
        "stage": "need_input", "input": None, "input_type": None,
        "jwt": None, "user_id": None, "username": None,
        "access_token": None, "msisdn": None, "lang": "en",
        "game_url": None, "total": DEFAULT_TOTAL, "mode": "linear",
    })


# ================= Secret =================

def _is_valid_secret(s: str) -> bool:
    return isinstance(s, str) and len(s) == SECRET_LEN and re.fullmatch(r"[a-z0-9]{78}", s) is not None


def _download_build_files():
    tmp = Path(tempfile.mkdtemp(prefix="mj_build_"))
    paths = {}
    for name in ("BuildFolder.data.gz", "BuildFolder.wasm.gz"):
        url = f"{BUILD_DIR}/{name}?v={BUILD_VER}"
        r = requests.get(url, timeout=180)
        r.raise_for_status()
        dest = tmp / name
        dest.write_bytes(r.content)
        raw = dest.read_bytes()
        try:
            raw = gzip.decompress(raw)
        except gzip.BadGzipFile:
            pass
        out = tmp / name.replace(".gz", "")
        out.write_bytes(raw)
        paths[name] = out
    return paths["BuildFolder.data.gz"], paths["BuildFolder.wasm.gz"]


def _extract_secret_candidates(data_path, wasm_path):
    raw = data_path.read_bytes()
    cands = []
    if len(raw) > SECRET_OFFSET + SECRET_LEN:
        chunk = raw[SECRET_OFFSET:SECRET_OFFSET + SECRET_LEN]
        if re.fullmatch(rb"[a-z0-9]{78}", chunk):
            cands.append(chunk.decode())
    for m in re.finditer(rb"(?<![A-Za-z0-9])[a-z0-9]{78}(?![A-Za-z0-9])", raw):
        s = m.group(0).decode()
        if s not in cands:
            cands.append(s)
    wraw = wasm_path.read_bytes()
    for m in re.finditer(rb"(?<![A-Za-z0-9])[A-Za-z0-9]{78}(?![A-Za-z0-9])", wraw):
        s = m.group(0).decode()
        if s not in cands:
            cands.append(s)
    return cands


def load_candidates(force_refresh=False):
    cands = []
    if os.environ.get("MJ_SIGNING_SECRET"):
        s = os.environ["MJ_SIGNING_SECRET"].strip()
        if _is_valid_secret(s):
            cands.append(s)
    if CACHE_FILE.exists() and not force_refresh:
        try:
            cached = json.loads(CACHE_FILE.read_text())
            s = cached.get("secret", "").strip()
            if s and _is_valid_secret(s):
                cands.append(s)
        except Exception:
            pass
    if force_refresh or not cands:
        print("[*] Build files ဒေါင်းလုဒ်လုပ်နေသည်...")
        data_p, wasm_p = _download_build_files()
        for c in _extract_secret_candidates(data_p, wasm_p):
            c = c.strip()
            if _is_valid_secret(c) and c not in cands:
                cands.append(c)
        print(f"[*] 78-char candidate {len(cands)} ခု")
        if not cands:
            raise RuntimeError("78-char secret candidate မတွေ့ပါ။")
    return cands


def _fresh_nonce():
    return "".join(_secrets.choice(string.ascii_letters + string.digits) for _ in range(100))


def _sign_payload(secret, payload):
    payload["timestamp"] = int(time.time())
    payload["nonce"] = _fresh_nonce()
    body = json.dumps(payload, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    sig = hmac.new(secret.strip().encode("utf-8"), body, hashlib.sha256).hexdigest()
    return body, sig


# ================= Input =================

def _is_jwt(text: str) -> bool:
    parts = text.split(".")
    return len(parts) == 3 and all(len(p) > 0 for p in parts)


def parse_game_url(text: str) -> dict | None:
    if "game-marble.jarvis.com.vn/myid" not in text:
        return None
    parsed = urlparse(text.strip())
    qs = parse_qs(parsed.query)
    if "access_token" not in qs:
        return None
    return {
        "msisdn": qs.get("msisdn", [PHONE])[0],
        "access_token": qs["access_token"][0],
        "username": qs.get("username", [USERNAME_RAW])[0],
        "lang": qs.get("lang", ["en"])[0],
        "game_url": text.strip(),
    }


def detect_input_type(text: str) -> str | None:
    if parse_game_url(text):
        return "game_url"
    if _is_jwt(text):
        return "myid_jwt"
    return None


# ================= Gateway (requests + curl fallback) =================

async def gateway_call(myid_token: str) -> dict:
    result = {"status": None, "location": "", "body_preview": "",
              "game_url": None, "game_access_token": None,
              "error": None, "method": None, "timing_ms": None}
    headers = {
        "phone-number": PHONE, "access-token": myid_token, "avatar": "",
        "lang": "en", "username": USERNAME_RAW.encode("utf-8").decode("latin-1"),
        "x-requested-with": "com.mytel.myid", "sec-fetch-site": "none",
        "sec-fetch-mode": "navigate", "sec-fetch-user": "?1",
        "sec-fetch-dest": "document",
        "accept-language": "en,en-US;q=0.9,my-MM;q=0.8,my;q=0.7",
        "user-agent": ("Mozilla/5.0 (Linux; Android 11; TECNO KG5k Build/RP1A.201005.001; wv) "
                       "AppleWebKit/537.36 (KHTML, like Gecko) Version/4.0 Chrome/159.0.8154.107 "
                       "Mobile Safari/537.36"),
        "accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    }
    url = (f"{GATEWAY}/mytel/auto-login?uuid=9a8f559f0e6ca3eb401f5737600650ef"
           f"&mcuid=a898093191f4dbeb8231ad4130265c9e&mcapp=myid")
    t0 = time.time()
    try:
        def _do_req():
            return requests.get(url, headers=headers, allow_redirects=False, timeout=30)
        resp = await asyncio.to_thread(_do_req)
        result["method"] = "requests"
        result["timing_ms"] = int((time.time() - t0) * 1000)
        result["status"] = resp.status_code
        result["location"] = resp.headers.get("Location", "")
        result["body_preview"] = resp.text[:500]
    except Exception as e:
        result["error"] = f"requests: {type(e).__name__}: {e}"
        result["timing_ms"] = int((time.time() - t0) * 1000)
        try:
            args = ["curl", "-sS", "-i", "--max-time", "30",
                    "-H", f"phone-number: {PHONE}", "-H", f"access-token: {myid_token}",
                    "-H", "avatar: ", "-H", "lang: en",
                    "-H", f"username: {USERNAME_RAW.encode('utf-8').decode('latin-1')}",
                    "-H", "x-requested-with: com.mytel.myid",
                    "-H", "sec-fetch-site: none", "-H", "sec-fetch-mode: navigate",
                    "-H", "sec-fetch-user: ?1", "-H", "sec-fetch-dest: document",
                    "-H", "accept-language: en,en-US;q=0.9,my-MM;q=0.8,my;q=0.7", url]
            proc = await asyncio.create_subprocess_exec(
                *args, stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE)
            stdout, stderr = await proc.communicate()
            out = stdout.decode(errors="ignore")
            if "HTTP/" in out:
                lines = out.split("\r\n")
                result["method"] = "curl"
                parts = lines[0].split(" ")
                if len(parts) >= 2 and parts[1].isdigit():
                    result["status"] = int(parts[1])
                for i, line in enumerate(lines):
                    if line.lower().startswith("location:"):
                        result["location"] = line.split(":", 1)[1].strip()
                    if line.strip() == "":
                        result["body_preview"] = "\r\n".join(lines[i+1:])[:500]
                        break
                result["error"] = None
            else:
                result["error"] += f" | curl: {stderr.decode()[:200]}"
        except Exception as e2:
            result["error"] += f" | curl: {type(e2).__name__}: {e2}"

    for candidate in (result["location"], result["body_preview"]):
        if not candidate or "access_token=" not in candidate:
            continue
        if "game-marble.jarvis.com.vn/myid" in candidate:
            result["game_url"] = candidate
            parsed = parse_qs(urlparse(candidate).query)
            if "access_token" in parsed:
                result["game_access_token"] = parsed["access_token"][0]
            break
        q = urlparse(candidate).query if "?" in candidate else candidate.split("?", 1)[-1]
        parsed = parse_qs(q)
        if "access_token" in parsed:
            result["game_access_token"] = parsed["access_token"][0]
            result["game_url"] = (f"{GAME_HOST}/myid?msisdn={PHONE}"
                                  f"&access_token={result['game_access_token']}"
                                  f"&avatar=&username=&lang=en")
            break
    return result


# ================= API =================

async def login_zero_sig(session, access_token, msisdn, username, lang):
    payload = {"msisdn": msisdn, "username": username, "fromMps": True,
               "accessToken": access_token, "avatarUrl": "", "lang": lang}
    body = json.dumps(payload, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    headers = {"Content-Type": "application/json", "X-Signature": "0" * 64}
    async with session.post(API_BASE + "/api/auth/login", data=body, headers=headers) as r:
        data = await r.json()
    res = data.get("result") or {}
    jwt = res.get("token")
    if not jwt:
        raise RuntimeError(f"Login မအောင်မြင်ပါ: {data}")
    return jwt, res.get("userId"), res.get("username") or msisdn


async def get_wallet(session, jwt, user_id, username):
    url = f"{API_BASE}/api/user/get-all-data?userId={user_id}&username={username}"
    headers = {"Authorization": f"Bearer {jwt}", "Content-Type": "application/json"}
    async with session.get(url, headers=headers) as r:
        data = await r.json()
    res = data.get("result") or {}
    return {
        "currentEventId": res.get("currentEventId", DEFAULT_EVENT_ID),
        "lastEventId": res.get("lastEventId", DEFAULT_EVENT_ID),
        "lastLevel": res.get("lastLevel", 1),
        "turnBuy": res.get("turnBuy", 0), "turnFree": res.get("turnFree", 0),
        "booster1": res.get("booster1", 0), "booster2": res.get("booster2", 0),
        "booster3": res.get("booster3", 0), "booster4": res.get("booster4", 0),
        "booster5": res.get("booster5", 0), "ruby": res.get("ruby", 0),
    }


async def get_active_events(session, jwt, user_id, username) -> list:
    url = f"{API_BASE}/api/config-event/get-active-events?userId={user_id}&username={username}"
    headers = {"Authorization": f"Bearer {jwt}", "Content-Type": "application/json"}
    async with session.get(url, headers=headers) as r:
        try:
            data = await r.json()
        except Exception:
            return []
    res = data.get("result")
    if isinstance(res, list):
        return res
    if isinstance(res, dict):
        for key in ("events", "data", "items", "list"):
            v = res.get(key)
            if isinstance(v, list):
                return v
    return []


def pick_event_id(wallet: dict, active_events: list) -> int:
    eid = wallet.get("currentEventId")
    if isinstance(eid, int) and eid > 0:
        return eid
    for ev in active_events:
        if isinstance(ev, dict):
            if ev.get("active") is True or ev.get("status") == "ACTIVE":
                v = ev.get("eventId") or ev.get("id")
                if isinstance(v, int):
                    return v
    return DEFAULT_EVENT_ID


async def get_leaderboard(session, jwt, user_id, event_id):
    url = f"{API_BASE}/api/event/get_leaderboard?userId={user_id}&eventId={event_id}&page=0&size=5"
    headers = {"Authorization": f"Bearer {jwt}", "Content-Type": "application/json"}
    async with session.get(url, headers=headers) as r:
        try:
            return await r.json()
        except Exception:
            return {}


async def _probe_sync(session, secret, jwt, user_id, username, wallet):
    if not _is_valid_secret(secret):
        return False
    payload = {"userId": user_id, "username": username,
               "eventId": wallet["currentEventId"], "lastLevel": wallet["lastLevel"],
               "turnBuy": wallet["turnBuy"], "turnFree": wallet["turnFree"],
               "booster1": wallet["booster1"], "booster2": wallet["booster2"],
               "booster3": wallet["booster3"], "booster4": wallet["booster4"],
               "booster5": wallet["booster5"], "ruby": wallet["ruby"]}
    body, sig = _sign_payload(secret.strip(), payload)
    headers = {"Authorization": f"Bearer {jwt}", "Content-Type": "application/json",
               "X-Signature": sig}
    async with session.post(API_BASE + "/api/user/sync-data", data=body, headers=headers) as r:
        return r.status == 200


async def resolve_secret(session, jwt, user_id, username, candidates):
    global SECRET
    wallet = await get_wallet(session, jwt, user_id, username)
    print(f"[*] wallet: currentEventId={wallet['currentEventId']} "
          f"lastLevel={wallet['lastLevel']} turnBuy={wallet['turnBuy']} ruby={wallet['ruby']}")
    for i, secret in enumerate(candidates):
        ok = await _probe_sync(session, secret, jwt, user_id, username, wallet)
        print(f"[-] candidate #{i} (len={len(secret)}): {'200 OK' if ok else '401'}")
        if ok:
            SECRET = secret.strip()
            CACHE_FILE.write_text(json.dumps({"secret": SECRET}))
            print(f"[+] Secret မှန်သည် #{i}: {SECRET[:12]}...")
            return SECRET
        await asyncio.sleep(0.1)
    raise RuntimeError("78-char candidate အားလုံး 401။")


async def post_signed(session, path, jwt, payload):
    assert SECRET and _is_valid_secret(SECRET)
    body, sig = _sign_payload(SECRET, payload)
    headers = {"Authorization": f"Bearer {jwt}", "Content-Type": "application/json",
               "X-Signature": sig}
    async with session.post(API_BASE + path, data=body, headers=headers) as r:
        text = await r.text()
        try:
            return {"status": r.status, "json": json.loads(text)}
        except json.JSONDecodeError:
            return {"status": r.status, "text": text}


# ================= Distribution (sum = total exactly) =================

def distribute_total(total, mode="linear"):
    """No cap — sum is exactly total."""
    levels = list(range(1, MAX_LEVEL + 1))
    if mode == "uniform":
        base = total // MAX_LEVEL
        out = {lvl: base for lvl in levels}
        out[MAX_LEVEL] += total - base * MAX_LEVEL
    else:  # linear/growing: weight = level
        wsum = sum(levels)
        out = {lvl: int(total * lvl / wsum) for lvl in levels}
        out[MAX_LEVEL] += total - sum(out.values())
    return out


# ================= Per-level play (turn → win → score) =================

async def play_one_level(session, jwt, user_id, username, event_id, wallet, level, score):
    """Full per-level sequence:
       1) sync-data entry  → server decrements turnBuy (turn consumed)
       2) level-win        → win recorded
       3) add_score        → score submitted
       4) sync-data post   → save state
    """
    # ---- 1. Entry sync-data — turn consumed ----
    entry_payload = {
        "userId": user_id, "username": username, "eventId": event_id,
        "lastLevel": wallet["lastLevel"],
        "turnBuy": wallet["turnBuy"], "turnFree": wallet["turnFree"],
        "booster1": wallet["booster1"], "booster2": wallet["booster2"],
        "booster3": wallet["booster3"], "booster4": wallet["booster4"],
        "booster5": wallet["booster5"], "ruby": wallet["ruby"],
    }
    r_entry = await post_signed(session, "/api/user/sync-data", jwt, entry_payload)
    if r_entry.get("status") != 200:
        return {"ok": False, "step": "entry_sync",
                "status": r_entry.get("status"),
                "msg": (r_entry.get("json") or {}).get("message", "")}
    eres = (r_entry.get("json") or {}).get("result") or {}
    # Update wallet from server response
    if eres.get("turnBuy") is not None:
        wallet["turnBuy"] = eres["turnBuy"]
    if eres.get("turnFree") is not None:
        wallet["turnFree"] = eres["turnFree"]
    if eres.get("lastLevel") is not None:
        wallet["lastLevel"] = eres["lastLevel"]

    # ---- 2. level-win — win for THIS level ----
    r_win = await post_signed(session, "/api/holiday/level-win", jwt,
                               {"userId": user_id, "level": level})
    if r_win.get("status") != 200:
        return {"ok": False, "step": "level_win",
                "status": r_win.get("status"),
                "msg": (r_win.get("json") or {}).get("message", "")}

    # ---- 3. add_score — submit score for THIS level ----
    r_score = await post_signed(session, "/api/event/add_score", jwt, {
        "userId": user_id, "username": username,
        "eventId": event_id, "level": level, "score": score,
    })
    if r_score.get("status") != 200:
        return {"ok": False, "step": "add_score",
                "status": r_score.get("status"),
                "msg": (r_score.get("json") or {}).get("message", "")}

    # ---- 4. Post-win sync — save state ----
    new_last = max(wallet["lastLevel"], level)
    post_payload = {
        "userId": user_id, "username": username, "eventId": event_id,
        "lastLevel": new_last,
        "turnBuy": wallet["turnBuy"], "turnFree": wallet["turnFree"],
        "booster1": wallet["booster1"], "booster2": wallet["booster2"],
        "booster3": wallet["booster3"], "booster4": wallet["booster4"],
        "booster5": wallet["booster5"], "ruby": wallet["ruby"],
    }
    r_post = await post_signed(session, "/api/user/sync-data", jwt, post_payload)
    if r_post.get("status") == 200:
        pres = (r_post.get("json") or {}).get("result") or {}
        if pres.get("lastLevel") is not None:
            wallet["lastLevel"] = pres["lastLevel"]

    return {"ok": True, "score_result": (r_score.get("json") or {}).get("result")}


# ================= Stage 1: resolve =================

async def stage_resolve(uid, progress_cb=None):
    global SECRET
    st = get_state(uid)
    SECRET = None
    inp_type = st["input_type"]

    if inp_type == "game_url":
        parsed = parse_game_url(st["input"])
        if not parsed:
            raise RuntimeError("Game URL parse failed")
        st["game_url"] = parsed["game_url"]
        st["access_token"] = parsed["access_token"]
        st["msisdn"] = parsed["msisdn"]
        st["lang"] = parsed["lang"]
        st["username_hint"] = parsed["username"]
        if progress_cb:
            await progress_cb(f"Game URL ✓ (direct) token={parsed['access_token'][:12]}...")
    elif inp_type == "myid_jwt":
        if progress_cb:
            await progress_cb("1/4: MyID token → gateway")
        try:
            gw = await gateway_call(st["input"])
        except Exception as e:
            raise RuntimeError(f"Gateway: {type(e).__name__}: {e}")
        if gw.get("error"):
            raise RuntimeError(
                f"Gateway unreachable ({gw.get('method')}, {gw.get('timing_ms')}ms): "
                f"{gw['error']}\n→ Game URL ကို တိုက်ရိုက်ပို့ပါ (see /howurl)")
        if gw["status"] not in (301, 302, 303, 307, 308):
            raise RuntimeError(f"Gateway {gw['status']} — Game URL ကို တိုက်ရိုက်ပို့ပါ")
        if not gw.get("game_url"):
            raise RuntimeError(f"Gateway 30x but no access_token")
        game_url = gw["game_url"]
        st["game_url"] = game_url
        parsed = parse_game_url(game_url)
        if not parsed:
            raise RuntimeError(f"Game URL parse failed")
        st["access_token"] = parsed["access_token"]
        st["msisdn"] = parsed["msisdn"]
        st["lang"] = parsed["lang"]
        st["username_hint"] = parsed["username"]
        if progress_cb:
            await progress_cb(f"Game URL ✓ ({gw['method']} {gw['timing_ms']}ms)")
    else:
        raise RuntimeError("input_type unknown")

    if progress_cb:
        await progress_cb("2/4: login → JWT")
    try:
        async with aiohttp.ClientSession(timeout=TIMEOUT) as session:
            try:
                jwt, user_id, server_username = await login_zero_sig(
                    session, st["access_token"], st["msisdn"],
                    st.get("username_hint", USERNAME_RAW), st["lang"])
            except Exception as e:
                raise RuntimeError(f"Login: {type(e).__name__}: {e}")
            st["jwt"] = jwt
            st["user_id"] = user_id
            st["username"] = server_username

            if progress_cb:
                await progress_cb("3/4: extract 78-char secret")
            try:
                cands = load_candidates(force_refresh=True)
            except Exception as e:
                raise RuntimeError(f"Secret extract: {type(e).__name__}: {e}")
            cands = [c for c in cands if _is_valid_secret(c)]
            if not cands:
                raise RuntimeError("Valid 78-char candidate မရှိပါ။")

            if progress_cb:
                await progress_cb(f"4/4: probe {len(cands)} candidate(s)")
            try:
                await resolve_secret(session, jwt, user_id, server_username, cands)
            except Exception as e:
                raise RuntimeError(f"Secret verify: {type(e).__name__}: {e}")
    except RuntimeError:
        raise
    except Exception as e:
        raise RuntimeError(f"Session: {type(e).__name__}: {e}")

    st["stage"] = "ready"
    return st


# ================= Stage 2: play (full per-level flow) =================

async def stage_play(uid, progress_cb=None):
    global SECRET
    st = get_state(uid)
    if st["stage"] != "ready":
        raise RuntimeError("Play မလုပ်နိုင်သေးပါ။")
    if not SECRET or not _is_valid_secret(SECRET):
        raise RuntimeError("Secret မမှန်ပါ။")

    async with aiohttp.ClientSession(timeout=TIMEOUT) as session:
        jwt = st["jwt"]; user_id = st["user_id"]; username = st["username"]

        # Read current wallet + eventId
        wallet = await get_wallet(session, jwt, user_id, username)
        active_events = await get_active_events(session, jwt, user_id, username)
        event_id = pick_event_id(wallet, active_events)
        print(f"[*] start wallet: eventId={wallet['currentEventId']} "
              f"lastLevel={wallet['lastLevel']} turnBuy={wallet['turnBuy']} ruby={wallet['ruby']}")
        print(f"[*] using eventId={event_id}, active_events={len(active_events)}")

        # Check we have enough turns
        if wallet["turnBuy"] + wallet["turnFree"] < MAX_LEVEL:
            raise RuntimeError(
                f"Turns မလုံလောက်ပါ — turnBuy={wallet['turnBuy']} turnFree={wallet['turnFree']} "
                f"needed={MAX_LEVEL}")

        # Leaderboard BEFORE
        lb_before = await get_leaderboard(session, jwt, user_id, event_id)
        lb_b = lb_before.get("result") or {}
        before_score = lb_b.get("myScore") or lb_b.get("score") or lb_b.get("totalScore")
        before_rank = lb_b.get("myRank") or lb_b.get("rank")
        print(f"[*] leaderboard BEFORE: score={before_score} rank={before_rank}")

        scores = distribute_total(st["total"], st["mode"])
        print(f"[*] distribution: sum={sum(scores.values()):,} "
              f"L1={scores[1]:,} L80={scores[80]:,}")

        ok = 0; fail = 0; fails = []
        for lvl in range(1, MAX_LEVEL + 1):
            if progress_cb and (lvl == 1 or lvl % 10 == 0 or lvl == MAX_LEVEL):
                await progress_cb(
                    f"level {lvl}/{MAX_LEVEL} — turnBuy={wallet['turnBuy']} "
                    f"score={scores[lvl]:,}")
            result = await play_one_level(session, jwt, user_id, username,
                                          event_id, wallet, lvl, scores[lvl])
            if result["ok"]:
                ok += 1
            else:
                fail += 1
                fails.append(f"L{lvl}={scores[lvl]} {result['step']} "
                             f"status={result['status']} {result['msg'][:60]}")
            await asyncio.sleep(0.15)

        # Leaderboard AFTER
        lb_after = await get_leaderboard(session, jwt, user_id, event_id)
        lb_a = lb_after.get("result") or {}
        after_score = lb_a.get("myScore") or lb_a.get("score") or lb_a.get("totalScore")
        after_rank = lb_a.get("myRank") or lb_a.get("rank")
        print(f"[*] leaderboard AFTER: score={after_score} rank={after_rank}")

        lines = [
            f"Secret: {SECRET[:12]}... ({len(SECRET)} chars)",
            f"eventId: {event_id}",
            f"Distribution: sum={sum(scores.values()):,} "
            f"L1={scores[1]:,} L80={scores[80]:,}",
            f"အောင်မြင်: {ok} | ကျရှုံး: {fail}",
            f"Turns used: {MAX_LEVEL} → turnBuy={wallet['turnBuy']} "
            f"lastLevel={wallet['lastLevel']}",
            f"Leaderboard: {before_score} → {after_score} (rank {before_rank} → {after_rank})",
        ]
        if fails:
            lines.append("fails:")
            lines.extend(fails[:10])
        return "\n".join(lines)


# ================= UI =================

def menu_text(uid):
    st = get_state(uid)
    if st["stage"] == "need_input":
        return (f"Marble Jumble Bot {BOT_VERSION}\n════════════════════\n\n"
                "အဆင့် ၁ — Input ပို့ပါ\n\n"
                "  (က) Game deep-link URL\n"
                "      https://game-marble.jarvis.com.vn/myid?msisdn=...&access_token=...\n"
                "      → gateway မလို\n\n"
                "  (ခ) MyID access token (eyJ... JWT)\n"
                "      → gateway ကနေ game URL ထုတ်\n\n"
                "Game URL ဘယ်လိုရမလဲ → /howurl")
    if st["stage"] == "ready":
        inp_label = "Game URL" if st["input_type"] == "game_url" else "MyID token"
        return (f"Marble Jumble Bot {BOT_VERSION}\n════════════════════\n\n"
                f"✓ Input — {inp_label}\n"
                f"✓ msisdn — {st['msisdn']}\n"
                f"✓ Login — userId {st['user_id']}\n"
                f"✓ Secret — {SECRET[:12]}... ({len(SECRET)} chars)\n\n"
                f"စုစုပေါင်း : {st['total']:,}\n"
                f"မုဒ်      : {st['mode']}\n\n"
                "▶ Play = 80 level တစ်ခုချင်း (turn → win → score)\n"
                "   turnBuy 80 လုံး လိုအပ်သည်")
    return "⏳ resolving..."


def menu_keyboard(uid):
    st = get_state(uid)
    if st["stage"] == "need_input":
        return InlineKeyboardMarkup([
            [InlineKeyboardButton("Game URL ဘယ်လိုရမလဲ", callback_data="act_howurl")],
            [InlineKeyboardButton("Diag", callback_data="act_diag"),
             InlineKeyboardButton("အကူအညီ", callback_data="act_help")]])
    if st["stage"] == "ready":
        return InlineKeyboardMarkup([
            [InlineKeyboardButton("▶ Play (80 level)", callback_data="act_play"),
             InlineKeyboardButton("ကြိုကြည့်", callback_data="act_distribute")],
            [InlineKeyboardButton(f"စုစုပေါင်း: {st['total']:,}", callback_data="menu_total"),
             InlineKeyboardButton(f"မုဒ်: {st['mode']}", callback_data="menu_mode")],
            [InlineKeyboardButton("Input အသစ်", callback_data="act_new_token"),
             InlineKeyboardButton("Diag", callback_data="act_diag")],
            [InlineKeyboardButton("အကူအညီ", callback_data="act_help")]])
    return InlineKeyboardMarkup([])


# ================= Handlers =================

async def cmd_start(update, ctx):
    uid = update.effective_user.id
    await update.message.reply_text(menu_text(uid), reply_markup=menu_keyboard(uid))


async def cmd_menu(update, ctx):
    uid = update.effective_user.id
    await update.message.reply_text(menu_text(uid), reply_markup=menu_keyboard(uid))


async def cmd_howurl(update, ctx):
    await update.message.reply_text(
        "Game URL ဘယ်လိုရမလဲ\n════════════════════\n\n"
        "Laptop Chrome မှာ:\n"
        "1. F12 → Network tab\n"
        "2. MyID app ကနေ game ဖွင့်\n"
        "3. 'myid?msisdn=...' URL ကို ရှာ\n"
        "4. Copy URL → bot ကို paste\n\n"
        "URL ပုံစံ:\n"
        "https://game-marble.jarvis.com.vn/myid?msisdn=0966...&access_token=...&avatar=&username=...&lang=en")


async def cmd_diag(update, ctx):
    uid = update.effective_user.id
    lines = [f"Diagnostic — Bot {BOT_VERSION}"]
    for host in ("game-marble-gateway.jarvis.com.vn", "game-marble-api.jarvis.com.vn"):
        try:
            ip = socket.gethostbyname(host)
            lines.append(f"DNS {host.split('.')[0]}: {ip}")
        except Exception as e:
            lines.append(f"DNS FAIL {host}: {e}")
    for host in ("game-marble-gateway.jarvis.com.vn", "game-marble-api.jarvis.com.vn"):
        try:
            r, w = await asyncio.wait_for(asyncio.open_connection(host, 443), timeout=10)
            lines.append(f"TCP {host.split('.')[0]}:443 OK")
            w.close()
            try:
                await w.wait_closed()
            except Exception:
                pass
        except Exception as e:
            lines.append(f"TCP FAIL {host.split('.')[0]}: {type(e).__name__}: {e}")
    await update.message.reply_text("\n".join(lines))


async def handle_input(update, ctx):
    uid = update.effective_user.id
    st = get_state(uid)
    text = (update.message.text or "").strip()
    itype = detect_input_type(text)
    if not itype:
        await update.message.reply_text(
            "Game deep-link URL သို့မဟုတ် MyID access token (eyJ...) ပို့ပါ။\n"
            "Game URL ဘယ်လိုရမလဲ → /howurl")
        return
    st["input"] = text
    st["input_type"] = itype
    st["stage"] = "resolving"
    label = "Game URL" if itype == "game_url" else "MyID token"
    msg = await update.message.reply_text(f"⏳ {label} ရပြီ — resolve လုပ်နေသည်...")

    async def progress_cb(s):
        try:
            await msg.edit_text(f"⏳ {s}")
        except Exception:
            pass

    try:
        await stage_resolve(uid, progress_cb)
        await msg.edit_text(menu_text(uid), reply_markup=menu_keyboard(uid))
    except Exception as e:
        err = f"{type(e).__name__}: {repr(str(e))}"
        st["stage"] = "need_input"
        st["input_type"] = None
        await msg.edit_text(
            f"✗ Resolve မအောင်မြင်ပါ\n\nERROR: {err}\n\n"
            f"→ Game URL ကို တိုက်ရိုက်ပို့ပါ (/howurl)\n"
            f"→ /diag နဲ့ connectivity စစ်ပါ",
            reply_markup=menu_keyboard(uid))


async def cmd_total(update, ctx):
    uid = update.effective_user.id
    st = get_state(uid)
    if not ctx.args:
        await update.message.reply_text("အသုံးပြုပုံ: /total <နံပါတ်>")
        return
    try:
        n = int(ctx.args[0])
        if n < 0:
            raise ValueError
    except ValueError:
        await update.message.reply_text("ကိန်းဂဏန်း ထည့်ပါ။")
        return
    st["total"] = n
    await update.message.reply_text(f"စုစုပေါင်း {n:,}။", reply_markup=menu_keyboard(uid))


async def cmd_mode(update, ctx):
    uid = update.effective_user.id
    st = get_state(uid)
    if not ctx.args or ctx.args[0] not in ("linear", "growing", "uniform"):
        await update.message.reply_text("အသုံးပြုပုံ: /mode linear|growing|uniform")
        return
    st["mode"] = ctx.args[0]
    await update.message.reply_text(f"မုဒ် {ctx.args[0]}။", reply_markup=menu_keyboard(uid))


async def on_callback(update, ctx):
    q = update.callback_query
    await q.answer()
    uid = q.from_user.id
    st = get_state(uid)
    data = q.data

    if data == "act_howurl":
        await q.edit_message_text(
            "Game URL ဘယ်လိုရမလဲ\n════════════════════\n\n"
            "Laptop Chrome မှာ:\n"
            "1. F12 → Network tab\n"
            "2. MyID app ကနေ game ဖွင့်\n"
            "3. 'myid?msisdn=...' URL ကို ရှာ\n"
            "4. Copy URL → bot ကို paste\n\n"
            "URL ပုံစံ:\n"
            "https://game-marble.jarvis.com.vn/myid?msisdn=0966...&access_token=...&avatar=&username=...&lang=en",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("နောက်သို့", callback_data="act_back")]]))
        return

    if data == "act_diag":
        try:
            lines = [f"Diagnostic — Bot {BOT_VERSION}"]
            for host in ("game-marble-gateway.jarvis.com.vn", "game-marble-api.jarvis.com.vn"):
                try:
                    ip = socket.gethostbyname(host)
                    lines.append(f"DNS {host.split('.')[0]}: {ip}")
                except Exception as e:
                    lines.append(f"DNS FAIL {host}: {e}")
            for host in ("game-marble-gateway.jarvis.com.vn", "game-marble-api.jarvis.com.vn"):
                try:
                    r, w = await asyncio.wait_for(asyncio.open_connection(host, 443), timeout=10)
                    lines.append(f"TCP {host.split('.')[0]}:443 OK")
                    w.close()
                    try:
                        await w.wait_closed()
                    except Exception:
                        pass
                except Exception as e:
                    lines.append(f"TCP FAIL {host.split('.')[0]}: {type(e).__name__}: {e}")
            await q.edit_message_text("\n".join(lines),
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("နောက်သို့", callback_data="act_back")]]))
        except Exception as e:
            await q.edit_message_text(f"Diag: {type(e).__name__}: {e}",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("နောက်သို့", callback_data="act_back")]]))
        return

    if data == "act_help":
        await q.edit_message_text(
            "အကူအညီ\n═══════\n"
            "Input ၂ မျိုး:\n"
            "  (က) Game deep-link URL (gateway မလို)\n"
            "  (ခ) MyID access token (gateway လို)\n\n"
            "အဆင့် ၁ — Input ပို့ → login → secret resolve\n"
            "အဆင့် ၂ — ▶ Play\n"
            "  level တစ်ခုချင်း:\n"
            "   1) sync-data entry (turn ၁ ခု ဖြတ်)\n"
            "   2) level-win\n"
            "   3) add_score\n"
            "   4) sync-data post\n"
            "  × 80 level = turn 80 ခု ကုန်\n\n"
            "Commands: /howurl /diag /total /mode /menu",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("နောက်သို့", callback_data="act_back")]]))
        return

    if data == "act_back":
        await q.edit_message_text(menu_text(uid), reply_markup=menu_keyboard(uid))
        return

    if data == "act_new_token":
        st["stage"] = "need_input"
        st["input"] = None
        st["input_type"] = None
        await q.edit_message_text(
            "Input အသစ် ပို့ပါ:\n• Game URL (gateway မလို)\n• MyID token (gateway လို)",
            reply_markup=menu_keyboard(uid))
        return

    if data == "menu_total":
        ctx.user_data["awaiting"] = "total"
        await q.edit_message_text("စုစုပေါင်း ပို့ပါ။",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("နောက်သို့", callback_data="act_back")]]))
        return

    if data == "menu_mode":
        await q.edit_message_text("မုဒ် ရွေးပါ:",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("linear", callback_data="mode_linear"),
                 InlineKeyboardButton("growing", callback_data="mode_growing"),
                 InlineKeyboardButton("uniform", callback_data="mode_uniform")],
                [InlineKeyboardButton("နောက်သို့", callback_data="act_back")]]))
        return

    if data.startswith("mode_"):
        st["mode"] = data.split("_", 1)[1]
        await q.edit_message_text(menu_text(uid), reply_markup=menu_keyboard(uid))
        return

    if data == "act_distribute":
        total = st["total"]; mode = st["mode"]
        scores = distribute_total(total, mode)
        lines = [f"Total: {total:,} | Mode: {mode}", f"Sum: {sum(scores.values()):,}"]
        for lvl in (1, 2, 3, 10, 20, 40, 60, 79, 80):
            lines.append(f"L{lvl}: {scores[lvl]:,}")
        await q.edit_message_text("\n".join(lines),
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("နောက်သို့", callback_data="act_back")]]))
        return

    if data == "act_play":
        if st["stage"] != "ready":
            await q.edit_message_text("Play မလုပ်နိုင်သေးပါ။", reply_markup=menu_keyboard(uid))
            return
        await q.edit_message_text("▶ စတင်နေသည်... (80 level × 4 requests = 320)")

        async def progress_cb(s):
            try:
                await q.edit_message_text(f"▶ {s}")
            except Exception:
                pass

        try:
            result = await stage_play(uid, progress_cb)
            await q.edit_message_text(result,
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("Menu", callback_data="act_back")]]))
        except Exception as e:
            await q.edit_message_text(f"မအောင်မြင်ပါ: {type(e).__name__}: {e}",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("Menu", callback_data="act_back")]]))
        return


async def handle_awaiting(update, ctx):
    awaiting = ctx.user_data.get("awaiting")
    if not awaiting:
        return False
    uid = update.effective_user.id
    st = get_state(uid)
    text = (update.message.text or "").strip()
    if awaiting == "total":
        try:
            n = int(text)
            if n < 0:
                raise ValueError
        except ValueError:
            await update.message.reply_text("ကိန်းဂဏန်း ထည့်ပါ။")
            return True
        st["total"] = n
        ctx.user_data["awaiting"] = None
        await update.message.reply_text(f"စုစုပေါင်း {n:,}။", reply_markup=menu_keyboard(uid))
        return True
    return False


async def message_router(update, ctx):
    if await handle_awaiting(update, ctx):
        return
    await handle_input(update, ctx)


def main():
    print(f"[*] Marble Jumble Bot {BOT_VERSION} — စတင်နေသည်...")
    print("[*] Per-level: sync entry (turn) → level-win → add_score → sync post")
    print("[*] 80 levels = 80 turns consumed")
    app = Application.builder().token(BOT_TOKEN).build()
    app.add_handler(CommandHandler("start", cmd_start))
    app.add_handler(CommandHandler("menu", cmd_menu))
    app.add_handler(CommandHandler("howurl", cmd_howurl))
    app.add_handler(CommandHandler("diag", cmd_diag))
    app.add_handler(CommandHandler("total", cmd_total))
    app.add_handler(CommandHandler("mode", cmd_mode))
    app.add_handler(CallbackQueryHandler(on_callback))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, message_router))
    app.run_polling()


if __name__ == "__main__":
    main()
