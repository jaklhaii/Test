# language: Python 3.11, file: bot.py
# v21c: buttons fixed (safe callback + safe_edit). level-win robust retry:
#       40 attempts, 0.5s→1.5s adaptive backoff on "wait a moment".
#       L1..79 win-only @0.2s. 2s pause. L80 win + add_score(total).
#       Rest of v21b unchanged.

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
import httpx
import requests
from telegram import Update, InlineKeyboardButton, InlineKeyboardMarkup
from telegram.ext import (Application, CommandHandler, MessageHandler,
                          CallbackQueryHandler, ContextTypes, filters)

BOT_VERSION = "v21c"
API_BASE = "https://game-marble-api.jarvis.com.vn"
GATEWAY = "https://game-marble-gateway.jarvis.com.vn"
GAME_HOST = "https://game-marble.jarvis.com.vn"
BUILD_DIR = f"{GAME_HOST}/Build"
BUILD_VER = "2026122401"

BOT_TOKEN = (os.environ.get("TG_BOT_TOKEN") or "").strip() or "9103312746:AAFlhLAKBERTUJbGRGdWM85eOSOGToiclDM"
PHONE_DEFAULT = (os.environ.get("MJ_PHONE") or "").strip() or "09660377241"
USERNAME_DEFAULT = (os.environ.get("MJ_USERNAME") or "").strip() or "Mîñ Khâñt"
DEFAULT_TOTAL = int((os.environ.get("MJ_TOTAL") or "").strip() or "60000000")

MAX_LEVEL = 80
SCORE_LEVEL = 80
DEFAULT_EVENT_ID = 121
SECRET_OFFSET = 29008093
SECRET_LEN = 78
CACHE_FILE = Path.home() / ".marble_secret.json"
ACCOUNT_MAP_FILE = Path.home() / ".marble_account_map.json"
SECRET: str | None = None
TIMEOUT = aiohttp.ClientTimeout(total=60, connect=15, sock_read=45)
user_state: dict[int, dict] = {}

LEVEL_COOLDOWN = 0.2
RETRY_WAIT = 0.5
WIN_BACKOFF_MAX = 1.5
MAX_WIN_RETRIES = 40
PLAY_PAUSE_BEFORE_80 = 2.0
_last_level_win_ts = 0.0


def get_state(uid: int) -> dict:
    return user_state.setdefault(uid, {
        "stage": "need_input", "token": None, "sub": None,
        "username_raw": None, "username_mojibake": None,
        "phone": None, "input_type": None,
        "jwt": None, "user_id": None, "username": None,
        "game_phone": None,
        "access_token": None, "msisdn": None, "lang": "en",
        "game_url": None, "turns": None,
        "phone_attempts": 0,
        "total": DEFAULT_TOTAL, "mode": "linear",
    })


# ================= Progress =================

class Progress:
    def __init__(self, msg):
        self.msg = msg
        self.last_pct = -100
        self.last_text = ""
        self.last_send_time = 0.0

    async def cb(self, pct: int, text: str):
        now = time.time()
        should = (
            pct - self.last_pct >= 3
            or pct == 100
            or (text != self.last_text and pct % 5 == 0)
        )
        if should and (now - self.last_send_time) >= 1.5:
            self.last_pct = pct
            self.last_text = text
            self.last_send_time = now
            try:
                await self.msg.edit_text(f"[{pct}%] {text}")
            except Exception as e:
                # "not modified" is harmless — ignore
                if "not modified" not in str(e).lower():
                    print(f"[!] progress edit failed: {type(e).__name__}: {e}")


# ================= Account map =================

def load_account_map() -> dict:
    if ACCOUNT_MAP_FILE.exists():
        try:
            return json.loads(ACCOUNT_MAP_FILE.read_text())
        except Exception:
            return {}
    return {}


def save_account_map(m: dict):
    try:
        ACCOUNT_MAP_FILE.write_text(json.dumps(m, indent=2))
    except Exception as e:
        print(f"[!] save: {e}")


# ================= Token helpers =================

def _jwt_claims(token: str) -> dict | None:
    try:
        parts = token.split(".")
        if len(parts) != 3:
            return None
        p = parts[1]
        p += "=" * (-len(p) % 4)
        return json.loads(base64.urlsafe_b64decode(p))
    except Exception:
        return None


def _is_jwt(text: str) -> bool:
    parts = text.split(".")
    return len(parts) == 3 and all(len(p) > 0 for p in parts)


def _is_game_jwt(token: str) -> bool:
    claims = _jwt_claims(token) or {}
    return "user_id" in claims and "azp" not in claims


def to_mojibake(s: str) -> str:
    if not s:
        return ""
    try:
        return s.encode("utf-8").decode("latin-1")
    except Exception:
        return s


def _clean_input(text: str) -> str:
    for ch in ("\u200b", "\u200c", "\u200d", "\ufeff", "\u2060", "\xa0"):
        text = text.replace(ch, "")
    return text.strip()


def parse_game_url(text: str) -> dict | None:
    if not text or not isinstance(text, str):
        return None
    if "game-marble.jarvis.com.vn/myid" not in text:
        return None
    parsed = urlparse(text.strip())
    qs = parse_qs(parsed.query)
    if "access_token" not in qs:
        return None
    return {
        "msisdn": qs.get("msisdn", [PHONE_DEFAULT])[0],
        "access_token": qs["access_token"][0],
        "username": qs.get("username", [USERNAME_DEFAULT])[0],
        "lang": qs.get("lang", ["en"])[0],
        "game_url": text.strip(),
    }


# ================= Secret extraction =================

def _is_valid_secret(s: str) -> bool:
    return isinstance(s, str) and len(s) == SECRET_LEN and re.fullmatch(r"[a-z0-9]{78}", s) is not None


async def _download_one_file(url: str, dest: Path, label: str,
                              pct_start: int, pct_end: int,
                              progress_cb=None, max_retries: int = 4) -> bool:
    last_err = None
    for attempt in range(max_retries):
        try:
            existing = dest.stat().st_size if dest.exists() else 0
            hdrs = {}
            if existing > 0:
                hdrs["Range"] = f"bytes={existing}-"

            timeout = httpx.Timeout(connect=20, read=120, write=30, pool=20)
            async with httpx.AsyncClient(timeout=timeout, follow_redirects=True) as client:
                async with client.stream("GET", url, headers=hdrs) as r:
                    if r.status_code not in (200, 206):
                        raise RuntimeError(f"HTTP {r.status_code}")
                    cl = int(r.headers.get("content-length", 0) or 0)
                    total = (cl + existing) if r.status_code == 206 else cl
                    mode = "ab" if r.status_code == 206 else "wb"

                    downloaded = existing
                    last_sent = -1
                    with open(dest, mode) as f:
                        async for chunk in r.aiter_bytes(chunk_size=131072):
                            if not chunk:
                                continue
                            f.write(chunk)
                            downloaded += len(chunk)
                            if total and progress_cb:
                                dl_pct = min(1.0, downloaded / total)
                                cur = pct_start + int((pct_end - pct_start) * dl_pct)
                                if cur - last_sent >= 2:
                                    last_sent = cur
                                    try:
                                        await progress_cb(cur, f"download {label} {int(dl_pct*100)}%")
                                    except Exception:
                                        pass

                    if total and downloaded < total:
                        print(f"[!] {label}: {downloaded}/{total} — retry {attempt+1}/{max_retries}")
                        await asyncio.sleep(2)
                        continue

                    if progress_cb:
                        try:
                            await progress_cb(pct_end, f"download {label} 100%")
                        except Exception:
                            pass
                    return True

        except httpx.TimeoutException as e:
            last_err = e
            print(f"[!] {label} timeout attempt {attempt+1}: {e}")
            if attempt < max_retries - 1:
                await asyncio.sleep(2)
        except Exception as e:
            last_err = e
            print(f"[!] {label} attempt {attempt+1}: {type(e).__name__}: {e}")
            if attempt < max_retries - 1:
                await asyncio.sleep(2)
    print(f"[!] {label} final error: {last_err}")
    return False


async def _download_build_files_async(progress_cb=None):
    tmp = Path(tempfile.mkdtemp(prefix="mj_build_"))
    paths = {}
    files = [
        ("BuildFolder.data.gz", "data", 5, 22),
        ("BuildFolder.wasm.gz", "wasm", 22, 40),
    ]
    for name, label, pct_start, pct_end in files:
        url = f"{BUILD_DIR}/{name}?v={BUILD_VER}"
        dest = tmp / name
        if progress_cb:
            try:
                await progress_cb(pct_start, f"download {label} (start)")
            except Exception:
                pass
        ok = await _download_one_file(url, dest, label, pct_start, pct_end,
                                       progress_cb, max_retries=4)
        if not ok:
            raise RuntimeError(f"{label} download failed after retries")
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


def _fresh_nonce():
    return "".join(_secrets.choice(string.ascii_letters + string.digits) for _ in range(100))


def _sign_payload(secret, payload):
    payload["timestamp"] = int(time.time())
    payload["nonce"] = _fresh_nonce()
    body = json.dumps(payload, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    sig = hmac.new(secret.strip().encode("utf-8"), body, hashlib.sha256).hexdigest()
    return body, sig


# ================= Gateway =================

async def gateway_call(myid_token: str, phone: str, username_moji: str) -> dict:
    result = {"status": None, "location": "", "body_preview": "",
              "game_url": None, "game_access_token": None,
              "error": None, "method": None, "timing_ms": None}
    headers = {
        "Host": "game-marble-gateway.jarvis.com.vn",
        "User-Agent": ("Mozilla/5.0 (Linux; Android 11; TECNO KG5k Build/RP1A.201005.001; wv) "
                       "AppleWebKit/537.36 (KHTML, like Gecko) Version/4.0 Chrome/159.0.8154.107 "
                       "Mobile Safari/537.36"),
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "phone-number": phone,
        "access-token": myid_token,
        "avatar": "", "lang": "en",
        "username": username_moji,
        "x-requested-with": "com.mytel.myid",
        "sec-fetch-site": "none", "sec-fetch-mode": "navigate",
        "sec-fetch-user": "?1", "sec-fetch-dest": "document",
        "accept-language": "en,en-US;q=0.9,my-MM;q=0.8,my;q=0.7",
    }
    url = (f"{GATEWAY}/mytel/auto-login?uuid=9a8f559f0e6ca3eb401f5737600650ef"
           f"&mcuid=a898093191f4dbeb8231ad4130265c9e&mcapp=myid")
    t0 = time.time()
    try:
        def _do_req():
            return requests.Session().get(url, headers=headers,
                                          allow_redirects=False, timeout=15)
        resp = await asyncio.to_thread(_do_req)
        result["method"] = "requests-session"
        result["timing_ms"] = int((time.time() - t0) * 1000)
        result["status"] = resp.status_code
        result["location"] = resp.headers.get("Location", "")
        result["body_preview"] = resp.text[:500]
    except Exception as e:
        result["error"] = f"{type(e).__name__}: {e}"
        result["timing_ms"] = int((time.time() - t0) * 1000)
        return result

    for cand in (result["location"], result["body_preview"]):
        if not cand or "access_token=" not in cand:
            continue
        if "game-marble.jarvis.com.vn/myid" in cand:
            result["game_url"] = cand
            parsed = parse_qs(urlparse(cand).query)
            if "access_token" in parsed:
                result["game_access_token"] = parsed["access_token"][0]
            break
        q = urlparse(cand).query if "?" in cand else cand.split("?", 1)[-1]
        parsed = parse_qs(q)
        if "access_token" in parsed:
            result["game_access_token"] = parsed["access_token"][0]
            result["game_url"] = (f"{GAME_HOST}/myid?msisdn={phone}"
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
        raise RuntimeError(f"Login failed: {data.get('message', '?')}")
    return jwt, res.get("userId"), res.get("username") or msisdn, res


async def get_wallet(session, jwt, user_id, username):
    url = f"{API_BASE}/api/user/get-all-data?userId={user_id}&username={username}"
    headers = {"Authorization": f"Bearer {jwt}", "Content-Type": "application/json"}
    async with session.get(url, headers=headers) as r:
        data = await r.json()
    res = data.get("result") or {}
    return {
        "currentEventId": res.get("currentEventId", DEFAULT_EVENT_ID),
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


def pick_event_id(wallet, active_events):
    eid = wallet.get("currentEventId")
    if isinstance(eid, int) and eid > 0:
        return eid
    for ev in active_events:
        if isinstance(ev, dict) and (ev.get("active") is True or ev.get("status") == "ACTIVE"):
            v = ev.get("eventId") or ev.get("id")
            if isinstance(v, int):
                return v
    return DEFAULT_EVENT_ID


async def get_leaderboard(session, jwt, user_id, event_id):
    url = (f"{API_BASE}/api/event/get_leaderboard"
           f"?userId={user_id}&eventId={event_id}&page=0&size=100")
    headers = {"Authorization": f"Bearer {jwt}", "Content-Type": "application/json"}
    async with session.get(url, headers=headers) as r:
        try:
            return await r.json()
        except Exception:
            return {}


def parse_leaderboard_my_score(lb_data: dict, user_id: int):
    res = lb_data.get("result")
    if not isinstance(res, dict):
        return None, None
    my_score = res.get("myScore") or res.get("score") or res.get("totalScore")
    my_rank = res.get("myRank") or res.get("rank")
    if my_score is not None:
        return my_score, my_rank
    items = None
    for key in ("list", "items", "data", "records", "leaderboard"):
        v = res.get(key)
        if isinstance(v, list):
            items = v
            break
    if isinstance(res, list):
        items = res
    if items:
        for it in items:
            if not isinstance(it, dict):
                continue
            if it.get("userId") == user_id or it.get("user_id") == user_id:
                return (it.get("score") or it.get("totalScore") or it.get("myScore"),
                        it.get("rank") or it.get("myRank"))
    return None, None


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


# ================= Win-only helper (robust) =================

async def win_only_level_for(session, jwt, user_id, level: int) -> dict:
    """level-win only. Retries on 400 'wait a moment' until 200 or MAX_WIN_RETRIES.
    Backoff: 0.5s → 1.5s (grows 1.3x per retry)."""
    global _last_level_win_ts
    win_status = None
    win_msg = ""
    backoff = RETRY_WAIT
    for attempt in range(MAX_WIN_RETRIES):
        now = time.time()
        wait = LEVEL_COOLDOWN - (now - _last_level_win_ts)
        if wait > 0:
            await asyncio.sleep(wait)
        r = await post_signed(session, "/api/holiday/level-win", jwt,
                              {"userId": user_id, "level": level})
        win_status = r.get("status")
        win_msg = (r.get("json") or {}).get("message", "") or ""
        _last_level_win_ts = time.time()
        if win_status == 200:
            return {"ok": True, "status": 200, "attempts": attempt + 1}
        if win_status == 400 and "wait" in win_msg.lower():
            if attempt == 0 or (attempt + 1) % 5 == 0:
                print(f"[!] L{level} cooldown ({attempt+1}/{MAX_WIN_RETRIES}) "
                      f"— wait {backoff:.1f}s")
            await asyncio.sleep(backoff)
            backoff = min(backoff * 1.3, WIN_BACKOFF_MAX)
            continue
        # non-"wait" error — brief retry, then break
        if attempt < 5:
            await asyncio.sleep(backoff)
            continue
        break
    return {"ok": False, "status": win_status, "msg": win_msg}


# ================= Resolve =================

async def do_resolve(uid: int, phone_hint: str | None = None,
                     progress_cb=None) -> dict:
    global SECRET
    st = get_state(uid)
    SECRET = None

    async def cb(pct, text):
        if progress_cb:
            await progress_cb(pct, text)

    input_type = st.get("input_type")

    if input_type == "game_url":
        parsed = parse_game_url(st.get("input") or "")
        if not parsed:
            raise RuntimeError("invalid game URL")
        await cb(5, "game URL parse")
        st["access_token"] = parsed["access_token"]
        st["msisdn"] = parsed["msisdn"]
        st["lang"] = parsed["lang"]
        st["username_mojibake"] = parsed["username"]
        st["game_url"] = parsed["game_url"]
    elif input_type == "myid_jwt":
        token = st.get("token")
        if not token:
            raise RuntimeError("no token")
        sub = st.get("sub")
        display_moji = st.get("username_mojibake") or USERNAME_DEFAULT

        await cb(5, "download build files")
        data_p, wasm_p = await _download_build_files_async(cb)
        await cb(40, "extract secret candidates")
        cands = await asyncio.to_thread(_extract_secret_candidates, data_p, wasm_p)
        cands = [c.strip() for c in cands if _is_valid_secret(c.strip())]
        if not cands:
            raise RuntimeError("no 78-char candidate")
        print(f"[*] {len(cands)} candidate(s)")
        await cb(45, f"{len(cands)} candidate(s)")

        account_map = load_account_map()
        attempts = []
        if phone_hint:
            attempts.append(("hint", phone_hint))
        if sub and sub in account_map and account_map[sub].get("phone"):
            attempts.append(("saved", account_map[sub]["phone"]))
        attempts.append(("env", PHONE_DEFAULT))
        attempts.append(("empty", ""))

        gw = None
        phone_used = None
        for idx, (source, phone) in enumerate(attempts):
            await cb(45 + idx * 3, f"gateway ({source})")
            g = await gateway_call(token, phone, display_moji)
            if g.get("status") in (301, 302, 303, 307, 308) and g.get("game_url"):
                gw = g
                phone_used = phone
                break
            gw = g

        if not gw or not gw.get("game_url"):
            return {"need_phone": True}

        parsed = parse_game_url(gw.get("game_url") or "")
        if not parsed:
            raise RuntimeError("gateway URL parse failed")
        st["access_token"] = parsed["access_token"]
        st["msisdn"] = parsed["msisdn"]
        st["lang"] = parsed["lang"]
        st["game_url"] = gw["game_url"]
        st["phone"] = phone_used

        if sub:
            account_map[sub] = {
                "phone": phone_used,
                "username_raw": st.get("username_raw", ""),
                "username_mojibake": display_moji,
                "last_ok": int(time.time()),
            }
            save_account_map(account_map)
        await cb(58, f"game URL ✓ ({phone_used})")
    else:
        raise RuntimeError("unknown input_type")

    await cb(60, "login → JWT")
    async with aiohttp.ClientSession(timeout=TIMEOUT) as session:
        jwt, user_id, server_username, login_result = await login_zero_sig(
            session, st["access_token"], st["msisdn"],
            st.get("username_mojibake") or USERNAME_DEFAULT, st["lang"])
        st["jwt"] = jwt
        st["user_id"] = user_id
        st["username"] = server_username
        game_phone = login_result.get("phoneNumber") or server_username
        st["game_phone"] = game_phone

        await cb(65, "wallet")
        wallet = await get_wallet(session, jwt, user_id, server_username)

        if input_type == "myid_jwt":
            await cb(68, f"probe secret 0/{len(cands)}")
            found = False
            for i, secret in enumerate(cands):
                pct = 68 + int((i + 1) / len(cands) * 22)
                await cb(pct, f"probe secret {i+1}/{len(cands)}")
                if await _probe_sync(session, secret, jwt, user_id, server_username, wallet):
                    SECRET = secret
                    CACHE_FILE.write_text(json.dumps({"secret": SECRET}))
                    found = True
                    print(f"[+] secret: {SECRET[:12]}...")
                    break
                await asyncio.sleep(0.1)
            if not found:
                raise RuntimeError("all candidates 401")
        else:
            if CACHE_FILE.exists():
                try:
                    cached = json.loads(CACHE_FILE.read_text()).get("secret")
                    if cached and _is_valid_secret(cached):
                        if await _probe_sync(session, cached, jwt, user_id, server_username, wallet):
                            SECRET = cached
                            print(f"[+] secret (cached): {SECRET[:12]}...")
                except Exception:
                    pass
            if not SECRET:
                await cb(70, "download build files")
                data_p, wasm_p = await _download_build_files_async(cb)
                cands = await asyncio.to_thread(_extract_secret_candidates, data_p, wasm_p)
                cands = [c.strip() for c in cands if _is_valid_secret(c.strip())]
                found = False
                for i, secret in enumerate(cands):
                    await cb(80 + int((i + 1) / max(1, len(cands)) * 15),
                             f"probe secret {i+1}/{len(cands)}")
                    if await _probe_sync(session, secret, jwt, user_id, server_username, wallet):
                        SECRET = secret
                        CACHE_FILE.write_text(json.dumps({"secret": SECRET}))
                        found = True
                        break
                    await asyncio.sleep(0.1)
                if not found:
                    raise RuntimeError("all candidates 401")

        await cb(92, "turns")
        turns = {
            "turnBuy": wallet["turnBuy"],
            "turnFree": wallet["turnFree"],
            "available": wallet["turnBuy"] + wallet["turnFree"],
            "lastLevel": wallet["lastLevel"],
        }
        st["turns"] = turns

        if sub:
            account_map = load_account_map()
            if sub in account_map:
                account_map[sub]["user_id"] = user_id
                account_map[sub]["turns"] = turns
                account_map[sub]["game_phone"] = game_phone
                save_account_map(account_map)

        await cb(98, "saving")

    st["stage"] = "ready"
    st["phone_attempts"] = 0
    await cb(100, "ready")
    return {"need_phone": False}


# ================= Stage play =================

async def stage_play(uid: int, progress_cb=None) -> str:
    global SECRET
    st = get_state(uid)
    if st["stage"] != "ready":
        raise RuntimeError("not ready")
    if not SECRET or not _is_valid_secret(SECRET):
        raise RuntimeError("secret invalid")

    async with aiohttp.ClientSession(timeout=TIMEOUT) as session:
        jwt = st["jwt"]; user_id = st["user_id"]; username = st["username"]
        wallet = await get_wallet(session, jwt, user_id, username)
        active_events = await get_active_events(session, jwt, user_id, username)
        event_id = pick_event_id(wallet, active_events)
        available = wallet["turnBuy"] + wallet["turnFree"]
        playable = min(available, MAX_LEVEL)

        if playable <= 0:
            raise RuntimeError(f"No turns (turnBuy={wallet['turnBuy']})")

        lb_b = await get_leaderboard(session, jwt, user_id, event_id)
        before_score, before_rank = parse_leaderboard_my_score(lb_b, user_id)
        if before_score is None:
            before_score = 0

        cur_last = wallet.get("lastLevel", 1)
        cur_last = max(1, min(cur_last, MAX_LEVEL))

        lows = list(range(cur_last, SCORE_LEVEL)) + list(range(1, cur_last))
        lows = [l for l in lows if 1 <= l <= SCORE_LEVEL - 1][:playable]

        total_score = int(st["total"])

        # Entry sync
        r = await post_signed(session, "/api/user/sync-data", jwt, {
            "userId": user_id, "username": username, "eventId": event_id,
            "lastLevel": wallet["lastLevel"],
            "turnBuy": wallet["turnBuy"], "turnFree": wallet["turnFree"],
            "booster1": wallet["booster1"], "booster2": wallet["booster2"],
            "booster3": wallet["booster3"], "booster4": wallet["booster4"],
            "booster5": wallet["booster5"], "ruby": wallet["ruby"]})
        if r.get("status") == 200:
            eres = (r.get("json") or {}).get("result") or {}
            for k in ("turnBuy", "turnFree", "lastLevel"):
                if eres.get(k) is not None:
                    wallet[k] = eres[k]

        # Phase 1: L1..79 win-only (robust retry)
        ok = 0; fail = 0; fails = []
        for idx, lvl in enumerate(lows, 1):
            if progress_cb and (idx == 1 or idx % 5 == 0 or idx == len(lows)):
                pct = int(idx / max(1, len(lows)) * 70)
                await progress_cb(pct, f"win L{lvl} ({idx}/{len(lows)}) @0.2s")
            r = await win_only_level_for(session, jwt, user_id, lvl)
            if r["ok"]:
                ok += 1
            else:
                fail += 1
                fails.append(f"L{lvl} win {r.get('status')} {r.get('msg', '')[:60]}")

        # Phase 2: pause → L80 win → add_score
        if progress_cb:
            await progress_cb(72, f"pause {PLAY_PAUSE_BEFORE_80:.1f}s → L80")
        await asyncio.sleep(PLAY_PAUSE_BEFORE_80)

        r80 = await win_only_level_for(session, jwt, user_id, SCORE_LEVEL)
        if r80["ok"]:
            ok += 1
            if progress_cb:
                await progress_cb(80, f"L{SCORE_LEVEL} add_score {total_score:,}")
            r = await post_signed(session, "/api/event/add_score", jwt, {
                "userId": user_id, "username": username,
                "eventId": event_id, "level": SCORE_LEVEL, "score": total_score})
            if r.get("status") != 200:
                fail += 1
                fails.append(f"L{SCORE_LEVEL} add_score {r.get('status')} "
                             f"{(r.get('json') or {}).get('message', '')[:60]}")
        else:
            fail += 1
            fails.append(f"L{SCORE_LEVEL} win {r80.get('status')} {r80.get('msg', '')[:60]}")

        # Post sync — lastLevel = 80
        new_last = MAX_LEVEL if SCORE_LEVEL >= wallet["lastLevel"] else wallet["lastLevel"]
        r = await post_signed(session, "/api/user/sync-data", jwt, {
            "userId": user_id, "username": username, "eventId": event_id,
            "lastLevel": new_last,
            "turnBuy": wallet["turnBuy"], "turnFree": wallet["turnFree"],
            "booster1": wallet["booster1"], "booster2": wallet["booster2"],
            "booster3": wallet["booster3"], "booster4": wallet["booster4"],
            "booster5": wallet["booster5"], "ruby": wallet["ruby"]})
        if r.get("status") == 200:
            pres = (r.get("json") or {}).get("result") or {}
            wallet["lastLevel"] = pres.get("lastLevel", new_last)
        else:
            wallet["lastLevel"] = new_last

        try:
            wallet = await get_wallet(session, jwt, user_id, username)
        except Exception:
            pass

        lb_a = await get_leaderboard(session, jwt, user_id, event_id)
        after_score, after_rank = parse_leaderboard_my_score(lb_a, user_id)
        if after_score is None:
            after_score = before_score

        new_turns = {"turnBuy": wallet["turnBuy"], "turnFree": wallet["turnFree"],
                     "available": wallet["turnBuy"] + wallet["turnFree"],
                     "lastLevel": wallet["lastLevel"]}
        st["turns"] = new_turns
        sub = st.get("sub")
        if sub:
            account_map = load_account_map()
            if sub in account_map:
                account_map[sub]["turns"] = new_turns
                save_account_map(account_map)

        lines = [
            f"v21c | win-only L1..79 @0.2s + {PLAY_PAUSE_BEFORE_80:.1f}s pause + L80 win+score",
            f"Order start L{cur_last} | win levels: {len(lows)}",
            f"Win OK: {ok} | Fail: {fail}",
            f"L80 add_score: {total_score:,}",
            f"Turns after: {wallet['turnBuy']} | lastLevel: {wallet['lastLevel']}",
            f"Score: {before_score} → {after_score} (rank {before_rank} → {after_rank})",
        ]
        if fails:
            lines.append(f"fails: {fails[:6]}")
        return "\n".join(lines)


# ================= Safe callback edit =================

async def _safe_edit(q, text: str, reply_markup=None):
    """Edit callback message; ignore 'not modified'; fall back to reply if edit fails."""
    try:
        await q.edit_message_text(text, reply_markup=reply_markup)
    except Exception as e:
        if "not modified" in str(e).lower():
            return
        print(f"[!] edit: {type(e).__name__}: {e}")
        try:
            await q.message.reply_text(text, reply_markup=reply_markup)
        except Exception as e2:
            print(f"[!] fallback reply: {type(e2).__name__}: {e2}")


# ================= UI =================

def menu_text(uid: int) -> str:
    st = get_state(uid)
    if st["stage"] == "need_phone":
        attempts = st.get("phone_attempts", 0)
        uname = (st.get("username_raw") or "?")[:25]
        if attempts > 0:
            return (f"📱 Phone မှားနေပါ ({attempts} attempt{'s' if attempts > 1 else ''})\n\n"
                    f"username: {uname}\n\n"
                    f"အခြား phone ကို ပို့ပါ\n"
                    f"ဥပမာ — 09660998888")
        return (f"📱 Phone number လိုတယ်\n\n"
                f"username: {uname}\n\n"
                f"account ရဲ့ phone ကိုပို့ပါ\n"
                f"ဥပမာ — 09666666666")
    if st["stage"] == "need_input":
        accs = load_account_map()
        return (f"Marble Jumble Bot {BOT_VERSION}\n"
                f"────────────────\n\n"
                f"MyID token (eyJ...) သို့မဟုတ် game URL ပို့ပါ\n\n"
                f"Auto-extract:\n"
                f"• username: token ကနေ\n"
                f"• phone: login response ကနေ\n"
                f"• secret: build ကနေ (progress %)\n\n"
                f"Accounts: {len(accs)}")
    if st["stage"] == "ready":
        t = st.get("turns") or {}
        avail = t.get("available", 0)
        playable = min(avail, MAX_LEVEL)
        ll = t.get("lastLevel", "?")
        return (f"✓ Username: {st.get('username_raw') or '?'}\n"
                f"✓ Phone: {st.get('game_phone') or st.get('phone') or '?'}\n"
                f"✓ userId: {st.get('user_id', '?')} | lastLevel: {ll}\n"
                f"✓ Turns: {avail} (playable {playable}/{MAX_LEVEL})")
    return "⏳ ..."


def menu_keyboard(uid: int) -> InlineKeyboardMarkup:
    st = get_state(uid)
    if st["stage"] == "ready":
        t = st.get("turns") or {}
        playable = min(t.get("available", 0), MAX_LEVEL) or MAX_LEVEL
        return InlineKeyboardMarkup([
            [InlineKeyboardButton(f"▶ Play ({playable})", callback_data="act_play")],
            [InlineKeyboardButton("Turns", callback_data="act_turns"),
             InlineKeyboardButton("Accounts", callback_data="act_list")],
            [InlineKeyboardButton("Help", callback_data="act_help")],
        ])
    if st["stage"] == "need_input":
        return InlineKeyboardMarkup([
            [InlineKeyboardButton("Accounts", callback_data="act_list"),
             InlineKeyboardButton("Turns", callback_data="act_turns")],
            [InlineKeyboardButton("Help", callback_data="act_help")],
        ])
    if st["stage"] == "need_phone":
        return InlineKeyboardMarkup([
            [InlineKeyboardButton("Cancel", callback_data="act_cancel")],
        ])
    return InlineKeyboardMarkup([])


# ================= Handlers =================

async def cmd_start(update, ctx):
    uid = update.effective_user.id
    await update.message.reply_text(menu_text(uid), reply_markup=menu_keyboard(uid))


async def cmd_menu(update, ctx):
    uid = update.effective_user.id
    await update.message.reply_text(menu_text(uid), reply_markup=menu_keyboard(uid))


async def cmd_turns(update, ctx):
    uid = update.effective_user.id
    st = get_state(uid)
    t = st.get("turns")
    if not t:
        await update.message.reply_text("Turns: (token resolve လုပ်ပြီးမှ)")
        return
    await update.message.reply_text(
        f"turnBuy: {t['turnBuy']}\n"
        f"turnFree: {t['turnFree']}\n"
        f"available: {t['available']}\n"
        f"lastLevel: {t.get('lastLevel', '?')}\n"
        f"playable: {min(t['available'], MAX_LEVEL)}/{MAX_LEVEL}")


async def cmd_list(update, ctx):
    accs = load_account_map()
    if not accs:
        await update.message.reply_text("Account မရှိသေးပါ")
        return
    lines = [f"Accounts ({len(accs)}):"]
    for sub, a in accs.items():
        t = a.get("turns") or {}
        avail = t.get("available", "?")
        lines.append(f"• {a.get('phone', '?')} | {a.get('username_raw', '?')} | turns={avail}")
    await update.message.reply_text("\n".join(lines))


async def cmd_howurl(update, ctx):
    await update.message.reply_text(
        "Game URL ရနည်း:\n"
        "Termux: auto_login_marble.py → Redirect Location copy\n"
        "Laptop: F12 → Network → myid?msisdn=... URL copy")


async def cmd_diag(update, ctx):
    uid = update.effective_user.id
    st = get_state(uid)
    lines = [f"Bot {BOT_VERSION}"]
    for host in ("game-marble-gateway.jarvis.com.vn", "game-marble-api.jarvis.com.vn"):
        try:
            ip = socket.gethostbyname(host)
            lines.append(f"DNS {host.split('.')[0]}: {ip}")
        except Exception as e:
            lines.append(f"DNS FAIL: {e}")
    lines.append(f"stage={st.get('stage')} phone={st.get('phone', '?')}")
    accs = load_account_map()
    lines.append(f"accounts={len(accs)}")
    await update.message.reply_text("\n".join(lines))


async def cmd_total(update, ctx):
    uid = update.effective_user.id
    st = get_state(uid)
    if not ctx.args:
        await update.message.reply_text(f"Current: {st['total']:,}\nUsage: /total <number>")
        return
    try:
        n = int(ctx.args[0])
        if n < 0:
            raise ValueError
        st["total"] = n
        await update.message.reply_text(f"Total: {n:,}")
    except ValueError:
        await update.message.reply_text("number ပို့ပါ")


async def cmd_mode(update, ctx):
    uid = update.effective_user.id
    st = get_state(uid)
    if not ctx.args or ctx.args[0] not in ("linear", "growing", "uniform"):
        await update.message.reply_text(f"Current: {st['mode']}\nUsage: /mode linear|growing|uniform")
        return
    st["mode"] = ctx.args[0]
    await update.message.reply_text(f"Mode: {ctx.args[0]}")


async def _run_resolve_with_progress(uid: int, msg, phone_hint: str | None = None):
    st = get_state(uid)
    progress = Progress(msg)

    try:
        res = await do_resolve(uid, phone_hint=phone_hint, progress_cb=progress.cb)
        if res.get("need_phone"):
            st["stage"] = "need_phone"
            try:
                await msg.edit_text(menu_text(uid), reply_markup=menu_keyboard(uid))
            except Exception:
                await msg.edit_text(menu_text(uid))
            return
        try:
            await msg.edit_text(menu_text(uid), reply_markup=menu_keyboard(uid))
        except Exception:
            await msg.edit_text(menu_text(uid))
    except Exception as e:
        st["stage"] = "need_input"
        try:
            await msg.edit_text(f"✗ {type(e).__name__}: {e}",
                                reply_markup=menu_keyboard(uid))
        except Exception:
            await msg.edit_text(f"✗ {type(e).__name__}: {e}")


async def handle_input(update, ctx):
    uid = update.effective_user.id
    st = get_state(uid)
    text = _clean_input(update.message.text or "")

    if st["stage"] == "need_phone":
        if not re.fullmatch(r"0\d{8,10}", text):
            await update.message.reply_text("Phone ပုံစံ မှားနေပါ\nဥပမာ — 09660377241")
            return
        st["phone_attempts"] = st.get("phone_attempts", 0) + 1
        sub = st.get("sub")
        if sub:
            account_map = load_account_map()
            account_map[sub] = {
                "phone": text,
                "username_raw": st.get("username_raw", ""),
                "username_mojibake": st.get("username_mojibake", ""),
                "last_ok": int(time.time()),
            }
            save_account_map(account_map)
        st["stage"] = "resolving"
        st["phone"] = text
        msg = await update.message.reply_text("⏳ Resolving...")
        await _run_resolve_with_progress(uid, msg, phone_hint=text)
        return

    parsed = parse_game_url(text)
    if parsed:
        st["input"] = text
        st["input_type"] = "game_url"
        st["msisdn"] = parsed["msisdn"]
        st["username_mojibake"] = parsed["username"]
        st["username_raw"] = parsed["username"]
        st["phone"] = parsed["msisdn"]
        st["stage"] = "resolving"
        msg = await update.message.reply_text("⏳ Resolving game URL...")
        await _run_resolve_with_progress(uid, msg)
        return

    if _is_jwt(text):
        if _is_game_jwt(text):
            await update.message.reply_text(
                "⚠ ဒါက game JWT — MyID token မဟုတ်ပါ\n"
                "MyID token (eyJ... ~1285 chars) ပို့ပါ")
            return

        claims = _jwt_claims(text) or {}
        sub = claims.get("sub")
        display_raw = claims.get("preferred_username", "") or ""
        display_moji = to_mojibake(display_raw) if display_raw else USERNAME_DEFAULT

        st["token"] = text
        st["input"] = text
        st["input_type"] = "myid_jwt"
        st["sub"] = sub
        st["username_raw"] = display_raw
        st["username_mojibake"] = display_moji
        st["stage"] = "resolving"
        st["phone_attempts"] = 0

        msg = await update.message.reply_text(
            f"✓ Username: {display_raw}\n"
            f"  (from token auto)\n\n"
            f"⏳ Resolving...")
        await _run_resolve_with_progress(uid, msg)
        return

    await update.message.reply_text(
        "MyID token (eyJ...) သို့မဟုတ် game URL ပို့ပါ")


async def on_callback(update, ctx):
    q = update.callback_query
    uid = q.from_user.id

    # acknowledge click first — swallow errors so handler never dies
    try:
        await q.answer()
    except Exception as e:
        print(f"[!] answer: {type(e).__name__}: {e}")

    try:
        st = get_state(uid)
        data = q.data

        if data == "act_play":
            if st["stage"] != "ready":
                await _safe_edit(q, "Play not ready", reply_markup=menu_keyboard(uid))
                return
            await _safe_edit(q, "▶ Starting... (v21c: robust win retry on 'wait a moment')")
            progress = Progress(q.message)
            try:
                result = await stage_play(uid, progress.cb)
                await _safe_edit(q, result,
                    reply_markup=InlineKeyboardMarkup(
                        [[InlineKeyboardButton("Menu", callback_data="act_back")]]))
            except Exception as e:
                await _safe_edit(q, f"✗ {type(e).__name__}: {e}",
                    reply_markup=InlineKeyboardMarkup(
                        [[InlineKeyboardButton("Menu", callback_data="act_back")]]))
            return

        if data == "act_turns":
            t = st.get("turns")
            if not t:
                await _safe_edit(q, "Turns: (token resolve လုပ်ပြီးမှ)",
                    reply_markup=InlineKeyboardMarkup(
                        [[InlineKeyboardButton("Back", callback_data="act_back")]]))
                return
            await _safe_edit(q,
                f"turnBuy: {t['turnBuy']}\n"
                f"turnFree: {t['turnFree']}\n"
                f"available: {t['available']}\n"
                f"lastLevel: {t.get('lastLevel', '?')}\n"
                f"playable: {min(t['available'], MAX_LEVEL)}/{MAX_LEVEL}",
                reply_markup=InlineKeyboardMarkup(
                    [[InlineKeyboardButton("Back", callback_data="act_back")]]))
            return

        if data == "act_list":
            accs = load_account_map()
            if not accs:
                await _safe_edit(q, "Account မရှိသေးပါ",
                    reply_markup=InlineKeyboardMarkup(
                        [[InlineKeyboardButton("Back", callback_data="act_back")]]))
                return
            lines = [f"Accounts ({len(accs)}):"]
            for sub, a in accs.items():
                t = a.get("turns") or {}
                avail = t.get("available", "?")
                lines.append(f"• {a.get('phone', '?')} | {a.get('username_raw', '?')} | turns={avail}")
            await _safe_edit(q, "\n".join(lines)[:4000],
                reply_markup=InlineKeyboardMarkup(
                    [[InlineKeyboardButton("Back", callback_data="act_back")]]))
            return

        if data == "act_help":
            await _safe_edit(q,
                "Help\n────────────────\n"
                "Send MyID token (eyJ...) or game URL\n\n"
                "v21c: robust win retry (40×, 0.5→1.5s), L1..79 @0.2s, 2s pause, L80 win+score\n\n"
                "Commands: /turns /list /howurl /diag /total /mode",
                reply_markup=InlineKeyboardMarkup(
                    [[InlineKeyboardButton("Back", callback_data="act_back")]]))
            return

        if data == "act_cancel":
            st["stage"] = "need_input"
            st["phone_attempts"] = 0
            await _safe_edit(q, menu_text(uid), reply_markup=menu_keyboard(uid))
            return

        if data == "act_back":
            await _safe_edit(q, menu_text(uid), reply_markup=menu_keyboard(uid))
            return

    except Exception as e:
        print(f"[!] callback: {type(e).__name__}: {e}")
        try:
            await q.message.reply_text(f"callback error: {type(e).__name__}: {e}")
        except Exception:
            pass


def main():
    print(f"[*] Marble Jumble Bot {BOT_VERSION} — starting...")
    print(f"[*] win retry: {MAX_WIN_RETRIES}× {RETRY_WAIT}s→{WIN_BACKOFF_MAX}s, "
          f"L1..79 @{LEVEL_COOLDOWN}s, pause {PLAY_PAUSE_BEFORE_80}s, L80 win+score")
    app = Application.builder().token(BOT_TOKEN).build()
    app.add_handler(CommandHandler("start", cmd_start))
    app.add_handler(CommandHandler("menu", cmd_menu))
    app.add_handler(CommandHandler("turns", cmd_turns))
    app.add_handler(CommandHandler("list", cmd_list))
    app.add_handler(CommandHandler("howurl", cmd_howurl))
    app.add_handler(CommandHandler("diag", cmd_diag))
    app.add_handler(CommandHandler("total", cmd_total))
    app.add_handler(CommandHandler("mode", cmd_mode))
    app.add_handler(CallbackQueryHandler(on_callback))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, handle_input))
    app.run_polling()


if __name__ == "__main__":
    main()
