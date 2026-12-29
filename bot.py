# language: Python 3.11, file: bot.py
# v24: visibility + faster recovery + hard per-level timeout.
#      - flush=True on every print (survives SIGKILL)
#      - LEVEL_TIMEOUT=30s per level (wall-clock cap, break early)
#      - MAX_WIN_RETRIES=15 (was 40)
#      - consecutive_wins≥3 → cooldown reset to base (was 0.9 decay only)
#      - 5 consecutive level fails → abort run (don't burn hours on rejected server)
#      - per-level print in stage_play for log visibility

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
from telegram import Update, BotCommand, BotCommandScopeChat
from telegram.ext import (Application, CommandHandler, MessageHandler,
                          ContextTypes, filters)

BOT_VERSION = "v24"
API_BASE = "https://game-marble-api.jarvis.com.vn"
GATEWAY = "https://game-marble-gateway.jarvis.com.vn"
GAME_HOST = "https://game-marble.jarvis.com.vn"
BUILD_DIR = f"{GAME_HOST}/Build"
BUILD_VER = "2026122401"

BOT_TOKEN = (os.environ.get("TG_BOT_TOKEN") or "").strip() or "9103312746:AAFlhLAKBERTUJbGRGdWM85eOSOGToiclDM"
PHONE_DEFAULT = (os.environ.get("MJ_PHONE") or "").strip() or "09660377241"
USERNAME_DEFAULT = (os.environ.get("MJ_USERNAME") or "").strip() or "Mîñ Khâñt"
DEFAULT_TOTAL = int((os.environ.get("MJ_TOTAL") or "").strip() or "600000000")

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

# ---- adaptive cooldown ----
LEVEL_COOLDOWN_BASE = 0.2
LEVEL_COOLDOWN_MAX = 5.0
_current_cooldown = LEVEL_COOLDOWN_BASE
_peak_cooldown = LEVEL_COOLDOWN_BASE
_last_level_win_ts = 0.0
_consecutive_wins = 0
LEVEL_TIMEOUT = 30.0
MAX_WIN_RETRIES = 15
MAX_CONSECUTIVE_FAILS = 5
PLAY_PAUSE_BEFORE_80 = 2.0


def log(msg: str):
    print(msg, flush=True)


# ================= Stage command sets =================

CMDS_INPUT = [
    BotCommand("start", "Start"),
    BotCommand("menu", "Menu"),
    BotCommand("turns", "Turns"),
    BotCommand("list", "Accounts"),
    BotCommand("howurl", "How to get URL"),
    BotCommand("diag", "Diagnostics"),
    BotCommand("total", "Set score total"),
    BotCommand("mode", "Set mode"),
    BotCommand("help", "Help"),
]
CMDS_RESOLVING = [BotCommand("menu", "Menu")]
CMDS_READY = [
    BotCommand("play", "▶ Play L1..80"),
    BotCommand("turns", "Turns"),
    BotCommand("total", "Set score total"),
    BotCommand("list", "Accounts"),
    BotCommand("menu", "Menu"),
    BotCommand("help", "Help"),
]
CMDS_PHONE = [
    BotCommand("cancel", "Cancel phone prompt"),
    BotCommand("menu", "Menu"),
]


def cmds_for_stage(stage: str):
    if stage == "ready": return CMDS_READY
    if stage == "need_phone": return CMDS_PHONE
    if stage == "resolving": return CMDS_RESOLVING
    return CMDS_INPUT


async def _apply_stage_commands(bot, uid: int, stage: str):
    try:
        await bot.set_my_commands(cmds_for_stage(stage),
                                  scope=BotCommandScopeChat(chat_id=uid))
    except Exception as e:
        log(f"[!] set_my_commands({uid},{stage}): {type(e).__name__}: {e}")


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


# ================= Adaptive cooldown helpers =================

def _parse_wait_seconds(msg: str) -> float | None:
    if not msg: return None
    m = re.search(r"(\d+(?:\.\d+)?)\s*(?:s|sec|second|seconds|m|min|minute|minutes)\b",
                  msg.lower())
    if not m: return None
    try:
        val = float(m.group(1))
        tail = msg.lower()[m.end():m.end() + 8]
        if tail.startswith("m") and not tail.startswith("ms"):
            val *= 60
        return val
    except Exception:
        return None


def _cooldown_bump(server_msg: str):
    global _current_cooldown, _peak_cooldown
    server_sec = _parse_wait_seconds(server_msg)
    if server_sec is not None:
        new_cd = max(_current_cooldown * 1.5, server_sec + 0.2)
    else:
        new_cd = _current_cooldown * 1.5
    _current_cooldown = min(LEVEL_COOLDOWN_MAX, new_cd)
    if _current_cooldown > _peak_cooldown:
        _peak_cooldown = _current_cooldown
    return _current_cooldown


def _cooldown_decay():
    global _current_cooldown
    _current_cooldown = max(LEVEL_COOLDOWN_BASE, _current_cooldown * 0.7)
    return _current_cooldown


def _cooldown_reset():
    global _current_cooldown, _peak_cooldown, _last_level_win_ts, _consecutive_wins
    _current_cooldown = LEVEL_COOLDOWN_BASE
    _peak_cooldown = LEVEL_COOLDOWN_BASE
    _last_level_win_ts = 0.0
    _consecutive_wins = 0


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
                if "not modified" not in str(e).lower():
                    log(f"[!] progress edit failed: {type(e).__name__}: {e}")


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
        log(f"[!] save: {e}")


# ================= Token helpers =================

def _jwt_claims(token: str) -> dict | None:
    try:
        parts = token.split(".")
        if len(parts) != 3: return None
        p = parts[1]; p += "=" * (-len(p) % 4)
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
    if not s: return ""
    try: return s.encode("utf-8").decode("latin-1")
    except Exception: return s


def _clean_input(text: str) -> str:
    for ch in ("\u200b", "\u200c", "\u200d", "\ufeff", "\u2060", "\xa0"):
        text = text.replace(ch, "")
    return text.strip()


def parse_game_url(text: str) -> dict | None:
    if not text or not isinstance(text, str): return None
    if "game-marble.jarvis.com.vn/myid" not in text: return None
    parsed = urlparse(text.strip())
    qs = parse_qs(parsed.query)
    if "access_token" not in qs: return None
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
                            if not chunk: continue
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
                        log(f"[!] {label}: {downloaded}/{total} — retry {attempt+1}/{max_retries}")
                        await asyncio.sleep(2)
                        continue
                    if progress_cb:
                        try: await progress_cb(pct_end, f"download {label} 100%")
                        except Exception: pass
                    return True
        except httpx.TimeoutException as e:
            last_err = e
            log(f"[!] {label} timeout attempt {attempt+1}: {e}")
            if attempt < max_retries - 1: await asyncio.sleep(2)
        except Exception as e:
            last_err = e
            log(f"[!] {label} attempt {attempt+1}: {type(e).__name__}: {e}")
            if attempt < max_retries - 1: await asyncio.sleep(2)
    log(f"[!] {label} final error: {last_err}")
    return False


async def _download_build_files_async(progress_cb=None):
    tmp = Path(tempfile.mkdtemp(prefix="mj_build_"))
    paths = {}
    files = [("BuildFolder.data.gz", "data", 5, 22),
             ("BuildFolder.wasm.gz", "wasm", 22, 40)]
    for name, label, pct_start, pct_end in files:
        url = f"{BUILD_DIR}/{name}?v={BUILD_VER}"
        dest = tmp / name
        if progress_cb:
            try: await progress_cb(pct_start, f"download {label} (start)")
            except Exception: pass
        ok = await _download_one_file(url, dest, label, pct_start, pct_end,
                                       progress_cb, max_retries=4)
        if not ok:
            raise RuntimeError(f"{label} download failed after retries")
        raw = dest.read_bytes()
        try: raw = gzip.decompress(raw)
        except gzip.BadGzipFile: pass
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
        if s not in cands: cands.append(s)
    wraw = wasm_path.read_bytes()
    for m in re.finditer(rb"(?<![A-Za-z0-9])[A-Za-z0-9]{78}(?![A-Za-z0-9])", wraw):
        s = m.group(0).decode()
        if s not in cands: cands.append(s)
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
        "phone-number": phone, "access-token": myid_token,
        "avatar": "", "lang": "en", "username": username_moji,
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
        if not cand or "access_token=" not in cand: continue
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
    if not jwt: raise RuntimeError(f"Login failed: {data.get('message', '?')}")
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
        try: data = await r.json()
        except Exception: return []
    res = data.get("result")
    if isinstance(res, list): return res
    if isinstance(res, dict):
        for key in ("events", "data", "items", "list"):
            v = res.get(key)
            if isinstance(v, list): return v
    return []


def pick_event_id(wallet, active_events):
    eid = wallet.get("currentEventId")
    if isinstance(eid, int) and eid > 0: return eid
    for ev in active_events:
        if isinstance(ev, dict) and (ev.get("active") is True or ev.get("status") == "ACTIVE"):
            v = ev.get("eventId") or ev.get("id")
            if isinstance(v, int): return v
    return DEFAULT_EVENT_ID


async def get_leaderboard(session, jwt, user_id, event_id):
    url = (f"{API_BASE}/api/event/get_leaderboard"
           f"?userId={user_id}&eventId={event_id}&page=0&size=100")
    headers = {"Authorization": f"Bearer {jwt}", "Content-Type": "application/json"}
    async with session.get(url, headers=headers) as r:
        try: return await r.json()
        except Exception: return {}


def parse_leaderboard_my_score(lb_data: dict, user_id: int):
    res = lb_data.get("result")
    if not isinstance(res, dict): return None, None
    my_score = res.get("myScore") or res.get("score") or res.get("totalScore")
    my_rank = res.get("myRank") or res.get("rank")
    if my_score is not None: return my_score, my_rank
    items = None
    for key in ("list", "items", "data", "records", "leaderboard"):
        v = res.get(key)
        if isinstance(v, list): items = v; break
    if isinstance(res, list): items = res
    if items:
        for it in items:
            if not isinstance(it, dict): continue
            if it.get("userId") == user_id or it.get("user_id") == user_id:
                return (it.get("score") or it.get("totalScore") or it.get("myScore"),
                        it.get("rank") or it.get("myRank"))
    return None, None


async def _probe_sync(session, secret, jwt, user_id, username, wallet):
    if not _is_valid_secret(secret): return False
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
        try: return {"status": r.status, "json": json.loads(text)}
        except json.JSONDecodeError: return {"status": r.status, "text": text}


# ================= Win-only helper (v24: hard timeout + fast recovery) =================

async def win_only_level_for(session, jwt, user_id, level: int) -> dict:
    global _last_level_win_ts, _consecutive_wins
    win_status = None
    win_msg = ""
    server_sec = None
    attempts = 0
    start_ts = time.time()
    timed_out = False

    for attempt in range(MAX_WIN_RETRIES):
        attempts = attempt + 1
        elapsed = time.time() - start_ts
        if elapsed > LEVEL_TIMEOUT:
            timed_out = True
            log(f"[L{level}] TIMEOUT after {attempts-1} tries, {elapsed:.1f}s, "
                f"cd={_current_cooldown:.2f}s")
            break

        now = time.time()
        gap = _current_cooldown - (now - _last_level_win_ts)
        if gap > 0:
            await asyncio.sleep(gap)

        try:
            r = await post_signed(session, "/api/holiday/level-win", jwt,
                                  {"userId": user_id, "level": level})
        except Exception as e:
            log(f"[L{level}] req exception try {attempts}: {type(e).__name__}: {e}")
            win_status = None
            win_msg = str(e)
            if attempt < 3:
                await asyncio.sleep(0.5 * (attempt + 1))
            continue

        win_status = r.get("status")
        win_msg = (r.get("json") or {}).get("message", "") or ""
        _last_level_win_ts = time.time()

        if win_status == 200:
            _consecutive_wins += 1
            if _consecutive_wins >= 3:
                # 3 clean wins → back to base
                from_ = _current_cooldown
                _current_cooldown = LEVEL_COOLDOWN_BASE
                log(f"[L{level}] OK tries={attempts} cd {from_:.2f}→"
                    f"{_current_cooldown:.2f} (reset, win streak={_consecutive_wins})")
            else:
                from_ = _current_cooldown
                _cooldown_decay()
                log(f"[L{level}] OK tries={attempts} cd {from_:.2f}→"
                    f"{_current_cooldown:.2f} (decay, streak={_consecutive_wins})")
            return {"ok": True, "status": 200, "attempts": attempts,
                    "adjust_sec": _current_cooldown, "server_sec": server_sec,
                    "msg": win_msg}

        if win_status == 400 and "wait" in win_msg.lower():
            _consecutive_wins = 0
            server_sec = _parse_wait_seconds(win_msg)
            old_cd = _current_cooldown
            new_cd = _cooldown_bump(win_msg)
            log(f"[L{level}] wait try {attempts}/{MAX_WIN_RETRIES} "
                f"server_sec={server_sec} cd {old_cd:.2f}→{new_cd:.2f} "
                f"msg={win_msg[:50]}")
            continue

        # non-wait error
        log(f"[L{level}] err {win_status} try {attempts} msg={win_msg[:60]}")
        if attempt < 3:
            await asyncio.sleep(min(1.5, 0.5 * (attempt + 1)))
            continue
        break

    return {"ok": False, "status": win_status, "attempts": attempts,
            "adjust_sec": _current_cooldown, "server_sec": server_sec,
            "msg": win_msg,
            "reason": "timeout" if timed_out else "exhausted"}


# ================= Resolve =================

async def do_resolve(uid: int, phone_hint: str | None = None,
                     progress_cb=None) -> dict:
    global SECRET
    st = get_state(uid)
    SECRET = None

    async def cb(pct, text):
        if progress_cb: await progress_cb(pct, text)

    input_type = st.get("input_type")

    if input_type == "game_url":
        parsed = parse_game_url(st.get("input") or "")
        if not parsed: raise RuntimeError("invalid game URL")
        await cb(5, "game URL parse")
        st["access_token"] = parsed["access_token"]
        st["msisdn"] = parsed["msisdn"]
        st["lang"] = parsed["lang"]
        st["username_mojibake"] = parsed["username"]
        st["game_url"] = parsed["game_url"]
    elif input_type == "myid_jwt":
        token = st.get("token")
        if not token: raise RuntimeError("no token")
        sub = st.get("sub")
        display_moji = st.get("username_mojibake") or USERNAME_DEFAULT
        await cb(5, "download build files")
        data_p, wasm_p = await _download_build_files_async(cb)
        await cb(40, "extract secret candidates")
        cands = await asyncio.to_thread(_extract_secret_candidates, data_p, wasm_p)
        cands = [c.strip() for c in cands if _is_valid_secret(c.strip())]
        if not cands: raise RuntimeError("no 78-char candidate")
        log(f"[*] {len(cands)} candidate(s)")
        await cb(45, f"{len(cands)} candidate(s)")

        account_map = load_account_map()
        attempts = []
        if phone_hint: attempts.append(("hint", phone_hint))
        if sub and sub in account_map and account_map[sub].get("phone"):
            attempts.append(("saved", account_map[sub]["phone"]))
        attempts.append(("env", PHONE_DEFAULT))
        attempts.append(("empty", ""))

        gw = None; phone_used = None
        for idx, (source, phone) in enumerate(attempts):
            await cb(45 + idx * 3, f"gateway ({source})")
            g = await gateway_call(token, phone, display_moji)
            if g.get("status") in (301, 302, 303, 307, 308) and g.get("game_url"):
                gw = g; phone_used = phone; break
            gw = g
        if not gw or not gw.get("game_url"):
            return {"need_phone": True}

        parsed = parse_game_url(gw.get("game_url") or "")
        if not parsed: raise RuntimeError("gateway URL parse failed")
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
        st["jwt"] = jwt; st["user_id"] = user_id; st["username"] = server_username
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
                    log(f"[+] secret: {SECRET[:12]}...")
                    break
                await asyncio.sleep(0.1)
            if not found: raise RuntimeError("all candidates 401")
        else:
            if CACHE_FILE.exists():
                try:
                    cached = json.loads(CACHE_FILE.read_text()).get("secret")
                    if cached and _is_valid_secret(cached):
                        if await _probe_sync(session, cached, jwt, user_id, server_username, wallet):
                            SECRET = cached
                            log(f"[+] secret (cached): {SECRET[:12]}...")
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
                        found = True; break
                    await asyncio.sleep(0.1)
                if not found: raise RuntimeError("all candidates 401")

        await cb(92, "turns")
        turns = {"turnBuy": wallet["turnBuy"], "turnFree": wallet["turnFree"],
                 "available": wallet["turnBuy"] + wallet["turnFree"],
                 "lastLevel": wallet["lastLevel"]}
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


# ================= Stage play (v24) =================

async def stage_play(uid: int, progress_cb=None) -> str:
    global SECRET
    st = get_state(uid)
    if st["stage"] != "ready": raise RuntimeError("not ready")
    if not SECRET or not _is_valid_secret(SECRET): raise RuntimeError("secret invalid")

    _cooldown_reset()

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
        if before_score is None: before_score = 0

        cur_last = wallet.get("lastLevel", 1)
        cur_last = max(1, min(cur_last, MAX_LEVEL))
        lows = list(range(cur_last, SCORE_LEVEL)) + list(range(1, cur_last))
        lows = [l for l in lows if 1 <= l <= SCORE_LEVEL - 1][:playable]
        total_score = int(st["total"])

        log(f"[*] stage_play start: user_id={user_id} cur_last=L{cur_last} "
            f"playable={playable} total_score={total_score:,}")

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
                if eres.get(k) is not None: wallet[k] = eres[k]

        ok = 0; fail = 0; fails = []
        consecutive_fails = 0
        aborted = False
        last_cd = _current_cooldown

        for idx, lvl in enumerate(lows, 1):
            r = await win_only_level_for(session, jwt, user_id, lvl)
            last_cd = r.get("adjust_sec", _current_cooldown)
            if r["ok"]:
                ok += 1; consecutive_fails = 0
            else:
                fail += 1; consecutive_fails += 1
                fails.append(f"L{lvl} {r.get('reason','fail')} "
                             f"{r.get('status')} r={r.get('attempts')} "
                             f"cd={last_cd:.2f}s {(r.get('msg') or '')[:40]}")

            if progress_cb and (idx == 1 or idx % 3 == 0 or idx == len(lows)):
                pct = int(idx / max(1, len(lows)) * 70)
                await progress_cb(
                    pct,
                    f"L{lvl} ({idx}/{len(lows)}) "
                    f"{'✓' if r['ok'] else '✗'} r={r.get('attempts',1)} "
                    f"cd={last_cd:.2f}s peak={_peak_cooldown:.2f}s")
            await asyncio.sleep(0)

            if consecutive_fails >= MAX_CONSECUTIVE_FAILS:
                log(f"[!] {consecutive_fails} consecutive fails at L{lvl} — aborting run")
                fails.append(f"ABORT: {consecutive_fails} consecutive fails")
                aborted = True
                break

        if not aborted:
            if progress_cb:
                await progress_cb(72, f"pause {PLAY_PAUSE_BEFORE_80:.1f}s → L80 "
                                      f"(cd={_current_cooldown:.2f}s)")
            await asyncio.sleep(PLAY_PAUSE_BEFORE_80)

            r80 = await win_only_level_for(session, jwt, user_id, SCORE_LEVEL)
            if r80["ok"]:
                ok += 1
                if progress_cb:
                    await progress_cb(80, f"L80 win ✓ → add_score {total_score:,}")
                r = await post_signed(session, "/api/event/add_score", jwt, {
                    "userId": user_id, "username": username,
                    "eventId": event_id, "level": SCORE_LEVEL, "score": total_score})
                if r.get("status") != 200:
                    fail += 1
                    fails.append(f"L80 add_score {r.get('status')} "
                                 f"{(r.get('json') or {}).get('message', '')[:60]}")
                else:
                    log(f"[+] L80 add_score OK: {total_score:,}")
            else:
                fail += 1
                fails.append(f"L80 win {r80.get('reason')} {r80.get('status')} "
                             f"r={r80.get('attempts')} "
                             f"{(r80.get('msg') or '')[:40]}")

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

        try: wallet = await get_wallet(session, jwt, user_id, username)
        except Exception: pass

        lb_a = await get_leaderboard(session, jwt, user_id, event_id)
        after_score, after_rank = parse_leaderboard_my_score(lb_a, user_id)
        if after_score is None: after_score = before_score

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
            f"v24 | adaptive cooldown + 30s/level cap",
            f"Cooldown: {LEVEL_COOLDOWN_BASE:.2f}s → {_current_cooldown:.2f}s "
            f"(peak {_peak_cooldown:.2f}s)",
            f"Order start L{cur_last} | win levels: {len(lows)}",
            f"Win OK: {ok} | Fail: {fail}" + (" | ABORTED" if aborted else ""),
            f"L80 add_score: {total_score:,}" + (" (skipped)" if aborted else ""),
            f"Turns after: {wallet['turnBuy']} | lastLevel: {wallet['lastLevel']}",
            f"Score: {before_score} → {after_score} (rank {before_rank} → {after_rank})",
            f"Next: /play | /menu",
        ]
        if fails: lines.append(f"fails: {fails[:6]}")
        log(f"[+] stage_play done: OK={ok} FAIL={fail} "
            f"cd={_current_cooldown:.2f} peak={_peak_cooldown:.2f} "
            f"aborted={aborted}")
        return "\n".join(lines)


# ================= UI =================

def menu_text(uid: int) -> str:
    st = get_state(uid)
    if st["stage"] == "need_phone":
        attempts = st.get("phone_attempts", 0)
        uname = (st.get("username_raw") or "?")[:25]
        if attempts > 0:
            return (f"📱 Phone မှားနေပါ ({attempts} attempt{'s' if attempts > 1 else ''})\n\n"
                    f"username: {uname}\n\n"
                    f"အခြား phone ကို ပို့ပါ — ဥပမာ 09660998888\n"
                    f"ပြန်စချင်ရင် /cancel")
        return (f"📱 Phone number လိုတယ်\n\n"
                f"username: {uname}\n\n"
                f"account ရဲ့ phone ကိုပို့ပါ — ဥပမာ 09666666666\n"
                f"ပြန်စချင်ရင် /cancel")
    if st["stage"] == "need_input":
        accs = load_account_map()
        return (f"Marble Jumble Bot {BOT_VERSION}\n"
                f"────────────────\n\n"
                f"MyID token (eyJ...) သို့မဟုတ် game URL ပို့ပါ\n\n"
                f"Accounts: {len(accs)}\n\n"
                f"Commands: /start /menu /list /howurl /diag /total /mode /help")
    if st["stage"] == "ready":
        t = st.get("turns") or {}
        avail = t.get("available", 0)
        playable = min(avail, MAX_LEVEL)
        ll = t.get("lastLevel", "?")
        return (f"✓ Username: {st.get('username_raw') or '?'}\n"
                f"✓ Phone: {st.get('game_phone') or st.get('phone') or '?'}\n"
                f"✓ userId: {st.get('user_id', '?')} | lastLevel: {ll}\n"
                f"✓ Turns: {avail} (playable {playable}/{MAX_LEVEL})\n\n"
                f"▶ /play — run L1..80\n"
                f"/turns /total /list /help")
    return "⏳ resolving... /menu"


# ================= Handlers =================

async def cmd_start(update, ctx):
    uid = update.effective_user.id
    st = get_state(uid)
    await update.message.reply_text(menu_text(uid))
    await _apply_stage_commands(ctx.bot, uid, st["stage"])


async def cmd_menu(update, ctx):
    uid = update.effective_user.id
    st = get_state(uid)
    await update.message.reply_text(menu_text(uid))
    await _apply_stage_commands(ctx.bot, uid, st["stage"])


async def cmd_play(update, ctx):
    uid = update.effective_user.id
    st = get_state(uid)
    if st["stage"] != "ready":
        await update.message.reply_text("Play not ready — token resolve လုပ်ပြီးမှ\n\n" + menu_text(uid))
        await _apply_stage_commands(ctx.bot, uid, st["stage"])
        return
    msg = await update.message.reply_text(
        f"▶ Starting... v24 (adaptive cd, 30s/level cap, 5-fail abort)")
    progress = Progress(msg)
    try:
        result = await stage_play(uid, progress.cb)
        await msg.edit_text(result)
    except Exception as e:
        log(f"[!] cmd_play exception: {type(e).__name__}: {e}")
        await msg.edit_text(f"✗ {type(e).__name__}: {e}\n\n▶ /play | /menu")
    await _apply_stage_commands(ctx.bot, uid, "ready")


async def cmd_cancel(update, ctx):
    uid = update.effective_user.id
    st = get_state(uid)
    st["stage"] = "need_input"
    st["phone_attempts"] = 0
    await update.message.reply_text("Cancelled.\n\n" + menu_text(uid))
    await _apply_stage_commands(ctx.bot, uid, "need_input")


async def cmd_help(update, ctx):
    await update.message.reply_text(
        "Help\n────────────────\n"
        "Send MyID token (eyJ...) or game URL\n\n"
        "v24: adaptive cooldown + 30s/level hard cap + 5-fail abort.\n"
        "3-win streak resets cooldown to 0.2s. Server 'wait' bumps ×1.5 (cap 5s).\n"
        "L1..79 win-only. 2s pause. L80 win + add_score(total).\n\n"
        "Commands: /play /turns /list /howurl /diag /total /mode /menu /help")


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
    lines = [f"Bot {BOT_VERSION}",
             f"cooldown base={LEVEL_COOLDOWN_BASE:.2f}s "
             f"current={_current_cooldown:.2f}s peak={_peak_cooldown:.2f}s "
             f"max={LEVEL_COOLDOWN_MAX:.2f}s",
             f"streak={_consecutive_wins} timeout={LEVEL_TIMEOUT}s "
             f"max_retries={MAX_WIN_RETRIES}"]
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
        if n < 0: raise ValueError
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


async def _run_resolve_with_progress(uid: int, msg, bot, phone_hint: str | None = None):
    st = get_state(uid)
    progress = Progress(msg)
    try:
        res = await do_resolve(uid, phone_hint=phone_hint, progress_cb=progress.cb)
        if res.get("need_phone"):
            st["stage"] = "need_phone"
            await msg.edit_text(menu_text(uid))
            await _apply_stage_commands(bot, uid, "need_phone")
            return
        await msg.edit_text(menu_text(uid))
        await _apply_stage_commands(bot, uid, "ready")
    except Exception as e:
        st["stage"] = "need_input"
        log(f"[!] resolve exception: {type(e).__name__}: {e}")
        await msg.edit_text(f"✗ {type(e).__name__}: {e}\n\n" + menu_text(uid))
        await _apply_stage_commands(bot, uid, "need_input")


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
        await _apply_stage_commands(ctx.bot, uid, "resolving")
        st["phone"] = text
        msg = await update.message.reply_text("⏳ Resolving...")
        await _run_resolve_with_progress(uid, msg, ctx.bot, phone_hint=text)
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
        await _apply_stage_commands(ctx.bot, uid, "resolving")
        msg = await update.message.reply_text("⏳ Resolving game URL...")
        await _run_resolve_with_progress(uid, msg, ctx.bot)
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
        await _apply_stage_commands(ctx.bot, uid, "resolving")
        msg = await update.message.reply_text(
            f"✓ Username: {display_raw}\n"
            f"  (from token auto)\n\n"
            f"⏳ Resolving...")
        await _run_resolve_with_progress(uid, msg, ctx.bot)
        return

    await update.message.reply_text(
        "MyID token (eyJ...) သို့မဟုတ် game URL ပို့ပါ")


async def _post_init(app):
    try:
        await app.bot.set_my_commands(CMDS_INPUT)
    except Exception as e:
        log(f"[!] default commands: {type(e).__name__}: {e}")


def main():
    log(f"[*] Marble Jumble Bot {BOT_VERSION} — starting...")
    log(f"[*] v24: adaptive cd, {LEVEL_TIMEOUT}s/level cap, "
        f"{MAX_WIN_RETRIES} retries, {MAX_CONSECUTIVE_FAILS}-fail abort")
    log(f"[*] DEFAULT_TOTAL={DEFAULT_TOTAL:,}")
    app = Application.builder().token(BOT_TOKEN).post_init(_post_init).build()
    app.add_handler(CommandHandler("start", cmd_start))
    app.add_handler(CommandHandler("menu", cmd_menu))
    app.add_handler(CommandHandler("play", cmd_play))
    app.add_handler(CommandHandler("cancel", cmd_cancel))
    app.add_handler(CommandHandler("help", cmd_help))
    app.add_handler(CommandHandler("turns", cmd_turns))
    app.add_handler(CommandHandler("list", cmd_list))
    app.add_handler(CommandHandler("howurl", cmd_howurl))
    app.add_handler(CommandHandler("diag", cmd_diag))
    app.add_handler(CommandHandler("total", cmd_total))
    app.add_handler(CommandHandler("mode", cmd_mode))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, handle_input))
    app.run_polling()


if __name__ == "__main__":
    main()
