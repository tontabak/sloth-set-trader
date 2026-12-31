#!/usr/bin/env python3
"""Local Web App server for SLOTH SET Trader Control Center (Port 8792)."""

from __future__ import annotations

import concurrent.futures
import contextvars
import hashlib
import hmac
import json
import math
import os
import random
import re
import secrets
import smtplib
import threading
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta
from email.message import EmailMessage
from http import HTTPStatus
from http.cookies import SimpleCookie
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urlparse
from zoneinfo import ZoneInfo

import numpy as np

BKK_TZ = ZoneInfo("Asia/Bangkok")
NY_TZ = ZoneInfo("America/New_York")
LON_TZ = ZoneInfo("Europe/London")

HOST = os.environ.get("HOST", "0.0.0.0" if os.environ.get("PORT") else "127.0.0.1")
PORT = int(os.environ.get("PORT", 8792))

WEBAPP_DIR = Path(__file__).resolve().parent
WORKSPACE = WEBAPP_DIR.parent
SET_DIR = WORKSPACE / "set_data"
GOLD_DIR = SET_DIR

SYMBOL_RE = re.compile(r"^[A-Za-z0-9.\-^=]{1,16}$")
USERNAME_RE = re.compile(r"^[a-zA-Z0-9_\-]{3,24}$")
EMAIL_RE = re.compile(r"^[^@\s]+@[^@\s]+\.[^@\s]+$")
ACTIVE_DATA_DIR: contextvars.ContextVar[Path] = contextvars.ContextVar("ACTIVE_DATA_DIR", default=SET_DIR)


def data_dir() -> Path:
    d = ACTIVE_DATA_DIR.get()
    d.mkdir(parents=True, exist_ok=True)
    return d


def get_session_secret() -> bytes:
    env_sec = os.environ.get("SESSION_SECRET")
    if env_sec:
        return env_sec.encode("utf-8")
    sec_path = GOLD_DIR / "secret.key"
    if sec_path.exists():
        return sec_path.read_text(encoding="utf-8").strip().encode("utf-8")
    GOLD_DIR.mkdir(parents=True, exist_ok=True)
    new_sec = secrets.token_hex(32)
    sec_path.write_text(new_sec, encoding="utf-8")
    return new_sec.encode("utf-8")


def sign_session(username: str, ttl_sec: int = 86400 * 7) -> str:
    exp = int(time.time()) + ttl_sec
    payload = f"{username}|{exp}"
    sig = hmac.new(get_session_secret(), payload.encode("utf-8"), hashlib.sha256).hexdigest()
    return f"{payload}|{sig}"


def verify_session(cookie_header: str | None) -> str | None:
    if not cookie_header:
        return None
    try:
        c = SimpleCookie()
        c.load(cookie_header)
        morsel = c.get("sloth_session")
        if not morsel:
            return None
        parts = morsel.value.split("|")
        if len(parts) != 3:
            return None
        username, exp_s, sig = parts
        if int(exp_s) < int(time.time()):
            return None
        expected = hmac.new(get_session_secret(), f"{username}|{exp_s}".encode("utf-8"), hashlib.sha256).hexdigest()
        if not hmac.compare_digest(sig, expected):
            return None
        if USERNAME_RE.match(username) and username.lower() != "guest":
            return username
    except Exception:
        return None
    return None


def _hash_password(password: str, salt_hex: str) -> str:
    dk = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), bytes.fromhex(salt_hex), 100_000)
    return dk.hex()


def _sha256(val: str) -> str:
    return hashlib.sha256(val.strip().encode("utf-8")).hexdigest()


def _find_user_key(users: dict, identifier: str) -> str | None:
    ident = (identifier or "").strip().lower()
    if not ident:
        return None
    if ident in users:
        return ident
    for k, rec in users.items():
        if (rec.get("email") or "").strip().lower() == ident:
            return k
    return None


def send_reset_email(to_email: str, username: str, otp: str) -> dict:
    subject = "SLOTH Gold Trader — รหัส OTP รีเซ็ตรหัสผ่าน"
    body = (
        f"สวัสดีคุณ {username},\n\n"
        f"รหัส OTP สำหรับรีเซ็ตรหัสผ่าน SLOTH Gold Trader ของคุณคือ: {otp}\n"
        f"(รหัสนี้มีอายุ 15 นาที)\n\n"
        f"หากคุณไม่ได้เป็นผู้ขอรีเซ็ตรหัสผ่าน สามารถเพิกเฉยอีเมลนี้ได้ทันที"
    )
    resend_key = (os.environ.get("RESEND_API_KEY") or "").strip()
    if resend_key:
        try:
            payload = json.dumps({
                "from": os.environ.get("RESEND_FROM", "SLOTH Gold Trader <onboarding@resend.dev>"),
                "to": [to_email],
                "subject": subject,
                "text": body,
            }).encode("utf-8")
            req = urllib.request.Request(
                "https://api.resend.com/emails",
                data=payload,
                headers={"Authorization": f"Bearer {resend_key}", "Content-Type": "application/json"},
            )
            with urllib.request.urlopen(req, timeout=10) as r:
                return {"sent": r.status in (200, 201), "provider": "resend"}
        except Exception as exc:
            return {"sent": False, "reason": str(exc)}

    smtp_user = (os.environ.get("SMTP_USER") or "").strip()
    smtp_pass = (os.environ.get("SMTP_PASS") or "").strip()
    if smtp_user and smtp_pass:
        try:
            host = os.environ.get("SMTP_HOST", "smtp.gmail.com")
            port = int(os.environ.get("SMTP_PORT", "465"))
            msg = EmailMessage()
            msg["Subject"] = subject
            msg["From"] = smtp_user
            msg["To"] = to_email
            msg.set_content(body)
            with smtplib.SMTP_SSL(host, port, timeout=12) as srv:
                srv.login(smtp_user, smtp_pass)
                srv.send_message(msg)
            return {"sent": True, "provider": "smtp"}
        except Exception as exc:
            return {"sent": False, "reason": str(exc)}

    return {"sent": False, "reason": "no_email_config"}


def register_user(username: str, email: str, password: str) -> dict:
    username = (username or "").strip()
    email = (email or "").strip().lower()
    if not USERNAME_RE.match(username) or username.lower() == "guest":
        return {"ok": False, "error": "ชื่อผู้ใช้ต้องมี 3-24 ตัวอักษร (a-z, 0-9, _ หรือ -) และห้ามใช้คำว่า guest"}
    if not EMAIL_RE.match(email):
        return {"ok": False, "error": "กรุณากรอกอีเมลให้ถูกต้อง (เช่น name@example.com)"}
    if len(password or "") < 6:
        return {"ok": False, "error": "รหัสผ่านต้องมีอย่างน้อย 6 ตัวอักษร"}
    users_path = GOLD_DIR / "users.json"
    users = read_json_safe(users_path, {})
    if not isinstance(users, dict):
        users = {}
    key = username.lower()
    if key in users:
        return {"ok": False, "error": "ชื่อผู้ใช้นี้มีคนใช้แล้ว กรุณาเลือกชื่ออื่น"}
    if any((u.get("email") or "").lower() == email for u in users.values()):
        return {"ok": False, "error": "อีเมลนี้ถูกใช้สมัครสมาชิกแล้ว"}
    salt = secrets.token_hex(16)
    rec_code = f"SLOTH-{secrets.token_hex(2).upper()}-{secrets.token_hex(2).upper()}"
    users[key] = {
        "username": username,
        "email": email,
        "salt": salt,
        "password_hash": _hash_password(password, salt),
        "recovery_hash": _sha256(rec_code),
        "created_bkk": datetime.now(BKK_TZ).strftime("%Y-%m-%d %H:%M:%S"),
    }
    write_json(users_path, users)
    return {"ok": True, "user": username, "email": email, "recovery_code": rec_code}


def request_password_reset(identifier: str) -> dict:
    users_path = GOLD_DIR / "users.json"
    users = read_json_safe(users_path, {})
    if not isinstance(users, dict):
        users = {}
    key = _find_user_key(users, identifier)
    if not key:
        return {"ok": False, "error": "ไม่พบบัญชีผู้ใช้หรืออีเมลนี้ในระบบ"}
    rec = users[key]
    to_email = rec.get("email") or ""
    if not to_email:
        return {"ok": False, "error": "บัญชีนี้ยังไม่ได้ผูกอีเมล กรุณาใช้ Recovery Code แทน"}
    otp = f"{secrets.randbelow(900000) + 100000}"
    rec["reset_otp_hash"] = _sha256(otp)
    rec["reset_otp_exp"] = int(time.time()) + 900
    write_json(users_path, users)
    mail_res = send_reset_email(to_email, rec["username"], otp)
    masked = to_email[:2] + "***@" + to_email.split("@")[-1]
    if mail_res.get("sent"):
        return {"ok": True, "email_sent": True, "message": f"ส่งรหัส OTP 6 หลักไปยัง {masked} แล้ว (อายุ 15 นาที)"}
    return {
        "ok": True,
        "email_sent": False,
        "message": f"ยังไม่ได้ตั้งค่า SMTP/Resend บนเซิร์ฟเวอร์ จึงส่งเมลถึง {masked} ไม่ได้ — สามารถใช้ Recovery Code กู้คืนได้ทันที",
    }


def reset_password_with_code(identifier: str, method: str, code: str, new_password: str) -> dict:
    if len(new_password or "") < 6:
        return {"ok": False, "error": "รหัสผ่านใหม่ต้องมีอย่างน้อย 6 ตัวอักษร"}
    users_path = GOLD_DIR / "users.json"
    users = read_json_safe(users_path, {})
    if not isinstance(users, dict):
        users = {}
    key = _find_user_key(users, identifier)
    if not key:
        return {"ok": False, "error": "ไม่พบบัญชีผู้ใช้หรืออีเมลนี้"}
    rec = users[key]
    code_clean = (code or "").strip().upper() if method == "recovery" else (code or "").strip()
    if method == "recovery":
        expected = rec.get("recovery_hash") or ""
        if not expected or not hmac.compare_digest(_sha256(code_clean), expected):
            return {"ok": False, "error": "Recovery Code ไม่ถูกต้อง"}
    else:
        expected = rec.get("reset_otp_hash") or ""
        exp = int(rec.get("reset_otp_exp") or 0)
        if not expected or time.time() > exp:
            return {"ok": False, "error": "รหัส OTP หมดอายุหรือยังไม่ได้ขอรหัส"}
        if not hmac.compare_digest(_sha256(code_clean), expected):
            return {"ok": False, "error": "รหัส OTP ไม่ถูกต้อง"}

    salt = secrets.token_hex(16)
    rec["salt"] = salt
    rec["password_hash"] = _hash_password(new_password, salt)
    rec.pop("reset_otp_hash", None)
    rec.pop("reset_otp_exp", None)
    write_json(users_path, users)
    return {"ok": True, "user": rec["username"], "message": "เปลี่ยนรหัสผ่านสำเร็จ! กรุณาเข้าสู่ระบบด้วยรหัสใหม่"}


def authenticate_user(username: str, password: str) -> dict:
    username = (username or "").strip()
    users = read_json_safe(GOLD_DIR / "users.json", {})
    if not isinstance(users, dict):
        return {"ok": False, "error": "ชื่อผู้ใช้หรือรหัสผ่านไม่ถูกต้อง"}
    rec = users.get(username.lower())
    if not rec:
        return {"ok": False, "error": "ชื่อผู้ใช้หรือรหัสผ่านไม่ถูกต้อง"}
    cand = _hash_password(password or "", rec["salt"])
    if not hmac.compare_digest(cand, rec["password_hash"]):
        return {"ok": False, "error": "ชื่อผู้ใช้หรือรหัสผ่านไม่ถูกต้อง"}
    return {"ok": True, "user": rec["username"]}

DEFAULT_CONFIG = {
    "symbol": "PTT.BK",
    "mode": "set_board_lot",
    "risk_profile": "balanced",
    "risk_pct_per_trade": 1.0,
    "daily_loss_pct": 3.0,
    "budget_thb": 100000,
    "budget_usd": 100000,
    "cash_buffer_pct": 10,
    "max_position_pct": 50,
    "max_order_thb": 50000,
    "max_order_usd": 50000,
    "max_loss_per_trade_thb": 1000,
    "max_loss_per_trade_usd": 1000,
    "max_daily_loss_thb": 3000,
    "max_daily_loss_usd": 3000,
    "max_trades_per_day": 3,
    "min_reward_risk": 1.5,
    "require_stop": True,
    "board_lot_size": 100,
    "contract_size_oz": 100,
    "min_lot": 100,
    "max_lot": 100000,
    "flat_by_bkk": "16:25",
    "blocked": [],
    "telegram_bot_token": "",
    "telegram_chat_id": "",
    "discord_webhook_url": "",
    "line_channel_token": "",
    "line_user_id": "",
    "gemini_api_key": "",
    "display_name": "",
    "preferred_style": "daytrade",
    "news_alert_minutes": 30,
    "smart_alerts_enabled": True,
    "sound_enabled": True,
}


_DB_URL = (os.environ.get("DATABASE_URL") or "").strip()
_SUPA_URL = (os.environ.get("SUPABASE_URL") or "").strip().rstrip("/")
_SUPA_KEY = (os.environ.get("SUPABASE_KEY") or os.environ.get("SUPABASE_SERVICE_ROLE_KEY") or "").strip()
_PG_LOCK = threading.Lock()
_PG_INIT_DONE = False


def get_storage_mode() -> str:
    if _DB_URL:
        return "postgresql"
    if _SUPA_URL and _SUPA_KEY:
        return "supabase"
    return "local_json"


def _storage_key(path: Path) -> str:
    try:
        return path.resolve().relative_to(SET_DIR.resolve()).as_posix()
    except Exception:
        return path.name


def _pg_connect():
    import ssl
    import pg8000
    u = urlparse(_DB_URL)
    ssl_ctx = None
    if "localhost" not in (u.hostname or "") and "127.0.0.1" not in (u.hostname or ""):
        ssl_ctx = ssl.create_default_context()
    return pg8000.connect(
        user=urllib.parse.unquote(u.username or "postgres"),
        password=urllib.parse.unquote(u.password or ""),
        host=u.hostname or "localhost",
        port=u.port or 5432,
        database=(u.path or "/postgres").lstrip("/"),
        ssl_context=ssl_ctx,
        timeout=8,
    )


def _pg_ensure_table() -> None:
    global _PG_INIT_DONE
    if _PG_INIT_DONE or not _DB_URL:
        return
    with _PG_LOCK:
        if _PG_INIT_DONE:
            return
        conn = _pg_connect()
        try:
            cur = conn.cursor()
            cur.execute("CREATE TABLE IF NOT EXISTS sloth_kv (k TEXT PRIMARY KEY, v JSONB NOT NULL, updated_at TIMESTAMPTZ DEFAULT NOW())")
            conn.commit()
            _PG_INIT_DONE = True
        finally:
            conn.close()


def _cloud_get_doc(key: str):
    if _DB_URL:
        try:
            _pg_ensure_table()
            conn = _pg_connect()
            try:
                cur = conn.cursor()
                cur.execute("SELECT v FROM sloth_kv WHERE k = %s", (key,))
                row = cur.fetchone()
                if not row:
                    return None, False
                val = row[0]
                if isinstance(val, str):
                    val = json.loads(val)
                return val, True
            finally:
                conn.close()
        except Exception:
            return None, False
    if _SUPA_URL and _SUPA_KEY:
        try:
            url = f"{_SUPA_URL}/rest/v1/sloth_kv?k=eq.{urllib.parse.quote(key)}&select=v"
            req = urllib.request.Request(url, headers={"apikey": _SUPA_KEY, "Authorization": f"Bearer {_SUPA_KEY}"})
            with urllib.request.urlopen(req, timeout=8) as r:
                rows = json.loads(r.read().decode("utf-8"))
            if rows and isinstance(rows, list) and "v" in rows[0]:
                return rows[0]["v"], True
            return None, False
        except Exception:
            return None, False
    return None, False


def _cloud_set_doc(key: str, data) -> None:
    raw_json = json.dumps(data, ensure_ascii=False)
    if _DB_URL:
        try:
            _pg_ensure_table()
            conn = _pg_connect()
            try:
                cur = conn.cursor()
                cur.execute(
                    "INSERT INTO sloth_kv (k, v, updated_at) VALUES (%s, %s::jsonb, NOW()) "
                    "ON CONFLICT (k) DO UPDATE SET v = EXCLUDED.v, updated_at = NOW()",
                    (key, raw_json),
                )
                conn.commit()
            finally:
                conn.close()
        except Exception:
            pass
    elif _SUPA_URL and _SUPA_KEY:
        try:
            url = f"{_SUPA_URL}/rest/v1/sloth_kv"
            payload = json.dumps([{"k": key, "v": data}], ensure_ascii=False).encode("utf-8")
            req = urllib.request.Request(
                url,
                data=payload,
                method="POST",
                headers={
                    "apikey": _SUPA_KEY,
                    "Authorization": f"Bearer {_SUPA_KEY}",
                    "Content-Type": "application/json",
                    "Prefer": "resolution=merge-duplicates",
                },
            )
            urllib.request.urlopen(req, timeout=8).read()
        except Exception:
            pass


def read_json_safe(path: Path, default=None):
    if _DB_URL or (_SUPA_URL and _SUPA_KEY):
        val, found = _cloud_get_doc(_storage_key(path))
        if found:
            return val
    if not path.exists():
        return default
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except Exception:
        return default


def write_json(path: Path, data) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    if _DB_URL or (_SUPA_URL and _SUPA_KEY):
        _cloud_set_doc(_storage_key(path), data)


def get_set_tick_size(price: float) -> float:
    p = float(price or 0)
    if p < 2.0:
        return 0.01
    if p < 5.0:
        return 0.02
    if p < 10.0:
        return 0.05
    if p < 25.0:
        return 0.10
    if p < 100.0:
        return 0.25
    if p < 200.0:
        return 0.50
    if p < 400.0:
        return 1.00
    return 2.00


def round_set_tick(price: float, mode: str = "nearest") -> float:
    p = max(0.01, float(price or 0.01))
    tick = get_set_tick_size(p)
    if mode == "down":
        val = math.floor(p / tick + 1e-9) * tick
    elif mode == "up":
        val = math.ceil(p / tick - 1e-9) * tick
    else:
        val = round(p / tick) * tick
    return round(max(0.01, val), 2)


def get_set_ceiling_floor(prev_close: float | None) -> tuple[float | None, float | None]:
    if not prev_close or prev_close <= 0:
        return None, None
    ceil_px = round_set_tick(prev_close * 1.30, "down")
    floor_px = round_set_tick(prev_close * 0.70, "up")
    return ceil_px, floor_px


def clean_symbol(raw: str, default: str = "PTT.BK") -> str:
    s = (raw or "").strip().upper()
    if not s:
        return default
    if s in ("SET", "SETINDEX", "^SET"):
        return "^SET.BK"
    if "." not in s and not s.startswith("^") and "=" not in s and "-" not in s:
        if s.isalpha() or s.isalnum():
            s = f"{s}.BK"
    if SYMBOL_RE.match(s):
        return s
    return default


def fetch_yahoo_chart(symbol: str, interval: str = "5m", range_str: str = "2d") -> dict | None:
    for host in ("query2.finance.yahoo.com", "query1.finance.yahoo.com"):
        url = (
            f"https://{host}/v8/finance/chart/{urllib.parse.quote(symbol)}"
            f"?interval={urllib.parse.quote(interval)}&range={urllib.parse.quote(range_str)}"
        )
        req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
        try:
            with urllib.request.urlopen(req, timeout=12) as resp:
                data = json.loads(resp.read().decode("utf-8"))
            res = (data.get("chart") or {}).get("result") or []
            if res:
                return res[0]
        except Exception:
            continue
    return None


def parse_bars(res: dict) -> list[dict]:
    ts_list = res.get("timestamp") or []
    quote = ((res.get("indicators") or {}).get("quote") or [{}])[0]
    opens = quote.get("open") or []
    highs = quote.get("high") or []
    lows = quote.get("low") or []
    closes = quote.get("close") or []
    vols = quote.get("volume") or []

    bars = []
    for i, ts in enumerate(ts_list):
        if i >= len(closes) or closes[i] is None or opens[i] is None or highs[i] is None or lows[i] is None:
            continue
        dt_bkk = datetime.fromtimestamp(ts, tz=BKK_TZ)
        bars.append({
            "ts": int(ts),
            "time_bkk": dt_bkk.strftime("%H:%M"),
            "date_bkk": dt_bkk.strftime("%Y-%m-%d"),
            "dt_bkk": dt_bkk.strftime("%Y-%m-%d %H:%M"),
            "open": round(float(opens[i]), 3),
            "high": round(float(highs[i]), 3),
            "low": round(float(lows[i]), 3),
            "close": round(float(closes[i]), 3),
            "volume": int(vols[i] or 0) if i < len(vols) else 0,
        })
    return bars


def compute_atr(bars: list[dict], period: int = 14) -> float | None:
    if len(bars) < 2:
        return None
    trs = []
    for i in range(1, len(bars)):
        h = bars[i]["high"]
        l = bars[i]["low"]
        pc = bars[i - 1]["close"]
        tr = max(h - l, abs(h - pc), abs(l - pc))
        trs.append(tr)
    if not trs:
        return None
    recent = trs[-period:] if len(trs) >= period else trs
    return round(sum(recent) / len(recent), 2)


def get_set_session_clock() -> dict:
    now_bkk = datetime.now(BKK_TZ)
    now_ny = now_bkk.astimezone(NY_TZ)
    now_lon = now_bkk.astimezone(LON_TZ)
    hhmm = now_bkk.strftime("%H:%M")
    is_weekend = now_bkk.weekday() >= 5

    if is_weekend:
        session = "ตลาดหุ้นไทยปิดทำการ (เสาร์-อาทิตย์)"
        session_code = "CLOSED"
        desc = "ตลาด SET หยุดวันเสาร์-อาทิตย์ เหมาะสำหรับวางแผน Backtest, Time Machine และทบทวน Journal"
        liquidity = "ปิดตลาด"
    elif "10:00" <= hhmm < "12:30":
        session = "SET รอบเช้า (Morning Session)"
        session_code = "MORNING"
        desc = "ตลาดหุ้นไทยรอบเช้า (10:00-12:30 น.) ช่วงเปิดตลาดและสร้างกรอบ Morning Range"
        liquidity = "สูง"
    elif "12:30" <= hhmm < "14:30":
        session = "SET พักเที่ยง (Lunch Break)"
        session_code = "LUNCH"
        desc = "ตลาดหุ้นไทยพักเที่ยง (12:30-14:30 น.) รอเปิดรอบบ่าย 14:30 น. และเช็กข่าว/งบระหว่างวัน"
        liquidity = "พักตลาด"
    elif "14:30" <= hhmm < "16:30":
        session = "SET รอบบ่าย (Afternoon Session)"
        session_code = "AFTERNOON"
        desc = "ตลาดหุ้นไทยรอบบ่าย (14:30-16:30 น.) ระวังแรงซื้อ-ขายปิดตลาดช่วง 16:00-16:30 น."
        liquidity = "สูง"
    elif "16:30" <= hhmm <= "16:40":
        session = "SET Pre-Close / ATC (ช่วงปิดตลาด)"
        session_code = "ATC"
        desc = "ช่วงสุ่มเวลาปิดตลาด (ATC) 16:30-16:40 น. ควรระวังการจับคู่ราคาปิด"
        liquidity = "ATC"
    else:
        session = "ตลาดหุ้นไทยปิดทำการ (นอกเวลาซื้อขาย)"
        session_code = "CLOSED"
        desc = "นอกเวลาซื้อขาย SET (เปิด 10:00-12:30 น. และ 14:30-16:30 น.) ใช้เตรียม Watchlist และวางแผนล่วงหน้า"
        liquidity = "ปิดตลาด"

    return {
        "bkk_time": now_bkk.strftime("%H:%M:%S"),
        "bkk_date": now_bkk.strftime("%Y-%m-%d"),
        "ny_time": now_ny.strftime("%H:%M:%S"),
        "lon_time": now_lon.strftime("%H:%M:%S"),
        "session": session,
        "session_code": session_code,
        "desc": desc,
        "liquidity": liquidity,
        "sessions_schedule": [
            {"name": "SET รอบเช้า (Morning)", "bkk": "10:00 - 12:30", "code": "MORNING", "active": session_code == "MORNING"},
            {"name": "SET พักเที่ยง (Lunch)", "bkk": "12:30 - 14:30", "code": "LUNCH", "active": session_code == "LUNCH"},
            {"name": "SET รอบบ่าย (Afternoon)", "bkk": "14:30 - 16:30", "code": "AFTERNOON", "active": session_code in ("AFTERNOON", "ATC")},
            {"name": "นอกเวลาตลาด (Closed)", "bkk": "16:30 - 10:00", "code": "CLOSED", "active": session_code == "CLOSED"},
        ],
    }


get_gold_session_clock = get_set_session_clock


def fetch_quote_summary(symbol: str) -> dict:
    res = fetch_yahoo_chart(symbol, interval="5m", range_str="1d")
    if not res:
        return {"symbol": symbol, "ok": False, "error": "ไม่สามารถดึงข้อมูลได้"}
    meta = res.get("meta") or {}
    bars = parse_bars(res)
    price = meta.get("regularMarketPrice")
    if price is None and bars:
        price = bars[-1]["close"]
    prev = meta.get("chartPreviousClose") or meta.get("previousClose")
    if price is not None:
        price = round(float(price), 3 if symbol == "^TNX" or symbol == "DX-Y.NYB" else 2)
    if prev is not None:
        prev = round(float(prev), 3 if symbol == "^TNX" or symbol == "DX-Y.NYB" else 2)
    chg = round(price - prev, 3) if (price is not None and prev is not None) else 0.0
    chg_pct = round((chg / prev) * 100, 2) if (prev and prev != 0) else 0.0
    day_high = round(max((b["high"] for b in bars), default=price or 0), 2)
    day_low = round(min((b["low"] for b in bars), default=price or 0), 2)
    return {
        "symbol": symbol,
        "ok": True,
        "price": price,
        "prev_close": prev,
        "change": chg,
        "change_pct": chg_pct,
        "day_high": day_high,
        "day_low": day_low,
        "updated_bkk": datetime.now(BKK_TZ).strftime("%H:%M:%S"),
    }



def get_macro_overview() -> dict:
    syms = ["^SET.BK", "USDTHB=X", "^GSPC", "CL=F", "^TNX"]
    quotes = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(syms)) as ex:
        futs = {ex.submit(fetch_quote_summary, s): s for s in syms}
        for fut in concurrent.futures.as_completed(futs):
            s = futs[fut]
            try:
                quotes[s] = fut.result()
            except Exception:
                quotes[s] = {"symbol": s, "ok": False}

    set_idx = quotes.get("^SET.BK") or {}
    thb = quotes.get("USDTHB=X") or {}
    gspc = quotes.get("^GSPC") or {}
    oil = quotes.get("CL=F") or {}
    tnx = quotes.get("^TNX") or {}

    set_pct = set_idx.get("change_pct", 0) if set_idx.get("ok") else 0
    thb_pct = thb.get("change_pct", 0) if thb.get("ok") else 0
    gspc_pct = gspc.get("change_pct", 0) if gspc.get("ok") else 0
    tnx_pct = tnx.get("change_pct", 0) if tnx.get("ok") else 0

    if gspc_pct > 0.2 and thb_pct <= 0.1 and tnx_pct <= 0.3:
        macro_bias = "หนุนตลาดหุ้นไทย (Macro Bullish / Risk-On)"
        macro_tone = "ok"
        macro_reason = "ตลาดหุ้นสหรัฐฯ บวก + เงินบาทไม่อ่อนค่าแรง + บอนด์ยีลด์ทรงตัว เอื้อต่อ Fund Flow ไหลเข้า SET"
    elif thb_pct > 0.25 and (gspc_pct < -0.2 or tnx_pct > 0.4):
        macro_bias = "กดดันหุ้นไทย (Macro Bearish / Risk-Off)"
        macro_tone = "err"
        macro_reason = "เงินบาทอ่อนค่าพร้อมบอนด์ยีลด์/หุ้นโลกกดดัน ระวังแรงขายต่างชาติ (Foreign Outflow)"
    elif set_pct > 0.2 or gspc_pct > 0 or thb_pct < 0:
        macro_bias = "เอียงบวกเล็กน้อย (Mild Bullish)"
        macro_tone = "ok"
        macro_reason = "บรรยากาศการลงทุนเริ่มผ่อนคลาย เงินบาทมีเสถียรภาพ หนุนหุ้นขนาดใหญ่ (SET50)"
    else:
        macro_bias = "ผสม / แกว่งออกข้าง (Mixed)"
        macro_tone = "warn"
        macro_reason = "ปัจจัยต่างประเทศและค่าเงินบาทยังแกว่งสวนทางกัน เน้นเลือกเล่นรายตัว (Selective Buy)"

    return {
        "ok": True,
        "quotes": quotes,
        "macro_bias": macro_bias,
        "macro_headline": macro_bias,
        "macro_tone": macro_tone,
        "macro_reason": macro_reason,
        "set_change_pct": set_pct,
        "gc_change_pct": set_pct,
        "clock": get_set_session_clock(),
    }


def _get_shared_tg_token() -> str:
    env_tok = (os.environ.get("TELEGRAM_BOT_TOKEN") or "").strip()
    if env_tok:
        return env_tok
    bot_cfg = read_json_safe(GOLD_DIR / "telegram_bot.json", {})
    if isinstance(bot_cfg, dict):
        return str(bot_cfg.get("bot_token") or "").strip()
    return ""


def _tg_reply(chat_id: str, text: str) -> None:
    tok = _get_shared_tg_token()
    if not tok or not chat_id:
        return
    try:
        url = f"https://api.telegram.org/bot{tok}/sendMessage"
        payload = json.dumps({"chat_id": chat_id, "text": text[:4000]}).encode("utf-8")
        req = urllib.request.Request(url, data=payload, headers={"Content-Type": "application/json"})
        urllib.request.urlopen(req, timeout=8).close()
    except Exception:
        pass


def handle_telegram_webhook(body: dict) -> dict:
    msg = body.get("message") or body.get("edited_message") or {}
    chat_id = str((msg.get("chat") or {}).get("id") or "")
    txt = (msg.get("text") or "").strip()
    if not chat_id or not txt:
        return {"ok": True}
    low = txt.lower().lstrip("/")
    if low == "start":
        _tg_reply(
            chat_id,
            "สวัสดีครับ! 🦥 ยินดีต้อนรับสู่ SLOTH Gold Trader (Telegram)\n"
            "• พิมพ์: /bind ชื่อผู้ใช้ (เพื่อผูกแจ้งเตือนเข้าบัญชีของคุณ)\n"
            "• พิมพ์: /myid (เพื่อดู Chat ID ของคุณ)",
        )
        return {"ok": True}
    if low == "myid":
        _tg_reply(chat_id, f"🆔 Telegram Chat ID ของคุณคือ:\n{chat_id}")
        return {"ok": True}
    if low.startswith("bind "):
        uname = txt.lstrip("/")[5:].strip()
        users = read_json_safe(GOLD_DIR / "users.json", {}) or {}
        if uname.lower() == "guest":
            gdir = GOLD_DIR / "users" / "guest"
            cfg = read_json_safe(gdir / "config.json") or dict(DEFAULT_CONFIG)
            cfg["telegram_chat_id"] = chat_id
            cfg["smart_alerts_enabled"] = True
            write_json(gdir / "config.json", cfg)
            _tg_reply(chat_id, "✅ ผูก Telegram กับโหมดผู้มาเยือน (Guest) เรียบร้อยแล้ว!")
            return {"ok": True}
        rec = users.get(uname.lower())
        if not rec:
            _tg_reply(chat_id, f"❌ ไม่พบชื่อผู้ใช้ '{uname}' กรุณาสมัครสมาชิกบนหน้าเว็บก่อนนะครับ")
            return {"ok": True}
        real_user = rec["username"]
        udir = GOLD_DIR / "users" / real_user
        cfg = read_json_safe(udir / "config.json") or dict(DEFAULT_CONFIG)
        cfg["telegram_chat_id"] = chat_id
        cfg["smart_alerts_enabled"] = True
        write_json(udir / "config.json", cfg)
        _tg_reply(chat_id, f"✅ ผูก Telegram กับบัญชี '{real_user}' เรียบร้อยแล้ว!\nระบบจะส่งสัญญาณแจ้งเตือนทองคำให้ฟรีไม่จำกัดข้อความครับ 🦥✨")
    return {"ok": True}


def _get_shared_line_token() -> str:
    env_tok = (os.environ.get("LINE_CHANNEL_TOKEN") or "").strip()
    if env_tok:
        return env_tok
    bot_cfg = read_json_safe(GOLD_DIR / "line_bot.json", {})
    if isinstance(bot_cfg, dict):
        return str(bot_cfg.get("channel_token") or "").strip()
    return ""


def _line_reply(reply_token: str, text: str) -> None:
    tok = _get_shared_line_token()
    if not tok or not reply_token:
        return
    try:
        payload = json.dumps({
            "replyToken": reply_token,
            "messages": [{"type": "text", "text": text[:4500]}],
        }).encode("utf-8")
        req = urllib.request.Request(
            "https://api.line.me/v2/bot/message/reply",
            data=payload,
            headers={"Content-Type": "application/json", "Authorization": f"Bearer {tok}"},
        )
        urllib.request.urlopen(req, timeout=8).close()
    except Exception:
        pass


def handle_line_webhook(body: dict) -> dict:
    events = body.get("events") or []
    users = read_json_safe(GOLD_DIR / "users.json", {})
    if not isinstance(users, dict):
        users = {}

    for ev in events:
        etype = ev.get("type")
        reply_tok = ev.get("replyToken") or ""
        src = ev.get("source") or {}
        target_id = src.get("groupId") or src.get("roomId") or src.get("userId") or ""

        if etype == "follow":
            _line_reply(
                reply_tok,
                "สวัสดีครับ! 🦥 ยินดีต้อนรับสู่ SLOTH Gold Trader\n"
                "• พิมพ์: bind ชื่อผู้ใช้ (เพื่อผูกแจ้งเตือนเข้าบัญชีของคุณ)\n"
                "• พิมพ์: myid (เพื่อดู LINE ID ของคุณ)",
            )
            continue

        if etype == "message":
            msg = ev.get("message") or {}
            if msg.get("type") != "text":
                continue
            txt = (msg.get("text") or "").strip()
            low = txt.lower()

            if low == "myid":
                _line_reply(reply_tok, f"🆔 LINE ID ของคุณคือ:\n{target_id}")
                continue

            if low.startswith("bind "):
                uname = txt[5:].strip()
                if uname.lower() == "guest":
                    gdir = GOLD_DIR / "users" / "guest"
                    cfg = read_json_safe(gdir / "config.json") or dict(DEFAULT_CONFIG)
                    cfg["line_user_id"] = target_id
                    cfg["smart_alerts_enabled"] = True
                    write_json(gdir / "config.json", cfg)
                    _line_reply(reply_tok, "✅ ผูก LINE กับโหมดผู้มาเยือน (Guest) เรียบร้อยแล้ว!")
                    continue

                rec = users.get(uname.lower())
                if not rec:
                    _line_reply(reply_tok, f"❌ ไม่พบชื่อผู้ใช้ '{uname}' กรุณาสมัครสมาชิกบนหน้าเว็บก่อนนะครับ")
                    continue
                real_user = rec["username"]
                udir = GOLD_DIR / "users" / real_user
                cfg = read_json_safe(udir / "config.json") or dict(DEFAULT_CONFIG)
                cfg["line_user_id"] = target_id
                cfg["smart_alerts_enabled"] = True
                write_json(udir / "config.json", cfg)
                _line_reply(reply_tok, f"✅ ผูก LINE กับบัญชี '{real_user}' เรียบร้อยแล้ว!\nระบบจะส่งสัญญาณแจ้งเตือนทองคำให้อัตโนมัติครับ 🦥✨")

    return {"ok": True, "processed": len(events)}


def send_external_notifications(message: str) -> dict:
    cfg = read_json_safe(data_dir() / "config.json") or dict(DEFAULT_CONFIG)
    results = {"line": "skipped", "telegram": "skipped", "discord": "skipped"}

    line_tok = str(cfg.get("line_channel_token") or "").strip() or _get_shared_line_token()
    line_uid = str(cfg.get("line_user_id") or "").strip()
    if line_tok and line_uid:
        try:
            url = "https://api.line.me/v2/bot/message/push"
            payload = json.dumps({
                "to": line_uid,
                "messages": [{"type": "text", "text": message[:4500]}],
            }).encode("utf-8")
            req = urllib.request.Request(
                url,
                data=payload,
                headers={"Content-Type": "application/json", "Authorization": f"Bearer {line_tok}"},
            )
            with urllib.request.urlopen(req, timeout=8) as r:
                results["line"] = "sent" if r.status == 200 else f"http_{r.status}"
        except Exception as exc:
            results["line"] = f"error: {exc}"

    tg_token = str(cfg.get("telegram_bot_token") or "").strip() or _get_shared_tg_token()
    tg_chat = str(cfg.get("telegram_chat_id") or "").strip()
    if tg_token and tg_chat:
        try:
            url = f"https://api.telegram.org/bot{tg_token}/sendMessage"
            payload = json.dumps({"chat_id": tg_chat, "text": message}).encode("utf-8")
            req = urllib.request.Request(url, data=payload, headers={"Content-Type": "application/json"})
            with urllib.request.urlopen(req, timeout=8) as r:
                results["telegram"] = "sent" if r.status == 200 else f"http_{r.status}"
        except Exception as exc:
            results["telegram"] = f"error: {exc}"

    dc_url = str(cfg.get("discord_webhook_url") or "").strip()
    if dc_url:
        try:
            payload = json.dumps({"content": message}).encode("utf-8")
            req = urllib.request.Request(dc_url, data=payload, headers={"Content-Type": "application/json", "User-Agent": "GoldTraderBot/1.0"})
            with urllib.request.urlopen(req, timeout=8) as r:
                results["discord"] = "sent" if r.status in (200, 204) else f"http_{r.status}"
        except Exception as exc:
            results["discord"] = f"error: {exc}"

    return results


def _parse_num_val(s: str) -> float | None:
    if not s or s == "-":
        return None
    m = re.search(r"-?\d+(?:\.\d+)?", str(s).replace(",", ""))
    return float(m.group(0)) if m else None


def _analyze_cal_event(title: str, country: str, actual: str, forecast: str) -> tuple[str, str, str]:
    t = title.lower()
    inverted = False  # True when higher number = weaker USD = Bullish Gold
    th_note = "ตัวเลขเศรษฐกิจสำคัญ"

    if any(k in t for k in ("unemployment claims", "jobless claims", "unemployment rate")):
        th_note = "ตัวเลขว่างงาน (ยิ่งสูง = ดอลลาร์อ่อน/หนุนทอง)"
        inverted = True
    elif any(k in t for k in ("non-farm", "nonfarm", "adp", "payroll")):
        th_note = "การจ้างงานสหรัฐฯ (สูงกว่าคาด = กดดันทอง)"
    elif any(k in t for k in ("cpi", "pce", "ppi", "inflation")):
        th_note = "เงินเฟ้อ (สูงกว่าคาด = เฟดคงดอกเบี้ยสูง/กดดันทอง)"
    elif any(k in t for k in ("fomc", "federal funds", "interest rate", "powell", "fed ")):
        th_note = "ดอกเบี้ย/นโยบายเฟด (ทองสวิงแรง)"
    elif any(k in t for k in ("gdp", "retail sales", "pmi", "ism")):
        th_note = "ความแข็งแกร่งเศรษฐกิจ (สูงกว่าคาด = ดอลลาร์แข็ง/กดดันทอง)"
    elif country == "CNY":
        th_note = "เศรษฐกิจจีน (ผู้ซื้อทองคำรายใหญ่สุดของโลก)"
        inverted = True
    elif "holiday" in t:
        th_note = "วันหยุดตลาด (วอลุ่มอาจเบาบาง)"

    a_num = _parse_num_val(actual)
    f_num = _parse_num_val(forecast)
    if a_num is None or f_num is None:
        return th_note, "-", "warn"
    if abs(a_num - f_num) < 1e-6:
        return th_note, "ตามคาด (Neutral)", "warn"
    higher = a_num > f_num
    bull_gold = (higher and inverted) or (not higher and not inverted)
    if country != "USD" and country != "CNY":
        return th_note, "ออกแล้ว", "warn"
    if bull_gold:
        return th_note, "หนุนทอง (Bullish 📈)", "ok"
    return th_note, "กดดันทอง (Bearish 📉)", "err"


def _fetch_ff_calendar_cached() -> list[dict]:
    cache_path = GOLD_DIR / "calendar_cache.json"
    cached = read_json_safe(cache_path, {})
    now_ts = time.time()
    if isinstance(cached, dict) and (now_ts - float(cached.get("ts") or 0)) < 900 and isinstance(cached.get("data"), list):
        return cached["data"]
    try:
        req = urllib.request.Request(
            "https://nfs.faireconomy.media/ff_calendar_thisweek.json",
            headers={"User-Agent": "Mozilla/5.0"},
        )
        with urllib.request.urlopen(req, timeout=10) as resp:
            raw = json.loads(resp.read().decode("utf-8"))
        if isinstance(raw, list):
            write_json(cache_path, {"ts": now_ts, "data": raw})
            return raw
    except Exception:
        pass
    if isinstance(cached, dict) and isinstance(cached.get("data"), list):
        return cached["data"]
    return []


def get_economic_calendar(countries_str: str = "USD,CNY,EUR", alert_minutes: int = 30) -> dict:
    now_bkk = datetime.now(BKK_TZ)
    allowed_c = {c.strip().upper() for c in (countries_str or "USD,CNY,EUR").split(",") if c.strip()}
    events = []
    seen = set()
    source = "ForexFactory (Cached 15m)"
    raw = _fetch_ff_calendar_cached()
    for item in raw:
        ctry = (item.get("country") or "").upper()
        if ctry not in allowed_c:
            continue
        impact = (item.get("impact") or "").strip()
        if impact not in ("High", "Medium", "Low", "Holiday"):
            continue
        date_str = item.get("date") or ""
        try:
            dt = datetime.fromisoformat(date_str).astimezone(BKK_TZ)
        except Exception:
            continue
        diff_min = int((dt - now_bkk).total_seconds() // 60)
        if diff_min < -720:
            continue
        title = item.get("title", "")
        key = f"{ctry}|{title}|{date_str}"
        if key in seen:
            continue
        seen.add(key)

        if diff_min < 0:
            cd_text = f"ออกแล้ว {-diff_min // 60} ชม. {-diff_min % 60} น." if diff_min <= -60 else f"ออกแล้ว {-diff_min} นาที"
        elif diff_min < 60:
            cd_text = f"อีก {diff_min} นาที"
        elif diff_min < 1440:
            cd_text = f"อีก {diff_min // 60} ชม. {diff_min % 60} น."
        else:
            cd_text = f"อีก {diff_min // 1440} วัน {(diff_min % 1440) // 60} ชม."

        actual = item.get("actual") or "-"
        forecast = item.get("forecast") or "-"
        previous = item.get("previous") or "-"
        th_note, gold_impact, impact_tone = _analyze_cal_event(title, ctry, actual, forecast)

        events.append({
            "title": title,
            "country": ctry,
            "impact": impact,
            "time_bkk": dt.strftime("%d/%m %H:%M น."),
            "actual": actual,
            "forecast": forecast,
            "previous": previous,
            "th_note": th_note,
            "gold_impact": gold_impact,
            "impact_tone": impact_tone,
            "diff_min": diff_min,
            "countdown": cd_text,
            "danger_30m": 0 <= diff_min <= int(alert_minutes),
        })

    if not events:
        source = "ForexFactory (No events)"
    events.sort(key=lambda x: x["diff_min"])
    has_danger = any(e["danger_30m"] and e["impact"] == "High" for e in events)
    return {
        "ok": True,
        "source": source,
        "alert_minutes": int(alert_minutes),
        "has_danger_30m": has_danger,
        "events": events[:25],
        "updated_bkk": now_bkk.strftime("%H:%M:%S"),
    }


def build_broker_ticket() -> dict:
    plan = read_json_safe(data_dir() / "plan.json")
    order = read_json_safe(data_dir() / "orders.json")
    if not isinstance(plan, dict) or not isinstance(order, dict):
        return {"ok": False, "error": "กรุณาวางแผน Exit Plan และคำนวณ Board Lot (100 หุ้น) ก่อนสร้าง Order Ticket"}

    side = plan.get("side", "buy").lower()
    sym = plan.get("symbol", "PTT.BK")
    entry = plan.get("entry")
    stop = plan.get("stop")
    target = plan.get("target")

    set_sym = sym.replace(".BK", "")
    shares = order.get("shares") or 100
    contracts = order.get("contracts")
    risk_thb = order.get("risk_thb") or order.get("risk_usd") or 0

    if contracts:
        mt_text = (
            f"Streaming / TFEX Ticket\n"
            f"Symbol: S50 Futures ({set_sym})\n"
            f"Action: {side.upper()} (Open)\n"
            f"Volume: {contracts} สัญญา (200 THB/จุด)\n"
            f"Entry: {entry}\n"
            f"Stop Loss: {stop}\n"
            f"Take Profit: {target}\n"
            f"Max Risk: ฿{risk_thb:,.0f} | R:R = {plan.get('rr')}R"
        )
    else:
        mt_text = (
            f"Settrade Streaming Order Ticket\n"
            f"Symbol: {set_sym} (Board Lot)\n"
            f"Side: {side.upper()}\n"
            f"Volume: {int(shares):,} หุ้น ({int(shares)//100} Board Lot)\n"
            f"Price: {entry} บาท\n"
            f"Stop Loss: {stop} บาท | Take Profit: {target} บาท\n"
            f"มูลค่าคำสั่ง: ฿{float(order.get('order_value_thb') or 0):,.2f} | Max Risk: ฿{float(risk_thb):,.2f} ({plan.get('rr')}R)"
        )

    settrade_json = {
        "symbol": set_sym,
        "board": "MAIN",
        "volume": int(shares),
        "price": float(entry),
        "side": "Buy" if side == "buy" else "Sell",
        "order_type": "LIMIT",
        "validity": "DAY",
        "conditional_stop_loss": float(stop),
        "take_profit": float(target),
    }
    ticket = {
        "ok": True,
        "mt_text": mt_text,
        "alpaca_paper_json": settrade_json,
        "created_bkk": datetime.now(BKK_TZ).strftime("%Y-%m-%d %H:%M:%S"),
    }
    write_json(data_dir() / "paper_ticket.json", ticket)
    return ticket


def get_mtf_confluence(symbol: str = "PTT.BK") -> dict:
    tfs = [("5m", "5 นาที (สั้น)"), ("15m", "15 นาที (Session)"), ("1h", "1 ชั่วโมง (กลาง)"), ("4h", "4 ชั่วโมง (เทรนด์)"), ("1d", "1 วัน (ภาพใหญ่)")]
    results = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=5) as ex:
        futs = {ex.submit(get_chart_data, symbol, tf): tf for tf, _ in tfs}
        for fut in concurrent.futures.as_completed(futs):
            tf = futs[fut]
            try:
                results[tf] = fut.result()
            except Exception:
                results[tf] = {"ok": False}

    rows = []
    bull_cnt = 0
    bear_cnt = 0
    neut_cnt = 0
    dirs = {}

    for tf, label in tfs:
        c = results.get(tf) or {}
        if not c.get("ok"):
            rows.append({"tf": tf, "label": label, "ok": False})
            dirs[tf] = 0
            continue
        ind = c.get("indicators") or {}
        sc = int(ind.get("score") or 0)
        if sc >= 1:
            d = 1
            bull_cnt += 1
        elif sc <= -1:
            d = -1
            bear_cnt += 1
        else:
            d = 0
            neut_cnt += 1
        dirs[tf] = d

        items = {it["name"]: it for it in (ind.get("items") or [])}
        ema_it = items.get("EMA 20 / 50 / 200", {})
        rsi_it = items.get("RSI (14) & Divergence", {})
        macd_it = items.get("MACD (12,26,9)", {})
        adx_it = items.get("ADX (14) ความแรงเทรนด์", {})

        rows.append({
            "tf": tf,
            "label": label,
            "ok": True,
            "price": c.get("latest_price"),
            "atr14": c.get("atr14"),
            "overall": ind.get("overall", "-"),
            "overall_tone": ind.get("overall_tone", "warn"),
            "score": sc,
            "ema_status": ema_it.get("status", "-"),
            "ema_tone": ema_it.get("tone", "warn"),
            "rsi_level": rsi_it.get("level", "-"),
            "rsi_tone": rsi_it.get("tone", "warn"),
            "macd_status": macd_it.get("status", "-"),
            "macd_tone": macd_it.get("tone", "warn"),
            "adx_status": adx_it.get("status", "-"),
            "adx_tone": adx_it.get("tone", "warn"),
        })

    total_valid = max(1, bull_cnt + bear_cnt + neut_cnt)
    align_pct = round((max(bull_cnt, bear_cnt) / total_valid) * 100)
    htf_sum = dirs.get("1h", 0) + dirs.get("4h", 0) + dirs.get("1d", 0)
    ltf_sum = dirs.get("5m", 0) + dirs.get("15m", 0)

    if bull_cnt >= 4:
        headline = "🟢 ขาขึ้นสอดคล้องทั้งกระดาน (Strong Bullish Alignment)"
        tone = "ok"
        advice = "ทุกไทม์เฟรมชี้ขึ้นตรงกัน เหมาะกับการ Follow Trend ฝั่ง Buy (รอแท่งย่อหรือ Breakout)"
    elif bear_cnt >= 4:
        headline = "🔴 ขาลงสอดคล้องทั้งกระดาน (Strong Bearish Alignment)"
        tone = "err"
        advice = "ทุกไทม์เฟรมชี้ลงตรงกัน เหมาะกับการ Follow Trend ฝั่ง Sell (ห้ามสวนเทรนด์)"
    elif htf_sum >= 2 and ltf_sum <= 0:
        headline = "🎯 จังหวะย่อซื้อตามเทรนด์ใหญ่ (Buy on Dip Setup)"
        tone = "ok"
        advice = "ภาพใหญ่ (1h/4h/1d) เป็นขาขึ้น แต่กราฟสั้น (5m/15m) กำลังย่อพักตัว — รอ 5m กลับตัวขึ้นเพื่อเข้า Buy จะได้เปรียบมาก!"
    elif htf_sum <= -2 and ltf_sum >= 0:
        headline = "🎯 จังหวะเด้งขายตามเทรนด์ใหญ่ (Sell on Rally Setup)"
        tone = "err"
        advice = "ภาพใหญ่ (1h/4h/1d) เป็นขาลง แต่กราฟสั้น (5m/15m) กำลังเด้งขึ้น — รอ 5m หมดแรงเพื่อเข้า Sell ตามเทรนด์ใหญ่!"
    else:
        headline = "🟡 ไทม์เฟรมขัดแย้งกัน (Mixed / Wait for Alignment)"
        tone = "warn"
        advice = f"ความสอดคล้องเพียง {align_pct}% (ขึ้น {bull_cnt} / ลง {bear_cnt} / กลาง {neut_cnt}) — ตลาดกำลังเลือกทาง ควรลดขนาดไม้หรือรอให้ 1h + 15m ชี้ทางเดียวกันก่อน"

    return {
        "ok": True,
        "symbol": symbol,
        "bull_count": bull_cnt,
        "bear_count": bear_cnt,
        "neutral_count": neut_cnt,
        "alignment_pct": align_pct,
        "headline": headline,
        "tone": tone,
        "advice": advice,
        "rows": rows,
        "updated_bkk": datetime.now(BKK_TZ).strftime("%H:%M:%S"),
    }


def _classify_bkk_session(hour: int) -> str:
    if 10 <= hour <= 11:
        return "🌅 SET เช้า (10:00-12:30)"
    if hour == 12:
        return "🍜 ปิดเช้า / พักเที่ยง"
    if 14 <= hour <= 16:
        return "🌇 SET บ่าย (14:30-16:30)"
    return "🌙 นอกเวลาตลาด SET"


def get_gold_edge_heatmap(symbol: str = "PTT.BK") -> dict:
    res = fetch_yahoo_chart(symbol, interval="1h", range_str="3mo")
    if not res:
        return {"ok": False, "error": f"ไม่สามารถดึงข้อมูลสถิติรายชั่วโมงของ {symbol} ได้"}
    bars = parse_bars(res)
    if not bars or len(bars) < 20:
        return {"ok": False, "error": f"ข้อมูลไม่เพียงพอสำหรับ {symbol}"}

    hour_buckets = {h: [] for h in range(24)}
    day_names = ["จันทร์", "อังคาร", "พุธ", "พฤหัสบดี", "ศุกร์"]
    day_buckets = {d: [] for d in range(5)}

    for b in bars:
        op = b.get("open") or 0
        hi = b.get("high") or 0
        lo = b.get("low") or 0
        cl = b.get("close") or 0
        if op <= 0:
            continue
        dt = datetime.fromtimestamp(b["ts"], tz=BKK_TZ)
        rng = hi - lo
        rng_pct = (rng / op) * 100.0
        ret_pct = ((cl - op) / op) * 100.0
        is_bull = 1 if cl > op else 0
        rec = (rng, rng_pct, ret_pct, is_bull)
        hour_buckets[dt.hour].append(rec)
        if dt.weekday() < 5:
            day_buckets[dt.weekday()].append(rec)

    hours = []
    for h in range(24):
        items = hour_buckets[h]
        n = len(items)
        if n == 0:
            hours.append({
                "hour": h,
                "label": f"{h:02d}:00",
                "session": _classify_bkk_session(h),
                "samples": 0,
                "avg_range": 0.0,
                "avg_range_pct": 0.0,
                "avg_ret_pct": 0.0,
                "bull_rate": 0.0,
                "bias": "ไม่มีข้อมูล",
            })
            continue
        avg_rng = sum(x[0] for x in items) / n
        avg_rng_pct = sum(x[1] for x in items) / n
        avg_ret_pct = sum(x[2] for x in items) / n
        bull_rate = (sum(x[3] for x in items) / n) * 100.0
        if bull_rate >= 57 and avg_ret_pct > 0:
            bias = "🟢 เด่นฝั่งขึ้น"
        elif bull_rate <= 43 and avg_ret_pct < 0:
            bias = "🔴 เด่นฝั่งลง"
        else:
            bias = "🟡 สองทาง"
        hours.append({
            "hour": h,
            "label": f"{h:02d}:00",
            "session": _classify_bkk_session(h),
            "samples": n,
            "avg_range": round(avg_rng, 2),
            "avg_range_pct": round(avg_rng_pct, 3),
            "avg_ret_pct": round(avg_ret_pct, 4),
            "bull_rate": round(bull_rate, 1),
            "bias": bias,
        })

    days = []
    for d in range(5):
        items = day_buckets[d]
        n = len(items)
        if n == 0:
            days.append({"day": d, "name": day_names[d], "samples": 0, "avg_range": 0.0, "avg_range_pct": 0.0, "avg_ret_pct": 0.0, "bull_rate": 0.0})
            continue
        avg_rng = sum(x[0] for x in items) / n
        avg_rng_pct = sum(x[1] for x in items) / n
        avg_ret_pct = sum(x[2] for x in items) / n
        bull_rate = (sum(x[3] for x in items) / n) * 100.0
        days.append({
            "day": d,
            "name": day_names[d],
            "samples": n,
            "avg_range": round(avg_rng, 2),
            "avg_range_pct": round(avg_rng_pct, 3),
            "avg_ret_pct": round(avg_ret_pct, 4),
            "bull_rate": round(bull_rate, 1),
        })

    valid_hours = [x for x in hours if x["samples"] >= 10]
    best_vol_hour = max(valid_hours, key=lambda x: x["avg_range"], default=None)
    quiet_hour = min(valid_hours, key=lambda x: x["avg_range"], default=None)
    best_bull_hour = max(valid_hours, key=lambda x: (x["bull_rate"], x["avg_ret_pct"]), default=None)
    best_bear_hour = min(valid_hours, key=lambda x: (x["bull_rate"], x["avg_ret_pct"]), default=None)

    valid_days = [x for x in days if x["samples"] > 0]
    best_vol_day = max(valid_days, key=lambda x: x["avg_range"], default=None)
    best_bull_day = max(valid_days, key=lambda x: x["bull_rate"], default=None)

    now_bkk = datetime.now(BKK_TZ)
    cur_h = now_bkk.hour
    cur_info = hours[cur_h]
    max_avg_rng = max((x["avg_range"] for x in valid_hours), default=1.0) or 1.0

    if cur_info["samples"] >= 5 and cur_info["avg_range"] >= max_avg_rng * 0.72:
        now_advice = f"⚡ ชั่วโมงนี้ ({cur_h:02d}:00 น. • {cur_info['session']}) เป็นช่วงตลาดวิ่งแรงระดับ Top (แกว่งเฉลี่ย {cur_info['avg_range']} / ชม.) เหมาะกับการเทรด Breakout และ Follow Trend"
        now_tone = "ok"
    elif cur_info["samples"] >= 5 and cur_info["avg_range"] <= max_avg_rng * 0.35:
        now_advice = f"😴 ชั่วโมงนี้ ({cur_h:02d}:00 น. • {cur_info['session']}) ตลาดค่อนข้างเงียบ (แกว่งเฉลี่ย {cur_info['avg_range']} / ชม.) ระวังโดนหลอกในกรอบแคบ ควรรอช่วงเปิดเช้า/บ่าย SET"
        now_tone = "warn"
    else:
        now_advice = f"⚖️ ชั่วโมงนี้ ({cur_h:02d}:00 น. • {cur_info['session']}) ความผันผวนปานกลาง (แกว่งเฉลี่ย {cur_info['avg_range']} / ชม. • โอกาสปิดเขียว {cur_info['bull_rate']}%) เทรดตามแผนหลักและคุม Risk ได้ปกติ"
        now_tone = "ok"

    return {
        "ok": True,
        "symbol": symbol,
        "total_bars": len(bars),
        "range_label": "ย้อนหลัง 3 เดือน (แท่ง 1 ชั่วโมง • เวลาไทย BKK)",
        "current_hour": cur_h,
        "now_advice": now_advice,
        "now_tone": now_tone,
        "max_avg_range": round(max_avg_rng, 2),
        "hours": hours,
        "days": days,
        "insights": {
            "best_vol_hour": best_vol_hour,
            "quiet_hour": quiet_hour,
            "best_bull_hour": best_bull_hour,
            "best_bear_hour": best_bear_hour,
            "best_vol_day": best_vol_day,
            "best_bull_day": best_bull_day,
        },
        "updated_bkk": now_bkk.strftime("%H:%M:%S"),
    }


def _pearson_corr(xs: list[float], ys: list[float]) -> float | None:
    n = min(len(xs), len(ys))
    if n < 8:
        return None
    xs = xs[-n:]
    ys = ys[-n:]
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx == 0 or dy == 0:
        return 0.0
    return round(num / (dx * dy), 3)


def get_gold_correlation_matrix(symbol: str = "PTT.BK") -> dict:
    benchmarks = [
        ("^SET.BK", "🇹🇭 ดัชนีตลาดหุ้นไทย (SET Index)", "วัดค่า Beta เทียบตลาดหลักทรัพย์ไทย"),
        ("USDTHB=X", "💵 เงินบาท/ดอลลาร์ (USD/THB)", "บาทแข็ง (ลง) มักหนุน Fund Flow ไหลเข้าหุ้นไทย"),
        ("^GSPC", "📈 หุ้นสหรัฐฯ (S&P 500)", "บอกโหมด Risk-On / Risk-Off ของตลาดโลก"),
        ("CL=F", "🛢️ น้ำมันดิบ WTI (Crude Oil)", "ส่งผลตรงต่อกลุ่มพลังงาน (PTT, PTTEP, TOP)"),
        ("^TNX", "🏛️ บอนด์ยีลด์ 10 ปี (US10Y)", "ยีลด์พุ่งมักกดดันหุ้น Growth/Tech และ Fund Flow"),
    ]
    all_syms = [symbol] + [b[0] for b in benchmarks if b[0] != symbol]
    series_map = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(all_syms)) as ex:
        futs = {ex.submit(fetch_yahoo_chart, s, "1h" if s == "^SET.BK" else "1d", "3mo" if s == "^SET.BK" else "6mo"): s for s in all_syms}
        for fut in concurrent.futures.as_completed(futs):
            s = futs[fut]
            try:
                res = fut.result()
                bars = parse_bars(res) if res else []
                by_date = {}
                for b in bars:
                    d_str = (b.get("dt_bkk") or "")[:10]
                    if d_str and (b.get("close") or 0) > 0:
                        by_date[d_str] = float(b["close"])
                series_map[s] = by_date
            except Exception:
                series_map[s] = {}

    gold_dates = sorted(series_map.get(symbol, {}).keys())
    if len(gold_dates) < 20:
        return {"ok": False, "error": f"ข้อมูลรายวันของ {symbol} ไม่เพียงพอสำหรับคำนวณ Correlation"}

    gold_prices = series_map[symbol]
    gold_rets = {}
    for i in range(1, len(gold_dates)):
        d0, d1 = gold_dates[i - 1], gold_dates[i]
        gold_rets[d1] = (gold_prices[d1] - gold_prices[d0]) / gold_prices[d0]

    rows = []
    corr_map = {}
    for b_sym, b_name, b_note in benchmarks:
        b_prices = series_map.get(b_sym, {})
        b_dates = sorted(b_prices.keys())
        b_rets = {}
        for i in range(1, len(b_dates)):
            d0, d1 = b_dates[i - 1], b_dates[i]
            b_rets[d1] = (b_prices[d1] - b_prices[d0]) / b_prices[d0]

        common = sorted(d for d in gold_rets if d in b_rets)
        xs = [gold_rets[d] for d in common]
        ys = [b_rets[d] for d in common]
        r30 = _pearson_corr(xs[-30:], ys[-30:]) if len(common) >= 15 else None
        r90 = _pearson_corr(xs[-90:], ys[-90:]) if len(common) >= 30 else _pearson_corr(xs, ys)
        corr_map[b_sym] = r30

        latest_p = round(b_prices[b_dates[-1]], 2) if b_dates else None
        chg_30d = None
        if len(b_dates) >= 22:
            p_old = b_prices[b_dates[-22]]
            chg_30d = round(((b_prices[b_dates[-1]] - p_old) / p_old) * 100.0, 2)

        if r30 is None:
            rel_label, rel_tone = "ข้อมูลไม่พอ", "warn"
        elif r30 >= 0.6:
            rel_label, rel_tone = "🟢 วิ่งตามกันแรง (+)", "ok"
        elif r30 >= 0.25:
            rel_label, rel_tone = "🟢 วิ่งตามกันปานกลาง", "ok"
        elif r30 <= -0.6:
            rel_label, rel_tone = "🔴 สวนทางกันแรง (-)", "err"
        elif r30 <= -0.25:
            rel_label, rel_tone = "🔴 สวนทางกันปานกลาง", "err"
        else:
            rel_label, rel_tone = "🟡 ไร้ทิศทาง / Decoupled", "warn"

        rows.append({
            "symbol": b_sym,
            "name": b_name,
            "normal_note": b_note,
            "latest_price": latest_p,
            "chg_30d": chg_30d,
            "r30": r30,
            "r90": r90,
            "samples": len(common),
            "rel_label": rel_label,
            "rel_tone": rel_tone,
        })

    r_set = corr_map.get("^SET.BK")
    r_thb = corr_map.get("USDTHB=X")
    r_gspc = corr_map.get("^GSPC")
    r_oil = corr_map.get("CL=F")
    r_tnx = corr_map.get("^TNX")

    insights = []
    if r_set is not None:
        if r_set >= 0.6:
            insights.append(f"🇹🇭 หุ้น {symbol} วิ่งตามดัชนี ^SET.BK ชัดเจน (r = {r_set}) — ดูทิศทาง SET ประกอบการเข้าไม้")
        elif r_set <= 0.2:
            insights.append(f"⚡ หุ้น {symbol} เริ่มวิ่งอิสระจาก ^SET.BK (r = {r_set}) — เทรดตามปัจจัยเฉพาะตัวของหุ้นได้")
    if r_thb is not None:
        if r_thb <= -0.35:
            insights.append(f"💵 อิงเงินบาทแข็งค่า (USD/THB r = {r_thb}): ถ้าบาทแข็ง หุ้นนี้มีแรงหนุนจาก Fund Flow")
        elif r_thb >= 0.35:
            insights.append(f"💵 วิ่งสวนค่าเงินบาทแข็ง (USD/THB r = {r_thb}): ได้อานิสงส์กลุ่มส่งออกเมื่อบาทอ่อน")
    if r_oil is not None and abs(r_oil) >= 0.35:
        insights.append(f"🛢️ สัมพันธ์กับราคาน้ำมันดิบ CL=F (r = {r_oil}) — ติดตามราคาน้ำมันตลาดโลกควบคู่")
    if r_gspc is not None and r_gspc >= 0.35:
        insights.append(f"📈 เคลื่อนไหวสอดคล้องกับ S&P 500 (r = {r_gspc}) — ตลาดโลก Risk-On ช่วยหนุนราคา")
    if r_tnx is not None and r_tnx <= -0.35:
        insights.append(f"🏛️ อ่อนไหวต่อ US10Y Yield (r = {r_tnx}) — ยีลด์ลงจะช่วยหนุน Valuation")

    if (r_set or 0) >= 0.55 and (r_gspc or 0) >= 0.25:
        headline = f"📊 {symbol} เคลื่อนไหวตามภาพรวม SET และตลาดโลก (Risk-On Beta)"
        tone = "ok"
    elif (r_thb or 0) <= -0.35:
        headline = f"💵 {symbol} อิงกระแส Fund Flow และค่าเงินบาทเป็นหลัก"
        tone = "ok"
    else:
        headline = f"⚖️ {symbol} มีปัจจัยเฉพาะตัวผสม (ควรเช็กกราฟและข่าวบริษัทประกอบ)"
        tone = "warn"

    return {
        "ok": True,
        "symbol": symbol,
        "headline": headline,
        "tone": tone,
        "insights": insights,
        "rows": rows,
        "updated_bkk": datetime.now(BKK_TZ).strftime("%H:%M:%S"),
    }


def simulate_compound_and_streaks(body: dict) -> dict:
    capital = max(10.0, float(body.get("capital") or 1000.0))
    win_rate = min(95.0, max(5.0, float(body.get("win_rate") or 45.0)))
    rr = min(15.0, max(0.2, float(body.get("rr") or 2.0)))
    risk_pct = min(50.0, max(0.1, float(body.get("risk_pct") or 1.0)))
    trades = min(1000, max(20, int(float(body.get("trades") or 200))))
    ruin_dd_pct = min(95.0, max(5.0, float(body.get("ruin_dd_pct") or 30.0)))
    sims = min(2000, max(200, int(float(body.get("simulations") or 1000))))

    p_win = win_rate / 100.0
    p_loss = 1.0 - p_win
    r_frac = risk_pct / 100.0
    expectancy_r = (p_win * rr) - p_loss
    kelly_pct = (((p_win * (rr + 1.0)) - 1.0) / rr) * 100.0
    safe_kelly_pct = max(0.25, kelly_pct * 0.25) if kelly_pct > 0 else 0.0

    # Sample checkpoints for Fan Chart (~25 steps)
    step = max(1, trades // 24)
    checkpoints = list(range(0, trades + 1, step))
    if checkpoints[-1] != trades:
        checkpoints.append(trades)

    rng = random.Random()
    cp_values = {cp: [] for cp in checkpoints}
    end_equities = []
    max_dds = []
    max_streaks = []
    ruin_hits = 0

    for _ in range(sims):
        eq = capital
        peak = capital
        max_dd = 0.0
        cur_streak = 0
        worst_streak = 0
        hit_ruin = False
        cp_set_idx = 0
        if checkpoints[0] == 0:
            cp_values[0].append(eq)
            cp_set_idx = 1

        for t in range(1, trades + 1):
            if rng.random() < p_win:
                eq = eq * (1.0 + r_frac * rr)
                cur_streak = 0
            else:
                eq = eq * (1.0 - r_frac)
                cur_streak += 1
                if cur_streak > worst_streak:
                    worst_streak = cur_streak
            if eq > peak:
                peak = eq
            dd = ((peak - eq) / peak) * 100.0 if peak > 0 else 100.0
            if dd > max_dd:
                max_dd = dd
            if dd >= ruin_dd_pct:
                hit_ruin = True
            if cp_set_idx < len(checkpoints) and t == checkpoints[cp_set_idx]:
                cp_values[t].append(eq)
                cp_set_idx += 1

        end_equities.append(eq)
        max_dds.append(max_dd)
        max_streaks.append(worst_streak)
        if hit_ruin:
            ruin_hits += 1

    def _pct(vals: list[float], q: float) -> float:
        s = sorted(vals)
        idx = min(len(s) - 1, max(0, int(round((len(s) - 1) * q))))
        return s[idx]

    fan_chart = []
    for cp in checkpoints:
        vals = cp_values[cp]
        fan_chart.append({
            "trade": cp,
            "p10": round(_pct(vals, 0.10), 2),
            "p50": round(_pct(vals, 0.50), 2),
            "p90": round(_pct(vals, 0.90), 2),
        })

    med_eq = round(_pct(end_equities, 0.50), 2)
    p10_eq = round(_pct(end_equities, 0.10), 2)
    p90_eq = round(_pct(end_equities, 0.90), 2)
    med_dd = round(_pct(max_dds, 0.50), 1)
    p95_dd = round(_pct(max_dds, 0.95), 1)
    med_streak = int(_pct(max_streaks, 0.50))
    p95_streak = int(_pct(max_streaks, 0.95))
    ruin_prob = round((ruin_hits / sims) * 100.0, 1)

    streak_table = []
    for k in [3, 5, 8, 10, 12]:
        eq_left = capital * ((1.0 - r_frac) ** k)
        dd_k = (1.0 - ((1.0 - r_frac) ** k)) * 100.0
        # Approximate probability of seeing at least one streak of length k in `trades` trials
        prob_at_least_one = (1.0 - (1.0 - (p_loss ** k)) ** max(1, trades - k + 1)) * 100.0
        streak_table.append({
            "losses": k,
            "prob_pct": round(min(99.9, prob_at_least_one), 1),
            "dd_pct": round(dd_k, 1),
            "eq_left": round(eq_left, 2),
        })

    if expectancy_r <= 0:
        headline = f"🔴 ระบบขาดทุนเชิงคณิตศาสตร์ (Expectancy {expectancy_r:+.2f}R/ไม้)"
        tone = "err"
        advice = "Win Rate และ R:R ชุดนี้มีค่าคาดหวังติดลบ — ยิ่งเทรดนานพอร์ตยิ่งลด ควรเพิ่ม R:R หรือคัดจุดเข้าให้ Win Rate สูงขึ้นก่อนลงเงินจริง"
    elif ruin_prob >= 25.0 or p95_dd >= 50.0:
        headline = f"⚠️ เสี่ยงล้างพอร์ต/DD หนักสูงมาก ({ruin_prob}% ของรอบจำลองชน DD ≥ {ruin_dd_pct:.0f}%)"
        tone = "err"
        advice = f"แม้ระบบจะกำไรในระยะยาว แต่ Risk {risk_pct:.1f}% ต่อไม้สูงเกินไปสำหรับ Losing Streak {p95_streak} ไม้ติด! แนะนำลด Risk เหลือ ~{min(risk_pct, max(0.5, safe_kelly_pct)):.2f}% ต่อไม้"
    elif ruin_prob >= 8.0:
        headline = f"🟡 พอร์ตโตได้แต่ยังแกว่งแรง (โอกาสโดน DD ≥ {ruin_dd_pct:.0f}% อยู่ที่ {ruin_prob}%)"
        tone = "warn"
        advice = f"พอร์ตกลางคาดว่าจะโตเป็น ${med_eq:,.2f} แต่มีโอกาสเจอแพ้ติดกัน {p95_streak} ไม้ — หากลด Risk ลงเล็กน้อยเหลือ ~{max(0.5, safe_kelly_pct):.2f}% จะนุ่มนวลขึ้นมาก"
    else:
        headline = f"🟢 พอร์ตเติบโตยั่งยืนระดับกองทุน (โอกาสโดน DD หนักเพียง {ruin_prob}%)"
        tone = "ok"
        advice = f"Expectancy {expectancy_r:+.2f}R/ไม้ + Risk {risk_pct:.1f}% คุม Drawdown ได้ดีเยี่ยม! พอร์ตกลางคาดว่าจะโตจาก ${capital:,.0f} → ${med_eq:,.2f} ใน {trades} ไม้"

    return {
        "ok": True,
        "params": {
            "capital": capital,
            "win_rate": win_rate,
            "rr": rr,
            "risk_pct": risk_pct,
            "trades": trades,
            "ruin_dd_pct": ruin_dd_pct,
            "simulations": sims,
        },
        "expectancy_r": round(expectancy_r, 3),
        "kelly_pct": round(kelly_pct, 2),
        "safe_kelly_pct": round(safe_kelly_pct, 2),
        "median_equity": med_eq,
        "p10_equity": p10_eq,
        "p90_equity": p90_eq,
        "median_dd_pct": med_dd,
        "p95_dd_pct": p95_dd,
        "median_streak": med_streak,
        "p95_streak": p95_streak,
        "ruin_prob_pct": ruin_prob,
        "headline": headline,
        "tone": tone,
        "advice": advice,
        "fan_chart": fan_chart,
        "streak_table": streak_table,
    }


def get_executive_dashboard(symbol: str = "PTT.BK", interval: str = "5m") -> dict:
    results = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=5) as ex:
        futs = {
            ex.submit(get_action_signal, symbol, interval): "signal",
            ex.submit(get_mtf_confluence, symbol): "mtf",
            ex.submit(get_gold_edge_heatmap, symbol): "edge",
            ex.submit(get_macro_overview): "macro",
            ex.submit(get_gold_news, True, True): "news",
        }
        for fut in concurrent.futures.as_completed(futs):
            k = futs[fut]
            try:
                results[k] = fut.result()
            except Exception as exc:
                results[k] = {"ok": False, "error": str(exc)}

    sig = results.get("signal") or {}
    mtf = results.get("mtf") or {}
    edge = results.get("edge") or {}
    macro = results.get("macro") or {}
    news = results.get("news") or {}

    plan = read_json_safe(data_dir() / "plan.json")
    orders = read_json_safe(data_dir() / "orders.json")
    risk = read_json_safe(data_dir() / "risk.json")
    cfg = read_json_safe(data_dir() / "config.json") or dict(DEFAULT_CONFIG)
    journal = read_json_safe(data_dir() / "journal.json")
    if not isinstance(journal, list):
        journal = []

    j_wins = sum(1 for t in journal if float(t.get("r_multiple") or 0) > 0)
    j_total = len(journal)
    j_wr = round((j_wins / j_total) * 100.0, 1) if j_total > 0 else 0.0
    j_net_r = round(sum(float(t.get("r_multiple") or 0) for t in journal), 2)

    cur_h = edge.get("current_hour")
    cur_h_info = None
    if isinstance(cur_h, int) and isinstance(edge.get("hours"), list) and 0 <= cur_h < len(edge["hours"]):
        cur_h_info = edge["hours"][cur_h]

    # Pre-Flight 5-point checklist
    mtf_align = int(mtf.get("alignment_pct") or 0)
    macro_tone = macro.get("macro_tone", "warn")
    edge_tone = edge.get("now_tone", "warn")
    danger_min = sig.get("danger_minutes")
    has_plan = isinstance(plan, dict) and bool(plan.get("entry")) and bool(plan.get("stop"))
    risk_verdict = (risk or {}).get("verdict") if isinstance(risk, dict) else None

    checklist = [
        {
            "title": "1. ทิศทาง Multi-Timeframe (MTF)",
            "ok": mtf_align >= 60,
            "tone": "ok" if mtf_align >= 80 else ("warn" if mtf_align >= 60 else "err"),
            "detail": f"สอดคล้อง {mtf_align}% — {mtf.get('headline', '-')}",
        },
        {
            "title": "2. ปัจจัย Macro (SET / USDTHB / S&P500)",
            "ok": macro_tone == "ok",
            "tone": macro_tone,
            "detail": macro.get("macro_headline", "ทรงตัว / รอปัจจัยใหม่"),
        },
        {
            "title": "3. จังหวะเวลา & ความแรงชั่วโมงนี้",
            "ok": edge_tone == "ok",
            "tone": edge_tone,
            "detail": (f"{cur_h_info.get('label')} น. ({cur_h_info.get('session')}) แกว่งเฉลี่ย {cur_h_info.get('avg_range')}" if cur_h_info else edge.get("now_advice", "-")),
        },
        {
            "title": "4. ความปลอดภัยจากข่าวแดงสหรัฐฯ",
            "ok": danger_min is None or int(danger_min) > 30,
            "tone": "err" if (danger_min is not None and int(danger_min) <= 30) else "ok",
            "detail": (f"⚠️ มีข่าวแรงในอีก {danger_min} นาที! ระวังสวิง" if (danger_min is not None and int(danger_min) <= 30) else "ไม่มีข่าวแรงระยะประชิด 30 นาที"),
        },
        {
            "title": "5. แผน SL/TP & ตรวจความเสี่ยง (Risk)",
            "ok": has_plan and risk_verdict == "PASS",
            "tone": "ok" if (has_plan and risk_verdict == "PASS") else ("err" if risk_verdict == "BLOCK" else "warn"),
            "detail": (f"PASS • Plan {plan.get('side','BUY')} @ {plan.get('entry')} | SL {plan.get('stop')} | TP {plan.get('target')}" if (has_plan and risk_verdict == "PASS") else "ยังไม่มีแผน/หรือยังไม่ผ่าน Risk Check"),
        },
    ]

    news_items = ((news.get("th_items") or [])[:2] + (news.get("en_items") or [])[:2]) if isinstance(news, dict) else []

    return {
        "ok": True,
        "symbol": symbol,
        "interval": interval,
        "signal": sig,
        "mtf": mtf,
        "macro": macro,
        "regime": get_set_market_regime(),
        "cur_hour": cur_h_info,
        "edge_now_advice": edge.get("now_advice", ""),
        "edge_now_tone": edge_tone,
        "news_sentiment": news.get("summary", {}) if isinstance(news, dict) else {},
        "news_items": news_items,
        "plan": plan if isinstance(plan, dict) else None,
        "orders": orders if isinstance(orders, dict) else None,
        "risk": risk if isinstance(risk, dict) else None,
        "config": {
            "budget": cfg.get("budget_thb", cfg.get("budget", 100000)),
            "risk_pct": cfg.get("risk_pct_per_trade", cfg.get("risk_pct", 1.0)),
            "style": cfg.get("risk_profile", "balanced"),
        },
        "journal_stats": {"total": j_total, "win_rate": j_wr, "net_r": j_net_r},
        "checklist": checklist,
        "updated_bkk": datetime.now(BKK_TZ).strftime("%H:%M:%S"),
    }


def _default_demo_portfolio() -> dict:
    return {
        "cash_thb": 1000000.0,
        "start_thb": 1000000.0,
        "positions": [],
        "history": [],
    }


def _load_demo_portfolio() -> dict:
    d = read_json_safe(data_dir() / "demo_portfolio.json")
    if not isinstance(d, dict) or "cash_thb" not in d:
        d = _default_demo_portfolio()
        write_json(data_dir() / "demo_portfolio.json", d)
    d.setdefault("positions", [])
    d.setdefault("history", [])
    d.setdefault("start_thb", 1000000.0)
    return d


def _get_demo_live_prices(extra_syms: list[str] | None = None) -> dict:
    base_syms = ["PTT.BK", "AOT.BK", "DELTA.BK", "KBANK.BK", "ADVANC.BK", "^SET.BK"]
    syms = list(dict.fromkeys(base_syms + [s for s in (extra_syms or []) if s]))
    out = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(8, len(syms))) as ex:
        futs = {ex.submit(fetch_quote_summary, s): s for s in syms}
        for fut in concurrent.futures.as_completed(futs):
            s = futs[fut]
            try:
                out[s] = fut.result() or {}
            except Exception:
                out[s] = {}
    prices = {}
    for s in syms:
        px = (out.get(s) or {}).get("price")
        if px is not None:
            prices[s] = round(float(px), 2)
    return prices


def _calc_pos_pnl(pos: dict, prices: dict) -> tuple[float, float, str]:
    itype = pos.get("instrument_type", "set_stock")
    sym = pos.get("symbol") or "PTT.BK"
    side = (pos.get("side") or "BUY").upper()
    qty = float(pos.get("qty") or 0)
    entry = float(pos.get("entry_price") or 0)
    sgn = 1.0 if side == "BUY" else -1.0

    cur = float(prices.get(sym) or entry)
    if itype == "tfex_s50":
        # SET50 Futures: 200 THB per index point
        pnl = (cur - entry) * qty * 200.0 * sgn
        return round(cur, 2), round(pnl, 0), "THB"
    # SET Stock (shares)
    pnl = (cur - entry) * qty * sgn
    return round(cur, 2), round(pnl, 2), "THB"


def get_demo_portfolio() -> dict:
    p = _load_demo_portfolio()
    pos_syms = [pos.get("symbol") for pos in p["positions"] if pos.get("symbol")]
    prices = _get_demo_live_prices(pos_syms)
    eval_pos = []
    unreal_thb = 0.0
    locked_thb = 0.0

    for pos in p["positions"]:
        cur_px, pnl, ccy = _calc_pos_pnl(pos, prices)
        m_used = float(pos.get("margin_used") or 0)
        unreal_thb += pnl
        locked_thb += m_used
        eval_pos.append({**pos, "current_price": cur_px, "unrealized_pnl": pnl, "currency": "THB"})

    eq_thb = round(float(p["cash_thb"]) + locked_thb + unreal_thb, 2)
    sector_map = {}
    for ep in eval_pos:
        s = ep.get("symbol") or ""
        _, sec = SET_META_MAP.get(s, ("SET", "อื่นๆ"))
        val = float(ep.get("margin_used") or 0) + float(ep.get("unrealized_pnl") or 0)
        sector_map[sec] = sector_map.get(sec, 0.0) + max(0.0, val)
    sector_exposure = []
    for sec, val in sorted(sector_map.items(), key=lambda x: x[1], reverse=True):
        pct = round((val / max(1.0, eq_thb)) * 100.0, 1)
        sector_exposure.append({"sector": sec, "value_thb": round(val, 0), "pct": pct, "over_cap": pct > 40.0})

    return {
        "ok": True,
        "prices": prices,
        "cash_thb": round(float(p["cash_thb"]), 2),
        "locked_thb": round(locked_thb, 2),
        "unrealized_thb": round(unreal_thb, 2),
        "equity_thb": eq_thb,
        "start_thb": p["start_thb"],
        "positions": eval_pos,
        "sector_exposure": sector_exposure,
        "history": list(reversed(p["history"][-25:])),
        "updated_bkk": datetime.now(BKK_TZ).strftime("%H:%M:%S"),
    }


def demo_portfolio_trade(body: dict) -> dict:
    itype = str(body.get("instrument_type") or "set_stock").strip().lower()
    sym = clean_symbol(body.get("symbol") or ("^SET.BK" if itype == "tfex_s50" else "PTT.BK"))
    side = str(body.get("side") or "BUY").strip().upper()
    qty = float(body.get("qty") or 0)
    if qty <= 0:
        return {"ok": False, "error": "กรุณาระบุจำนวนมากกว่า 0"}

    if itype == "set_stock":
        if int(qty) % 100 != 0 or int(qty) < 100:
            return {"ok": False, "error": "หุ้นไทยต้องซื้อ-ขายเป็น Board Lot (ทวีคูณของ 100 หุ้น เช่น 100, 200, 500, 1000)"}
        side = "BUY"  # Spot SET stock long-only

    p = _load_demo_portfolio()
    prices = _get_demo_live_prices([sym])
    entry = float(prices.get(sym) or 0)
    if entry <= 0:
        q = fetch_quote_summary(sym)
        if not q.get("ok") or not q.get("price"):
            return {"ok": False, "error": f"ไม่สามารถดึงราคาปัจจุบันของ {sym} ได้"}
        entry = float(q["price"])

    if itype == "tfex_s50":
        # Initial margin ~15,000 THB per S50 contract
        cost = round(qty * 15000.0, 2)
        label = f"⚡ TFEX S50 ({sym.replace('.BK','')})"
    else:
        cost = round(qty * entry, 2)
        label = f"🇹🇭 หุ้น {sym.replace('.BK','')} ({int(qty):,} หุ้น)"

    if cost > float(p["cash_thb"]):
        return {"ok": False, "error": f"เงิน THB คงเหลือไม่พอ (ต้องใช้ ฿{cost:,.2f} แต่มี ฿{p['cash_thb']:,.2f})"}
    p["cash_thb"] = round(float(p["cash_thb"]) - cost, 2)

    pos = {
        "id": f"dm-{int(time.time()*1000)}",
        "instrument_type": itype,
        "symbol": sym,
        "label": label,
        "side": side,
        "qty": int(qty),
        "units": int(qty),
        "entry_price": round(entry, 2),
        "margin_used": cost,
        "currency": "THB",
        "opened_bkk": datetime.now(BKK_TZ).strftime("%d/%m %H:%M"),
    }
    p["positions"].append(pos)
    write_json(data_dir() / "demo_portfolio.json", p)
    return get_demo_portfolio()


def demo_portfolio_close(body: dict) -> dict:
    pid = str(body.get("id") or "")
    p = _load_demo_portfolio()
    pos_syms = [pos.get("symbol") for pos in p["positions"] if pos.get("symbol")]
    prices = _get_demo_live_prices(pos_syms)
    idx = next((i for i, x in enumerate(p["positions"]) if x.get("id") == pid), None)
    if idx is None:
        return {"ok": False, "error": "ไม่พบออเดอร์ที่ต้องการปิด"}
    pos = p["positions"].pop(idx)
    cur_px, pnl, ccy = _calc_pos_pnl(pos, prices)
    returned = float(pos.get("margin_used") or 0) + pnl
    p["cash_thb"] = round(max(0.0, float(p["cash_thb"]) + returned), 2)

    p["history"].append({
        "label": pos.get("label"),
        "symbol": pos.get("symbol"),
        "side": pos.get("side"),
        "qty": pos.get("qty"),
        "entry_price": pos.get("entry_price"),
        "close_price": cur_px,
        "pnl": pnl,
        "currency": "THB",
        "closed_bkk": datetime.now(BKK_TZ).strftime("%d/%m %H:%M"),
    })
    write_json(data_dir() / "demo_portfolio.json", p)
    return get_demo_portfolio()


def demo_portfolio_reset(body: dict) -> dict:
    d = _default_demo_portfolio()
    write_json(data_dir() / "demo_portfolio.json", d)
    return get_demo_portfolio()


def run_tv_strategy_backtest(body: dict) -> dict:
    symbol = clean_symbol(body.get("symbol") or "PTT.BK")
    interval = str(body.get("interval") or "15m")
    iv_map = {"5m": ("5m", "1mo"), "15m": ("15m", "1mo"), "1h": ("1h", "3mo"), "1d": ("1d", "1y")}
    fetch_iv, rng = iv_map.get(interval, ("15m", "1mo"))
    res = fetch_yahoo_chart(symbol, interval=fetch_iv, range_str=rng)
    if not res:
        return {"ok": False, "error": f"ไม่สามารถดึงข้อมูลย้อนหลัง {symbol} ({interval}) ได้"}
    bars = parse_bars(res)
    if not bars or len(bars) < 60:
        return {"ok": False, "error": f"ข้อมูลแท่งเทียนไม่เพียงพอ ({len(bars) if bars else 0} แท่ง)"}

    closes = [float(b["close"]) for b in bars]
    highs = [float(b["high"]) for b in bars]
    lows = [float(b["low"]) for b in bars]
    vols = [float(b.get("volume") or 1.0) for b in bars]
    n = len(bars)

    def _ema(vals, period):
        out = [vals[0]]
        k = 2.0 / (period + 1)
        for v in vals[1:]:
            out.append(v * k + out[-1] * (1 - k))
        return out

    ema20 = _ema(closes, 20)
    ema50 = _ema(closes, 50)
    ema200 = _ema(closes, min(200, max(50, n // 3)))

    # ATR(14)
    trs = [highs[0] - lows[0]]
    for i in range(1, n):
        trs.append(max(highs[i] - lows[i], abs(highs[i] - closes[i - 1]), abs(lows[i] - closes[i - 1])))
    atr = _ema(trs, 14)

    # RSI(14)
    rsi = [50.0] * n
    gains, losses = [0.0], [0.0]
    for i in range(1, n):
        d = closes[i] - closes[i - 1]
        gains.append(max(0.0, d))
        losses.append(max(0.0, -d))
    ag = _ema(gains, 14)
    al = _ema(losses, 14)
    for i in range(14, n):
        rs = ag[i] / max(1e-9, al[i])
        rsi[i] = 100.0 - (100.0 / (1.0 + rs))

    # Rolling VWAP(20) & Bollinger(20, 2)
    vwap20 = list(closes)
    bb_up = list(closes)
    bb_lo = list(closes)
    bb_w = [0.0] * n
    for i in range(19, n):
        sl_c = closes[i - 19 : i + 1]
        sl_v = vols[i - 19 : i + 1]
        sv = sum(sl_v) or 1.0
        vwap20[i] = sum(c * v for c, v in zip(sl_c, sl_v)) / sv
        mean = sum(sl_c) / 20.0
        std = math.sqrt(sum((x - mean) ** 2 for x in sl_c) / 20.0)
        bb_up[i] = mean + 2.0 * std
        bb_lo[i] = mean - 2.0 * std
        bb_w[i] = (bb_up[i] - bb_lo[i]) / max(1e-6, mean)

    is_thai_spot = symbol.endswith(".BK") and not symbol.startswith("^")

    def _sim(signal_fn):
        eq = 100.0
        peak = 100.0
        max_dd = 0.0
        wins, losses_cnt = 0, 0
        gross_win, gross_loss = 0.0, 0.0
        i = 30
        while i < n - 2:
            sig = signal_fn(i)
            if is_thai_spot and sig < 0:
                sig = 0  # SET spot stocks: Long-Only
            if sig == 0:
                i += 1
                continue
            entry = closes[i]
            a = max(0.02, atr[i])
            sl_dist = a * 1.5
            tp_dist = a * 2.5
            sl = entry - sig * sl_dist
            tp = entry + sig * tp_dist
            res_r = 0.0
            exit_j = i + 1
            for j in range(i + 1, min(n, i + 40)):
                exit_j = j
                if sig == 1:
                    if lows[j] <= sl:
                        res_r = -1.0
                        break
                    if highs[j] >= tp:
                        res_r = tp_dist / sl_dist
                        break
                else:
                    if highs[j] >= sl:
                        res_r = -1.0
                        break
                    if lows[j] <= tp:
                        res_r = tp_dist / sl_dist
                        break
            else:
                res_r = ((closes[exit_j] - entry) * sig) / sl_dist

            if is_thai_spot:
                comm_r = (entry * 0.0034) / max(0.01, sl_dist)  # ~0.34% round-trip commission + VAT
                res_r -= comm_r

            ret_pct = res_r * 1.0  # 1% risk per trade
            eq *= (1.0 + ret_pct / 100.0)
            if eq > peak:
                peak = eq
            dd = ((peak - eq) / peak) * 100.0
            if dd > max_dd:
                max_dd = dd
            if res_r > 0:
                wins += 1
                gross_win += res_r
            else:
                losses_cnt += 1
                gross_loss += abs(res_r)
            i = exit_j + 1

        total = wins + losses_cnt
        wr = round((wins / total) * 100.0, 1) if total > 0 else 0.0
        pf = round(gross_win / max(0.01, gross_loss), 2) if total > 0 else 0.0
        net_pct = round(eq - 100.0, 2)
        return {
            "trades": total,
            "wins": wins,
            "losses": losses_cnt,
            "win_rate": wr,
            "profit_factor": pf,
            "net_return_pct": net_pct,
            "max_dd_pct": round(max_dd, 1),
        }

    # Strategy 1: Trend Following (EMA20/50 + EMA200)
    def sig_supertrend_ema(i):
        if closes[i] > ema200[i] and ema20[i] > ema50[i] and closes[i - 1] <= ema20[i - 1] and closes[i] > ema20[i]:
            return 1
        if closes[i] < ema200[i] and ema20[i] < ema50[i] and closes[i - 1] >= ema20[i - 1] and closes[i] < ema20[i]:
            return -1
        return 0

    # Strategy 2: VWAP + RSI Pullback
    def sig_vwap_rsi(i):
        if closes[i] > vwap20[i] and rsi[i - 1] < 42 and rsi[i] >= 42:
            return 1
        if closes[i] < vwap20[i] and rsi[i - 1] > 58 and rsi[i] <= 58:
            return -1
        return 0

    # Strategy 3: Bollinger Squeeze Breakout
    def sig_bb_squeeze(i):
        avg_w = sum(bb_w[max(19, i - 10) : i]) / max(1, min(10, i - 19))
        if bb_w[i - 1] <= avg_w * 0.92:
            if closes[i] > bb_up[i] and closes[i - 1] <= bb_up[i - 1]:
                return 1
            if closes[i] < bb_lo[i] and closes[i - 1] >= bb_lo[i - 1]:
                return -1
        return 0

    strategies = [
        {"id": "supertrend_ema", "name": "🔥 Trend EMA 20/50 + EMA 200", "desc": "เทรดตามเทรนด์ใหญ่เมื่อราคาเหนือ EMA200 และตัด EMA20", **_sim(sig_supertrend_ema)},
        {"id": "vwap_rsi", "name": "⚖️ VWAP + RSI Pullback", "desc": "ดักย่อซื้อ/เด้งขายตามแนว VWAP เมื่อ RSI กลับตัว", **_sim(sig_vwap_rsi)},
        {"id": "bb_squeeze", "name": "💥 Bollinger Squeeze Breakout", "desc": "จับจังหวะกรอบบีบตัวแคบแล้วระเบิดทะลุ Bollinger Band", **_sim(sig_bb_squeeze)},
    ]
    best = max(strategies, key=lambda x: (x["net_return_pct"], x["profit_factor"]))
    return {
        "ok": True,
        "symbol": symbol,
        "interval": interval,
        "bars_tested": n,
        "long_only": is_thai_spot,
        "best_strategy": best["name"],
        "strategies": strategies,
        "updated_bkk": datetime.now(BKK_TZ).strftime("%H:%M:%S"),
    }


def run_walk_forward_backtest(body: dict) -> dict:
    symbol = clean_symbol(body.get("symbol") or "PTT.BK")
    interval = str(body.get("interval") or "15m")
    iv_map = {"5m": ("5m", "1mo"), "15m": ("15m", "1mo"), "1h": ("1h", "3mo"), "1d": ("1d", "1y")}
    fetch_iv, rng = iv_map.get(interval, ("15m", "1mo"))
    res = fetch_yahoo_chart(symbol, interval=fetch_iv, range_str=rng)
    bars = parse_bars(res) if res else []
    if len(bars) < 90:
        return {"ok": False, "error": f"ข้อมูลไม่เพียงพอสำหรับ Walk-Forward ({len(bars)} แท่ง)"}

    split = int(len(bars) * 0.70)
    is_thai_spot = symbol.endswith(".BK") and not symbol.startswith("^")

    def _eval_slice(sub_bars, strat_key):
        n = len(sub_bars)
        if n < 35:
            return {"trades": 0, "win_rate": 0.0, "profit_factor": 0.0, "net_return_pct": 0.0}
        def _ema_arr(vals, period):
            k = 2.0 / (period + 1.0)
            out = [vals[0]]
            for v in vals[1:]:
                out.append(v * k + out[-1] * (1.0 - k))
            return out
        cl = [float(b["close"]) for b in sub_bars]
        hi = [float(b["high"]) for b in sub_bars]
        lo = [float(b["low"]) for b in sub_bars]
        e20 = _ema_arr(cl, 20)
        e50 = _ema_arr(cl, 50)
        trs = [hi[0] - lo[0]] + [max(hi[i] - lo[i], abs(hi[i] - cl[i - 1]), abs(lo[i] - cl[i - 1])) for i in range(1, n)]
        atr = _ema_arr(trs, 14)

        eq, wins, losses, gw, gl = 100.0, 0, 0, 0.0, 0.0
        i = 22
        while i < n - 2:
            sig = 0
            if strat_key == "ema_trend":
                if e20[i] > e50[i] and cl[i - 1] <= e20[i - 1] and cl[i] > e20[i]:
                    sig = 1
            elif strat_key == "pullback":
                if cl[i] > e50[i] and lo[i] <= e20[i] and cl[i] > cl[i - 1]:
                    sig = 1
            else:  # breakout
                if cl[i] > max(hi[i - 20 : i]):
                    sig = 1
            if sig == 0:
                i += 1
                continue
            entry = cl[i]
            sl_d = max(0.02, atr[i]) * 1.5
            tp_d = sl_d * 2.0
            sl, tp = entry - sl_d, entry + tp_d
            res_r = 0.0
            exit_j = i + 1
            for j in range(i + 1, min(n, i + 36)):
                exit_j = j
                if lo[j] <= sl:
                    res_r = -1.0
                    break
                if hi[j] >= tp:
                    res_r = 2.0
                    break
            else:
                res_r = (cl[exit_j] - entry) / sl_d
            if is_thai_spot:
                res_r -= (entry * 0.0034) / max(0.01, sl_d)
            eq *= (1.0 + (res_r * 1.0) / 100.0)
            if res_r > 0:
                wins += 1
                gw += res_r
            else:
                losses += 1
                gl += abs(res_r)
            i = exit_j + 1
        tot = wins + losses
        return {
            "trades": tot,
            "win_rate": round((wins / tot) * 100.0, 1) if tot else 0.0,
            "profit_factor": round(gw / max(0.01, gl), 2) if tot else 0.0,
            "net_return_pct": round(eq - 100.0, 2),
        }

    strat_defs = [
        ("ema_trend", "EMA 20/50 Trend"),
        ("pullback", "Buy on Dip (EMA20)"),
        ("breakout", "20-Bar High Breakout"),
    ]
    in_bars, out_bars = bars[:split], bars[split:]
    in_results = [(k, lbl, _eval_slice(in_bars, k)) for k, lbl in strat_defs]
    best_k, best_lbl, best_in = max(in_results, key=lambda x: (x[2]["net_return_pct"], x[2]["profit_factor"]))
    out_res = _eval_slice(out_bars, best_k)

    if out_res["net_return_pct"] > 0 and out_res["profit_factor"] >= 1.1:
        verdict = "✅ ผ่าน Walk-Forward (ทำกำไรได้ทั้งช่วงฝึกและทดสอบจริง ไม่ Overfit)"
        tone = "ok"
    elif out_res["net_return_pct"] >= -0.5:
        verdict = "🟡 ก้ำกึ่ง (Out-of-Sample ทรงตัว ควรคัดกรองด้วย SET Regime เพิ่ม)"
        tone = "warn"
    else:
        verdict = "⚠️ ระวัง Overfit (ชนะในช่วงฝึก แต่ช่วง Out-of-Sample ติดลบหลังหักค่าคอมฯ)"
        tone = "err"

    return {
        "ok": True,
        "symbol": symbol,
        "interval": interval,
        "total_bars": len(bars),
        "in_bars": len(in_bars),
        "out_bars": len(out_bars),
        "best_strategy": best_lbl,
        "in_sample": best_in,
        "out_of_sample": out_res,
        "verdict": verdict,
        "tone": tone,
        "updated_bkk": datetime.now(BKK_TZ).strftime("%H:%M:%S"),
    }


def get_tv_webhooks() -> dict:
    logs = read_json_safe(data_dir() / "tv_webhooks.json")
    if not isinstance(logs, list):
        logs = []
    cfg = read_json_safe(data_dir() / "config.json") or {}
    tok = cfg.get("tv_webhook_token")
    if not tok:
        tok = secrets.token_hex(8)
        cfg["tv_webhook_token"] = tok
        write_json(data_dir() / "config.json", cfg)
    return {
        "ok": True,
        "token": tok,
        "logs": list(reversed(logs[-20:])),
    }


def receive_tv_webhook(body: dict, query_token: str = "") -> dict:
    logs = read_json_safe(data_dir() / "tv_webhooks.json")
    if not isinstance(logs, list):
        logs = []
    sym = str(body.get("symbol") or body.get("ticker") or "PTT.BK")
    act = str(body.get("action") or body.get("side") or "ALERT").upper()
    px = body.get("price") or body.get("close") or "-"
    note = str(body.get("msg") or body.get("message") or "สัญญาณแจ้งเตือนจาก TradingView")
    entry = {
        "time_bkk": datetime.now(BKK_TZ).strftime("%d/%m %H:%M:%S"),
        "symbol": sym,
        "action": act,
        "price": px,
        "msg": note,
    }
    logs.append(entry)
    write_json(data_dir() / "tv_webhooks.json", logs[-50:])
    txt = (
        f"📺 TradingView Alert → SLOTH SET Trader\n"
        f"🇹🇭 หุ้น: {sym}\n"
        f"📣 สัญญาณ: {act} @ {px}\n"
        f"📝 รายละเอียด: {note}\n"
        f"⏰ เวลา: {entry['time_bkk']} น."
    )
    notify_res = send_external_notifications(txt)
    return {"ok": True, "saved": entry, "notified": notify_res}


def get_briefing_config() -> dict:
    cfg = read_json_safe(data_dir() / "config.json") or {}
    return {
        "ok": True,
        "morning_enabled": bool(cfg.get("briefing_morning_enabled", False)),
        "morning_time": str(cfg.get("briefing_morning_time") or "09:30"),
        "ny_enabled": bool(cfg.get("briefing_ny_enabled", False)),
        "ny_time": str(cfg.get("briefing_ny_time") or "16:45"),
    }


def save_briefing_config(body: dict) -> dict:
    cfg = read_json_safe(data_dir() / "config.json") or dict(DEFAULT_CONFIG)
    cfg["briefing_morning_enabled"] = bool(body.get("morning_enabled", False))
    cfg["briefing_morning_time"] = str(body.get("morning_time") or "09:30")
    cfg["briefing_ny_enabled"] = bool(body.get("ny_enabled", False))
    cfg["briefing_ny_time"] = str(body.get("ny_time") or "16:45")
    write_json(data_dir() / "config.json", cfg)
    return get_briefing_config()


def build_gold_briefing_text(slot: str = "สรุปตลาดหุ้นไทย SET") -> str:
    macro = get_macro_overview()
    sig = get_action_signal("PTT.BK", "15m")
    quotes = macro.get("quotes") or {}
    set_idx = quotes.get("^SET.BK") or {}
    thb = quotes.get("USDTHB=X") or {}
    gspc = quotes.get("^GSPC") or {}
    now_str = datetime.now(BKK_TZ).strftime("%d/%m/%Y %H:%M น.")
    sug = (sig.get("suggested") or {}) if sig.get("ok") else {}
    return (
        f"🦥 SLOTH SET Briefing ({slot})\n"
        f"⏰ {now_str}\n"
        f"🇹🇭 SET Index (^SET.BK): {set_idx.get('price', '--')} ({set_idx.get('change_pct', 0):+}%)\n"
        f"💵 USD/THB: {thb.get('price', '--')} | 📈 S&P 500: {gspc.get('price', '--')}\n"
        f"📊 Macro: {macro.get('macro_headline', '-')}\n"
        f"🎯 สัญญาณ PTT.BK (15m): {sig.get('action_th', sig.get('action', 'WAIT'))}\n"
        f"📍 แผนอ้างอิง: Entry ฿{sug.get('entry', '-')} | SL ฿{sug.get('stop', '-')} | TP ฿{sug.get('target', '-')}"
    )


def send_briefing_now(slot: str = "สรุปตลาดหุ้นไทย SET") -> dict:
    txt = build_gold_briefing_text(slot)
    res = send_external_notifications(txt)
    return {"ok": True, "message": txt, "results": res}


def get_journal_review() -> dict:
    journal = read_json_safe(data_dir() / "journal.json")
    if not isinstance(journal, list):
        journal = []
    n = len(journal)
    if n == 0:
        return {
            "ok": True,
            "total": 0,
            "headline": "ยังไม่มีบันทึกเทรดใน Journal",
            "tips": ["เริ่มบันทึกผลการเทรดในตารางด้านล่างอย่างน้อย 5–10 ไม้ เพื่อให้ AI วิเคราะห์จุดแข็ง-จุดอ่อนของคุณได้แม่นยำ"],
        }
    wins = [t for t in journal if float(t.get("r_multiple") or 0) > 0]
    losses = [t for t in journal if float(t.get("r_multiple") or 0) <= 0]
    wr = round((len(wins) / n) * 100.0, 1)
    net_r = round(sum(float(t.get("r_multiple") or 0) for t in journal), 2)
    gw = sum(float(t.get("r_multiple") or 0) for t in wins)
    gl = abs(sum(float(t.get("r_multiple") or 0) for t in losses))
    pf = round(gw / max(0.01, gl), 2) if gl > 0 else round(gw, 2)

    by_side = {"BUY": [], "SELL": []}
    for t in journal:
        s = str(t.get("side") or "BUY").upper()
        if s in by_side:
            by_side[s].append(float(t.get("r_multiple") or 0))

    tips = []
    if wr < 40 and pf < 1.0:
        tips.append("⚠️ Win Rate และ Profit Factor ยังต่ำกว่าเกณฑ์ — แนะนำใช้หน้า 🧭 MTF เช็คให้ 1h/4h/1d ตรงกันก่อนเข้าทุกครั้ง")
    elif pf >= 1.5:
        tips.append(f"🏆 ระบบของคุณมี Profit Factor {pf} (ยอดเยี่ยม!) — รักษาวินัยคุม Risk ต่อไม้ให้คงที่")
    else:
        tips.append(f"⚖️ Profit Factor {pf} (พอใช้ได้) — ลองขยับเป้าหมายจาก 1.5R เป็น 2.0R เพื่อเพิ่มค่าเฉลี่ยกำไร")

    for s, vals in by_side.items():
        if len(vals) >= 3:
            swr = round((sum(1 for v in vals if v > 0) / len(vals)) * 100.0, 1)
            tips.append(f"📊 ฝั่ง {s}: เทรด {len(vals)} ไม้ • ชนะ {swr}% • รวม {sum(vals):+.2f}R")

    return {
        "ok": True,
        "total": n,
        "win_rate": wr,
        "net_r": net_r,
        "profit_factor": pf,
        "headline": f"วิเคราะห์จาก {n} ไม้: Win Rate {wr}% • Net {net_r:+.2f}R • PF {pf}",
        "tips": tips,
    }


def export_journal_csv_bytes() -> bytes:
    import csv, io
    journal = read_json_safe(data_dir() / "journal.json")
    if not isinstance(journal, list):
        journal = []
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow(["Date", "Symbol", "Side", "Setup", "Entry", "Stop", "Target", "Exit", "R_Multiple", "PnL_THB", "Note"])
    for t in journal:
        w.writerow([
            t.get("date", ""),
            t.get("symbol", ""),
            t.get("side", ""),
            t.get("setup", ""),
            t.get("entry", ""),
            t.get("stop", ""),
            t.get("target", ""),
            t.get("exit_price", ""),
            t.get("r_multiple", ""),
            t.get("pnl", t.get("pnl_thb", t.get("pnl_usd", ""))),
            t.get("note", ""),
        ])
    return ("\ufeff" + buf.getvalue()).encode("utf-8")


def fetch_set_fundamentals_and_xd(symbol: str, cur_px: float | None = None, bars_1d: list[dict] | None = None) -> dict:
    company_name = symbol
    div_12m = 0.0
    div_yield_pct = None
    div_history = []
    next_xd_est = "-"
    w52_pos_pct = None
    beta_vs_set = None

    try:
        url = f"https://query1.finance.yahoo.com/v8/finance/chart/{urllib.parse.quote(symbol)}?interval=1d&range=2y&events=div%2Csplit"
        req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
        with urllib.request.urlopen(req, timeout=10) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        res = (data.get("chart") or {}).get("result") or []
        if res:
            r0 = res[0]
            meta = r0.get("meta") or {}
            company_name = meta.get("longName") or meta.get("shortName") or symbol
            px = float(cur_px or meta.get("regularMarketPrice") or 0)
            hi52 = meta.get("fiftyTwoWeekHigh")
            lo52 = meta.get("fiftyTwoWeekLow")
            if px > 0 and hi52 and lo52 and float(hi52) > float(lo52):
                w52_pos_pct = round(((px - float(lo52)) / (float(hi52) - float(lo52))) * 100.0, 1)

            divs = ((r0.get("events") or {}).get("dividends") or {})
            now_ts = time.time()
            one_yr_ago = now_ts - 365 * 86400
            thai_months = ["ม.ค.", "ก.พ.", "มี.ค.", "เม.ย.", "พ.ค.", "มิ.ย.", "ก.ค.", "ส.ค.", "ก.ย.", "ต.ค.", "พ.ย.", "ธ.ค."]
            sorted_divs = sorted(divs.items(), key=lambda x: int(x[0]))
            for ts_s, d_obj in sorted_divs:
                ts_i = int(ts_s)
                amt = float(d_obj.get("amount") or 0)
                if ts_i >= one_yr_ago:
                    div_12m += amt
                dt = datetime.fromtimestamp(ts_i, tz=BKK_TZ)
                div_history.append({
                    "date": dt.strftime("%Y-%m-%d"),
                    "date_th": f"{dt.day} {thai_months[dt.month - 1]} {dt.year + 543}",
                    "month": dt.month,
                    "amount": round(amt, 4),
                })
            div_history.reverse()
            if px > 0 and div_12m > 0:
                div_yield_pct = round((div_12m / px) * 100.0, 2)
            if div_history:
                now_m = datetime.now(BKK_TZ).month
                hist_months = sorted({x["month"] for x in div_history[:4]})
                upcoming = [m for m in hist_months if m >= now_m]
                est_m = upcoming[0] if upcoming else hist_months[0]
                next_xd_est = f"ราวเดือน {thai_months[est_m - 1]} (อิงสถิติ XD เดิม)"
    except Exception:
        pass

    # 60-day Beta vs ^SET.BK (use 1h 3mo for ^SET.BK because Yahoo 1d returns only 1 bar for ^SET.BK)
    if symbol != "^SET.BK" and bars_1d and len(bars_1d) >= 25:
        try:
            set_res = fetch_yahoo_chart("^SET.BK", interval="1h", range_str="3mo")
            set_bars = parse_bars(set_res) if set_res else []
            s_map = {b["date_bkk"]: b["close"] for b in bars_1d if b.get("close")}
            m_map = {}
            for b in set_bars:
                if b.get("date_bkk") and b.get("close"):
                    m_map[b["date_bkk"]] = b["close"]
            common = sorted(d for d in s_map if d in m_map)[-61:]
            if len(common) >= 20:
                rs = [(s_map[common[i]] - s_map[common[i-1]]) / s_map[common[i-1]] for i in range(1, len(common))]
                rm = [(m_map[common[i]] - m_map[common[i-1]]) / m_map[common[i-1]] for i in range(1, len(common))]
                var_m = float(np.var(rm))
                if var_m > 1e-12:
                    cov = float(np.cov(rs, rm)[0][1])
                    beta_vs_set = round(cov / var_m, 2)
        except Exception:
            pass

    return {
        "company_name": company_name,
        "div_12m_thb": round(div_12m, 2),
        "div_yield_pct": div_yield_pct,
        "div_history": div_history[:6],
        "next_xd_est": next_xd_est,
        "w52_pos_pct": w52_pos_pct,
        "beta_vs_set": beta_vs_set,
    }


def get_gold_intelligence(symbol: str = "PTT.BK") -> dict:
    # 1. SET Index & Stock Relative Strength
    set_idx = fetch_quote_summary("^SET.BK")
    cur_q = fetch_quote_summary(symbol) if symbol != "^SET.BK" else set_idx
    delta_q = fetch_quote_summary("DELTA.BK")
    ptt_q = fetch_quote_summary("PTT.BK")

    rel_diff = None
    gs_note = "ไม่สามารถคำนวณเทียบ ^SET.BK ได้"
    if cur_q.get("ok") and set_idx.get("ok"):
        rel_diff = round(float(cur_q.get("change_pct") or 0) - float(set_idx.get("change_pct") or 0), 2)
        if rel_diff >= 0.5:
            gs_note = f"แข็งแกร่งกว่า SET ({rel_diff:+}%) — มีแรงซื้อนำตลาด (Outperform)"
        elif rel_diff <= -0.5:
            gs_note = f"อ่อนแอกว่า SET ({rel_diff:+}%) — ระวังแรงขายกดดัน (Underperform)"
        else:
            gs_note = f"เคลื่อนไหวใกล้เคียง SET ({rel_diff:+}%) — เกาะกลุ่มตลาด"

    # 2. Key Levels & Pivot Points + SET Tick/Ceiling/Floor + 52W High/Low
    res_1d = fetch_yahoo_chart(symbol, interval="1d", range_str="1y")
    meta_1d = (res_1d or {}).get("meta") or {}
    bars_1d = parse_bars(res_1d) if res_1d else []
    levels = []
    cur_px = None
    tick_sz = None
    ceil_px = None
    floor_px = None
    w52_hi = meta_1d.get("fiftyTwoWeekHigh")
    w52_lo = meta_1d.get("fiftyTwoWeekLow")
    if len(bars_1d) >= 2:
        cur_px = bars_1d[-1]["close"]
        prev = bars_1d[-2]
        tick_sz = get_set_tick_size(cur_px)
        ceil_px, floor_px = get_set_ceiling_floor(prev["close"])
        if w52_hi is None:
            w52_hi = max(b["high"] for b in bars_1d)
        if w52_lo is None:
            w52_lo = min(b["low"] for b in bars_1d)
        pdh, pdl, pdc = round(prev["high"], 2), round(prev["low"], 2), round(prev["close"], 2)
        pp = round((pdh + pdl + pdc) / 3.0, 2)
        r1 = round(2 * pp - pdl, 2)
        s1 = round(2 * pp - pdh, 2)
        r2 = round(pp + (pdh - pdl), 2)
        s2 = round(pp - (pdh - pdl), 2)

        week_bars = bars_1d[-6:-1] if len(bars_1d) >= 6 else bars_1d[:-1]
        pwh = round(max(b["high"] for b in week_bars), 2)
        pwl = round(min(b["low"] for b in week_bars), 2)

        raw_lvls = [
            ("R2 (Pivot ต้าน 2)", r2),
            ("PWH (High สัปดาห์ก่อน)", pwh),
            ("R1 (Pivot ต้าน 1)", r1),
            ("PDH (High เมื่อวาน)", pdh),
            ("PP (Pivot กลาง)", pp),
            ("PDC (Close เมื่อวาน)", pdc),
            ("PDL (Low เมื่อวาน)", pdl),
            ("S1 (Pivot รับ 1)", s1),
            ("PWL (Low สัปดาห์ก่อน)", pwl),
            ("S2 (Pivot รับ 2)", s2),
        ]

        # Psychological round numbers in THB
        step = 50.0 if cur_px >= 500 else (10.0 if cur_px >= 100 else (5.0 if cur_px >= 25 else 1.0))
        base_round = math.floor(cur_px / step) * step
        for mul in (-1, 0, 1, 2):
            rnd = round(base_round + mul * step, 2)
            raw_lvls.append((f"แนวเลขกลม (฿{rnd:g})", rnd))

        for name, px in raw_lvls:
            diff = round(px - cur_px, 2)
            levels.append({
                "name": name,
                "price": px,
                "diff": diff,
                "diff_pct": round((diff / cur_px) * 100, 2) if cur_px else 0.0,
                "role": "แนวต้าน" if diff > 0 else ("แนวรับ" if diff < 0 else "ราคาปัจจุบัน"),
            })
        levels.sort(key=lambda x: abs(x["diff"]))

    # 3. SET50 Leaders Volume Flow
    etf_flows = []
    for leader in ("PTT.BK", "AOT.BK", "DELTA.BK", "KBANK.BK", "ADVANC.BK"):
        r_etf = fetch_yahoo_chart(leader, interval="1d", range_str="1mo")
        b_etf = parse_bars(r_etf) if r_etf else []
        if len(b_etf) >= 6:
            vols = [b["volume"] for b in b_etf[:-1] if b["volume"] > 0]
            avg_v = sum(vols) / len(vols) if vols else 1
            last_v = b_etf[-1]["volume"]
            v_ratio = round(last_v / avg_v, 2) if avg_v > 0 else 1.0
            chg_5d = round(((b_etf[-1]["close"] - b_etf[-6]["close"]) / b_etf[-6]["close"]) * 100, 2)
            if chg_5d > 0.5 and v_ratio >= 1.0:
                flow_lbl = "สะสมซื้อ (Accumulation)"
                tone = "ok"
            elif chg_5d < -0.5 and v_ratio >= 1.0:
                flow_lbl = "ทยอยขาย (Distribution)"
                tone = "err"
            else:
                flow_lbl = "ทรงตัว (Neutral)"
                tone = "warn"
            etf_flows.append({
                "symbol": leader,
                "price": b_etf[-1]["close"],
                "chg_5d_pct": chg_5d,
                "vol_ratio": v_ratio,
                "flow": flow_lbl,
                "tone": tone,
            })

    funda = fetch_set_fundamentals_and_xd(symbol, cur_px=cur_px, bars_1d=bars_1d)
    return {
        "ok": True,
        "symbol": symbol,
        "current_price": cur_px,
        "tick_size": tick_sz,
        "ceiling": ceil_px,
        "floor": floor_px,
        "w52_high": round(float(w52_hi), 2) if w52_hi else None,
        "w52_low": round(float(w52_lo), 2) if w52_lo else None,
        "fundamentals": funda,
        "ratios": {
            "set_idx": set_idx, "cur_q": cur_q, "delta": delta_q, "ptt": ptt_q,
            "gold_silver_ratio": rel_diff,
            "gs_note": gs_note,
        },
        "key_levels": levels[:14],
        "etf_flows": etf_flows,
        "updated_bkk": datetime.now(BKK_TZ).strftime("%H:%M:%S"),
    }


SET_STOCK_CATALOG = [
    # SET50 Blue-Chips
    ("PTT.BK", "SET50", "พลังงาน"),
    ("PTTEP.BK", "SET50", "พลังงาน"),
    ("AOT.BK", "SET50", "ขนส่ง/ท่องเที่ยว"),
    ("DELTA.BK", "SET50", "อิเล็กทรอนิกส์"),
    ("ADVANC.BK", "SET50", "สื่อสาร"),
    ("TRUE.BK", "SET50", "สื่อสาร"),
    ("KBANK.BK", "SET50", "ธนาคาร"),
    ("SCB.BK", "SET50", "ธนาคาร"),
    ("BBL.BK", "SET50", "ธนาคาร"),
    ("KTB.BK", "SET50", "ธนาคาร"),
    ("CPALL.BK", "SET50", "ค้าปลีก"),
    ("BDMS.BK", "SET50", "การแพทย์"),
    ("BH.BK", "SET50", "การแพทย์"),
    ("GULF.BK", "SET50", "โรงไฟฟ้า"),
    ("SCC.BK", "SET50", "วัสดุก่อสร้าง"),
    ("CPN.BK", "SET50", "อสังหาฯ/ค้าปลีก"),
    ("CRC.BK", "SET50", "ค้าปลีก"),
    ("MINT.BK", "SET50", "ท่องเที่ยว/อาหาร"),
    ("BEM.BK", "SET50", "ขนส่ง"),
    ("OR.BK", "SET50", "พลังงาน/ค้าปลีก"),
    # SET100 Mid-Large Cap
    ("TOP.BK", "SET100", "โรงกลั่น/พลังงาน"),
    ("IVL.BK", "SET100", "ปิโตรเคมี"),
    ("HANA.BK", "SET100", "อิเล็กทรอนิกส์"),
    ("KCE.BK", "SET100", "อิเล็กทรอนิกส์"),
    ("JMT.BK", "SET100", "การเงิน"),
    ("SAWAD.BK", "SET100", "การเงิน"),
    ("MTC.BK", "SET100", "การเงิน"),
    ("TIDLOR.BK", "SET100", "การเงิน"),
    ("WHA.BK", "SET100", "นิคมอุตสาหกรรม"),
    ("AMATA.BK", "SET100", "นิคมอุตสาหกรรม"),
    ("COM7.BK", "SET100", "ไอที/ค้าปลีก"),
    ("DOHOME.BK", "SET100", "ค้าปลีกวัสดุก่อสร้าง"),
    # อื่นๆ / ปันผลสูง / REIT / เติบโต
    ("TISCO.BK", "อื่นๆ/ปันผล", "ธนาคารปันผลสูง"),
    ("LH.BK", "อื่นๆ/ปันผล", "อสังหาฯ/ปันผล"),
    ("AP.BK", "อื่นๆ/ปันผล", "อสังหาฯ/ปันผล"),
    ("SPALI.BK", "อื่นๆ/ปันผล", "อสังหาฯ/ปันผล"),
    ("CPNREIT.BK", "อื่นๆ/REIT", "REIT/อสังหาฯ"),
    ("SISB.BK", "อื่นๆ/เติบโต", "การศึกษา/Growth"),
    ("MASTER.BK", "อื่นๆ/เติบโต", "ความงาม/Growth"),
]
SET_META_MAP = {s: (grp, sec) for s, grp, sec in SET_STOCK_CATALOG}


def get_set_watchlist_scanner(group: str = "all") -> dict:
    g = (group or "all").strip().lower()
    if g == "set50":
        syms = [s for s, grp, _ in SET_STOCK_CATALOG if grp == "SET50"][:15]
    elif g == "set100":
        syms = [s for s, grp, _ in SET_STOCK_CATALOG if grp == "SET100"]
    elif g == "dividend":
        syms = [s for s, grp, _ in SET_STOCK_CATALOG if grp.startswith("อื่นๆ")]
    elif g == "energy_bank":
        syms = [s for s, _, sec in SET_STOCK_CATALOG if any(k in sec for k in ("พลังงาน", "ธนาคาร", "โรงกลั่น", "โรงไฟฟ้า"))][:12]
    elif g == "tech_health":
        syms = [s for s, _, sec in SET_STOCK_CATALOG if any(k in sec for k in ("อิเล็กทรอนิกส์", "สื่อสาร", "การแพทย์", "ไอที", "ความงาม"))][:12]
    else:
        syms = ["PTT.BK", "AOT.BK", "DELTA.BK", "KBANK.BK", "ADVANC.BK", "SCB.BK", "CPALL.BK", "BDMS.BK", "GULF.BK", "TOP.BK", "WHA.BK", "TISCO.BK"]

    rows = []

    def _scan_one(s: str) -> dict | None:
        res = fetch_yahoo_chart(s, interval="1d", range_str="1mo")
        if not res:
            return None
        bars = parse_bars(res)
        if len(bars) < 5:
            return None
        cur = float(bars[-1]["close"])
        prev = float(bars[-2]["close"])
        chg = round(cur - prev, 2)
        chg_pct = round((chg / prev) * 100.0, 2) if prev > 0 else 0.0
        vols = [b["volume"] for b in bars[:-1] if b["volume"] > 0]
        avg_v = (sum(vols[-10:]) / len(vols[-10:])) if vols else 1
        vol_ratio = round(bars[-1]["volume"] / avg_v, 2) if avg_v > 0 else 1.0
        ma5 = sum(b["close"] for b in bars[-5:]) / 5.0
        ma20 = sum(b["close"] for b in bars[-min(20, len(bars)):]) / min(20, len(bars))
        if cur > ma5 and cur > ma20 and chg_pct >= 0:
            trend = "🟢 ขาขึ้น (Uptrend)"
            tone = "ok"
        elif cur < ma5 and cur < ma20 and chg_pct <= 0:
            trend = "🔴 อ่อนแรง (Downtrend)"
            tone = "err"
        else:
            trend = "🟡 พักตัว (Sideways)"
            tone = "warn"
        ceil_px, floor_px = get_set_ceiling_floor(prev)
        grp, sec = SET_META_MAP.get(s, ("SET", "ทั่วไป"))
        return {
            "symbol": s,
            "ticker": s.replace(".BK", ""),
            "group": grp,
            "sector": sec,
            "price": round(cur, 2),
            "change": chg,
            "change_pct": chg_pct,
            "tick_size": get_set_tick_size(cur),
            "ceiling": ceil_px,
            "floor": floor_px,
            "vol_ratio": vol_ratio,
            "trend": trend,
            "tone": tone,
        }

    with concurrent.futures.ThreadPoolExecutor(max_workers=min(12, len(syms))) as ex:
        futs = {ex.submit(_scan_one, s): s for s in syms}
        for fut in concurrent.futures.as_completed(futs):
            try:
                r = fut.result()
                if r:
                    rows.append(r)
            except Exception:
                pass
    rows.sort(key=lambda x: x["change_pct"], reverse=True)
    return {
        "ok": True,
        "group": g,
        "rows": rows,
        "updated_bkk": datetime.now(BKK_TZ).strftime("%H:%M:%S"),
    }


def get_set_10_signals(interval: str = "15m") -> dict:
    iv = interval if interval in ("5m", "15m", "1h", "1d") else "15m"
    syms = [
        "PTT.BK", "AOT.BK", "DELTA.BK", "KBANK.BK", "ADVANC.BK",
        "SCB.BK", "CPALL.BK", "BDMS.BK", "GULF.BK", "PTTEP.BK",
    ]
    cfg = read_json_safe(data_dir() / "config.json") or dict(DEFAULT_CONFIG)
    max_loss_thb = float(cfg.get("max_loss_per_trade_thb", cfg.get("max_loss_per_trade_usd", 1000)))
    macro = get_macro_overview()
    macro_score = 1 if macro.get("macro_tone") == "ok" else (-1 if macro.get("macro_tone") == "err" else 0)

    def _eval_one(s: str) -> dict | None:
        chart = get_chart_data(s, iv)
        if not chart.get("ok"):
            return None
        bars = chart.get("bars") or []
        if len(bars) < 5:
            return None
        px = float(chart.get("latest_price") or bars[-1]["close"])
        prev_c = float(bars[-2]["close"]) if len(bars) >= 2 else px
        chg_pct = round(((px - prev_c) / prev_c) * 100.0, 2) if prev_c > 0 else 0.0
        atr = float(chart.get("atr14") or max(0.1, px * 0.01))
        ind = chart.get("indicators") or {}
        tech_score = int(ind.get("score") or 0)
        sessions = chart.get("sessions") or {}
        morning = sessions.get("morning") or sessions.get("asia") or {}
        m_hi, m_lo = morning.get("high"), morning.get("low")

        total_score = tech_score + macro_score
        if m_hi and px > float(m_hi):
            total_score += 1
        elif m_lo and px < float(m_lo):
            total_score -= 1

        if total_score >= 2:
            action, action_th, tone, side = "BUY", "🟢 น่าเข้าซื้อ (BUY)", "ok", "buy"
        elif total_score <= -2:
            action, action_th, tone, side = "SELL", "🔴 ควรขาย/ระวัง (SELL)", "err", "sell"
        else:
            action, action_th, tone, side = "WAIT", "🟡 รอจังหวะ (WAIT)", "warn", "buy"

        tick = get_set_tick_size(px)
        risk_dist = round(max(tick, atr * 1.5), 2)
        entry_px = round_set_tick(px)
        if side == "buy":
            sl_px = round_set_tick(max(0.01, entry_px - risk_dist), "down")
            if sl_px >= entry_px:
                sl_px = round_set_tick(max(0.01, entry_px - tick), "down")
            r_dist = abs(entry_px - sl_px)
            tp1_px = round_set_tick(entry_px + r_dist * 1.0, "up")
            tp2_px = round_set_tick(entry_px + r_dist * 2.0, "up")
            tp3_px = round_set_tick(entry_px + r_dist * 3.0, "up")
        else:
            sl_px = round_set_tick(entry_px + risk_dist, "up")
            if sl_px <= entry_px:
                sl_px = round_set_tick(entry_px + tick, "up")
            r_dist = abs(sl_px - entry_px)
            tp1_px = round_set_tick(max(0.01, entry_px - r_dist * 1.0), "down")
            tp2_px = round_set_tick(max(0.01, entry_px - r_dist * 2.0), "down")
            tp3_px = round_set_tick(max(0.01, entry_px - r_dist * 3.0), "down")

        actual_risk = abs(entry_px - sl_px)
        sl_pct = round((actual_risk / max(0.01, entry_px)) * 100.0, 2)
        tp1_pct = round((abs(tp1_px - entry_px) / max(0.01, entry_px)) * 100.0, 2)
        tp2_pct = round((abs(tp2_px - entry_px) / max(0.01, entry_px)) * 100.0, 2)
        tp3_pct = round((abs(tp3_px - entry_px) / max(0.01, entry_px)) * 100.0, 2)

        conf = min(95, max(45, 52 + abs(total_score) * 7))
        if conf >= 78:
            conf_lbl, conf_tone = "🔥 สูงมาก", "ok"
        elif conf >= 64:
            conf_lbl, conf_tone = "⚡ ปานกลาง", "warn"
        else:
            conf_lbl, conf_tone = "🌤️ รอคอนเฟิร์ม", "muted"

        raw_shares = math.floor(max_loss_thb / max(0.01, actual_risk))
        board_lots = max(1, raw_shares // 100)
        shares = board_lots * 100
        grp, sec = SET_META_MAP.get(s, ("SET50", "หุ้นหลัก"))

        return {
            "symbol": s,
            "ticker": s.replace(".BK", ""),
            "sector": sec,
            "action": action,
            "action_th": action_th,
            "tone": tone,
            "side": side,
            "score": total_score,
            "confidence": conf,
            "conf_label": conf_lbl,
            "conf_tone": conf_tone,
            "price": round(px, 2),
            "change_pct": chg_pct,
            "entry": entry_px,
            "stop": sl_px,
            "sl_pct": sl_pct,
            "tp1": tp1_px,
            "tp2": tp2_px,
            "tp3": tp3_px,
            "tp1_pct": tp1_pct,
            "tp2_pct": tp2_pct,
            "tp3_pct": tp3_pct,
            "target": tp2_px,
            "rr": 2.0,
            "shares": shares,
            "board_lots": board_lots,
            "reason": ind.get("overall", "-"),
            "atr14": round(atr, 2),
        }

    rows = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=10) as ex:
        futs = {ex.submit(_eval_one, s): s for s in syms}
        for fut in concurrent.futures.as_completed(futs):
            try:
                r = fut.result()
                if r:
                    rows.append(r)
            except Exception:
                pass

    order_rank = {"BUY": 0, "SELL": 1, "WAIT": 2}
    rows.sort(key=lambda x: (order_rank.get(x["action"], 9), -abs(x["score"])))
    buy_cnt = sum(1 for r in rows if r["action"] == "BUY")
    sell_cnt = sum(1 for r in rows if r["action"] == "SELL")
    wait_cnt = sum(1 for r in rows if r["action"] == "WAIT")

    return {
        "ok": True,
        "interval": iv,
        "buy_count": buy_cnt,
        "sell_count": sell_cnt,
        "wait_count": wait_cnt,
        "rows": rows,
        "updated_bkk": datetime.now(BKK_TZ).strftime("%H:%M:%S"),
    }


def get_set_market_regime() -> dict:
    try:
        res = fetch_yahoo_chart("^SET.BK", interval="1h", range_str="3mo")
        bars = parse_bars(res) if res else []
        by_day = {}
        for b in bars:
            if b.get("date_bkk") and b.get("close"):
                by_day[b["date_bkk"]] = float(b["close"])
        days = sorted(by_day.keys())
        closes = [by_day[d] for d in days]
        if len(closes) < 20:
            return {"ok": False, "regime": "SIDEWAYS", "regime_th": "🟡 ไซด์เวย์ (ข้อมูลจำกัด)", "tone": "warn", "sizing_advice": "เทรดขนาดไม้ 75% (Selective Buy)"}
        cur = closes[-1]
        def _calc_ema(vals, p):
            k = 2.0 / (p + 1.0)
            e = vals[0]
            for v in vals[1:]:
                e = v * k + e * (1.0 - k)
            return e
        ema20 = _calc_ema(closes, min(20, len(closes)))
        ema50 = _calc_ema(closes, min(50, len(closes)))
        if cur > ema50 and cur >= ema20:
            regime, regime_th, tone = "BULLISH", "🟢 ขาขึ้น (SET > EMA20 & EMA50)", "ok"
            advice = "ตลาดเอื้อต่อการลงทุน — ใช้ขนาดไม้ปกติ (100% Risk Budget) เน้น Follow Trend หุ้นนำตลาด"
        elif cur < ema50 and cur < ema20:
            regime, regime_th, tone = "BEARISH", "🔴 ขาลง (SET < EMA20 & EMA50)", "err"
            advice = "ตลาดอ่อนแรง — ลดขนาดไม้เหลือ 50% หรือถือเงินสดรอ SET กลับมายืนเหนือ EMA20"
        else:
            regime, regime_th, tone = "SIDEWAYS", "🟡 พักตัว / เลือกเล่นรายตัว (Selective)", "warn"
            advice = "ตลาดแกว่งออกข้าง — ใช้ขนาดไม้ 75% คัดเฉพาะหุ้นที่แข็งแกร่งกว่า SET (Outperform)"
        return {
            "ok": True,
            "regime": regime,
            "regime_th": regime_th,
            "tone": tone,
            "sizing_advice": advice,
            "set_price": round(cur, 2),
            "ema20": round(ema20, 2),
            "ema50": round(ema50, 2),
        }
    except Exception:
        return {"ok": False, "regime": "SIDEWAYS", "regime_th": "🟡 พักตัว", "tone": "warn", "sizing_advice": "Selective Buy"}


def get_set_sector_rotation() -> dict:
    sc = get_set_watchlist_scanner("all")
    rows = sc.get("rows") or []
    sec_buckets = {}
    for r in rows:
        sec = r.get("sector") or "อื่นๆ"
        sec_buckets.setdefault(sec, []).append(r)
    sectors = []
    for sec, items in sec_buckets.items():
        avg_chg = round(sum(float(x.get("change_pct") or 0) for x in items) / len(items), 2)
        avg_vol = round(sum(float(x.get("vol_ratio") or 1) for x in items) / len(items), 2)
        top_pick = max(items, key=lambda x: float(x.get("change_pct") or 0))
        tone = "ok" if avg_chg > 0.2 else ("err" if avg_chg < -0.2 else "warn")
        sectors.append({
            "sector": sec,
            "avg_chg_pct": avg_chg,
            "avg_vol_ratio": avg_vol,
            "top_ticker": top_pick.get("ticker"),
            "top_chg_pct": top_pick.get("change_pct"),
            "count": len(items),
            "tone": tone,
        })
    sectors.sort(key=lambda x: x["avg_chg_pct"], reverse=True)
    return {"ok": True, "sectors": sectors, "updated_bkk": datetime.now(BKK_TZ).strftime("%H:%M:%S")}


def get_set_market_breadth() -> dict:
    syms = [s for s, _, _ in SET_STOCK_CATALOG]
    set_5d = 0.0
    try:
        sr = fetch_yahoo_chart("^SET.BK", interval="1h", range_str="1mo")
        sb = parse_bars(sr) if sr else []
        by_d = {}
        for b in sb:
            if b.get("date_bkk") and b.get("close"):
                by_d[b["date_bkk"]] = float(b["close"])
        ds = sorted(by_d.keys())
        if len(ds) >= 6:
            set_5d = ((by_d[ds[-1]] - by_d[ds[-6]]) / by_d[ds[-6]]) * 100.0
    except Exception:
        pass

    adv, dec, unch, above_ma20, valid = 0, 0, 0, 0, 0
    leaders = []

    def _one(s: str):
        r = fetch_yahoo_chart(s, interval="1d", range_str="1mo")
        bars = parse_bars(r) if r else []
        if len(bars) < 6:
            return None
        cur = float(bars[-1]["close"])
        prev = float(bars[-2]["close"])
        chg_pct = ((cur - prev) / prev) * 100.0 if prev > 0 else 0.0
        ma20 = sum(b["close"] for b in bars[-min(20, len(bars)):]) / min(20, len(bars))
        chg_5d = ((cur - float(bars[-6]["close"])) / float(bars[-6]["close"])) * 100.0
        rs_vs_set = round(chg_5d - set_5d, 2)
        vols = [b["volume"] for b in bars[:-1] if b["volume"] > 0]
        avg_v = (sum(vols[-10:]) / len(vols[-10:])) if vols else 1
        vol_ratio = round(bars[-1]["volume"] / avg_v, 2) if avg_v > 0 else 1.0
        grp, sec = SET_META_MAP.get(s, ("SET", "ทั่วไป"))
        return {
            "symbol": s,
            "ticker": s.replace(".BK", ""),
            "group": grp,
            "sector": sec,
            "price": round(cur, 2),
            "chg_pct": round(chg_pct, 2),
            "chg_5d": round(chg_5d, 2),
            "rs_vs_set": rs_vs_set,
            "vol_ratio": vol_ratio,
            "above_ma20": cur > ma20,
        }

    with concurrent.futures.ThreadPoolExecutor(max_workers=12) as ex:
        futs = {ex.submit(_one, s): s for s in syms}
        for fut in concurrent.futures.as_completed(futs):
            try:
                it = fut.result()
                if not it:
                    continue
                valid += 1
                if it["chg_pct"] > 0.05:
                    adv += 1
                elif it["chg_pct"] < -0.05:
                    dec += 1
                else:
                    unch += 1
                if it["above_ma20"]:
                    above_ma20 += 1
                leaders.append(it)
            except Exception:
                pass

    pct_ma20 = round((above_ma20 / max(1, valid)) * 100.0, 1)
    ad_ratio = round(adv / max(1, dec), 2)
    leaders.sort(key=lambda x: (x["rs_vs_set"], x["vol_ratio"]), reverse=True)
    health = "🟢 ตลาดแข็งแรงกว้างขวาง (Broad Rally)" if pct_ma20 >= 60 else ("🔴 หุ้นส่วนใหญ่ต่ำกว่า MA20 (Weak Breadth)" if pct_ma20 <= 35 else "🟡 ตลาดเลือกตัวเล่น (Selective Breadth)")
    return {
        "ok": True,
        "total": valid,
        "advancing": adv,
        "declining": dec,
        "unchanged": unch,
        "ad_ratio": ad_ratio,
        "pct_above_ma20": pct_ma20,
        "health": health,
        "top_leaders": leaders[:8],
        "updated_bkk": datetime.now(BKK_TZ).strftime("%H:%M:%S"),
    }


def get_settrade_config() -> dict:
    cfg = read_json_safe(data_dir() / "config.json") or {}
    app_id = str(cfg.get("settrade_app_id") or "")
    has_secret = bool(cfg.get("settrade_app_secret"))
    return {
        "ok": True,
        "env": str(cfg.get("settrade_env") or "sandbox"),
        "app_id": app_id,
        "has_secret": has_secret,
        "broker_id": str(cfg.get("settrade_broker_id") or "SANDBOX"),
        "account_no": str(cfg.get("settrade_account_no") or ""),
        "configured": bool(app_id and has_secret and cfg.get("settrade_account_no")),
    }


def save_settrade_config(body: dict) -> dict:
    cfg = read_json_safe(data_dir() / "config.json") or dict(DEFAULT_CONFIG)
    cfg["settrade_env"] = "live" if str(body.get("env") or "").lower() == "live" else "sandbox"
    if body.get("app_id") is not None:
        cfg["settrade_app_id"] = str(body.get("app_id") or "").strip()
    if body.get("app_secret"):
        cfg["settrade_app_secret"] = str(body.get("app_secret")).strip()
    if body.get("broker_id") is not None:
        cfg["settrade_broker_id"] = str(body.get("broker_id") or "SANDBOX").strip()
    if body.get("account_no") is not None:
        cfg["settrade_account_no"] = str(body.get("account_no") or "").strip()
    write_json(data_dir() / "config.json", cfg)
    return get_settrade_config()


def build_settrade_api_preview() -> dict:
    st = get_settrade_config()
    plan = read_json_safe(data_dir() / "plan.json") or {}
    order = read_json_safe(data_dir() / "orders.json") or {}
    sym = str(plan.get("symbol") or order.get("symbol") or "PTT.BK").replace(".BK", "")
    vol = int(order.get("shares") or 100)
    px = float(plan.get("entry") or order.get("entry") or 38.0)
    side = "Buy" if str(plan.get("side") or "buy").lower() == "buy" else "Sell"
    acc = st["account_no"] or "<ACCOUNT_NO>"
    sdk_code = (
        f"from settrade_v2 import Investor\n"
        f"inv = Investor(app_id='{st['app_id'] or '<APP_ID>'}', app_secret='<APP_SECRET>', "
        f"broker_id='{st['broker_id']}', app_code='SANDBOX' if '{st['env']}'=='sandbox' else 'ALGO')\n"
        f"equity = inv.Equity(account_no='{acc}')\n"
        f"res = equity.place_order(symbol='{sym}', side='{side}', volume={vol}, price={px}, price_type='Limit', validity_type='Day', pin='<PIN>')\n"
        f"print(res)"
    )
    return {"ok": True, "config": st, "sdk_preview": sdk_code}


def get_action_signal(symbol: str = "PTT.BK", interval: str = "5m") -> dict:
    macro = get_macro_overview()
    chart = get_chart_data(symbol, interval)
    cal = get_economic_calendar()
    cfg = read_json_safe(data_dir() / "config.json") or dict(DEFAULT_CONFIG)

    if not chart.get("ok"):
        return {"ok": False, "error": chart.get("error", "ไม่สามารถโหลดกราฟได้")}

    clock = macro.get("clock") or {}
    sess_code = clock.get("session_code", "")
    px = float(chart.get("latest_price") or 0)
    atr = float(chart.get("atr14") or max(0.25, px * 0.01))
    ind = chart.get("indicators") or {}
    tech_score = int(ind.get("score") or 0)
    sessions = chart.get("sessions") or {}
    morning = sessions.get("morning") or sessions.get("asia") or {}
    asia_hi = morning.get("high")
    asia_lo = morning.get("low")

    macro_score = 1 if macro.get("macro_tone") == "ok" else (-1 if macro.get("macro_tone") == "err" else 0)
    total_score = tech_score + macro_score

    bo_note = "ยังแกว่งในกรอบรอบเช้า (Morning Range)"
    if asia_hi and px > float(asia_hi):
        total_score += 1
        bo_note = f"ราคาทะลุกรอบบน Morning High (฿{asia_hi}) แล้ว"
    elif asia_lo and px < float(asia_lo):
        total_score -= 1
        bo_note = f"ราคาหลุดกรอบล่าง Morning Low (฿{asia_lo}) แล้ว"

    danger_news = cal.get("has_danger_30m", False)
    is_lunch = sess_code == "LUNCH"
    is_closed = sess_code == "CLOSED"

    if is_lunch:
        action = "WAIT"
        action_th = "🟡 พักเที่ยงตลาด SET (12:30-14:30 น.)"
        tone = "warn"
        timing_note = "ตลาดหุ้นไทยพักเที่ยง เตรียมแผนและรอดูวอลุ่มเปิดรอบบ่ายเวลา 14:30 น."
    elif is_closed:
        action = "WAIT"
        action_th = "🟡 ตลาด SET ปิดทำการ (วางแผนล่วงหน้า)"
        tone = "warn"
        timing_note = "ตลาดเปิดรอบเช้า 10:00-12:30 น. และรอบบ่าย 14:30-16:30 น. (ใช้วางแผนล่วงหน้าได้)"
    elif danger_news:
        action = "WAIT"
        action_th = "🟡 ทับมือรอ (มีข่าวเศรษฐกิจแรงใน 30 นาที)"
        tone = "warn"
        timing_note = "ใกล้เวลาประกาศตัวเลขเศรษฐกิจสำคัญ ควรรอความผันผวนนิ่งก่อนเข้าไม้"
    elif total_score >= 2:
        action = "BUY"
        action_th = "🟢 น่าเข้าซื้อ (BUY)"
        tone = "ok"
        timing_note = f"{clock.get('session')} — สภาพคล่อง{clock.get('liquidity')} เหมาะกับการเข้าเทรดตามเทรนด์"
    elif total_score <= -2:
        action = "SELL"
        action_th = "🔴 แนวโน้มอ่อนแรง / ขายทำกำไร (SELL)"
        tone = "err"
        timing_note = f"{clock.get('session')} — แรงขายกดดัน ควรลดพอร์ตหรือหลีกเลี่ยงการรับมีด"
    else:
        action = "WAIT"
        action_th = "🟡 รอจังหวะชัดกว่านี้ (WAIT)"
        tone = "warn"
        timing_note = f"{clock.get('session')} — ปัจจัยยังไม่สอดคล้องกัน 100% รอแท่งเทียนปิดยืนยันแนวสำคัญ"

    rec_side = "sell" if action == "SELL" else "buy"
    risk_dist = round(max(get_set_tick_size(px), atr * 1.5), 2)
    entry_px = round_set_tick(px)
    if rec_side == "buy":
        sl_px = round_set_tick(max(0.01, entry_px - risk_dist), "down")
        if sl_px >= entry_px:
            sl_px = round_set_tick(max(0.01, entry_px - get_set_tick_size(entry_px)), "down")
        tp_px = round_set_tick(entry_px + abs(entry_px - sl_px) * 2.0, "up")
        trigger_hint = f"ยืนเหนือ ฿{asia_hi}" if (asia_hi and px <= float(asia_hi)) else f"ราคาปัจจุบัน ฿{entry_px}"
    else:
        sl_px = round_set_tick(entry_px + risk_dist, "up")
        if sl_px <= entry_px:
            sl_px = round_set_tick(entry_px + get_set_tick_size(entry_px), "up")
        tp_px = round_set_tick(max(0.01, entry_px - abs(sl_px - entry_px) * 2.0), "down")
        trigger_hint = f"หลุดต่ำกว่า ฿{asia_lo}" if (asia_lo and px >= float(asia_lo)) else f"ราคาปัจจุบัน ฿{entry_px}"

    max_loss_thb = float(cfg.get("max_loss_per_trade_thb", cfg.get("max_loss_per_trade_usd", 1000)))
    raw_shares = math.floor(max_loss_thb / max(0.01, risk_dist))
    board_lots = max(1, raw_shares // 100)
    shares = board_lots * 100
    size_text = f"{shares:,} หุ้น ({board_lots} Board Lot)"

    return {
        "ok": True,
        "symbol": symbol,
        "interval": interval,
        "action": action,
        "action_th": action_th,
        "tone": tone,
        "score": total_score,
        "price": entry_px,
        "rec_side": rec_side,
        "suggested": {
            "entry": entry_px,
            "stop": sl_px,
            "target": tp_px,
            "rr": 2.0,
            "size_text": size_text,
            "trigger_hint": trigger_hint,
        },
        "reasons": {
            "timing": timing_note,
            "macro": f"{macro.get('macro_bias')} — {macro.get('macro_reason')}",
            "technical": f"{ind.get('overall', '-')} (คะแนนเทคนิค {tech_score:+d})",
            "breakout": bo_note,
        },
        "best_windows_bkk": "10:00-11:30 น. (เปิดเช้า SET) และ 14:30-16:00 น. (เปิดบ่าย SET)",
        "updated_bkk": datetime.now(BKK_TZ).strftime("%H:%M:%S"),
    }



def extract_session_ranges(bars: list[dict]) -> dict:
    if not bars:
        return {}
    last_dt = datetime.fromtimestamp(bars[-1]["ts"], tz=BKK_TZ)
    cycle_date = last_dt.strftime("%Y-%m-%d")

    morning_bars = []
    afternoon_bars = []
    orb_bars = []

    for b in bars:
        dt = datetime.fromtimestamp(b["ts"], tz=BKK_TZ)
        b_date = dt.strftime("%Y-%m-%d")
        if b_date != cycle_date:
            continue
        hhmm = dt.strftime("%H:%M")
        if "10:00" <= hhmm < "10:30":
            orb_bars.append(b)
        if "10:00" <= hhmm < "12:30":
            morning_bars.append(b)
        elif "14:30" <= hhmm <= "16:35":
            afternoon_bars.append(b)

    def summarize(arr):
        if not arr:
            return {"high": None, "low": None, "mid": None, "count": 0}
        hi = round(max(x["high"] for x in arr), 2)
        lo = round(min(x["low"] for x in arr), 2)
        return {"high": hi, "low": lo, "mid": round((hi + lo) / 2, 2), "count": len(arr)}

    m_sum = summarize(morning_bars)
    a_sum = summarize(afternoon_bars)
    o_sum = summarize(orb_bars)
    return {
        "cycle_date_bkk": cycle_date,
        "morning": m_sum,
        "afternoon": a_sum,
        "orb": o_sum,
        "asia": m_sum,
        "london": a_sum,
        "ny": o_sum,
    }


def _ema_series(arr: np.ndarray, period: int) -> np.ndarray:
    out = np.full_like(arr, np.nan, dtype=np.float64)
    if len(arr) == 0:
        return out
    alpha = 2.0 / (period + 1.0)
    out[0] = arr[0]
    for i in range(1, len(arr)):
        out[i] = alpha * arr[i] + (1.0 - alpha) * out[i - 1]
    return out


def compute_gold_indicators(bars: list[dict]) -> tuple[list[dict], dict]:
    if len(bars) < 5:
        return bars, {}
    closes = np.array([b["close"] for b in bars], dtype=np.float64)
    highs = np.array([b["high"] for b in bars], dtype=np.float64)
    lows = np.array([b["low"] for b in bars], dtype=np.float64)
    vols = np.array([max(1.0, float(b["volume"])) for b in bars], dtype=np.float64)

    ema20 = _ema_series(closes, 20)
    ema50 = _ema_series(closes, 50)
    ema200 = _ema_series(closes, 200)

    # Bollinger Bands (20, 2)
    n = len(closes)
    bb_mid = np.full(n, np.nan)
    bb_up = np.full(n, np.nan)
    bb_lo = np.full(n, np.nan)
    for i in range(19, n):
        win = closes[i - 19:i + 1]
        m = np.mean(win)
        s = np.std(win)
        bb_mid[i] = m
        bb_up[i] = m + 2.0 * s
        bb_lo[i] = m - 2.0 * s

    # Intraday VWAP (resets per cycle_date_bkk or cumulative if daily)
    vwap = np.full(n, np.nan)
    cum_pv = 0.0
    cum_v = 0.0
    prev_day = None
    for i in range(n):
        day = bars[i]["date_bkk"]
        if day != prev_day:
            cum_pv = 0.0
            cum_v = 0.0
            prev_day = day
        tp = (highs[i] + lows[i] + closes[i]) / 3.0
        cum_pv += tp * vols[i]
        cum_v += vols[i]
        vwap[i] = cum_pv / cum_v if cum_v > 0 else closes[i]

    # RSI (14)
    rsi = np.full(n, 50.0)
    if n > 14:
        deltas = np.diff(closes)
        gains = np.where(deltas > 0, deltas, 0.0)
        losses = np.where(deltas < 0, -deltas, 0.0)
        avg_g = np.mean(gains[:14])
        avg_l = np.mean(losses[:14])
        for i in range(14, n - 1):
            avg_g = (avg_g * 13.0 + gains[i]) / 14.0
            avg_l = (avg_l * 13.0 + losses[i]) / 14.0
            rs = avg_g / avg_l if avg_l > 1e-12 else 100.0
            rsi[i + 1] = 100.0 - (100.0 / (1.0 + rs))
        rs0 = np.mean(gains[:14]) / max(1e-12, np.mean(losses[:14]))
        rsi[14] = 100.0 - (100.0 / (1.0 + rs0))

    # MACD (12, 26, 9)
    macd_line = _ema_series(closes, 12) - _ema_series(closes, 26)
    macd_sig = _ema_series(macd_line, 9)
    macd_hist = macd_line - macd_sig

    # ADX (14)
    adx_val = 20.0
    if n > 28:
        tr = np.maximum(highs[1:] - lows[1:], np.maximum(np.abs(highs[1:] - closes[:-1]), np.abs(lows[1:] - closes[:-1])))
        up_move = highs[1:] - highs[:-1]
        dn_move = lows[:-1] - lows[1:]
        pdm = np.where((up_move > dn_move) & (up_move > 0), up_move, 0.0)
        ndm = np.where((dn_move > up_move) & (dn_move > 0), dn_move, 0.0)
        atr_s = _ema_series(tr, 14)
        pdi = 100.0 * _ema_series(pdm, 14) / np.maximum(atr_s, 1e-9)
        ndi = 100.0 * _ema_series(ndm, 14) / np.maximum(atr_s, 1e-9)
        dx = 100.0 * np.abs(pdi - ndi) / np.maximum(pdi + ndi, 1e-9)
        adx_s = _ema_series(dx, 14)
        adx_val = float(adx_s[-1])

    enriched = []
    for i, b in enumerate(bars):
        nb = dict(b)
        nb["ema20"] = round(float(ema20[i]), 2) if np.isfinite(ema20[i]) else None
        nb["ema50"] = round(float(ema50[i]), 2) if np.isfinite(ema50[i]) else None
        nb["ema200"] = round(float(ema200[i]), 2) if np.isfinite(ema200[i]) else None
        nb["bb_up"] = round(float(bb_up[i]), 2) if np.isfinite(bb_up[i]) else None
        nb["bb_mid"] = round(float(bb_mid[i]), 2) if np.isfinite(bb_mid[i]) else None
        nb["bb_lo"] = round(float(bb_lo[i]), 2) if np.isfinite(bb_lo[i]) else None
        nb["vwap"] = round(float(vwap[i]), 2) if np.isfinite(vwap[i]) else None
        nb["rsi14"] = round(float(rsi[i]), 1)
        nb["macd"] = round(float(macd_line[i]), 2) if np.isfinite(macd_line[i]) else 0.0
        nb["macd_sig"] = round(float(macd_sig[i]), 2) if np.isfinite(macd_sig[i]) else 0.0
        nb["macd_hist"] = round(float(macd_hist[i]), 2) if np.isfinite(macd_hist[i]) else 0.0
        enriched.append(nb)

    px = float(closes[-1])
    e20, e50, e200 = float(ema20[-1]), float(ema50[-1]), float(ema200[-1])
    r_now = float(rsi[-1])
    m_now, ms_now, mh_now = float(macd_line[-1]), float(macd_sig[-1]), float(macd_hist[-1])
    bbu = float(bb_up[-1]) if np.isfinite(bb_up[-1]) else px
    bbl = float(bb_lo[-1]) if np.isfinite(bb_lo[-1]) else px
    bbm = float(bb_mid[-1]) if np.isfinite(bb_mid[-1]) else px
    bw_pct = round(((bbu - bbl) / bbm) * 100, 2) if bbm > 0 else 0.0
    vw_now = float(vwap[-1])
    atr_now = compute_atr(bars, 14) or 0.0

    # Interpretations
    score = 0
    if px > e20 > e50:
        ema_st = "ขาขึ้นเรียงตัวสวย (Bullish Alignment)"
        ema_tone = "ok"
        ema_desc = f"ราคา ({px:.2f}) ยืนเหนือ EMA20 ({e20:.2f}) และ EMA50 ({e50:.2f}) แรงซื้อคุมตลาด"
        score += 1
    elif px < e20 < e50:
        ema_st = "ขาลงเรียงตัว (Bearish Alignment)"
        ema_tone = "err"
        ema_desc = f"ราคา ({px:.2f}) ต่ำกว่า EMA20 ({e20:.2f}) และ EMA50 ({e50:.2f}) แรงขายคุมตลาด"
        score -= 1
    else:
        ema_st = "แกว่งตัว / ตัดกัน (Mixed)"
        ema_tone = "warn"
        ema_desc = f"ราคากำลังทดสอบเส้นค่าเฉลี่ย EMA20 ({e20:.2f}) / EMA50 ({e50:.2f})"

    if r_now >= 70:
        rsi_st = f"Overbought ({r_now:.1f})"
        rsi_tone = "warn"
        rsi_desc = "ซื้อมากเกินไป (>70) — โมเมนตัมแรงแต่อาจย่อพักฐาน ระวังไล่ซื้อบนยอด"
    elif r_now >= 55:
        rsi_st = f"Bullish Momentum ({r_now:.1f})"
        rsi_tone = "ok"
        rsi_desc = "แรงซื้อแข็งแกร่ง (55-70) — เหมาะกับการถือฝั่ง Buy / Follow Trend"
        score += 1
    elif r_now <= 30:
        rsi_st = f"Oversold ({r_now:.1f})"
        rsi_tone = "warn"
        rsi_desc = "ขายมากเกินไป (<30) — อาจเกิดแรงดีดกลับ (Bounce) ระยะสั้น"
    elif r_now <= 45:
        rsi_st = f"Bearish Momentum ({r_now:.1f})"
        rsi_tone = "err"
        rsi_desc = "แรงขายคุมเกม (30-45) — โมเมนตัมเอียงลง"
        score -= 1
    else:
        rsi_st = f"Neutral ({r_now:.1f})"
        rsi_tone = "warn"
        rsi_desc = "อยู่โซนกลาง (45-55) — ตลาดยังไร้ทิศทางชัดเจน"

    if m_now > ms_now and mh_now > 0:
        macd_st = "Bullish (MACD > Signal)"
        macd_tone = "ok"
        macd_desc = f"MACD ({m_now:.2f}) อยู่เหนือ Signal ({ms_now:.2f}) โมเมนตัมฝั่งขึ้นได้เปรียบ"
        score += 1
    else:
        macd_st = "Bearish (MACD < Signal)"
        macd_tone = "err"
        macd_desc = f"MACD ({m_now:.2f}) ต่ำกว่า Signal ({ms_now:.2f}) โมเมนตัมฝั่งลงได้เปรียบ"
        score -= 1

    if adx_val < 20:
        adx_st = f"Sideways ({adx_val:.1f})"
        adx_tone = "warn"
        adx_desc = "ADX < 20: ตลาดไม่มีเทรนด์ (ไซด์เวย์) ระวังสัญญาณหลอก Breakout"
    elif adx_val < 25:
        adx_st = f"กำลังเริ่มเทรนด์ ({adx_val:.1f})"
        adx_tone = "warn"
        adx_desc = "ADX 20-25: เทรนด์เริ่มก่อตัว เตรียมพร้อมจับจังหวะเข้า"
    else:
        adx_st = f"เทรนด์แข็งแกร่ง ({adx_val:.1f})"
        adx_tone = "ok"
        adx_desc = "ADX > 25: มีเทรนด์ชัดเจน เหมาะกับกลยุทธ์ Follow Trend"

    if bw_pct < 0.35:
        bb_st = f"Squeeze บีบตัว ({bw_pct}%)"
        bb_tone = "warn"
        bb_desc = f"Bollinger Bands บีบแคบ ({bbl:.2f} - {bbu:.2f}) มักตามมาด้วยการระเบิดราคาแรง"
    elif px >= bbu:
        bb_st = "ชนขอบบน (Upper Band)"
        bb_tone = "ok"
        bb_desc = f"ราคาแตะขอบบน ({bbu:.2f}) แรงซื้อดันกรอบบน"
    elif px <= bbl:
        bb_st = "ชนขอบล่าง (Lower Band)"
        bb_tone = "err"
        bb_desc = f"ราคาแตะขอบล่าง ({bbl:.2f}) แรงขายกดกรอบล่าง"
    else:
        bb_st = f"แกว่งในกรอบ ({bw_pct}%)"
        bb_tone = "warn"
        bb_desc = f"ราคาเคลื่อนไหวระหว่างขอบล่าง {bbl:.2f} และขอบบน {bbu:.2f}"

    vwap_st = "เหนือ VWAP (แรงซื้อคุม)" if px >= vw_now else "ต่ำกว่า VWAP (แรงขายคุม)"
    vwap_tone = "ok" if px >= vw_now else "err"
    if px >= vw_now:
        score += 1
    else:
        score -= 1

    # Fibonacci Retracement (38.2%, 50.0%, 61.8%) from recent swing window (last 80 bars)
    win_bars = bars[-80:] if len(bars) >= 20 else bars
    sw_hi = max(b["high"] for b in win_bars)
    sw_lo = min(b["low"] for b in win_bars)
    sw_hi_idx = max(i for i, b in enumerate(win_bars) if b["high"] == sw_hi)
    sw_lo_idx = max(i for i, b in enumerate(win_bars) if b["low"] == sw_lo)
    fibo_trend = "up" if sw_hi_idx > sw_lo_idx else "down"
    diff_sw = max(0.01, sw_hi - sw_lo)
    if fibo_trend == "up":
        fib_382 = round(sw_hi - 0.382 * diff_sw, 2)
        fib_500 = round(sw_hi - 0.500 * diff_sw, 2)
        fib_618 = round(sw_hi - 0.618 * diff_sw, 2)
    else:
        fib_382 = round(sw_lo + 0.382 * diff_sw, 2)
        fib_500 = round(sw_lo + 0.500 * diff_sw, 2)
        fib_618 = round(sw_lo + 0.618 * diff_sw, 2)

    near_fib = min(
        [("38.2%", fib_382), ("50.0%", fib_500), ("61.8%", fib_618)],
        key=lambda x: abs(px - x[1]),
    )
    fibo_st = f"Swing {'ขึ้น' if fibo_trend == 'up' else 'ลง'} (ใกล้ {near_fib[0]})"
    fibo_desc = (
        f"กรอบ Swing {sw_lo:.2f}–{sw_hi:.2f} | แนวพักตัวสำคัญ: 38.2% ({fib_382}) • 50% ({fib_500}) • 61.8% ({fib_618}) — "
        f"ราคาอยู่ใกล้โซน {near_fib[0]} ({near_fib[1]})"
    )

    # RSI Divergence Detection (compare 1st half vs 2nd half of last 30 bars)
    div_st = "ยังไม่พบ Divergence"
    div_tone = "warn"
    div_desc = "ราคาและ RSI(14) เคลื่อนไหวสอดคล้องกัน ยังไม่เกิดสัญญาณขัดแย้ง"
    if n >= 30:
        p1 = closes[-30:-15]
        p2 = closes[-15:]
        r1 = rsi[-30:-15]
        r2 = rsi[-15:]
        if float(np.min(p2)) < float(np.min(p1)) and float(np.min(r2)) > float(np.min(r1)) + 2.0:
            div_st = "Bullish Divergence (กลับตัวขึ้น)"
            div_tone = "ok"
            div_desc = "ราคาทำจุดต่ำใหม่ต่ำลง แต่ RSI ยกตัวสูงขึ้น — สัญญาณแรงขายเริ่มอ่อน อาจดีดตัวขึ้น"
            score += 1
        elif float(np.max(p2)) > float(np.max(p1)) and float(np.max(r2)) < float(np.max(r1)) - 2.0:
            div_st = "Bearish Divergence (กลับตัวลง)"
            div_tone = "err"
            div_desc = "ราคาทำจุดสูงใหม่สูงขึ้น แต่ RSI อ่อนแรงลง — ระวังแรงเทขายหรือย่อตัว"
            score -= 1

    if score >= 3:
        overall = "ขาขึ้นแข็งแกร่ง (Strong Bullish)"
        overall_tone = "ok"
    elif score >= 1:
        overall = "เอียงขึ้น (Mild Bullish)"
        overall_tone = "ok"
    elif score <= -3:
        overall = "ขาลงแข็งแกร่ง (Strong Bearish)"
        overall_tone = "err"
    elif score <= -1:
        overall = "เอียงลง (Mild Bearish)"
        overall_tone = "err"
    else:
        overall = "ไซด์เวย์ / รอเลือกทาง (Neutral)"
        overall_tone = "warn"

    analysis = {
        "overall": overall,
        "overall_tone": overall_tone,
        "score": score,
        "fibo": {
            "trend": fibo_trend,
            "swing_high": round(sw_hi, 2),
            "swing_low": round(sw_lo, 2),
            "f382": fib_382,
            "f500": fib_500,
            "f618": fib_618,
        },
        "items": [
            {"name": "EMA 20 / 50 / 200", "level": f"{e20:.2f} / {e50:.2f} / {e200:.2f}", "status": ema_st, "tone": ema_tone, "meaning": ema_desc},
            {"name": "RSI (14) & Divergence", "level": f"RSI {r_now:.1f} | {div_st}", "status": rsi_st, "tone": div_tone if "Divergence" in div_st else rsi_tone, "meaning": f"{rsi_desc} • {div_desc}"},
            {"name": "MACD (12,26,9)", "level": f"{m_now:.2f} (Hist {mh_now:+.2f})", "status": macd_st, "tone": macd_tone, "meaning": macd_desc},
            {"name": "Fibonacci (38.2 / 50 / 61.8%)", "level": f"{fib_382} / {fib_500} / {fib_618}", "status": fibo_st, "tone": "ok" if fibo_trend == "up" else "err", "meaning": fibo_desc},
            {"name": "ADX (14) ความแรงเทรนด์", "level": f"{adx_val:.1f}", "status": adx_st, "tone": adx_tone, "meaning": adx_desc},
            {"name": "Bollinger Bands (20,2)", "level": f"{bbl:.2f} – {bbu:.2f}", "status": bb_st, "tone": bb_tone, "meaning": bb_desc},
            {"name": "VWAP & ATR (14)", "level": f"VWAP {vw_now:.2f} | ATR {atr_now:.2f}", "status": vwap_st, "tone": vwap_tone, "meaning": f"ระยะ Stop แนะนำ 1.5x ATR = ${round(atr_now * 1.5, 2)}"},
        ],
    }
    return enriched, analysis


def _resample_4h(bars: list[dict]) -> list[dict]:
    if not bars:
        return []
    out = []
    for i in range(0, len(bars), 4):
        grp = bars[i:i + 4]
        out.append({
            "ts": grp[0]["ts"],
            "time_bkk": grp[0]["time_bkk"],
            "date_bkk": grp[0]["date_bkk"],
            "dt_bkk": grp[0]["dt_bkk"],
            "open": grp[0]["open"],
            "high": max(x["high"] for x in grp),
            "low": min(x["low"] for x in grp),
            "close": grp[-1]["close"],
            "volume": sum(x["volume"] for x in grp),
        })
    return out


def get_chart_data(symbol: str, interval: str = "5m") -> dict:
    iv_map = {
        "1m": ("1m", "1d"),
        "5m": ("5m", "5d"),
        "15m": ("15m", "5d"),
        "30m": ("30m", "1mo"),
        "1h": ("1h", "1mo"),
        "4h": ("1h", "3mo"),
        "1d": ("1d", "1y"),
    }
    iv = interval if interval in iv_map else "5m"
    fetch_iv, rng = iv_map[iv]
    res = fetch_yahoo_chart(symbol, interval=fetch_iv, range_str=rng)
    if not res:
        return {"ok": False, "error": f"ไม่สามารถดึงกราฟ {symbol} ({iv}) ได้"}
    bars = parse_bars(res)
    if iv == "4h":
        bars = _resample_4h(bars)
    if not bars:
        return {"ok": False, "error": f"ไม่มีข้อมูลแท่งเทียนสำหรับ {symbol}"}

    sessions = extract_session_ranges(bars)
    atr14 = compute_atr(bars, 14)
    enriched, indicators_analysis = compute_gold_indicators(bars)
    display_bars = enriched[-110:]

    plan = read_json_safe(data_dir() / "plan.json")
    return {
        "ok": True,
        "symbol": symbol,
        "interval": iv,
        "bars": display_bars,
        "latest_price": bars[-1]["close"],
        "latest_time_bkk": bars[-1]["dt_bkk"],
        "atr14": atr14,
        "sessions": sessions,
        "indicators": indicators_analysis,
        "plan": plan if isinstance(plan, dict) and plan.get("symbol") == symbol else None,
    }


def check_entry_signal(symbol: str, setup: str = "asia_breakout", interval: str = "5m", level: float | None = None, side: str = "auto") -> dict:
    chart = get_chart_data(symbol, interval)
    if not chart.get("ok"):
        return chart

    bars = chart["bars"]
    sessions = chart["sessions"]
    latest = bars[-1]
    prev_bar = bars[-2] if len(bars) >= 2 else latest
    vols = [b["volume"] for b in bars[-20:] if b["volume"] > 0]
    avg_vol = (sum(vols) / len(vols)) if vols else 0
    vol_ok = True if avg_vol == 0 else (latest["volume"] >= avg_vol * 0.8)

    hi_level = None
    lo_level = None
    setup_label = setup

    if setup in ("asia_breakout", "morning_breakout"):
        morning = sessions.get("morning") or sessions.get("asia") or {}
        hi_level = morning.get("high")
        lo_level = morning.get("low")
        setup_label = "SET Morning Range Breakout (10:00-12:30)"
    elif setup in ("london_breakout", "afternoon_breakout"):
        aft = sessions.get("afternoon") or sessions.get("london") or {}
        hi_level = aft.get("high")
        lo_level = aft.get("low")
        setup_label = "SET Afternoon Range Breakout (14:30-16:30)"
    elif setup in ("ny_breakout", "orb_breakout"):
        orb = sessions.get("orb") or sessions.get("ny") or {}
        hi_level = orb.get("high")
        lo_level = orb.get("low")
        setup_label = "SET Opening Range Breakout (10:00-10:30)"
    elif setup == "level" and level is not None:
        hi_level = float(level)
        lo_level = float(level)
        setup_label = f"Level ฿{hi_level:.2f}"

    if hi_level is None and lo_level is None:
        return {
            "ok": True,
            "symbol": symbol,
            "status": "NO_RANGE",
            "message": f"ยังไม่มีกรอบราคาของ {setup_label} ในรอบวันนี้ (ลองสลับกรอบ หรือใช้ Level กำหนดเอง)",
            "latest_price": latest["close"],
            "time_bkk": latest["dt_bkk"],
        }

    px = latest["close"]
    status = "WAITING"
    triggered_side = None
    trigger_price = None
    dist_info = ""

    if side in ("auto", "buy") and hi_level is not None and px > hi_level:
        status = "TRIGGERED"
        triggered_side = "buy"
        trigger_price = px
        dist_info = f"แท่งปิดเหนือแนวต้าน {hi_level:.2f} (+{px - hi_level:.2f})"
    elif side in ("auto", "sell") and lo_level is not None and px < lo_level and setup != "level":
        status = "TRIGGERED"
        triggered_side = "sell"
        trigger_price = px
        dist_info = f"แท่งปิดหลุดแนวรับ {lo_level:.2f} (-{lo_level - px:.2f})"
    elif side == "sell" and lo_level is not None and px < lo_level:
        status = "TRIGGERED"
        triggered_side = "sell"
        trigger_price = px
        dist_info = f"แท่งปิดต่ำกว่าแนว {lo_level:.2f} (-{lo_level - px:.2f})"
    else:
        parts = []
        if hi_level is not None:
            parts.append(f"ห่างแนวบน ({hi_level:.2f}) อีก {hi_level - px:+.2f}")
        if lo_level is not None and lo_level != hi_level:
            parts.append(f"ห่างแนวล่าง ({lo_level:.2f}) อีก {px - lo_level:+.2f}")
        dist_info = " | ".join(parts)

    entry_doc = {
        "symbol": symbol,
        "interval": interval,
        "setup": setup,
        "setup_label": setup_label,
        "status": status,
        "side": triggered_side or ("buy" if side == "auto" else side),
        "entry": round(trigger_price or px, 2),
        "latest_price": px,
        "prev_close": prev_bar["close"],
        "hi_level": hi_level,
        "lo_level": lo_level,
        "atr14": chart.get("atr14"),
        "vol_ok": vol_ok,
        "time_bkk": latest["dt_bkk"],
        "message": dist_info,
        "sessions": sessions,
    }
    write_json(data_dir() / "entry.json", entry_doc)
    return {"ok": True, **entry_doc}


def build_exit_plan(params: dict) -> dict:
    entry_doc = read_json_safe(data_dir() / "entry.json") or {}
    symbol = clean_symbol(params.get("symbol") or entry_doc.get("symbol") or "PTT.BK")
    side = (params.get("side") or entry_doc.get("side") or "buy").lower()
    if side not in ("buy", "sell"):
        side = "buy"

    chart = get_chart_data(symbol, params.get("interval") or "5m")
    latest_px = float(chart.get("latest_price") or 30.0)
    atr = chart.get("atr14") or max(0.25, round(latest_px * 0.01, 2))
    sessions = chart.get("sessions") or {}
    asia = sessions.get("morning") or sessions.get("asia") or {}

    entry_px = params.get("entry")
    if entry_px in (None, ""):
        entry_px = entry_doc.get("entry") or chart.get("latest_price")
    entry_px = round(float(entry_px), 2)

    stop_rule = str(params.get("stop_rule") or "atr").strip()
    stop_val = params.get("stop_val")

    if stop_rule == "session_mid" and asia.get("mid"):
        stop_px = float(asia["mid"])
        stop_desc = "Asia Mid"
    elif stop_rule == "session_edge":
        if side == "buy" and asia.get("low"):
            stop_px = float(asia["low"])
            stop_desc = "Asia Low"
        elif side == "sell" and asia.get("high"):
            stop_px = float(asia["high"])
            stop_desc = "Asia High"
        else:
            stop_px = entry_px - atr * 1.5 if side == "buy" else entry_px + atr * 1.5
            stop_desc = "ATR 1.5x (Fallback)"
    elif stop_rule == "pct":
        pct = float(stop_val or 0.5) / 100.0
        stop_px = entry_px * (1 - pct) if side == "buy" else entry_px * (1 + pct)
        stop_desc = f"{float(stop_val or 0.5):.2f}%"
    elif stop_rule == "price" and stop_val not in (None, ""):
        stop_px = float(stop_val)
        stop_desc = "กำหนดราคาเอง"
    else:
        mult = float(stop_val or 1.5)
        stop_px = entry_px - atr * mult if side == "buy" else entry_px + atr * mult
        stop_desc = f"ATR(14) x {mult}"

    stop_px = round_set_tick(stop_px, "down" if side == "buy" else "up")
    risk = abs(entry_px - stop_px)
    if risk < get_set_tick_size(entry_px):
        return {"ok": False, "error": "ระยะ Stop Loss แคบเกิน 1 ช่วงราคา (Tick) กรุณาปรับ Stop ใหม่"}
    if side == "buy" and stop_px >= entry_px:
        return {"ok": False, "error": f"ฝั่ง Buy: Stop Loss (฿{stop_px}) ต้องต่ำกว่าราคาเข้า (฿{entry_px})"}
    if side == "sell" and stop_px <= entry_px:
        return {"ok": False, "error": f"ฝั่ง Sell: Stop Loss (฿{stop_px}) ต้องสูงกว่าราคาเข้า (฿{entry_px})"}

    target_rule = str(params.get("target_rule") or "2R").strip().upper()
    if target_rule == "PRICE" and params.get("target_val") not in (None, ""):
        target_px = round_set_tick(float(params["target_val"]))
        rr = round(abs(target_px - entry_px) / risk, 2)
    else:
        rr = float(target_rule.replace("R", "") or 2.0)
        target_px = round_set_tick(entry_px + risk * rr if side == "buy" else entry_px - risk * rr, "up" if side == "buy" else "down")

    if side == "buy" and target_px <= entry_px:
        return {"ok": False, "error": "ฝั่ง Buy: Target ต้องสูงกว่าราคาเข้า"}
    if side == "sell" and target_px >= entry_px:
        return {"ok": False, "error": "ฝั่ง Sell: Target ต้องต่ำกว่าราคาเข้า"}

    be_px = round_set_tick(entry_px * 1.0034 if side == "buy" else entry_px * 0.9966, "up" if side == "buy" else "down")
    trail_1r = round_set_tick(entry_px + risk if side == "buy" else entry_px - risk)
    plan = {
        "symbol": symbol,
        "side": side,
        "entry": entry_px,
        "stop": stop_px,
        "target": target_px,
        "break_even_px": be_px,
        "trail_1r_trigger": trail_1r,
        "risk_distance": round(risk, 2),
        "reward_distance": round(abs(target_px - entry_px), 2),
        "rr": rr,
        "atr14": atr,
        "stop_rule": stop_rule,
        "stop_desc": stop_desc,
        "target_rule": target_rule,
        "created_bkk": datetime.now(BKK_TZ).strftime("%Y-%m-%d %H:%M:%S"),
    }
    write_json(data_dir() / "plan.json", plan)
    return {"ok": True, "plan": plan}


def translate_en_to_th(text: str) -> str:
    text = (text or "").strip()
    if not text:
        return ""
    lines = text.splitlines()
    chunks = []
    cur = []
    cur_len = 0
    for ln in lines:
        if cur_len + len(ln) + 1 > 1400 and cur:
            chunks.append("\n".join(cur))
            cur = [ln]
            cur_len = len(ln)
        else:
            cur.append(ln)
            cur_len += len(ln) + 1
    if cur:
        chunks.append("\n".join(cur))

    out = []
    for ch in chunks:
        url = (
            "https://translate.googleapis.com/translate_a/single?client=gtx&sl=en&tl=th&dt=t&q="
            + urllib.parse.quote(ch)
        )
        req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
        try:
            with urllib.request.urlopen(req, timeout=10) as resp:
                data = json.loads(resp.read().decode("utf-8"))
            out.append("".join(p[0] for p in (data[0] or []) if p and p[0]))
        except Exception:
            out.append(ch)
    return "\n".join(out)


def fetch_rss_news(query: str, hl: str = "en-US", gl: str = "US", ceid: str = "US:en", limit: int = 8) -> list[dict]:
    url = (
        "https://news.google.com/rss/search?q="
        + urllib.parse.quote(query)
        + f"&hl={hl}&gl={gl}&ceid={ceid}"
    )
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
    items = []
    try:
        with urllib.request.urlopen(req, timeout=10) as resp:
            root = ET.fromstring(resp.read())
        for el in root.findall("./channel/item")[:limit]:
            title = (el.findtext("title") or "").strip().splitlines()[0]
            link = (el.findtext("link") or "").strip()
            pub = (el.findtext("pubDate") or "").strip()
            src = (el.findtext("source") or "").strip()
            if title:
                items.append({"title": title, "link": link, "pubDate": pub, "source": src})
    except Exception:
        pass
    return items


def get_gold_news(include_summary: bool = True, auto_translate: bool = True) -> dict:
    th_items = fetch_rss_news(
        "หุ้นไทย OR SET Index OR กนง. OR ตลาดหลักทรัพย์ OR หุ้นเด่น",
        hl="th", gl="TH", ceid="TH:th", limit=10,
    )
    en_items = fetch_rss_news(
        "Thailand stock market OR SET index OR Bank of Thailand OR Baht",
        hl="en-US", gl="US", ceid="US:en", limit=6,
    )

    if auto_translate and en_items:
        joined = "\n".join(it["title"] for it in en_items)
        translated = translate_en_to_th(joined).splitlines()
        for i, it in enumerate(en_items):
            it["title_th"] = translated[i].strip() if i < len(translated) else it["title"]

    bull_kw = (
        "surge", "rally", "gain", "rise", "jump", "inflow", "upgrade", "rate cut",
        "พุ่ง", "บวก", "ฟื้นตัว", "ต่างชาติซื้อ", "ลดดอกเบี้ย", "กำไรโต", "ปันผล",
        "นิวไฮ", "ปรับขึ้น", "หนุนตลาด", "หุ้นเด่น",
    )
    bear_kw = (
        "drop", "fall", "plunge", "slide", "outflow", "downgrade", "selloff",
        "ร่วง", "ดิ่ง", "ปรับลด", "ต่างชาติขาย", "ขึ้นดอกเบี้ย", "ขาดทุน",
        "กดดันตลาด", "ย่อตัว", "หลุดแนวรับ",
    )

    all_titles = [x["title"] for x in th_items] + [x["title"] for x in en_items]
    bull_cnt = sum(1 for t in all_titles if any(k in t.lower() for k in bull_kw))
    bear_cnt = sum(1 for t in all_titles if any(k in t.lower() for k in bear_kw))

    if bull_cnt > bear_cnt + 1:
        sentiment = "เชิงบวกต่อหุ้นไทย (Bullish)"
        tone = "ok"
    elif bear_cnt > bull_cnt + 1:
        sentiment = "เชิงลบกดดัน SET (Bearish)"
        tone = "err"
    elif bull_cnt > 0 and bear_cnt > 0:
        sentiment = "ผสม / เลือกเล่นรายตัว (Mixed)"
        tone = "warn"
    else:
        sentiment = "กลาง / รอปัจจัยใหม่ (Neutral)"
        tone = "warn"

    summary = None
    if include_summary:
        bullets = []
        for it in th_items[:4]:
            bullets.append(f"[ข่าวหุ้นไทย] {it['title']}")
        for it in en_items[:2]:
            bullets.append(f"[ข่าวต่างประเทศ] {it.get('title_th') or it['title']}")
        caution = (
            "ช่วงมีข่าว กนง. / ดอกเบี้ย / งบไตรมาส หุ้นใหญ่มักผันผวนแรง ควรรอแท่งเทียนปิดยืนยันแนวรับ-ต้านและตั้ง Stop Loss เสมอ"
            if any(k in " ".join(all_titles).lower() for k in ("กนง", "ดอกเบี้ย", "bot", "fed", "gdp"))
            else "ติดตาม Fund Flow ต่างชาติ, ค่าเงิน USD/THB และแรงซื้อขายหุ้นใหญ่ SET50"
        )
        summary = {
            "sentiment": sentiment,
            "tone": tone,
            "bull_cnt": bull_cnt,
            "bear_cnt": bear_cnt,
            "bullets": bullets,
            "caution": caution,
        }

    return {
        "ok": True,
        "en_items": en_items,
        "th_items": th_items,
        "summary": summary,
        "updated_bkk": datetime.now(BKK_TZ).strftime("%H:%M:%S"),
    }



def run_gold_timemachine(params: dict) -> dict:
    plan = read_json_safe(data_dir() / "plan.json") or {}
    symbol = clean_symbol(params.get("symbol") or plan.get("symbol") or "PTT.BK")
    interval = params.get("interval") or "5m"
    if interval not in ("5m", "15m"):
        interval = "5m"

    side = (params.get("side") or plan.get("side") or "buy").lower()
    entry = float(params.get("entry") or plan.get("entry") or 0)
    stop = float(params.get("stop") or plan.get("stop") or 0)
    target = float(params.get("target") or plan.get("target") or 0)

    res = fetch_yahoo_chart(symbol, interval=interval, range_str="60d")
    if not res:
        return {"ok": False, "error": f"ไม่สามารถดึงข้อมูลย้อนหลัง 60 วันของ {symbol} ได้"}
    bars = parse_bars(res)
    if len(bars) < 100:
        return {"ok": False, "error": "ข้อมูลย้อนหลังไม่เพียงพอสำหรับการจำลอง"}

    if entry <= 0 or stop <= 0 or target <= 0:
        atr = compute_atr(bars, 14) or 10.0
        entry = bars[-1]["close"]
        stop = round(entry - 1.5 * atr, 2) if side == "buy" else round(entry + 1.5 * atr, 2)
        target = round(entry + 3.0 * atr, 2) if side == "buy" else round(entry - 3.0 * atr, 2)

    risk_dist = abs(entry - stop)
    reward_dist = abs(target - entry)
    if risk_dist <= 0:
        return {"ok": False, "error": "ระยะ Stop ต้องมากกว่า 0"}

    closes = np.array([b["close"] for b in bars], dtype=np.float64)
    rets = np.diff(closes) / closes[:-1]
    rets = rets[np.isfinite(rets)]

    n_sims = 10000
    horizon = 48 if interval == "5m" else 24  # 4h on 5m, 6h on 15m
    rng = np.random.default_rng(42)
    sampled_rets = rng.choice(rets, size=(n_sims, horizon), replace=True)
    paths = entry * np.cumprod(1.0 + sampled_rets, axis=1)
    paths = np.hstack([np.full((n_sims, 1), entry), paths])

    # Determine first hit
    if side == "buy":
        hit_t = paths >= target
        hit_s = paths <= stop
    else:
        hit_t = paths <= target
        hit_s = paths >= stop

    t_any = hit_t.any(axis=1)
    s_any = hit_s.any(axis=1)
    t_idx = np.where(t_any, np.argmax(hit_t, axis=1), horizon + 1)
    s_idx = np.where(s_any, np.argmax(hit_s, axis=1), horizon + 1)

    win_mask = (t_idx < s_idx) & t_any
    loss_mask = (s_idx < t_idx) & s_any
    timeout_mask = ~(win_mask | loss_mask)

    wins = int(win_mask.sum())
    losses = int(loss_mask.sum())
    timeouts = int(timeout_mask.sum())

    rr = reward_dist / risk_dist
    end_prices = paths[:, -1]
    timeout_r = ((end_prices - entry) / risk_dist) if side == "buy" else ((entry - end_prices) / risk_dist)

    r_outcomes = np.zeros(n_sims)
    r_outcomes[win_mask] = rr
    r_outcomes[loss_mask] = -1.0
    r_outcomes[timeout_mask] = timeout_r[timeout_mask]

    avg_r = float(np.mean(r_outcomes))
    win_pct = round(wins / n_sims * 100, 1)
    loss_pct = round(losses / n_sims * 100, 1)
    timeout_pct = round(timeouts / n_sims * 100, 1)

    # Fan chart percentiles
    p10 = np.percentile(paths, 10, axis=0).round(2).tolist()
    p25 = np.percentile(paths, 25, axis=0).round(2).tolist()
    p50 = np.percentile(paths, 50, axis=0).round(2).tolist()
    p75 = np.percentile(paths, 75, axis=0).round(2).tolist()
    p90 = np.percentile(paths, 90, axis=0).round(2).tolist()

    # Historical 60d replay (every non-overlapping horizon window)
    hist_wins = 0
    hist_losses = 0
    hist_total = 0
    step = max(12, horizon // 2)
    for start in range(0, len(bars) - horizon, step):
        e0 = bars[start]["close"]
        if side == "buy":
            tp = e0 * (1 + reward_dist / entry)
            sp = e0 * (1 - risk_dist / entry)
        else:
            tp = e0 * (1 - reward_dist / entry)
            sp = e0 * (1 + risk_dist / entry)
        outcome = None
        for k in range(start + 1, start + horizon + 1):
            hi = bars[k]["high"]
            lo = bars[k]["low"]
            if side == "buy":
                if lo <= sp:
                    outcome = "loss"
                    break
                if hi >= tp:
                    outcome = "win"
                    break
            else:
                if hi >= sp:
                    outcome = "loss"
                    break
                if lo <= tp:
                    outcome = "win"
                    break
        hist_total += 1
        if outcome == "win":
            hist_wins += 1
        elif outcome == "loss":
            hist_losses += 1

    if avg_r >= 0.25:
        verdict = "ได้เปรียบทางสถิติ (Positive Expectancy)"
        verdict_tone = "ok"
    elif avg_r >= 0.0:
        verdict = "ก้ำกึ่ง / พอเทรดได้ (Marginal)"
        verdict_tone = "warn"
    else:
        verdict = "เสียเปรียบทางสถิติ (Negative Expectancy — ควรปรับ R:R หรือ Stop)"
        verdict_tone = "err"

    tm_doc = {
        "ok": True,
        "symbol": symbol,
        "interval": interval,
        "side": side,
        "entry": round(entry, 2),
        "stop": round(stop, 2),
        "target": round(target, 2),
        "rr": round(rr, 2),
        "n_sims": n_sims,
        "horizon_bars": horizon,
        "bars_used": len(bars),
        "win_pct": win_pct,
        "loss_pct": loss_pct,
        "timeout_pct": timeout_pct,
        "avg_r": round(avg_r, 3),
        "verdict": verdict,
        "verdict_tone": verdict_tone,
        "historical": {
            "sessions": hist_total,
            "wins": hist_wins,
            "losses": hist_losses,
            "win_pct": round((hist_wins / hist_total) * 100, 1) if hist_total else 0.0,
        },
        "fan": {"p10": p10, "p25": p25, "p50": p50, "p75": p75, "p90": p90},
        "created_bkk": datetime.now(BKK_TZ).strftime("%Y-%m-%d %H:%M:%S"),
    }
    write_json(data_dir() / "timemachine.json", tm_doc)
    return tm_doc


def calculate_gold_sizing(params: dict) -> dict:
    cfg = read_json_safe(data_dir() / "config.json") or dict(DEFAULT_CONFIG)
    plan = read_json_safe(data_dir() / "plan.json") or {}

    mode = params.get("mode") or cfg.get("mode") or "set_board_lot"
    symbol = clean_symbol(params.get("symbol") or plan.get("symbol") or cfg.get("symbol") or "PTT.BK")
    entry = float(params.get("entry") or plan.get("entry") or 0)
    stop = float(params.get("stop") or plan.get("stop") or 0)
    target = float(params.get("target") or plan.get("target") or 0)

    if entry <= 0 or stop <= 0:
        return {"ok": False, "error": "กรุณาวางแผน Exit Plan (Entry/Stop) ก่อนคำนวณขนาดไม้"}

    risk_dist = abs(entry - stop)
    reward_dist = abs(target - entry) if target > 0 else risk_dist * 2.0
    if risk_dist <= 0:
        return {"ok": False, "error": "ระยะ Stop Loss ต้องมากกว่า 0"}

    budget = float(cfg.get("budget_thb", cfg.get("budget_usd", 100000)))
    buffer_pct = float(cfg.get("cash_buffer_pct", 10))
    usable_cash = budget * (1 - buffer_pct / 100.0)
    max_loss = float(cfg.get("max_loss_per_trade_thb", cfg.get("max_loss_per_trade_usd", 1000)))
    max_pos_thb = budget * (float(cfg.get("max_position_pct", 50)) / 100.0)
    max_order_thb = float(cfg.get("max_order_thb", cfg.get("max_order_usd", 50000)))

    if mode == "tfex_s50":
        # SET50 Futures: 200 THB per point, ~15,000 THB initial margin/contract
        mult = 200.0
        contracts = math.floor(max_loss / (risk_dist * mult))
        if contracts < 1:
            return {
                "ok": False,
                "error": f"ระยะ Stop กว้างเกินไป ({risk_dist:.2f} จุด = ฿{risk_dist*mult:,.0f}/สัญญา) สำหรับงบเสี่ยงสูงสุด ฿{max_loss:,.0f}/ไม้",
            }
        actual_risk = round(contracts * risk_dist * mult, 2)
        est_profit = round(contracts * reward_dist * mult, 2)
        order = {
            "ok": True,
            "mode": "tfex_s50",
            "mode_label": "TFEX SET50 Futures (200 บาท/จุด)",
            "symbol": symbol,
            "side": plan.get("side", "buy"),
            "entry": entry,
            "stop": stop,
            "target": target,
            "contracts": int(contracts),
            "shares": int(contracts),
            "risk_thb": actual_risk,
            "risk_usd": actual_risk,
            "est_profit_thb": est_profit,
            "order_value_thb": round(contracts * 15000.0, 2),
            "limiting_factor": f"Max Loss/ไม้ (฿{max_loss:,.0f})",
            "created_bkk": datetime.now(BKK_TZ).strftime("%Y-%m-%d %H:%M:%S"),
        }
    else:
        # SET Board Lot (1 Board Lot = 100 shares)
        by_loss = (math.floor(max_loss / risk_dist) // 100) * 100
        by_pos = (math.floor(max_pos_thb / entry) // 100) * 100
        by_order = (math.floor(max_order_thb / entry) // 100) * 100
        by_cash = (math.floor(usable_cash / entry) // 100) * 100
        shares = min(by_loss, by_pos, by_order, by_cash)
        if shares < 100:
            return {
                "ok": False,
                "error": f"ไม่สามารถซื้อขั้นต่ำ 1 Board Lot (100 หุ้น = ฿{entry*100:,.2f} | เสี่ยง ฿{risk_dist*100:,.2f}) ภายใต้งบ ฿{usable_cash:,.0f} หรือ Max Loss ฿{max_loss:,.0f} ได้",
            }
        if shares == by_loss:
            lim = f"Max Loss/ไม้ (฿{max_loss:,.0f})"
        elif shares == by_cash:
            lim = f"เงินสดหลังกัน Buffer ({buffer_pct:.0f}%)"
        elif shares == by_pos:
            lim = f"Position Cap ({cfg.get('max_position_pct', 50)}%)"
        else:
            lim = f"Max Order (฿{max_order_thb:,.0f})"
        board_lots = int(shares) // 100
        order_val = round(shares * entry, 2)
        risk_thb = round(shares * risk_dist, 2)
        est_profit = round(shares * reward_dist, 2)
        order = {
            "ok": True,
            "mode": "set_board_lot",
            "mode_label": "SET หุ้นไทย (Board Lot ทวีคูณ 100 หุ้น)",
            "symbol": symbol,
            "side": plan.get("side", "buy"),
            "entry": entry,
            "stop": stop,
            "target": target,
            "shares": int(shares),
            "board_lots": board_lots,
            "order_value_thb": order_val,
            "risk_thb": risk_thb,
            "risk_usd": risk_thb,
            "est_profit_thb": est_profit,
            "limiting_factor": lim,
            "created_bkk": datetime.now(BKK_TZ).strftime("%Y-%m-%d %H:%M:%S"),
        }

    write_json(data_dir() / "orders.json", order)
    return order


def run_risk_check(pre_order: bool = False) -> dict:
    cfg = read_json_safe(data_dir() / "config.json") or dict(DEFAULT_CONFIG)
    plan = read_json_safe(data_dir() / "plan.json")
    order = read_json_safe(data_dir() / "orders.json")
    journal = read_json_safe(data_dir() / "journal.json") or []
    clock = get_set_session_clock()

    if not isinstance(plan, dict) or not isinstance(order, dict):
        return {"ok": False, "verdict": "BLOCK", "error": "ยังไม่มี Exit Plan หรือ Board Lot Sizing — กรุณาคำนวณขนาดไม้ก่อน"}

    today_bkk = datetime.now(BKK_TZ).strftime("%Y-%m-%d")
    today_trades = [t for t in journal if t.get("date") == today_bkk]
    today_loss = sum(abs(float(t.get("pnl", 0))) for t in today_trades if float(t.get("pnl", 0)) < 0)

    checks = []
    passed = True

    has_stop = bool(plan.get("stop"))
    checks.append({
        "rule": "ต้องมี Stop Loss เสมอ",
        "ok": has_stop or not cfg.get("require_stop", True),
        "detail": f"Stop @ ฿{plan.get('stop')}" if has_stop else "ไม่พบ Stop Loss",
    })
    if cfg.get("require_stop", True) and not has_stop:
        passed = False

    risk_thb = float(order.get("risk_thb", order.get("risk_usd", 0)))
    max_loss_lim = float(cfg.get("max_loss_per_trade_thb", cfg.get("max_loss_per_trade_usd", 1000)))
    ok_loss = risk_thb <= max_loss_lim + 0.01
    checks.append({
        "rule": f"ขาดทุนต่อไม้ <= ฿{max_loss_lim:,.0f}",
        "ok": ok_loss,
        "detail": f"ความเสี่ยงไม้นี้ ฿{risk_thb:,.2f}",
    })
    if not ok_loss:
        passed = False

    rr = float(plan.get("rr", 0))
    min_rr = float(cfg.get("min_reward_risk", 1.5))
    ok_rr = rr >= min_rr
    checks.append({
        "rule": f"Reward:Risk >= {min_rr:.1f}R",
        "ok": ok_rr,
        "detail": f"แผนนี้ {rr:.2f}R",
    })
    if not ok_rr:
        passed = False

    max_daily = float(cfg.get("max_daily_loss_thb", cfg.get("max_daily_loss_usd", 3000)))
    ok_daily = (today_loss + risk_thb) <= max_daily + 0.01
    checks.append({
        "rule": f"ขาดทุนสะสมวันนี้ + ไม้นี้ <= ฿{max_daily:,.0f}",
        "ok": ok_daily,
        "detail": f"เสียแล้ว ฿{today_loss:,.0f} + ไม้นี้ ฿{risk_thb:,.0f} = ฿{today_loss + risk_thb:,.0f}",
    })
    if not ok_daily:
        passed = False

    max_trades = int(cfg.get("max_trades_per_day", 3))
    ok_cnt = len(today_trades) < max_trades
    checks.append({
        "rule": f"จำนวนไม้ต่อวัน < {max_trades} ไม้",
        "ok": ok_cnt,
        "detail": f"วันนี้เทรดไปแล้ว {len(today_trades)} ไม้",
    })
    if not ok_cnt:
        passed = False

    ok_sess = True if pre_order else (clock.get("session_code") in ("MORNING", "AFTERNOON"))
    checks.append({
        "rule": "โหมด Pre-Order (วางแผนตั้ง Limit ล่วงหน้าได้ 24 ชม.)" if pre_order else "อยู่ในเวลาทำการตลาด SET (10:00-12:30 / 14:30-16:30 น.)",
        "ok": ok_sess,
        "detail": "Pre-Order 24 ชม." if pre_order else clock.get("session", ""),
    })
    if not ok_sess:
        passed = False

    verdict = "PASS" if passed else "BLOCK"
    doc = {
        "ok": True,
        "verdict": verdict,
        "symbol": plan.get("symbol"),
        "checks": checks,
        "checked_bkk": datetime.now(BKK_TZ).strftime("%Y-%m-%d %H:%M:%S"),
    }
    write_json(data_dir() / "risk.json", doc)
    return doc


def compute_journal_stats(entries: list[dict]) -> dict:
    if not entries:
        return {
            "total_trades": 0, "wins": 0, "losses": 0, "win_rate": 0.0,
            "avg_r": 0.0, "profit_factor": 0.0, "total_pnl": 0.0,
            "equity_curve": [0.0], "by_session": [], "by_setup": [],
        }
    wins = [e for e in entries if float(e.get("pnl", 0)) > 0]
    losses = [e for e in entries if float(e.get("pnl", 0)) < 0]
    gross_win = sum(float(e.get("pnl", 0)) for e in wins)
    gross_loss = abs(sum(float(e.get("pnl", 0)) for e in losses))
    pf = round(gross_win / gross_loss, 2) if gross_loss > 0 else (99.9 if gross_win > 0 else 0.0)
    avg_r = round(sum(float(e.get("r_multiple", 0)) for e in entries) / len(entries), 2)
    total_pnl = round(sum(float(e.get("pnl", 0)) for e in entries), 2)
    eq = [0.0]
    cur = 0.0
    sess_map = {}
    setup_map = {}
    for e in entries:
        pnl = float(e.get("pnl", 0))
        cur += pnl
        eq.append(round(cur, 2))
        sk = str(e.get("session") or "Other")
        st = str(e.get("setup") or "Other")
        for mp, k in ((sess_map, sk), (setup_map, st)):
            if k not in mp:
                mp[k] = {"name": k, "trades": 0, "wins": 0, "pnl": 0.0}
            mp[k]["trades"] += 1
            if pnl > 0:
                mp[k]["wins"] += 1
            mp[k]["pnl"] = round(mp[k]["pnl"] + pnl, 2)

    def _finalize(mp):
        out = []
        for v in mp.values():
            v["win_rate"] = round((v["wins"] / v["trades"]) * 100, 1) if v["trades"] else 0.0
            out.append(v)
        out.sort(key=lambda x: x["pnl"], reverse=True)
        return out

    return {
        "total_trades": len(entries),
        "wins": len(wins),
        "losses": len(losses),
        "win_rate": round((len(wins) / len(entries)) * 100, 1),
        "avg_r": avg_r,
        "profit_factor": pf,
        "total_pnl": total_pnl,
        "equity_curve": eq,
        "by_session": _finalize(sess_map),
        "by_setup": _finalize(setup_map),
    }


def run_scorecard(symbol: str, interval: str = "5m") -> dict:
    macro = get_macro_overview()
    news = get_gold_news(include_summary=True, auto_translate=True)
    entry = check_entry_signal(symbol, setup="asia_breakout", interval=interval)
    cal = get_economic_calendar()
    intel = get_gold_intelligence(symbol)
    signal = get_action_signal(symbol, interval=interval)
    chart = get_chart_data(symbol, interval=interval)

    plan = read_json_safe(data_dir() / "plan.json")
    if isinstance(plan, dict) and plan.get("symbol") == symbol:
        tm = run_gold_timemachine({"symbol": symbol, "interval": interval})
    else:
        tm = run_gold_timemachine({"symbol": symbol, "interval": interval, "side": signal.get("rec_side", "buy")})

    score = 50
    checklist = []

    clock = macro.get("clock") or {}
    sess_ok = clock.get("session_code") in ("MORNING", "AFTERNOON")
    if sess_ok:
        score += 5
        checklist.append({"label": "ตลาด SET เปิดทำการ (เช้า/บ่าย)", "ok": True})
    else:
        score -= 10
        checklist.append({"label": f"{clock.get('session', 'นอกเวลาตลาด SET')} (ใช้วางแผนล่วงหน้า)", "ok": False})

    danger_30m = cal.get("has_danger_30m", False)
    if not danger_30m:
        score += 5
        checklist.append({"label": "ไม่มีข่าวเศรษฐกิจแรงใน 30 นาที", "ok": True})
    else:
        score -= 15
        checklist.append({"label": "มีข่าวเศรษฐกิจแรงใน 30 นาที!", "ok": False})

    regime = get_set_market_regime()
    if regime.get("regime") == "BULLISH":
        score += 10
        checklist.append({"label": f"สภาวะตลาด SET: {regime.get('regime_th')}", "ok": True})
    elif regime.get("regime") == "BEARISH":
        score -= 12
        checklist.append({"label": f"สภาวะตลาด SET: {regime.get('regime_th')} (ควรลดขนาดไม้)", "ok": False})

    if macro.get("macro_tone") == "ok":
        score += 12
        checklist.append({"label": "Macro (SET / USDTHB / S&P500) หนุนหุ้นไทย", "ok": True})
    elif macro.get("macro_tone") == "err":
        score -= 10
        checklist.append({"label": "Macro (บาทอ่อน / ต่างประเทศ) กดดัน SET", "ok": False})

    ind = chart.get("indicators") or {}
    tech_score = int(ind.get("score") or 0)
    score += max(-15, min(15, tech_score * 4))
    checklist.append({"label": f"เทคนิค: {ind.get('overall', '-')}", "ok": tech_score > 0})

    news_sum = news.get("summary") or {}
    if news_sum.get("tone") == "ok":
        score += 8
    elif news_sum.get("tone") == "err":
        score -= 8

    if entry.get("status") == "TRIGGERED":
        score += 12
        checklist.append({"label": "Entry Breakout ยืนยันแล้ว", "ok": True})
    else:
        checklist.append({"label": "Entry ยังรอทะลุกรอบ", "ok": False})

    if tm.get("ok") and float(tm.get("avg_r", 0)) > 0.10:
        score += 8
        checklist.append({"label": f"Time Machine บวก ({tm.get('avg_r')}R)", "ok": True})
    elif tm.get("ok") and float(tm.get("avg_r", 0)) < 0:
        score -= 8
        checklist.append({"label": f"Time Machine ลบ ({tm.get('avg_r')}R)", "ok": False})

    score = max(0, min(100, score))
    if score >= 75:
        verdict = "พร้อมเทรดสูง (High Conviction)"
        tone = "ok"
    elif score >= 55:
        verdict = "พอเทรดได้ / รอจังหวะคมๆ (Moderate)"
        tone = "warn"
    else:
        verdict = "ยังไม่ชัด / ควรทับมือรอ (Wait)"
        tone = "err"

    # Nearest Resistance & Support from key_levels
    lvls = intel.get("key_levels") or []
    nearest_res = next((l for l in lvls if l.get("diff", 0) > 0), None)
    nearest_sup = next((l for l in lvls if l.get("diff", 0) < 0), None)

    return {
        "ok": True,
        "symbol": symbol,
        "interval": interval,
        "score": score,
        "verdict": verdict,
        "tone": tone,
        "checklist": checklist,
        "signal": signal,
        "macro": macro,
        "calendar": {"has_danger_30m": danger_30m, "next_event": (cal.get("events") or [None])[0]},
        "indicators": ind,
        "intel": {
            "gold_silver_ratio": (intel.get("ratios") or {}).get("gold_silver_ratio"),
            "gs_note": (intel.get("ratios") or {}).get("gs_note"),
            "nearest_res": nearest_res,
            "nearest_sup": nearest_sup,
            "etf_flows": intel.get("etf_flows") or [],
        },
        "news_summary": news_sum,
        "entry": entry,
        "timemachine": tm,
        "checked_bkk": datetime.now(BKK_TZ).strftime("%H:%M:%S"),
    }


def get_gold_vault() -> dict:
    items = read_json_safe(data_dir() / "vault.json", [])
    if not isinstance(items, list):
        items = []
    set_q = fetch_quote_summary("^SET.BK")
    ptt_q = fetch_quote_summary("PTT.BK")
    thb_q = fetch_quote_summary("USDTHB=X")

    quote_cache = {"PTT.BK": ptt_q, "^SET.BK": set_q}
    total_cost_thb = 0.0
    total_val_thb = 0.0
    enriched = []
    for it in items:
        sym = clean_symbol(it.get("symbol") or it.get("unit_type") or "PTT.BK")
        if sym not in quote_cache:
            quote_cache[sym] = fetch_quote_summary(sym)
        cur_unit_thb = float((quote_cache[sym] or {}).get("price") or it.get("avg_cost") or 0)
        qty = float(it.get("qty") or 0)
        avg = float(it.get("avg_cost") or 0)
        cost_thb = qty * avg
        val_thb = round(qty * cur_unit_thb, 2)
        pnl_thb = round(val_thb - cost_thb, 2)
        pnl_pct = round((pnl_thb / cost_thb) * 100, 2) if cost_thb > 0 else 0.0
        total_cost_thb += cost_thb
        total_val_thb += val_thb
        enriched.append({
            **it,
            "symbol": sym,
            "cur_unit_thb": round(cur_unit_thb, 2),
            "val_thb": round(val_thb, 0),
            "cost_thb": round(cost_thb, 0),
            "pnl_thb": round(pnl_thb, 0),
            "pnl_pct": pnl_pct,
        })

    tot_pnl = round(total_val_thb - total_cost_thb, 0)
    tot_pct = round((tot_pnl / total_cost_thb) * 100, 2) if total_cost_thb > 0 else 0.0
    return {
        "ok": True,
        "rates": {
            "set_idx": set_q.get("price"),
            "ptt_thb": ptt_q.get("price"),
            "usdk_thb": thb_q.get("price"),
        },
        "items": enriched,
        "summary": {
            "total_cost_thb": int(round(total_cost_thb, 0)),
            "total_val_thb": int(round(total_val_thb, 0)),
            "total_pnl_thb": int(tot_pnl),
            "total_pnl_pct": tot_pct,
        },
    }


def simulate_gold_dca(monthly_thb: float = 5000.0, months: int = 24, symbol: str = "PTT.BK") -> dict:
    months = max(3, min(int(months), 60))
    monthly_thb = max(500.0, float(monthly_thb))
    sym = clean_symbol(symbol or "PTT.BK")
    res = fetch_yahoo_chart(sym, interval="1mo", range_str="5y")
    bars = parse_bars(res) if res else []
    if len(bars) < 4:
        return {"ok": False, "error": f"ไม่สามารถดึงข้อมูลรายเดือนย้อนหลังของ {sym} ได้"}

    slice_bars = bars[-months:]
    tot_inv = 0.0
    tot_shares = 0.0
    curve = []
    for b in slice_bars:
        ym = b["date_bkk"][:7]
        px = float(b["close"])
        tot_inv += monthly_thb
        tot_shares += monthly_thb / max(0.01, px)
        cur_val = tot_shares * px
        curve.append({
            "ym": ym,
            "invested": round(tot_inv, 0),
            "value": round(cur_val, 0),
            "px_baht": round(px, 2),
        })

    final_px = curve[-1]["px_baht"]
    final_val = round(tot_shares * final_px, 0)
    profit = round(final_val - tot_inv, 0)
    ret_pct = round((profit / tot_inv) * 100, 2) if tot_inv > 0 else 0.0
    return {
        "ok": True,
        "symbol": sym,
        "months_simulated": len(slice_bars),
        "monthly_thb": monthly_thb,
        "total_invested_thb": int(tot_inv),
        "total_baht_weight": round(tot_shares, 1),
        "avg_cost_per_baht": round(tot_inv / tot_shares, 2) if tot_shares > 0 else 0,
        "current_value_thb": int(final_val),
        "profit_thb": int(profit),
        "return_pct": ret_pct,
        "curve": curve,
    }


def search_gold_knowledge(query: str = "วิเคราะห์หุ้นไทย SET") -> dict:
    q = (query or "วิเคราะห์หุ้นไทย SET").strip()
    articles = fetch_rss_news(f"{q} หุ้นไทย SET", hl="th", gl="TH", ceid="TH:th", limit=8)
    yt_url = "https://www.youtube.com/results?search_query=" + urllib.parse.quote(f"{q} หุ้นไทย")
    gg_url = "https://www.google.com/search?q=" + urllib.parse.quote(f"{q} หุ้นไทย")
    return {
        "ok": True,
        "query": q,
        "articles": articles,
        "youtube_search_url": yt_url,
        "google_search_url": gg_url,
    }


def run_ai_gold_analyst(question: str, symbol: str = "PTT.BK", interval: str = "5m", history: list | None = None) -> dict:
    q = (question or f"วิเคราะห์หุ้น {symbol} ตอนนี้ควรเข้าซื้อหรือรอ?").strip()
    sig = get_action_signal(symbol, interval)
    macro = get_macro_overview()
    chart_cur = get_chart_data(symbol, interval)
    chart_1h = get_chart_data(symbol, "1h") if interval != "1h" else chart_cur
    chart_1d = get_chart_data(symbol, "1d") if interval != "1d" else chart_cur
    cal = get_economic_calendar()
    intel = get_gold_intelligence(symbol)
    news = get_gold_news(include_summary=True, auto_translate=False)
    cfg = read_json_safe(data_dir() / "config.json") or dict(DEFAULT_CONFIG)
    journal = read_json_safe(data_dir() / "journal.json", []) or []
    j_stats = compute_journal_stats(journal if isinstance(journal, list) else [])
    tm = read_json_safe(data_dir() / "timemachine.json") or {}

    ind = chart_cur.get("indicators") or {}
    ind_1h = chart_1h.get("indicators") or {}
    ind_1d = chart_1d.get("indicators") or {}
    sug = sig.get("suggested") or {}
    quotes = macro.get("quotes") or {}
    th_gold = None
    lvls = intel.get("key_levels") or []
    nearest_res = next((l for l in lvls if l.get("diff", 0) > 0), None)
    nearest_sup = next((l for l in lvls if l.get("diff", 0) < 0), None)
    news_sum = news.get("summary") or {}

    context_summary = {
        "time_bkk": datetime.now(BKK_TZ).strftime("%Y-%m-%d %H:%M น."),
        "symbol": symbol,
        "interval": interval,
        "price": sig.get("price"),
        "thai_gold_965_thb": th_gold,
        "session": (macro.get("clock") or {}).get("session"),
        "set_index": (quotes.get("^SET.BK") or {}).get("price"),
        "usd_thb": (quotes.get("USDTHB=X") or {}).get("price"),
        "sp500": (quotes.get("^GSPC") or {}).get("price"),
        "macro_bias": macro.get("macro_bias"),
        "action_signal": sig.get("action_th"),
        "suggested_plan": sug,
        "multi_timeframe": {
            interval: ind.get("overall"),
            "1h": ind_1h.get("overall"),
            "1d": ind_1d.get("overall"),
        },
        "indicators": [{k: it[k] for k in ("name", "level", "status")} for it in (ind.get("items") or [])],
        "key_levels": {"nearest_res": nearest_res, "nearest_sup": nearest_sup, "gold_silver_ratio": (intel.get("ratios") or {}).get("gold_silver_ratio")},
        "news_sentiment": news_sum.get("sentiment"),
        "news_bullets": news_sum.get("bullets", [])[:4],
        "danger_news_30m": cal.get("has_danger_30m"),
        "next_event": (cal.get("events") or [None])[0],
        "timemachine": {"win_pct": tm.get("win_pct"), "avg_r": tm.get("avg_r")} if tm.get("ok") else None,
        "user_risk_profile": cfg.get("risk_profile", "balanced"),
        "user_budget_usd": cfg.get("budget_usd", 5000),
        "user_max_loss_usd": cfg.get("max_loss_per_trade_usd", 50),
        "journal_stats": {k: j_stats[k] for k in ("total_trades", "win_rate", "avg_r", "profit_factor", "total_pnl")},
    }

    gemini_key = str(cfg.get("gemini_api_key") or os.environ.get("GEMINI_API_KEY") or "").strip()
    if gemini_key:
        try:
            hist_txt = ""
            if history:
                hist_txt = "\nประวัติสนทนาล่าสุด:\n" + "\n".join(f"- {h.get('role')}: {h.get('text')}" for h in history[-4:])
            prompt = (
                "คุณคือ SLOTH SET Analyst AI ผู้เชี่ยวชาญการเทรดหุ้นไทย (SET) ระดับสถาบัน ตอบเป็นภาษาไทยที่เป็นระบบ ชัดเจน ใช้ข้อมูลจริงด้านล่างนี้เท่านั้น ห้ามแต่งตัวเลขเอง (สกุลเงินบาท THB และ Board Lot ทวีคูณ 100 หุ้น):\n"
                f"ข้อมูลตลาดสด Multi-Timeframe: {json.dumps(context_summary, ensure_ascii=False)}\n"
                f"{hist_txt}\n\n"
                f"คำถามล่าสุดจากผู้ใช้: {q}"
            )
            url = f"https://generativelanguage.googleapis.com/v1beta/models/gemini-2.0-flash:generateContent?key={urllib.parse.quote(gemini_key)}"
            payload = json.dumps({"contents": [{"parts": [{"text": prompt}]}]}).encode("utf-8")
            req = urllib.request.Request(url, data=payload, headers={"Content-Type": "application/json"})
            with urllib.request.urlopen(req, timeout=20) as r:
                resp = json.loads(r.read().decode("utf-8"))
            txt = resp["candidates"][0]["content"]["parts"][0]["text"]
            return {"ok": True, "mode": "gemini", "answer": txt.strip(), "updated_bkk": datetime.now(BKK_TZ).strftime("%H:%M:%S")}
        except Exception:
            pass

    # Built-in Multi-TF Smart Analysis fallback
    res_txt = f"{nearest_res['name']} ({nearest_res['price']})" if nearest_res else "-"
    sup_txt = f"{nearest_sup['name']} ({nearest_sup['price']})" if nearest_sup else "-"
    lines = [
        f"🦥 บทวิเคราะห์ Multi-Timeframe หุ้นไทย ({symbol}) เวลา {context_summary['time_bkk']}",
        f"1) 🎯 สรุปสัญญาณตอนนี้: {sig.get('action_th')} (ราคา ฿{sig.get('price')})",
        f"2) 🧭 ภาพรวม 3 ไทม์เฟรม: [{interval}: {ind.get('overall')}] | [1h: {ind_1h.get('overall')}] | [1d: {ind_1d.get('overall')}]",
        f"3) 🌐 Macro & SET: {macro.get('macro_bias')} | SET {context_summary['set_index']} | USD/THB {context_summary['usd_thb']}",
        f"4) 📐 แนวรับ-ต้านสำคัญ: ต้านใกล้สุด {res_txt} | รับใกล้สุด {sup_txt} | เทียบ SET {context_summary['key_levels']['gold_silver_ratio']}%",
        f"5) 📰 ข่าว & ปฏิทิน: {news_sum.get('sentiment', '-')} | " + ("⚠️ มีข่าวเศรษฐกิจแรงใน 30 นาที!" if cal.get("has_danger_30m") else "ไม่มีข่าวแรงใน 30 นาที"),
        f"6) 🛡️ แผนเทรดตามความเสี่ยง ({cfg.get('risk_profile', 'balanced')}, Max Loss ฿{cfg.get('max_loss_per_trade_thb', 1000)}): Entry/Trigger {sug.get('trigger_hint')} | SL ฿{sug.get('stop')} | TP ฿{sug.get('target')} ({sug.get('rr')}R) | ขนาดไม้ {sug.get('size_text')}",
    ]
    if tm.get("ok"):
        lines.append(f"7) ⏳ Time Machine ล่าสุด: โอกาสถึง TP {tm.get('win_pct')}% | ค่าคาดหวัง {tm.get('avg_r')}R")
    if "journal" in q.lower() or "ผลงาน" in q or "พลาด" in q or "โค้ช" in q:
        lines.append(
            f"8) 📒 โค้ชรีวิว Trade Journal: เทรดแล้ว {j_stats['total_trades']} ไม้ | Win Rate {j_stats['win_rate']}% | Avg {j_stats['avg_r']}R | Profit Factor {j_stats['profit_factor']} | PnL ${j_stats['total_pnl']}"
        )
    lines.append("💡 หมายเหตุ: ใส่ Gemini API Key ในหน้า '👤 โปรไฟล์สมาชิก' เพื่อปลดล็อกการถาม-ตอบเชิงลึกแบบจำบทสนทนาด้วย Gemini AI")
    return {"ok": True, "mode": "builtin", "answer": "\n".join(lines), "updated_bkk": datetime.now(BKK_TZ).strftime("%H:%M:%S")}


def get_member_profile(user: str | None) -> dict:
    if not user:
        return {"ok": False, "error": "กรุณาเข้าสู่ระบบสมาชิกก่อนเพื่อดูโปรไฟล์ส่วนตัว"}
    users = read_json_safe(GOLD_DIR / "users.json", {}) or {}
    rec = users.get(user.lower()) or {}
    cfg = read_json_safe(data_dir() / "config.json") or dict(DEFAULT_CONFIG)
    journal = read_json_safe(data_dir() / "journal.json", []) or []
    vault = read_json_safe(data_dir() / "vault.json", []) or []
    return {
        "ok": True,
        "username": rec.get("username", user),
        "email": rec.get("email", "-"),
        "created_bkk": rec.get("created_bkk", "-"),
        "display_name": cfg.get("display_name") or rec.get("username", user),
        "preferred_style": cfg.get("preferred_style", "daytrade"),
        "risk_profile": cfg.get("risk_profile", "balanced"),
        "line_bound": bool(cfg.get("line_user_id")),
        "tg_bound": bool(cfg.get("telegram_chat_id")),
        "has_gemini_key": bool(cfg.get("gemini_api_key")),
        "journal_count": len(journal) if isinstance(journal, list) else 0,
        "vault_count": len(vault) if isinstance(vault, list) else 0,
    }


def run_strategy_backtest(strategy: str = "ema_cross", symbol: str = "PTT.BK", interval: str = "15m", rr: float = 2.0) -> dict:
    iv = interval if interval in ("15m", "1h") else "15m"
    res = fetch_yahoo_chart(symbol, interval=iv, range_str="60d")
    if not res:
        return {"ok": False, "error": "ไม่สามารถดึงข้อมูลย้อนหลัง 60 วันได้"}
    bars = parse_bars(res)
    if len(bars) < 60:
        return {"ok": False, "error": "ข้อมูลไม่เพียงพอสำหรับการทดสอบย้อนหลัง"}

    enriched, _ = compute_gold_indicators(bars)
    closes = np.array([b["close"] for b in enriched], dtype=np.float64)
    trs = np.maximum(
        np.array([b["high"] for b in enriched[1:]]) - np.array([b["low"] for b in enriched[1:]]),
        np.maximum(
            np.abs(np.array([b["high"] for b in enriched[1:]]) - closes[:-1]),
            np.abs(np.array([b["low"] for b in enriched[1:]]) - closes[:-1]),
        ),
    )

    trades = []
    i = 55
    while i < len(enriched) - 2:
        b = enriched[i]
        pb = enriched[i - 1]
        atr = float(np.mean(trs[max(0, i - 14):i])) if i >= 14 else 5.0
        atr = max(0.5, atr)
        signal_side = None

        if strategy == "ema_cross":
            if pb.get("ema20") and pb.get("ema50") and b.get("ema20") and b.get("ema50"):
                if pb["ema20"] <= pb["ema50"] and b["ema20"] > b["ema50"]:
                    signal_side = "buy"
                elif pb["ema20"] >= pb["ema50"] and b["ema20"] < b["ema50"]:
                    signal_side = "sell"
        elif strategy == "rsi_bounce":
            if pb.get("rsi14", 50) <= 32 and b.get("rsi14", 50) > 32:
                signal_side = "buy"
            elif pb.get("rsi14", 50) >= 68 and b.get("rsi14", 50) < 68:
                signal_side = "sell"
        else:  # asia_breakout / momentum breakout
            hi20 = max(x["high"] for x in enriched[i - 20:i])
            lo20 = min(x["low"] for x in enriched[i - 20:i])
            if b["close"] > hi20:
                signal_side = "buy"
            elif b["close"] < lo20:
                signal_side = "sell"

        if not signal_side:
            i += 1
            continue

        entry_px = b["close"]
        risk_d = atr * 1.5
        sl = entry_px - risk_d if signal_side == "buy" else entry_px + risk_d
        tp = entry_px + risk_d * rr if signal_side == "buy" else entry_px - risk_d * rr

        outcome_r = 0.0
        exit_idx = min(len(enriched) - 1, i + 32)
        for k in range(i + 1, min(len(enriched), i + 33)):
            hk, lk = enriched[k]["high"], enriched[k]["low"]
            if signal_side == "buy":
                if lk <= sl:
                    outcome_r = -1.0
                    exit_idx = k
                    break
                if hk >= tp:
                    outcome_r = rr
                    exit_idx = k
                    break
            else:
                if hk >= sl:
                    outcome_r = -1.0
                    exit_idx = k
                    break
                if lk <= tp:
                    outcome_r = rr
                    exit_idx = k
                    break
        if outcome_r == 0.0:
            ex_c = enriched[exit_idx]["close"]
            outcome_r = round(((ex_c - entry_px) / risk_d) if signal_side == "buy" else ((entry_px - ex_c) / risk_d), 2)

        trades.append(round(outcome_r, 2))
        i = exit_idx + 1

    if not trades:
        return {"ok": True, "strategy": strategy, "symbol": symbol, "interval": iv, "trades": 0, "win_rate": 0, "profit_factor": 0, "total_r": 0, "max_drawdown_r": 0, "equity_r": [0]}

    wins = sum(1 for r in trades if r > 0)
    gw = sum(r for r in trades if r > 0)
    gl = abs(sum(r for r in trades if r < 0))
    pf = round(gw / gl, 2) if gl > 0 else 99.9
    eq = [0.0]
    cur = 0.0
    peak = 0.0
    max_dd = 0.0
    for r in trades:
        cur = round(cur + r, 2)
        eq.append(cur)
        if cur > peak:
            peak = cur
        dd = round(peak - cur, 2)
        if dd > max_dd:
            max_dd = dd

    return {
        "ok": True,
        "strategy": strategy,
        "symbol": symbol,
        "interval": iv,
        "rr": rr,
        "trades": len(trades),
        "wins": wins,
        "losses": len(trades) - wins,
        "win_rate": round((wins / len(trades)) * 100, 1),
        "profit_factor": pf,
        "total_r": round(sum(trades), 2),
        "max_drawdown_r": max_dd,
        "equity_r": eq,
    }


def export_user_backup() -> dict:
    return {
        "app": "SLOTH Gold Trader",
        "exported_bkk": datetime.now(BKK_TZ).strftime("%Y-%m-%d %H:%M:%S"),
        "config": read_json_safe(data_dir() / "config.json"),
        "journal": read_json_safe(data_dir() / "journal.json", []),
        "vault": read_json_safe(data_dir() / "vault.json", []),
        "alerts": read_json_safe(data_dir() / "alerts.json", []),
        "plan": read_json_safe(data_dir() / "plan.json"),
    }


def restore_user_backup(data: dict) -> dict:
    if not isinstance(data, dict) or data.get("app") != "SLOTH Gold Trader":
        return {"ok": False, "error": "ไฟล์ Backup ไม่ถูกต้อง (ต้องเป็นไฟล์จาก SLOTH Gold Trader)"}
    restored = []
    for key, fname in [("config", "config.json"), ("journal", "journal.json"), ("vault", "vault.json"), ("alerts", "alerts.json"), ("plan", "plan.json")]:
        if data.get(key) is not None:
            write_json(data_dir() / fname, data[key])
            restored.append(key)
    return {"ok": True, "restored": restored}


def export_csv_bytes(kind: str) -> tuple[str, bytes]:
    import csv
    import io
    buf = io.StringIO()
    writer = csv.writer(buf)
    if kind == "vault":
        items = read_json_safe(data_dir() / "vault.json", []) or []
        writer.writerow(["ID", "Label", "UnitType", "Qty", "AvgCost", "Note"])
        for it in items:
            writer.writerow([it.get("id"), it.get("label"), it.get("unit_type"), it.get("qty"), it.get("avg_cost"), it.get("note", "")])
        fname = "sloth_gold_vault.csv"
    else:
        items = read_json_safe(data_dir() / "journal.json", []) or []
        writer.writerow(["Date", "Symbol", "Side", "Session", "Setup", "Qty", "Entry", "Exit", "R", "PnL", "Note"])
        for it in items:
            writer.writerow([it.get("date"), it.get("symbol"), it.get("side"), it.get("session"), it.get("setup"), it.get("qty"), it.get("entry"), it.get("exit"), it.get("r_multiple"), it.get("pnl"), it.get("note", "")])
        fname = "sloth_trade_journal.csv"
    return fname, ("\ufeff" + buf.getvalue()).encode("utf-8")


def get_global_comparison() -> dict:
    assets = [("^SET.BK", "🇹🇭 SET Index (^SET.BK)"), ("PTT.BK", "⛽ PTT.BK"), ("DELTA.BK", "⚡ DELTA.BK"), ("^GSPC", "📈 หุ้นสหรัฐฯ (S&P 500)"), ("BTC-USD", "₿ Bitcoin (BTC)")]
    rows = []
    series = {}
    spy_px = None
    gc_px = None

    for sym, label in assets:
        r = fetch_yahoo_chart(sym, interval="1d", range_str="1y")
        bars = parse_bars(r) if r else []
        if len(bars) < 22:
            continue
        cur = bars[-1]["close"]
        if sym == "^SET.BK":
            gc_px = cur
        if sym == "^GSPC":
            spy_px = cur

        def pct_ago(idx_back):
            ref = bars[-min(len(bars), idx_back)]["close"]
            return round(((cur - ref) / ref) * 100, 2) if ref else 0.0

        rows.append({
            "symbol": sym,
            "label": label,
            "price": round(cur, 2),
            "r1m": pct_ago(22),
            "r3m": pct_ago(64),
            "r6m": pct_ago(126),
            "r1y": pct_ago(len(bars)),
        })
        step = max(1, len(bars) // 60)
        sampled = bars[::step]
        base = sampled[0]["close"] or 1.0
        series[sym] = [round((b["close"] / base) * 100, 2) for b in sampled]

    gs_spy = round(gc_px / spy_px, 2) if (gc_px and spy_px) else None
    return {
        "ok": True,
        "rows": rows,
        "series": series,
        "gold_spy_ratio": gs_spy,
        "updated_bkk": datetime.now(BKK_TZ).strftime("%H:%M:%S"),
    }



class Handler(BaseHTTPRequestHandler):
    def log_message(self, format: str, *args) -> None:
        pass

    def send_json(self, payload: dict, status: int = 200, set_cookie: str | None = None) -> None:
        body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        if set_cookie:
            self.send_header("Set-Cookie", set_cookie)
        self.end_headers()
        self.wfile.write(body)

    def _bind_user_context(self) -> tuple[str | None, str]:
        user = verify_session(self.headers.get("Cookie"))
        if user:
            ACTIVE_DATA_DIR.set(GOLD_DIR / "users" / user)
            return user, "member"
        ACTIVE_DATA_DIR.set(GOLD_DIR / "users" / "guest")
        return None, "guest"

    def read_body_json(self) -> dict:
        length = int(self.headers.get("Content-Length", "0"))
        if length <= 0:
            return {}
        raw = self.rfile.read(length).decode("utf-8")
        return json.loads(raw)

    def do_GET(self) -> None:
        user, mode = self._bind_user_context()
        parsed = urlparse(self.path)
        if parsed.path in ("/game", "/game/"):
            html = (WEBAPP_DIR / "game.html").read_bytes()
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(html)))
            self.end_headers()
            self.wfile.write(html)
            return

        if parsed.path in ("/", "/index.html"):
            html = (WEBAPP_DIR / "index.html").read_bytes()
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(html)))
            self.end_headers()
            self.wfile.write(html)
            return

        if parsed.path in ("/sloth-gold-bg.svg", "/sloth-set-bg.svg"):
            svg_file = WEBAPP_DIR / "sloth-set-bg.svg"
            if svg_file.exists():
                svg_bytes = svg_file.read_bytes()
            else:
                svg_bytes = (
                    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 120 120">'
                    '<rect width="120" height="120" rx="24" fill="#0e1422"/>'
                    '<text x="60" y="76" font-size="64" text-anchor="middle">🦥</text>'
                    '</svg>'
                ).encode("utf-8")
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "image/svg+xml; charset=utf-8")
            self.send_header("Content-Length", str(len(svg_bytes)))
            self.end_headers()
            self.wfile.write(svg_bytes)
            return

        if parsed.path == "/manifest.json":
            manifest = {
                "name": "SLOTH SET Trader — ศูนย์ควบคุมเทรดหุ้นไทย",
                "short_name": "SLOTH SET",
                "description": "ระบบวิเคราะห์และวางแผนเทรดหุ้นไทย (SET) พร้อมพอร์ตเดโม่และ AI โค้ช",
                "start_url": "/",
                "display": "standalone",
                "background_color": "#02070c",
                "theme_color": "#10b981",
                "icons": [{"src": "/sloth-set-bg.svg", "sizes": "any", "type": "image/svg+xml", "purpose": "any maskable"}],
            }
            self.send_json(manifest)
            return

        if parsed.path == "/sw.js":
            sw_js = b"self.addEventListener('install', () => self.skipWaiting());\nself.addEventListener('activate', (e) => e.waitUntil(self.clients.claim()));\nself.addEventListener('fetch', () => {});\n"
            self.send_response(200)
            self.send_header("Content-Type", "application/javascript; charset=utf-8")
            self.send_header("Content-Length", str(len(sw_js)))
            self.end_headers()
            self.wfile.write(sw_js)
            return

        if parsed.path == "/api/auth/me":
            self.send_json({"ok": True, "user": user, "mode": mode})
            return

        if parsed.path == "/api/state":
            journal = read_json_safe(data_dir() / "journal.json", [])
            if not isinstance(journal, list):
                journal = []
            cfg = read_json_safe(data_dir() / "config.json") or dict(DEFAULT_CONFIG)
            self.send_json({
                "ok": True,
                "auth": {"user": user, "mode": mode},
                "storage_mode": get_storage_mode(),
                "workspace": str(WORKSPACE),
                "clock": get_gold_session_clock(),
                "config": cfg,
                "entry": read_json_safe(data_dir() / "entry.json"),
                "plan": read_json_safe(data_dir() / "plan.json"),
                "timemachine": read_json_safe(data_dir() / "timemachine.json"),
                "orders": read_json_safe(data_dir() / "orders.json"),
                "risk": read_json_safe(data_dir() / "risk.json"),
                "alerts": read_json_safe(data_dir() / "alerts.json", []),
                "custom_watchlist": read_json_safe(data_dir() / "watchlist.json", []),
                "journal": journal,
                "journal_stats": compute_journal_stats(journal),
            })
            return

        if parsed.path == "/api/macro":
            self.send_json(get_macro_overview())
            return

        if parsed.path == "/api/chart":
            qs = parse_qs(parsed.query)
            sym = clean_symbol((qs.get("symbol") or ["PTT.BK"])[0])
            iv = (qs.get("interval") or ["5m"])[0]
            self.send_json(get_chart_data(sym, iv))
            return

        if parsed.path == "/api/news":
            qs = parse_qs(parsed.query)
            auto_tr = (qs.get("translate") or ["1"])[0] != "0"
            self.send_json(get_gold_news(include_summary=True, auto_translate=auto_tr))
            return

        if parsed.path == "/api/calendar":
            qs = parse_qs(parsed.query)
            countries = (qs.get("countries") or ["USD,CNY,EUR"])[0]
            cfg = read_json_safe(data_dir() / "config.json") or dict(DEFAULT_CONFIG)
            mins = int((qs.get("minutes") or [cfg.get("news_alert_minutes", 30)])[0])
            self.send_json(get_economic_calendar(countries, mins))
            return

        if parsed.path == "/api/broker/ticket":
            self.send_json(build_broker_ticket())
            return

        if parsed.path == "/api/gold/intelligence":
            qs = parse_qs(parsed.query)
            sym = clean_symbol((qs.get("symbol") or ["PTT.BK"])[0])
            self.send_json(get_gold_intelligence(sym))
            return

        if parsed.path == "/api/set/scanner":
            qs = parse_qs(parsed.query)
            grp = (qs.get("group") or ["all"])[0]
            self.send_json(get_set_watchlist_scanner(grp))
            return

        if parsed.path == "/api/set/sectors":
            self.send_json(get_set_sector_rotation())
            return

        if parsed.path == "/api/set/breadth":
            self.send_json(get_set_market_breadth())
            return

        if parsed.path == "/api/set/top10-signals":
            qs = parse_qs(parsed.query)
            iv = (qs.get("interval") or ["15m"])[0]
            self.send_json(get_set_10_signals(iv))
            return

        if parsed.path == "/api/settrade/config":
            self.send_json(get_settrade_config())
            return

        if parsed.path == "/api/settrade/preview":
            self.send_json(build_settrade_api_preview())
            return

        if parsed.path == "/api/mtf":
            qs = parse_qs(parsed.query)
            sym = clean_symbol((qs.get("symbol") or ["PTT.BK"])[0])
            self.send_json(get_mtf_confluence(sym))
            return

        if parsed.path == "/api/edge-heatmap":
            qs = parse_qs(parsed.query)
            sym = clean_symbol((qs.get("symbol") or ["PTT.BK"])[0])
            self.send_json(get_gold_edge_heatmap(sym))
            return

        if parsed.path == "/api/correlation":
            qs = parse_qs(parsed.query)
            sym = clean_symbol((qs.get("symbol") or ["PTT.BK"])[0])
            self.send_json(get_gold_correlation_matrix(sym))
            return

        if parsed.path == "/api/dashboard":
            qs = parse_qs(parsed.query)
            sym = clean_symbol((qs.get("symbol") or ["PTT.BK"])[0])
            iv = (qs.get("interval") or ["5m"])[0]
            self.send_json(get_executive_dashboard(sym, iv))
            return

        if parsed.path == "/api/demo-portfolio":
            self.send_json(get_demo_portfolio())
            return

        if parsed.path == "/manifest.json":
            manifest = {
                "name": "SLOTH Gold Trader",
                "short_name": "SLOTH Gold",
                "start_url": "/",
                "display": "standalone",
                "background_color": "#070a12",
                "theme_color": "#f59e0b",
                "icons": [
                    {"src": "/sloth-bg.png", "sizes": "512x512", "type": "image/png"}
                ],
            }
            self.send_json(manifest)
            return

        if parsed.path == "/api/tv-webhooks":
            self.send_json(get_tv_webhooks())
            return

        if parsed.path == "/api/briefing/config":
            self.send_json(get_briefing_config())
            return

        if parsed.path == "/api/journal/review":
            self.send_json(get_journal_review())
            return

        if parsed.path == "/api/journal/export.csv":
            data = export_journal_csv_bytes()
            self.send_response(200)
            self.send_header("Content-Type", "text/csv; charset=utf-8")
            self.send_header("Content-Disposition", 'attachment; filename="sloth_set_journal.csv"')
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return

        if parsed.path == "/api/signal":
            qs = parse_qs(parsed.query)
            sym = clean_symbol((qs.get("symbol") or ["PTT.BK"])[0])
            iv = (qs.get("interval") or ["5m"])[0]
            self.send_json(get_action_signal(sym, iv))
            return

        if parsed.path == "/api/vault":
            self.send_json(get_gold_vault())
            return

        if parsed.path == "/api/compare":
            self.send_json(get_global_comparison())
            return

        if parsed.path == "/api/knowledge/search":
            qs = parse_qs(parsed.query)
            q = (qs.get("q") or ["วิเคราะห์ทองคำ"])[0]
            self.send_json(search_gold_knowledge(q))
            return

        if parsed.path == "/api/member/profile":
            self.send_json(get_member_profile(user), status=200 if user else 401)
            return

        if parsed.path == "/api/export/csv":
            qs = parse_qs(parsed.query)
            kind = (qs.get("kind") or ["journal"])[0]
            fname, csv_bytes = export_csv_bytes(kind)
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "text/csv; charset=utf-8")
            self.send_header("Content-Disposition", f'attachment; filename="{fname}"')
            self.send_header("Content-Length", str(len(csv_bytes)))
            self.end_headers()
            self.wfile.write(csv_bytes)
            return

        if parsed.path == "/api/member/backup":
            bdata = json.dumps(export_user_backup(), indent=2, ensure_ascii=False).encode("utf-8")
            fname = f"sloth_backup_{user or 'guest'}.json"
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Disposition", f'attachment; filename="{fname}"')
            self.send_header("Content-Length", str(len(bdata)))
            self.end_headers()
            self.wfile.write(bdata)
            return

        self.send_json({"error": "Not found"}, status=404)

    def do_POST(self) -> None:
        user, mode = self._bind_user_context()
        parsed = urlparse(self.path)
        try:
            body = self.read_body_json()
        except Exception as exc:
            self.send_json({"ok": False, "error": f"Invalid JSON: {exc}"}, status=400)
            return

        if parsed.path == "/api/line/webhook":
            self.send_json(handle_line_webhook(body))
            return

        if parsed.path == "/api/telegram/webhook":
            self.send_json(handle_telegram_webhook(body))
            return

        if parsed.path == "/api/auth/register":
            res = register_user(body.get("username", ""), body.get("email", ""), body.get("password", ""))
            if not res.get("ok"):
                self.send_json(res, status=400)
                return
            tok = sign_session(res["user"])
            cookie = f"sloth_session={tok}; Path=/; Max-Age=604800; HttpOnly; SameSite=Lax"
            self.send_json(
                {"ok": True, "user": res["user"], "email": res["email"], "recovery_code": res["recovery_code"], "mode": "member"},
                set_cookie=cookie,
            )
            return

        if parsed.path == "/api/auth/forgot":
            res = request_password_reset(body.get("identifier", ""))
            self.send_json(res, status=200 if res.get("ok") else 400)
            return

        if parsed.path == "/api/auth/reset":
            res = reset_password_with_code(
                body.get("identifier", ""),
                body.get("method", "otp"),
                body.get("code", ""),
                body.get("new_password", ""),
            )
            self.send_json(res, status=200 if res.get("ok") else 400)
            return

        if parsed.path == "/api/auth/login":
            res = authenticate_user(body.get("username", ""), body.get("password", ""))
            if not res.get("ok"):
                self.send_json(res, status=401)
                return
            tok = sign_session(res["user"])
            cookie = f"sloth_session={tok}; Path=/; Max-Age=604800; HttpOnly; SameSite=Lax"
            self.send_json({"ok": True, "user": res["user"], "mode": "member"}, set_cookie=cookie)
            return

        if parsed.path == "/api/auth/logout":
            cookie = "sloth_session=; Path=/; Max-Age=0; HttpOnly; SameSite=Lax"
            self.send_json({"ok": True, "user": None, "mode": "guest"}, set_cookie=cookie)
            return

        if parsed.path == "/api/config":
            cfg = read_json_safe(data_dir() / "config.json") or dict(DEFAULT_CONFIG)
            allowed = set(DEFAULT_CONFIG.keys())
            for k, v in body.items():
                if k in allowed:
                    cfg[k] = v
            write_json(data_dir() / "config.json", cfg)
            self.send_json({"ok": True, "config": cfg})
            return

        if parsed.path == "/api/entry/check":
            sym = clean_symbol(body.get("symbol") or "PTT.BK")
            setup = str(body.get("setup") or "asia_breakout")
            iv = str(body.get("interval") or "5m")
            side = str(body.get("side") or "auto")
            lvl = float(body["level"]) if body.get("level") not in (None, "") else None
            res = check_entry_signal(sym, setup=setup, interval=iv, level=lvl, side=side)
            if res.get("status") == "TRIGGERED" and body.get("notify"):
                send_external_notifications(f"🚨 Gold Entry TRIGGERED ({res['symbol']}): {res['side'].upper()} @ {res['entry']} | {res['message']}")
            self.send_json(res)
            return

        if parsed.path == "/api/exit/plan":
            self.send_json(build_exit_plan(body))
            return

        if parsed.path == "/api/alerts/add":
            alerts = read_json_safe(data_dir() / "alerts.json", [])
            if not isinstance(alerts, list):
                alerts = []
            mode = body.get("mode", "custom")
            if mode == "from_plan":
                plan = read_json_safe(data_dir() / "plan.json")
                if not isinstance(plan, dict):
                    self.send_json({"ok": False, "error": "ยังไม่มี Exit Plan สำหรับสร้าง Alert"}, status=400)
                    return
                sym = plan["symbol"]
                now_id = int(time.time() * 1000)
                alerts.append({"id": now_id, "symbol": sym, "type": "target", "value": plan["target"], "triggered": False, "note": f"Target {plan['target']}"})
                alerts.append({"id": now_id + 1, "symbol": sym, "type": "stop", "value": plan["stop"], "triggered": False, "note": f"Stop {plan['stop']}"})
                write_json(data_dir() / "alerts.json", alerts)
                self.send_json({"ok": True, "alerts": alerts})
                return

            sym = clean_symbol(body.get("symbol") or "PTT.BK")
            rtype = body.get("rule_type", "above")
            val = float(body.get("value") or 0)
            alerts.append({
                "id": int(time.time() * 1000),
                "symbol": sym,
                "type": rtype,
                "value": val,
                "triggered": False,
                "note": f"{sym} {rtype} {val}",
            })
            write_json(data_dir() / "alerts.json", alerts)
            self.send_json({"ok": True, "alerts": alerts})
            return

        if parsed.path == "/api/alerts/check":
            alerts = read_json_safe(data_dir() / "alerts.json", [])
            if not isinstance(alerts, list):
                alerts = []
            syms = sorted({a["symbol"] for a in alerts if not a.get("triggered")})
            quotes = {s: fetch_quote_summary(s) for s in syms}
            newly_triggered = []
            for a in alerts:
                if a.get("triggered"):
                    continue
                q = quotes.get(a["symbol"]) or {}
                px = q.get("price")
                if px is None:
                    continue
                hit = False
                if a["type"] in ("above", "target") and px >= float(a["value"]):
                    hit = True
                elif a["type"] in ("below", "stop") and px <= float(a["value"]):
                    hit = True
                if hit:
                    a["triggered"] = True
                    a["hit_price"] = px
                    a["hit_bkk"] = datetime.now(BKK_TZ).strftime("%H:%M:%S")
                    newly_triggered.append(a)
            write_json(data_dir() / "alerts.json", alerts)
            if newly_triggered:
                msg = "🔔 Gold Price Alert:\n" + "\n".join(f"- {a['note']} (ราคา {a['hit_price']})" for a in newly_triggered)
                send_external_notifications(msg)
            self.send_json({"ok": True, "alerts": alerts, "newly_triggered": newly_triggered, "quotes": quotes})
            return

        if parsed.path == "/api/notify/test":
            res = send_external_notifications("✅ ทดสอบการแจ้งเตือนจาก SLOTH Gold Trader (LINE / Telegram / Discord)")
            self.send_json({"ok": True, "results": res})
            return

        if parsed.path == "/api/notify/signal":
            sym = clean_symbol(body.get("symbol") or "PTT.BK")
            iv = str(body.get("interval") or "5m")
            sig = get_action_signal(sym, iv)
            if not sig.get("ok"):
                self.send_json(sig, status=400)
                return
            sug = sig["suggested"]
            msg = (
                f"🦥 SLOTH Gold Trader ({sig['symbol']} • {sig['interval']})\n"
                f"สัญญาณ: {sig['action_th']}\n"
                f"ราคา: {sig['price']} | Trigger: {sug['trigger_hint']}\n"
                f"SL: {sug['stop']} | TP ({sug['rr']}R): {sug['target']}\n"
                f"ขนาดไม้แนะนำ: {sug['size_text']}\n"
                f"เวลา: {sig['updated_bkk']} น."
            )
            res = send_external_notifications(msg)
            self.send_json({"ok": True, "results": res, "message": msg})
            return

        if parsed.path == "/api/alerts/reset":
            write_json(data_dir() / "alerts.json", [])
            self.send_json({"ok": True, "alerts": []})
            return

        if parsed.path == "/api/timemachine/run":
            self.send_json(run_gold_timemachine(body))
            return

        if parsed.path == "/api/compound-sim":
            self.send_json(simulate_compound_and_streaks(body))
            return

        if parsed.path == "/api/demo-portfolio/trade":
            self.send_json(demo_portfolio_trade(body))
            return

        if parsed.path == "/api/demo-portfolio/close":
            self.send_json(demo_portfolio_close(body))
            return

        if parsed.path == "/api/demo-portfolio/reset":
            self.send_json(demo_portfolio_reset(body))
            return

        if parsed.path == "/api/tv-backtest":
            self.send_json(run_tv_strategy_backtest(body))
            return

        if parsed.path == "/api/walk-forward":
            self.send_json(run_walk_forward_backtest(body))
            return

        if parsed.path == "/api/settrade/config":
            self.send_json(save_settrade_config(body))
            return

        if parsed.path == "/api/webhook/tradingview":
            qs = parse_qs(parsed.query)
            qtok = (qs.get("token") or [""])[0]
            self.send_json(receive_tv_webhook(body, qtok))
            return

        if parsed.path == "/api/briefing/config":
            self.send_json(save_briefing_config(body))
            return

        if parsed.path == "/api/briefing/send-now":
            slot = str(body.get("slot") or "สรุปตลาดหุ้นไทย SET ทันที")
            self.send_json(send_briefing_now(slot))
            return

        if parsed.path == "/api/watchlist/add":
            sym = clean_symbol(body.get("symbol") or "")
            wl = read_json_safe(data_dir() / "watchlist.json", [])
            if not isinstance(wl, list):
                wl = []
            if sym and sym not in wl:
                wl.append(sym)
                write_json(data_dir() / "watchlist.json", wl[-30:])
            self.send_json({"ok": True, "custom_watchlist": wl})
            return

        if parsed.path == "/api/watchlist/remove":
            sym = clean_symbol(body.get("symbol") or "")
            wl = read_json_safe(data_dir() / "watchlist.json", [])
            if not isinstance(wl, list):
                wl = []
            wl = [x for x in wl if x != sym]
            write_json(data_dir() / "watchlist.json", wl)
            self.send_json({"ok": True, "custom_watchlist": wl})
            return

        if parsed.path == "/api/budget/size":
            self.send_json(calculate_gold_sizing(body))
            return

        if parsed.path == "/api/risk/check":
            self.send_json(run_risk_check(bool(body.get("pre_order", False))))
            return

        if parsed.path == "/api/scorecard":
            sym = clean_symbol(body.get("symbol") or "PTT.BK")
            iv = str(body.get("interval") or "5m")
            self.send_json(run_scorecard(sym, interval=iv))
            return

        if parsed.path == "/api/journal/add":
            entries = read_json_safe(data_dir() / "journal.json", [])
            if not isinstance(entries, list):
                entries = []
            sym = clean_symbol(body.get("symbol") or "PTT.BK")
            entry_px = float(body.get("entry") or 0)
            exit_px = float(body.get("exit") or 0)
            qty = float(body.get("qty") or 0.01)
            side = (body.get("side") or "buy").lower()
            pnl = body.get("pnl")
            if pnl in (None, ""):
                mult = 1.0
                pnl = ((exit_px - entry_px) * qty * mult) if side == "buy" else ((entry_px - exit_px) * qty * mult)
            else:
                pnl = float(pnl)
            item = {
                "id": int(time.time() * 1000),
                "date": body.get("date") or datetime.now(BKK_TZ).strftime("%Y-%m-%d"),
                "symbol": sym,
                "side": side,
                "session": str(body.get("session") or "London/NY"),
                "setup": str(body.get("setup") or "Asia Breakout")[:40],
                "qty": qty,
                "entry": round(entry_px, 2),
                "exit": round(exit_px, 2),
                "r_multiple": round(float(body.get("r_multiple") or 0), 2),
                "pnl": round(float(pnl), 2),
                "note": str(body.get("note") or "")[:300],
            }
            entries.append(item)
            write_json(data_dir() / "journal.json", entries)
            self.send_json({"ok": True, "item": item, "stats": compute_journal_stats(entries)})
            return

        if parsed.path == "/api/journal/delete":
            entries = read_json_safe(data_dir() / "journal.json", [])
            if not isinstance(entries, list):
                entries = []
            del_id = body.get("id")
            entries = [e for e in entries if e.get("id") != del_id]
            write_json(data_dir() / "journal.json", entries)
            self.send_json({"ok": True, "stats": compute_journal_stats(entries)})
            return

        if parsed.path == "/api/vault/add":
            items = read_json_safe(data_dir() / "vault.json", [])
            if not isinstance(items, list):
                items = []
            items.append({
                "id": int(time.time() * 1000),
                "label": str(body.get("label") or "ทองคำแท่ง 96.5%")[:50],
                "unit_type": str(body.get("unit_type") or "thai_965"),
                "qty": float(body.get("qty") or 0),
                "avg_cost": float(body.get("avg_cost") or 0),
                "note": str(body.get("note") or "")[:120],
            })
            write_json(data_dir() / "vault.json", items)
            self.send_json(get_gold_vault())
            return

        if parsed.path == "/api/vault/delete":
            items = read_json_safe(data_dir() / "vault.json", [])
            if not isinstance(items, list):
                items = []
            del_id = body.get("id")
            items = [e for e in items if e.get("id") != del_id]
            write_json(data_dir() / "vault.json", items)
            self.send_json(get_gold_vault())
            return

        if parsed.path == "/api/dca/simulate":
            m_thb = float(body.get("monthly_thb") or 5000)
            mos = int(body.get("months") or 24)
            self.send_json(simulate_gold_dca(m_thb, mos))
            return

        if parsed.path == "/api/ai/analyze":
            sym = clean_symbol(body.get("symbol") or "PTT.BK")
            iv = str(body.get("interval") or "5m")
            q = str(body.get("question") or "")
            hist = body.get("history") if isinstance(body.get("history"), list) else None
            self.send_json(run_ai_gold_analyst(q, sym, iv, hist))
            return

        if parsed.path == "/api/member/profile":
            if not user:
                self.send_json({"ok": False, "error": "กรุณาเข้าสู่ระบบก่อน"}, status=401)
                return
            cfg = read_json_safe(data_dir() / "config.json") or dict(DEFAULT_CONFIG)
            if "display_name" in body:
                cfg["display_name"] = str(body["display_name"])[:40]
            if "preferred_style" in body:
                cfg["preferred_style"] = str(body["preferred_style"])[:20]
            if body.get("gemini_api_key"):
                cfg["gemini_api_key"] = str(body["gemini_api_key"]).strip()
            write_json(data_dir() / "config.json", cfg)
            self.send_json(get_member_profile(user))
            return

        if parsed.path == "/api/member/change-password":
            if not user:
                self.send_json({"ok": False, "error": "กรุณาเข้าสู่ระบบก่อน"}, status=401)
                return
            auth_chk = authenticate_user(user, body.get("old_password", ""))
            if not auth_chk.get("ok"):
                self.send_json({"ok": False, "error": "รหัสผ่านเดิมไม่ถูกต้อง"}, status=400)
                return
            new_pw = str(body.get("new_password") or "")
            if len(new_pw) < 6:
                self.send_json({"ok": False, "error": "รหัสผ่านใหม่ต้องมีอย่างน้อย 6 ตัวอักษร"}, status=400)
                return
            users_path = GOLD_DIR / "users.json"
            users = read_json_safe(users_path, {}) or {}
            rec = users.get(user.lower())
            if rec:
                salt = secrets.token_hex(16)
                rec["salt"] = salt
                rec["password_hash"] = _hash_password(new_pw, salt)
                write_json(users_path, users)
            self.send_json({"ok": True, "message": "เปลี่ยนรหัสผ่านเรียบร้อยแล้ว"})
            return

        if parsed.path == "/api/member/recovery-regen":
            if not user:
                self.send_json({"ok": False, "error": "กรุณาเข้าสู่ระบบก่อน"}, status=401)
                return
            users_path = GOLD_DIR / "users.json"
            users = read_json_safe(users_path, {}) or {}
            rec = users.get(user.lower())
            if not rec:
                self.send_json({"ok": False, "error": "ไม่พบบัญชี"}, status=404)
                return
            new_code = f"SLOTH-{secrets.token_hex(2).upper()}-{secrets.token_hex(2).upper()}"
            rec["recovery_hash"] = _sha256(new_code)
            write_json(users_path, users)
            self.send_json({"ok": True, "recovery_code": new_code})
            return

        if parsed.path == "/api/backtest":
            strat = str(body.get("strategy") or "ema_cross")
            sym = clean_symbol(body.get("symbol") or "PTT.BK")
            iv = str(body.get("interval") or "15m")
            rr = float(body.get("rr") or 2.0)
            self.send_json(run_strategy_backtest(strat, sym, iv, rr))
            return

        if parsed.path == "/api/member/restore":
            res = restore_user_backup(body)
            self.send_json(res, status=200 if res.get("ok") else 400)
            return

        self.send_json({"error": "Not found"}, status=404)


def _run_smart_watcher_tick() -> None:
    users_root = GOLD_DIR / "users"
    if not users_root.exists():
        return
    # Collect user dirs that have at least one notification target & smart_alerts_enabled
    targets = []
    for udir in users_root.iterdir():
        if not udir.is_dir():
            continue
        cfg = read_json_safe(udir / "config.json") or dict(DEFAULT_CONFIG)
        if not cfg.get("smart_alerts_enabled", True):
            continue
        has_chan = bool(
            ((cfg.get("line_channel_token") or _get_shared_line_token()) and cfg.get("line_user_id"))
            or ((cfg.get("telegram_bot_token") or _get_shared_tg_token()) and cfg.get("telegram_chat_id"))
            or cfg.get("discord_webhook_url")
        )
        if has_chan:
            targets.append((udir, cfg))
    if not targets:
        return

    # Fetch shared market data once per tick
    clock = get_gold_session_clock()
    if clock.get("session_code") == "CLOSED":
        return  # Skip spam during rollover 04:00-07:00 BKK

    cal = get_economic_calendar()
    sig_gc = get_action_signal("PTT.BK", "5m")
    quotes_cache = {}

    for udir, cfg in targets:
        token = ACTIVE_DATA_DIR.set(udir)
        try:
            state_path = udir / "notify_state.json"
            nstate = read_json_safe(state_path, {})
            if not isinstance(nstate, dict):
                nstate = {}
            now_ts = int(time.time())
            changed = False

            # 1. Price Alerts (once per alert)
            alerts = read_json_safe(udir / "alerts.json", [])
            if isinstance(alerts, list) and alerts:
                newly_hit = []
                for a in alerts:
                    if a.get("triggered"):
                        continue
                    s = a.get("symbol", "PTT.BK")
                    if s not in quotes_cache:
                        quotes_cache[s] = fetch_quote_summary(s)
                    px = (quotes_cache[s] or {}).get("price")
                    if px is None:
                        continue
                    hit = (a["type"] in ("above", "target") and px >= float(a["value"])) or (
                        a["type"] in ("below", "stop") and px <= float(a["value"])
                    )
                    if hit:
                        a["triggered"] = True
                        a["hit_price"] = px
                        a["hit_bkk"] = datetime.now(BKK_TZ).strftime("%H:%M:%S")
                        newly_hit.append(a)
                if newly_hit:
                    write_json(udir / "alerts.json", alerts)
                    msg = "🎯 SLOTH Price Alert:\n" + "\n".join(f"- {a['note']} (ราคา {a['hit_price']})" for a in newly_hit)
                    send_external_notifications(msg)

            # 2. High-impact USD News warning (configurable 15/30/60 mins, once per event)
            alert_mins = int(cfg.get("news_alert_minutes") or 30)
            alerted_ev = set(nstate.get("alerted_events") or [])
            for ev in cal.get("events") or []:
                if ev.get("country") == "USD" and ev.get("impact") == "High" and 0 <= int(ev.get("diff_min", 999)) <= alert_mins:
                    ekey = f"{ev.get('title')}|{ev.get('time_bkk')}"
                    if ekey not in alerted_ev:
                        alerted_ev.add(ekey)
                        changed = True
                        send_external_notifications(
                            f"🚨 เตือนข่าวแรงใน {ev.get('diff_min')} นาที!\n{ev.get('title')} ({ev.get('time_bkk')})\nคาดการณ์: {ev.get('forecast')} | เดิม: {ev.get('previous')}"
                        )
            if changed:
                nstate["alerted_events"] = list(alerted_ev)[-30:]

            # 3. Session Breakout (London/NY only, once per cycle+direction)
            if clock.get("session_code") in ("MORNING", "AFTERNOON"):
                entry = check_entry_signal("PTT.BK", setup="asia_breakout", interval="5m")
                if entry.get("status") == "TRIGGERED":
                    cycle = (entry.get("sessions") or {}).get("cycle_date_bkk", datetime.now(BKK_TZ).strftime("%Y-%m-%d"))
                    bkey = f"{cycle}_{entry.get('side')}"
                    if bkey != nstate.get("last_breakout_key"):
                        nstate["last_breakout_key"] = bkey
                        changed = True
                        send_external_notifications(
                            f"🚀 SLOTH Session Breakout (PTT.BK)\nฝั่ง: {entry.get('side', '').upper()} @ {entry.get('entry')}\n{entry.get('message')}"
                        )

            # 4. High-Conviction Signal / Direction Flip with 60-min Cooldown
            if sig_gc.get("ok") and sig_gc.get("action") in ("BUY", "SELL"):
                act = sig_gc["action"]
                last_act = nstate.get("last_signal_action")
                last_ts = int(nstate.get("last_signal_ts") or 0)
                if act != last_act or (now_ts - last_ts >= 3600):
                    nstate["last_signal_action"] = act
                    nstate["last_signal_ts"] = now_ts
                    changed = True
                    sug = sig_gc["suggested"]
                    send_external_notifications(
                        f"⚡ SLOTH สัญญาณฟันธง: {sig_gc['action_th']}\nราคา: {sig_gc['price']} | SL: {sug['stop']} | TP: {sug['target']}\nขนาดไม้แนะนำ: {sug['size_text']}"
                    )

            if changed:
                write_json(state_path, nstate)
        except Exception:
            pass
        finally:
            ACTIVE_DATA_DIR.reset(token)


_BRIEFING_SENT_DATES: set[str] = set()


def _check_daily_briefing_tick() -> None:
    now = datetime.now(BKK_TZ)
    hhmm = now.strftime("%H:%M")
    today = now.strftime("%Y-%m-%d")
    cfg = read_json_safe(GOLD_DIR / "config.json") or {}
    slots = []
    if cfg.get("briefing_morning_enabled"):
        slots.append(("Morning 08:30", str(cfg.get("briefing_morning_time") or "08:30")))
    if cfg.get("briefing_ny_enabled"):
        slots.append(("NY Open 19:00", str(cfg.get("briefing_ny_time") or "19:00")))
    for name, target_hm in slots:
        key = f"{today}:{name}"
        if hhmm == target_hm and key not in _BRIEFING_SENT_DATES:
            _BRIEFING_SENT_DATES.add(key)
            send_briefing_now(name)


def start_smart_watcher_thread() -> None:
    def _loop():
        time.sleep(15)
        while True:
            try:
                _run_smart_watcher_tick()
                _check_daily_briefing_tick()
            except Exception:
                pass
            time.sleep(60)

    t = threading.Thread(target=_loop, daemon=True, name="sloth-smart-watcher")
    t.start()


if __name__ == "__main__":
    WORKSPACE.mkdir(parents=True, exist_ok=True)
    GOLD_DIR.mkdir(parents=True, exist_ok=True)
    start_smart_watcher_thread()
    server = ThreadingHTTPServer((HOST, PORT), Handler)
    print(f"SLOTH SET Trader Control Center running at http://{HOST}:{PORT}", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
