from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler
from urllib.parse import urlparse, parse_qs, unquote, urlencode
from urllib.request import Request, urlopen
from datetime import datetime, date
from threading import Thread, Lock
from pathlib import Path
from python_multipart.multipart import MultipartParser, parse_options_header
import hashlib
import hmac
import json
import mimetypes
import os
import re
import secrets
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import time
import uuid
import asyncio

from aiortc import RTCPeerConnection, RTCSessionDescription, RTCConfiguration, RTCIceServer
from aiortc.contrib.media import MediaRelay


# ============================================================
# КОНФИГУРАЦИЯ
# ============================================================

try:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    sys.stdin.reconfigure(encoding="utf-8", errors="replace")
except Exception:
    pass

HOST = "0.0.0.0"
PORT = 8765

BASE_DIR = Path(__file__).resolve().parent
DATA_DIR = BASE_DIR / "akk"
UPLOAD_DIR = DATA_DIR / "uploads"
AVATAR_DIR = UPLOAD_DIR / "avatars"
FILE_DIR = UPLOAD_DIR / "files"
QUARANTINE_DIR = UPLOAD_DIR / "quarantine"

DB_PATH = DATA_DIR / "dimanet.db"

CLAMSCAN = Path(r"C:\Program Files\ClamAV\clamscan.exe")
CLAM_DB = Path(r"C:\ProgramData\ClamAV")

MAX_FILE_BYTES = 2 * 1024**3 - 1
MAX_REQUEST_BYTES = MAX_FILE_BYTES + 1024 * 1024

DAILY_FILE_LIMIT = 20
DAILY_AVATAR_LIMIT = 10

LOGIN_LIMIT = 10
LOGIN_WINDOW = 10 * 60

REGISTER_LIMIT = 5
REGISTER_WINDOW = 60 * 60

USERNAME_RE = re.compile(r"^[A-Za-z0-9_]{3,24}$")

# Metered Open Relay (optional).
# Keep the credential-scoped API key in the SERVER environment only.
# Example:
# DIMANET_METERED_HOST="yourappname.metered.live"
# DIMANET_METERED_API_KEY="..."
METERED_HOST = os.environ.get("DIMANET_METERED_HOST", "").strip()
METERED_API_KEY = os.environ.get("DIMANET_METERED_API_KEY", "").strip()

# Optional manual TURN fallback (kept for compatibility).
TURN_URLS = [x.strip() for x in os.environ.get("DIMANET_TURN_URLS", "").split(",") if x.strip()]
TURN_USERNAME = os.environ.get("DIMANET_TURN_USERNAME", "").strip()
TURN_PASSWORD = os.environ.get("DIMANET_TURN_PASSWORD", "").strip()

_metered_cache_lock = Lock()
_metered_cache = {"servers": None, "expires": 0.0}


def _fetch_metered_ice_servers():
    """Fetch Metered ICE servers on the backend; never expose the API key to HTML."""
    if not METERED_HOST or not METERED_API_KEY:
        return None

    host = METERED_HOST.removeprefix("https://").removeprefix("http://").strip("/")
    if not host or "/" in host or any(ch.isspace() for ch in host):
        raise ValueError("Неверно задан DIMANET_METERED_HOST.")

    query = urlencode({"apiKey": METERED_API_KEY})
    url = f"https://{host}/api/v1/turn/credentials?{query}"
    request = Request(url, headers={"Accept": "application/json", "User-Agent": "DimaNet/1.0"})

    with urlopen(request, timeout=8) as response:
        if response.status != 200:
            raise RuntimeError(f"Metered вернул HTTP {response.status}.")
        payload = json.loads(response.read(256 * 1024).decode("utf-8"))

    if not isinstance(payload, list) or not payload:
        raise RuntimeError("Metered вернул пустой или неправильный список ICE-серверов.")

    valid = []
    for item in payload:
        if not isinstance(item, dict):
            continue
        urls = item.get("urls")
        if not urls or not isinstance(urls, (str, list)):
            continue
        entry = {"urls": urls}
        if item.get("username"):
            entry["username"] = str(item["username"])
        if item.get("credential"):
            entry["credential"] = str(item["credential"])
        valid.append(entry)

    if not any(
        ("turn:" in (u if isinstance(u, str) else " ".join(u)))
        or ("turns:" in (u if isinstance(u, str) else " ".join(u)))
        for entry in valid
        for u in [entry["urls"]]
    ):
        raise RuntimeError("В ответе Metered нет TURN-серверов.")

    return valid


def voice_ice_servers():
    # Cache for five minutes so normal calls do not wait on Metered every time.
    now = time.time()
    with _metered_cache_lock:
        cached = _metered_cache["servers"]
        if cached and now < _metered_cache["expires"]:
            return [dict(x) for x in cached]

    try:
        fresh = _fetch_metered_ice_servers()
        if fresh:
            with _metered_cache_lock:
                _metered_cache["servers"] = fresh
                _metered_cache["expires"] = time.time() + 300
            print(f"Metered TURN: загружено ICE-записей: {len(fresh)}.", flush=True)
            return [dict(x) for x in fresh]
    except Exception as e:
        print("Metered TURN: не удалось обновить ICE-настройки:", e, flush=True)
        with _metered_cache_lock:
            cached = _metered_cache["servers"]
            if cached:
                return [dict(x) for x in cached]

    # Fallback keeps local/STUN operation available if Metered is not configured.
    servers = [{"urls": "stun:stun.l.google.com:19302"}]
    if TURN_URLS and TURN_USERNAME and TURN_PASSWORD:
        servers.append({
            "urls": TURN_URLS,
            "username": TURN_USERNAME,
            "credential": TURN_PASSWORD
        })
    return servers

db_lock = Lock()
rate_lock = Lock()
rate_data = {}

# DimaNet Voice: server-mediated audio relay (no browser-to-browser media path).
call_lock = Lock()
voice_calls = {}
voice_relay = MediaRelay()
rtc_loop = asyncio.new_event_loop()

def _run_rtc_loop():
    asyncio.set_event_loop(rtc_loop)
    rtc_loop.run_forever()

Thread(target=_run_rtc_loop, daemon=True, name="DimaNet-Voice-Loop").start()

def run_rtc(coro, timeout=35):
    future = asyncio.run_coroutine_threadsafe(coro, rtc_loop)
    return future.result(timeout=timeout)


for folder in (
    DATA_DIR,
    UPLOAD_DIR,
    AVATAR_DIR,
    FILE_DIR,
    QUARANTINE_DIR
):
    folder.mkdir(parents=True, exist_ok=True)


# ============================================================
# HTML И ИНТЕРФЕЙС
# ============================================================

HTML = r"""<!doctype html>
<html lang="ru">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>DimaNet Messenger</title>
<style>
*{box-sizing:border-box}
body{margin:0;background:#f4f6f5;color:#202923;font:15px Arial,sans-serif}
button,input,textarea{font:inherit}
button{cursor:pointer;border:0;border-radius:10px;padding:11px 15px}
.green{background:#239b61;color:white;font-weight:700}
.plain{background:#edf1ee;color:#25332b}
.danger{background:#fff0f0;color:#c83232;font-weight:700;border:1px solid #f1d5d5}
.danger:hover{background:#ffe4e4}
input,textarea{width:100%;padding:12px;border:1px solid #d9e1dc;border-radius:10px;background:white;outline:none}
input:focus,textarea:focus{border-color:#35a873}
.auth{max-width:420px;margin:8vh auto;padding:28px;background:white;border:1px solid #e4e9e5;border-radius:18px;box-shadow:0 12px 40px #1c392014}
.brand{font-size:25px;font-weight:800;margin-bottom:8px}
.brand span{color:#239b61}
.muted{color:#77847c;font-size:13px}
.auth h2{margin:22px 0 16px}
.field{margin:12px 0}
.field label{display:block;font-size:13px;color:#69766e;margin-bottom:6px}
.auth-actions{display:flex;gap:10px;margin-top:18px}
.auth-actions button{flex:1}
#app{display:none;height:100dvh;max-width:1150px;margin:auto;background:white;border-left:1px solid #e7ece8;border-right:1px solid #e7ece8}
.sidebar{width:310px;border-right:1px solid #e7ece8;display:flex;flex-direction:column;min-width:0}
.top{padding:18px;border-bottom:1px solid #edf0ed;display:flex;justify-content:space-between;align-items:center}
.logo{font-size:20px;font-weight:800}
.logo span{color:#239b61}
.me{padding:14px 18px;display:flex;gap:11px;align-items:center;border-bottom:1px solid #edf0ed}
.avatar{width:42px;height:42px;border-radius:50%;background:#111;color:white;display:grid;place-items:center;font-size:23px;overflow:hidden;flex:none}
.avatar img{width:100%;height:100%;object-fit:cover}
.meinfo{min-width:0;flex:1}
.meinfo b{display:block;overflow:hidden;text-overflow:ellipsis}
.search{padding:12px}
.contacts{overflow:auto;flex:1}
.contact{padding:13px 16px;display:flex;gap:10px;align-items:center;cursor:pointer;border-bottom:1px solid #f0f2f0}
.contact:hover,.contact.active{background:#eff8f2}
.contact .meta{min-width:0}
.contact b{display:block}
.contact small{color:#7b877f}
.main{flex:1;min-width:0;display:flex;flex-direction:column}
.chathead{padding:16px 20px;border-bottom:1px solid #edf0ed;display:flex;align-items:center;gap:12px}
.chatbody{flex:1;overflow:auto;padding:20px;display:flex;flex-direction:column;gap:10px;background:#fbfcfb}
.bubble{max-width:min(75%,600px);padding:10px 13px;border-radius:14px;background:#edf1ee;align-self:flex-start;overflow-wrap:anywhere;white-space:pre-wrap}
.bubble.mine{background:#e2f5e9;align-self:flex-end}
.bubble small{display:block;color:#718077;font-size:11px;margin-top:6px}
.bubble img{max-width:100%;max-height:300px;border-radius:9px;display:block}
.bubble a{color:#167a4a}
.msg-actions{display:flex;gap:6px;justify-content:flex-end;margin-top:8px;flex-wrap:wrap}
.msg-actions button{padding:5px 9px;font-size:12px;background:#fff;color:#46534b;border:1px solid #dce5df}
.composer{padding:14px;border-top:1px solid #edf0ed;display:flex;gap:9px;align-items:center}
.composer textarea{height:46px;resize:none}
.empty{margin:auto;color:#829087;text-align:center;padding:20px}
.tools{display:flex;gap:7px}
.tools button{padding:10px;background:#edf1ee}
.hidden{display:none!important}
.mobileback{display:none}
.progress{font-size:12px;color:#718077;padding:0 14px 8px}
#callWindow{position:fixed;inset:0;z-index:9999;background:#050607;color:#fff;display:none;align-items:center;justify-content:center;padding:24px}
#callWindow.visible{display:flex}
.call-panel{width:min(100%,440px);min-height:min(680px,88dvh);display:flex;flex-direction:column;align-items:center;justify-content:center;text-align:center;gap:16px}
.call-caption{font-size:14px;color:#a3a3a3;letter-spacing:.08em;text-transform:uppercase}
.call-avatar{width:148px;height:148px;border-radius:50%;background:#202326;color:#fff;font-size:54px;display:grid;place-items:center;overflow:hidden;border:3px solid #333;box-shadow:0 0 50px #ffffff12}
.call-avatar img{width:100%;height:100%;object-fit:cover}
.call-person{font-size:27px;font-weight:700;max-width:90%;overflow-wrap:anywhere}
.call-nick{font-size:16px;color:#aaa;margin-top:-10px}
.call-state{font-size:15px;color:#b8b8b8;min-height:22px}
.call-actions{display:flex;align-items:center;justify-content:center;gap:28px;margin-top:28px}
.call-action{width:68px;height:68px;border-radius:50%;display:grid;place-items:center;font-size:25px;color:#fff;background:#303338;padding:0}
.call-action span{font-size:12px;position:absolute;transform:translateY(49px);white-space:nowrap;color:#ddd}
.call-action.hangup{background:#df3447}
.call-action.accept{background:#21a366}
.call-action.muted{background:#b57a24}
.call-incoming-actions{display:flex;gap:22px;margin-top:20px}
.call-incoming-actions .call-action{width:64px;height:64px}
.call-panel{position:relative;width:100%;height:100%;min-height:100%;max-width:none;z-index:1}
.call-video-remote{position:absolute;inset:0;width:100%;height:100%;object-fit:contain;background:#050607;display:none}
.call-video-local-wrap{position:absolute;right:18px;bottom:110px;width:min(26vw,190px);aspect-ratio:4/3;background:#202326;border:2px solid #777;border-radius:14px;z-index:3;display:none;overflow:hidden}
.call-video-local{display:block;width:100%;height:100%;object-fit:cover}
.call-camera-switch{position:absolute;top:7px;left:7px;width:34px;height:34px;border:0;border-radius:9px;background:#111c;color:#fff;font-size:19px;display:grid;place-items:center;z-index:2;cursor:pointer;backdrop-filter:blur(5px)}
.call-camera-switch:disabled{opacity:.55;cursor:wait}
.call-panel.video-active #callAvatar,.call-panel.video-active #callPerson,.call-panel.video-active #callNick{display:none}
.call-panel.video-active{justify-content:flex-end;padding-bottom:28px}
.call-panel.video-active .call-caption{position:absolute;top:10px;left:0;right:0;z-index:2}
.call-panel.video-active .call-state{z-index:2;text-shadow:0 1px 5px #000}
.call-panel.video-active .call-actions{z-index:4;background:#111a;padding:10px 18px;border-radius:40px}
#cameraCallButton{background:#315c8d}
#cameraCallButton.camera-on{background:#239b61}
@media(max-width:700px){
.call-video-local-wrap{right:12px;bottom:115px;width:112px}
#app{height:100dvh}
.sidebar{width:100%;border:0}
.main{display:none}
.sidebar.chatopen{display:none}
.main.chatopen{display:flex}
.mobileback{display:inline-block}
}
</style>
</head>
<body>

<section id="auth" class="auth">
<div class="brand">DIMA<span>NET</span></div>
<div class="muted">Мессенджер в локальной сети и через интернет</div>

<div id="loginForm">
<h2>Вход</h2>
<div class="field">
<label>Никнейм</label>
<input id="loginNick" placeholder="например dima123" autocomplete="username">
</div>
<div class="field">
<label>Пароль</label>
<input id="loginPass" type="password" autocomplete="current-password">
</div>
<div class="auth-actions">
<button class="green" onclick="login()">Войти</button>
<button class="plain" onclick="showRegister()">Регистрация</button>
</div>
</div>

<div id="registerForm" class="hidden">
<h2>Создать аккаунт</h2>
<div class="field">
<label>Никнейм (латиница, цифры, _)</label>
<input id="regNick" placeholder="dima123" maxlength="24">
</div>
<div class="field">
<label>Пароль (минимум 8 символов)</label>
<input id="regPass" type="password" maxlength="128">
</div>
<div class="field">
<label>Повторите пароль</label>
<input id="regPass2" type="password" maxlength="128">
</div>
<div class="field">
<label>Имя, которое увидят контакты</label>
<input id="regName" placeholder="Дима" maxlength="40">
</div>
<div class="auth-actions">
<button class="plain" onclick="showLogin()">Назад</button>
<button class="green" onclick="register()">Создать аккаунт</button>
</div>
</div>
<p class="muted" id="authError"></p>
</section>

<div id="app">
<aside class="sidebar" id="sidebar">
<div class="top">
<div class="logo">DIMA<span>NET</span></div>
<button class="plain" onclick="openSettings()">⚙</button>
</div>

<div class="me">
<div class="avatar" id="myAvatar">?</div>
<div class="meinfo">
<b id="myName"></b>
<small id="myNick" class="muted"></small>
</div>
</div>

<div class="search">
<input id="contactSearch" placeholder="Найти по нику">
<button class="green" style="width:100%;margin-top:8px" onclick="addContact()">Добавить контакт</button>
</div>

<div class="contacts" id="contacts">
<div class="empty">Пока нет контактов</div>
</div>
</aside>

<main class="main" id="main">
<div class="chathead">
<button class="plain mobileback" onclick="backContacts()">←</button>
<div class="avatar" id="peerAvatar">?</div>
<div style="flex:1;min-width:0">
<b id="peerName">Выберите контакт</b>
<div class="muted" id="peerNick"></div>
<div class="muted" id="callStatus"></div>
</div>
<button class="green" id="callButton" onclick="toggleVoiceCall()" disabled>☎ Позвонить</button>
</div>

<div class="chatbody" id="chat">
<div class="empty">Добавьте контакт, чтобы начать переписку</div>
</div>

<div class="progress" id="uploadInfo"></div>
<div class="composer">
<div class="tools">
<button title="Прикрепить файл" onclick="document.getElementById('filePick').click()">＋</button>
</div>
<input id="filePick" type="file" class="hidden" onchange="uploadFile()">
<textarea id="messageText" placeholder="Сообщение..." disabled></textarea>
<button class="green" onclick="sendText()">➤</button>
</div>
</main>
</div>

<div id="settings" class="auth hidden">
<div class="brand">Настройки</div>
<div class="field">
<label>Ваш никнейм</label>
<input id="settingsNick" readonly>
</div>
<div class="field">
<label>Отображаемое имя</label>
<input id="settingsName" maxlength="40">
</div>
<div class="field">
<label>Аватарка</label>
<input id="avatarPick" type="file" accept="image/png,image/jpeg,image/gif,image/webp">
</div>

<div class="auth-actions">
<button class="plain" onclick="closeSettings()">Назад</button>
<button class="green" onclick="saveSettings()">Сохранить</button>
</div>

<div style="margin-top:22px;padding-top:18px;border-top:1px solid #edf0ed">
<button class="danger" style="width:100%" onclick="logout()">
Выйти из аккаунта
</button>
</div>

<p class="muted" id="settingsInfo"></p>
</div>

<div id="callWindow" aria-live="polite">
 <div class="call-panel" id="callPanel">
  <video id="remoteCallVideo" class="call-video-remote" autoplay playsinline></video>
  <div class="call-video-local-wrap" id="localCallVideoWrap">
   <video id="localCallVideo" class="call-video-local" autoplay muted playsinline></video>
   <button class="call-camera-switch" id="switchCallCameraButton" onclick="switchCallCamera()" title="Переключить камеру" aria-label="Переключить камеру">🔄</button>
  </div>
  <div class="call-caption" id="callCaption">DimaNet · Звонок</div>
  <div class="call-avatar" id="callAvatar">?</div>
  <div class="call-person" id="callPerson">Собеседник</div>
  <div class="call-nick" id="callNick">@nickname</div>
  <div class="call-state" id="callWindowStatus">Подключаемся…</div>
  <div class="call-actions" id="activeCallActions">
   <button class="call-action" id="muteCallButton" onclick="toggleCallMute()" title="Выключить микрофон">🎙️<span>Микрофон</span></button>
   <button class="call-action" id="cameraCallButton" onclick="toggleCallCamera()" title="Включить камеру">📷<span>Камера</span></button>
   <button class="call-action hangup" onclick="endVoiceCall()" title="Завершить звонок">☎<span>Сбросить</span></button>
  </div>
  <div class="call-incoming-actions hidden" id="incomingCallActions">
   <button class="call-action hangup" onclick="declineIncomingCall()" title="Отклонить">✕<span>Отклонить</span></button>
   <button class="call-action accept" onclick="answerIncomingCall()" title="Принять">☎<span>Принять</span></button>
  </div>
 </div>
</div>

<script>
let token=localStorage.getItem('dnet_token')||'';
let me=null,active=null,contacts=[],pollTimer=null;
const $=id=>document.getElementById(id);
const MAX_FILE=2*1024*1024*1024-1;
const mediaCache = new Map();

async function getMediaUrl(path){
 if(!path)return null;

 if(mediaCache.has(path)){
  return mediaCache.get(path);
 }

 const promise=(async()=>{
  const response=await fetch(path,{
   headers:{Authorization:'Bearer '+token}
  });

  if(!response.ok){
   throw Error('Не удалось загрузить изображение: HTTP '+response.status);
  }

  const blob=await response.blob();
  return URL.createObjectURL(blob);
 })();

 mediaCache.set(path,promise);

 try{
  return await promise;
 }catch(e){
  mediaCache.delete(path);
  throw e;
 }
}

async function api(path,method='GET',body=null){
 let o={method,headers:{}};
 if(token)o.headers.Authorization='Bearer '+token;

 if(body!==null){
  o.headers['Content-Type']='application/json';
  o.body=JSON.stringify(body);
 }

 let r=await fetch(path,o),d={};

 try{
  d=await r.json();
 }catch(e){
  throw Error('Сервер вернул некорректный ответ');
 }

 if(!r.ok||d.success===false){
  throw Error(d.error||'Ошибка запроса');
 }

 return d;
}

function err(id,e){
 $(id).textContent=e.message;
}

function showLogin(){
 $('loginForm').classList.remove('hidden');
 $('registerForm').classList.add('hidden');
 $('authError').textContent='';
}

function showRegister(){
 $('loginForm').classList.add('hidden');
 $('registerForm').classList.remove('hidden');
 $('authError').textContent='';
}

async function register(){
 try{
  let nick=$('regNick').value.trim();
  let pass=$('regPass').value;
  let name=$('regName').value.trim();

  if(pass!==$('regPass2').value){
   throw Error('Пароли не совпадают');
  }

  await api('/api/register','POST',{nick,pass,name});

  $('loginNick').value=nick;
  $('loginPass').value='';
  showLogin();
  $('authError').textContent='Аккаунт создан. Теперь войдите.';

 }catch(e){
  err('authError',e);
 }
}

async function login(){
 try{
  let d=await api('/api/login','POST',{
   nick:$('loginNick').value.trim(),
   pass:$('loginPass').value
  });

  token=d.token;
  localStorage.setItem('dnet_token',token);
  await boot();

 }catch(e){
  err('authError',e);
 }
}

async function boot(){
 try{
  let d=await api('/api/me');
  me=d.user;

  $('auth').style.display='none';
  $('settings').classList.add('hidden');
  $('settings').style.display='none';
  $('app').style.display='flex';

  $('myName').textContent=me.name;
  $('myNick').textContent='@'+me.nick;

  await setAvatar($('myAvatar'),me.avatar);
  await loadContacts();

  if(active){
   await openChat(active);
  }

  if(pollTimer)clearTimeout(pollTimer);
  poll();

 }catch(e){
  token='';
  localStorage.removeItem('dnet_token');

  $('app').style.display='none';
  $('settings').classList.add('hidden');
  $('settings').style.display='none';
  $('auth').style.display='block';

  err('authError',e);
 }
}

async function setAvatar(el,url){
 el.replaceChildren();

 if(!url){
  el.textContent='?';
  return;
 }

 el.textContent='…';
 el.dataset.avatarUrl=url;

 try{
  const src=await getMediaUrl(url);

  if(el.dataset.avatarUrl!==url)return;

  const img=document.createElement('img');
  img.src=src;
  img.alt='Аватар';
  el.replaceChildren(img);

 }catch(e){
  if(el.dataset.avatarUrl===url){
   el.textContent='?';
  }
  console.error('Ошибка загрузки аватарки:',e);
 }
}

async function loadContacts(){
 let d=await api('/api/contacts');
 contacts=d.contacts;

 $('contacts').replaceChildren();

 if(!contacts.length){
  $('contacts').innerHTML='<div class="empty">Контактов пока нет</div>';
  return;
 }

 for(let c of contacts){
  let el=document.createElement('div');
  el.className='contact'+(active===c.id?' active':'');

  let av=document.createElement('div');
  av.className='avatar';
  await setAvatar(av,c.avatar);

  let meta=document.createElement('div');
  meta.className='meta';

  let b=document.createElement('b');
  b.textContent=c.name;

  let s=document.createElement('small');
  s.textContent='@'+c.nick;

  meta.append(b,s);
  el.append(av,meta);
  el.onclick=()=>openChat(c.id);

  $('contacts').append(el);
 }
}

async function addContact(){
 try{
  let nick=$('contactSearch').value.trim().replace(/^@/,'');
  await api('/api/contacts','POST',{nick});
  $('contactSearch').value='';
  await loadContacts();

 }catch(e){
  alert(e.message);
 }
}

async function openChat(id){
 active=id;

 let p=contacts.find(c=>c.id===id);

 if(!p){
  await loadContacts();
  p=contacts.find(c=>c.id===id);
 }

 if(!p)return;

 $('peerName').textContent=p.name;
 $('peerNick').textContent='@'+p.nick;

 await setAvatar($('peerAvatar'),p.avatar);

 $('messageText').disabled=false;
 $('callButton').disabled=false;

 $('sidebar').classList.add('chatopen');
 $('main').classList.add('chatopen');

 await loadChat();
}

function backContacts(){
 $('sidebar').classList.remove('chatopen');
 $('main').classList.remove('chatopen');
}

async function loadChat(){
 if(!active)return;

 let d=await api('/api/messages?with='+active);
 let box=$('chat');

 let near=box.scrollHeight-box.scrollTop-box.clientHeight<100;

 box.replaceChildren();

 if(!d.messages.length){
  box.innerHTML='<div class="empty">Напишите первое сообщение</div>';
  return;
 }

 for(let m of d.messages){
  let b=document.createElement('div');
  b.className='bubble'+(m.mine?' mine':'');

  if(m.kind==='text'){
   b.textContent=m.text;

  }else if(m.kind==='image'||m.kind==='gif'){
   let im=document.createElement('img');
   im.alt=m.name;
   im.style.opacity='0.5';
   b.append(im);

   try{
    im.src=await getMediaUrl(m.url);
    im.style.opacity='1';
   }catch(e){
    im.alt='Не удалось загрузить изображение';
    im.style.display='none';
    console.error(e);
   }

   if(m.text){
    let t=document.createElement('div');
    t.textContent=m.text;
    b.append(t);
   }

  }else{
   let a=document.createElement('a');
   a.textContent='Скачать: '+(m.name||'файл');
   a.href='#';

   a.onclick=async e=>{
    e.preventDefault();

    try{
     const src=await getMediaUrl(m.url);
     const link=document.createElement('a');
     link.href=src;
     link.download=m.name||'file';
     document.body.append(link);
     link.click();
     link.remove();
    }catch(error){
     alert(error.message);
    }
   };

   b.append(a);
  }

  let tm=document.createElement('small');
  tm.textContent=m.time;
  b.append(tm);

  if(m.mine){
   let actions=document.createElement('div');
   actions.className='msg-actions';

   if(m.kind==='text'){
    let edit=document.createElement('button');
    edit.textContent='Изменить';
    edit.onclick=()=>editMessage(m.id,m.text);
    actions.append(edit);
   }

   let delMe=document.createElement('button');
   delMe.textContent='Удалить у себя';
   delMe.onclick=()=>deleteMessage(m.id,'me');
   actions.append(delMe);

   let delAll=document.createElement('button');
   delAll.textContent='Удалить у всех';
   delAll.onclick=()=>deleteMessage(m.id,'all');
   actions.append(delAll);

   b.append(actions);
  }

  box.append(b);
 }

 if(near){
  box.scrollTop=box.scrollHeight;
 }
}

async function sendText(){
 let text=$('messageText').value.trim();

 if(!text||!active)return;

 try{
  await api('/api/messages','POST',{to:active,text});
  $('messageText').value='';
  await loadChat();

 }catch(e){
  alert(e.message);
 }
}

async function editMessage(id,oldText){
 let text=prompt('Изменить сообщение:',oldText);

 if(text===null)return;

 text=text.trim();

 if(!text){
  return alert('Сообщение не может быть пустым');
 }

 try{
  await api('/api/messages/'+id,'PATCH',{text});
  await loadChat();

 }catch(e){
  alert(e.message);
 }
}

async function deleteMessage(id,mode){
 let q=mode==='all'
  ?'Удалить сообщение у обоих собеседников?'
  :'Удалить сообщение только у себя?';

 if(!confirm(q))return;

 try{
  await api('/api/messages/'+id+'?mode='+mode,'DELETE');
  await loadChat();

 }catch(e){
  alert(e.message);
 }
}

async function uploadFile(){
 let f=$('filePick').files[0];

 if(!f||!active)return;

 if(f.size>MAX_FILE){
  alert('Файл должен быть меньше 2 ГБ');
  $('filePick').value='';
  return;
 }

 let fd=new FormData();
 fd.append('file',f);
 fd.append('to',active);

 $('uploadInfo').textContent='Загрузка файла...';

 try{
  let r=await fetch('/api/upload',{
   method:'POST',
   headers:{Authorization:'Bearer '+token},
   body:fd
  });

  let d=await r.json();

  if(!r.ok||!d.success){
   throw Error(d.error||'Ошибка загрузки');
  }

  $('uploadInfo').textContent='Файл загружен и проверен';
  await loadChat();

 }catch(e){
  $('uploadInfo').textContent=e.message;

 }finally{
  $('filePick').value='';
 }
}

async function poll(){
 if(!token)return;

 try{
  await loadContacts();

  if(active&&contacts.some(c=>c.id===active)){
   await loadChat();
  }
  await pollVoiceCalls();

 }catch(e){}

 pollTimer=setTimeout(poll,1200);
}

function openSettings(){
 $('app').style.display='none';
 $('settings').classList.remove('hidden');
 $('settings').style.display='block';

 $('settingsNick').value='@'+me.nick;
 $('settingsName').value=me.name;
 $('settingsInfo').textContent='';
}

function closeSettings(){
 $('settings').classList.add('hidden');
 $('settings').style.display='none';
 $('app').style.display='flex';
}

async function saveSettings(){
 try{
  await api('/api/profile','POST',{
   name:$('settingsName').value.trim()
  });

  let f=$('avatarPick').files[0];

  if(f){
   if(f.size>MAX_FILE){
    throw Error('Аватарка слишком большая');
   }

   let fd=new FormData();
   fd.append('file',f);

   let r=await fetch('/api/avatar',{
    method:'POST',
    headers:{Authorization:'Bearer '+token},
    body:fd
   });

   let d=await r.json();

   if(!r.ok||!d.success){
    throw Error(d.error||'Не удалось загрузить аватарку');
   }
  }

  $('avatarPick').value='';
  await boot();
  $('settingsInfo').textContent='Сохранено';

 }catch(e){
  $('settingsInfo').textContent=e.message;
 }
}

async function logout(){
 if(!confirm('Вы действительно хотите выйти из аккаунта?')){
  return;
 }

 let serverConfirmed=false;

 try{
  await api('/api/logout','POST',{});
  serverConfirmed=true;

 }catch(e){
  alert(
   'Сервер не подтвердил выход: '+e.message+
   '\nЛокальная сессия будет очищена.'
  );
 }

 if(pollTimer){
  clearTimeout(pollTimer);
  pollTimer=null;
 }

 for(const value of mediaCache.values()){
  try{
   const url=await value;
   URL.revokeObjectURL(url);
  }catch(e){}
 }

 mediaCache.clear();

 token='';
 me=null;
 active=null;
 contacts=[];

 localStorage.removeItem('dnet_token');

 $('app').style.display='none';
 $('settings').classList.add('hidden');
 $('settings').style.display='none';
 $('auth').style.display='block';

 $('loginPass').value='';
 $('messageText').value='';
 $('messageText').disabled=true;
 $('avatarPick').value='';

 $('authError').textContent=serverConfirmed
  ?'Вы вышли из аккаунта.'
  :'Локальная сессия очищена. Проверьте подключение к серверу.';

 showLogin();
}

$('messageText').addEventListener('keydown',e=>{
 if(e.key==='Enter'&&!e.shiftKey){
  e.preventDefault();
  sendText();
 }
});

// DimaNet Voice: WebRTC connection from this browser to the DimaNet server.
let voiceCallId=null;
let voicePc=null;
let voiceStream=null;
let voiceAudio=null;
let voiceVideoSender=null;
let cameraStream=null;
let remoteVideoFrameWatchdog=null;
let remoteCameraEnabled=false;
let voiceRole=null;
let voicePollBusy=false;

async function waitIceComplete(pc){
 if(pc.iceGatheringState==='complete')return;
 await new Promise(resolve=>{
  const done=()=>{
   if(pc.iceGatheringState==='complete'){
    pc.removeEventListener('icegatheringstatechange',done);
    resolve();
   }
  };
  pc.addEventListener('icegatheringstatechange',done);
  setTimeout(resolve,12000);
 });
}

async function voicePost(path,data){
 return await api(path,'POST',data);
}

async function makeVoiceConnection(callId){
 if(!navigator.mediaDevices||!navigator.mediaDevices.getUserMedia){
  throw Error('Для звонков откройте DimaNet по HTTPS или через localhost в современном браузере.');
 }
 voiceStream=await navigator.mediaDevices.getUserMedia({
  audio:{echoCancellation:true,noiseSuppression:true,autoGainControl:true},
  video:false
 });
 const iceConfig=await api('/api/calls/ice');
 voicePc=new RTCPeerConnection({iceServers:iceConfig.iceServers||[{urls:'stun:stun.l.google.com:19302'}]});
 for(const track of voiceStream.getAudioTracks())voicePc.addTrack(track,voiceStream);
 const videoTransceiver=voicePc.addTransceiver('video',{direction:'sendrecv'});
 voiceVideoSender=videoTransceiver.sender;
 voiceAudio=document.createElement('audio');
 voiceAudio.autoplay=true;
 voiceAudio.playsInline=true;
 voiceAudio.style.display='none';
 document.body.append(voiceAudio);
 voicePc.ontrack=e=>{
  if(e.track.kind==='audio'){
   voiceAudio.srcObject=e.streams[0]||new MediaStream([e.track]);
   voiceAudio.play().catch(()=>{});
   return;
  }
  if(e.track.kind==='video'){
   const remote=$('remoteCallVideo');
   remote.srcObject=e.streams[0]||new MediaStream([e.track]);
   remote.style.display='none';
   $('callPanel').classList.remove('video-active');
   remote.play().catch(()=>{});
   const showFallback=()=>{
    remote.style.display='none';
    $('callPanel').classList.remove('video-active');
   };
   const showVideo=()=>{
    if(!remoteCameraEnabled)return;
    remote.style.display='block';
    $('callPanel').classList.add('video-active');
   };
   e.track.onmute=showFallback;
   e.track.onunmute=showVideo;
   e.track.onended=showFallback;
   if(typeof remote.requestVideoFrameCallback==='function'){
    const onRemoteFrame=()=>{
     if(e.track.readyState==='ended')return;
     if(remoteCameraEnabled)showVideo();
     remote.requestVideoFrameCallback(onRemoteFrame);
    };
    remote.requestVideoFrameCallback(onRemoteFrame);
   }else{
    remote.addEventListener('timeupdate',()=>{
     if(remoteCameraEnabled)showVideo();
    });
   }
  }
 };
 voicePc.onconnectionstatechange=()=>{
  if(!voicePc)return;
  const state=voicePc.connectionState;
  if(state==='connected'){ $('callStatus').textContent='Звонок подключён'; $('callWindowStatus').textContent='Звонок подключён'; }
  else if(state==='connecting'){ $('callStatus').textContent='Подключаем звук…'; $('callWindowStatus').textContent='Подключаем звук…'; }
  else if(state==='failed'){ $('callStatus').textContent='Не удалось подключить аудио'; $('callWindowStatus').textContent='Не удалось подключить аудио'; }
 };
 const offer=await voicePc.createOffer();
 await voicePc.setLocalDescription(offer);
 await waitIceComplete(voicePc);
 const answer=await voicePost('/api/calls/offer',{
  call_id:callId,
  sdp:voicePc.localDescription.sdp,
  type:voicePc.localDescription.type
 });
 await voicePc.setRemoteDescription({type:answer.type,sdp:answer.sdp});
 $('callButton').textContent='Завершить звонок';
 $('callStatus').textContent='Ожидаем соединения…';
 $('muteCallButton').firstChild.nodeValue='🎙️';
 $('muteCallButton').classList.remove('muted');
 $('callWindowStatus').textContent='Ожидаем соединения…';
}

function showCallWindow(person,caption,status){
 const p=person||contacts.find(c=>c.id===active)||{};
 $('callCaption').textContent=caption||'DimaNet · Звонок';
 $('callPerson').textContent=p.name||'Собеседник';
 $('callNick').textContent=p.nick?'@'+p.nick:'';
 $('callWindowStatus').textContent=status||'Подключаемся…';
 $('callWindow').classList.add('visible');
 $('activeCallActions').classList.remove('hidden');
 $('incomingCallActions').classList.add('hidden');
 setAvatar($('callAvatar'),p.avatar);
}

function hideCallWindow(){
 $('callWindow').classList.remove('visible');
 $('incomingCallActions').classList.add('hidden');
 $('activeCallActions').classList.remove('hidden');
}

function setRemoteCameraState(enabled){
 remoteCameraEnabled=!!enabled;
 const remote=$('remoteCallVideo');
 if(!remoteCameraEnabled){
  remote.style.display='none';
  $('callPanel').classList.remove('video-active');
 }else if(remote.readyState>=2){
  remote.style.display='block';
  $('callPanel').classList.add('video-active');
 }
}

async function toggleCallCamera(){
 if(!voicePc||!voiceVideoSender){alert('Сначала подключитесь к звонку.');return;}
 const button=$('cameraCallButton');
 try{
  if(cameraStream){
   await voiceVideoSender.replaceTrack(null);
   await voicePost('/api/calls/camera-state',{call_id:voiceCallId,enabled:false});
   for(const track of cameraStream.getTracks())track.stop();
   cameraStream=null;
   $('localCallVideo').srcObject=null;
   $('localCallVideoWrap').style.display='none';
   button.classList.remove('camera-on');
   button.innerHTML='📷<span>Камера</span>';
   button.title='Включить камеру';
   return;
  }
  cameraStream=await navigator.mediaDevices.getUserMedia({video:{width:{ideal:1280},height:{ideal:720},frameRate:{ideal:24,max:30}},audio:false});
  const track=cameraStream.getVideoTracks()[0];
  await voiceVideoSender.replaceTrack(track);
  await voicePost('/api/calls/camera-state',{call_id:voiceCallId,enabled:true});
  $('localCallVideo').srcObject=cameraStream;
  $('localCallVideoWrap').style.display='block';
  $('localCallVideo').play().catch(()=>{});
  button.classList.add('camera-on');
  button.innerHTML='📹<span>Камера вкл.</span>';
  button.title='Выключить камеру';
 }catch(e){
  if(cameraStream){for(const track of cameraStream.getTracks())track.stop();cameraStream=null;}
  alert('Не удалось включить камеру: '+e.message);
 }
}

async function switchCallCamera(){
 if(!cameraStream||!voiceVideoSender)return;
 const button=$('switchCallCameraButton');
 button.disabled=true;
 let nextStream=null;
 try{
  const devices=await navigator.mediaDevices.enumerateDevices();
  const cameras=devices.filter(device=>device.kind==='videoinput');
  if(cameras.length<2){
   alert('В системе обнаружена только одна камера.');
   return;
  }
  const currentTrack=cameraStream.getVideoTracks()[0];
  const currentId=currentTrack.getSettings().deviceId;
  const currentIndex=cameras.findIndex(device=>device.deviceId===currentId);
  const nextCamera=cameras[(currentIndex+1+cameras.length)%cameras.length];
  nextStream=await navigator.mediaDevices.getUserMedia({
   video:{
    deviceId:{exact:nextCamera.deviceId},
    width:{ideal:1280},
    height:{ideal:720},
    frameRate:{ideal:24,max:30}
   },
   audio:false
  });
  const nextTrack=nextStream.getVideoTracks()[0];
  await voiceVideoSender.replaceTrack(nextTrack);
  const oldStream=cameraStream;
  cameraStream=nextStream;
  nextStream=null;
  $('localCallVideo').srcObject=cameraStream;
  $('localCallVideo').play().catch(()=>{});
  for(const track of oldStream.getTracks())track.stop();
 }catch(e){
  alert('Не удалось переключить камеру: '+e.message);
 }finally{
  if(nextStream)for(const track of nextStream.getTracks())track.stop();
  button.disabled=false;
 }
}

function toggleCallMute(){
 if(!voiceStream)return;
 const tracks=voiceStream.getAudioTracks();
 if(!tracks.length)return;
 const enabled=!tracks[0].enabled;
 for(const track of tracks)track.enabled=enabled;
 $('muteCallButton').firstChild.nodeValue=enabled?'🎙️':'🔇';
 $('muteCallButton').classList.toggle('muted',!enabled);
 $('muteCallButton').title=enabled?'Выключить микрофон':'Включить микрофон';
}

let pendingIncomingCall=null;
async function answerIncomingCall(){
 if(!pendingIncomingCall)return;
 const call=pendingIncomingCall;
 pendingIncomingCall=null;
 $('incomingCallActions').classList.add('hidden');
 await acceptIncomingCall(call);
}
async function declineIncomingCall(){
 const call=pendingIncomingCall;
 pendingIncomingCall=null;
 if(call){try{await voicePost('/api/calls/decline',{call_id:call.call_id});}catch(e){}}
 hideCallWindow();
}

async function toggleVoiceCall(){
 if(voiceCallId){await endVoiceCall();return;}
 if(!active){alert('Сначала откройте чат с контактом.');return;}
 const button=$('callButton');
 button.disabled=true;
 button.textContent='Вызов…';
 try{
  const result=await voicePost('/api/calls/start',{to:active});
  voiceCallId=result.call_id;
  voiceRole='caller';
  showCallWindow(contacts.find(c=>c.id===active),'Исходящий звонок','Вызов…');
  await makeVoiceConnection(voiceCallId);
 }catch(e){
  await endVoiceCall();
  alert('Не удалось начать звонок: '+e.message);
 }finally{
  button.disabled=!active;
  if(!voiceCallId)button.textContent='☎ Позвонить';
 }
}

async function acceptIncomingCall(call){
 if(voiceCallId)return;
 voiceCallId=call.call_id;
 voiceRole='callee';
 if(call.from_id&&contacts.some(c=>c.id===call.from_id)){
  await openChat(call.from_id);
 }
 const person=contacts.find(c=>c.id===call.from_id)||{name:call.from_name,nick:call.from_nick};
 showCallWindow(person,'DimaNet · Звонок','Принимаем вызов…');
 $('callStatus').textContent='Принимаем вызов…';
 try{
  await voicePost('/api/calls/accept',{call_id:voiceCallId});
  $('callButton').textContent='Завершить звонок';
  $('callButton').disabled=false;
  await makeVoiceConnection(voiceCallId);
 }catch(e){
  alert('Не удалось принять звонок: '+e.message);
  await cleanupVoice(true);
 }
}

async function endVoiceCall(){
 const id=voiceCallId;
 try{
  if(id)await voicePost('/api/calls/hangup',{call_id:id});
 }catch(e){}
 await cleanupVoice(false);
}

async function cleanupVoice(notifyServer){
 const id=voiceCallId;
 voiceCallId=null;
 voiceRole=null;
 remoteCameraEnabled=false;
 if(voicePc){try{voicePc.close();}catch(e){} voicePc=null;}
 if(voiceStream){for(const track of voiceStream.getTracks())track.stop();voiceStream=null;}
 if(voiceAudio){voiceAudio.srcObject=null;voiceAudio.remove();voiceAudio=null;}
 if(cameraStream){for(const track of cameraStream.getTracks())track.stop();cameraStream=null;}
 voiceVideoSender=null;
 if(remoteVideoFrameWatchdog!==null){clearTimeout(remoteVideoFrameWatchdog);remoteVideoFrameWatchdog=null;}
 $('localCallVideo').srcObject=null;
 $('localCallVideoWrap').style.display='none';
 $('remoteCallVideo').srcObject=null;
 $('remoteCallVideo').style.display='none';
 $('callPanel').classList.remove('video-active');
 $('cameraCallButton').classList.remove('camera-on');
 $('cameraCallButton').innerHTML='📷<span>Камера</span>';
 $('cameraCallButton').title='Включить камеру';
 $('callButton').textContent='☎ Позвонить';
 $('callButton').disabled=!active;
 $('callStatus').textContent='';
 hideCallWindow();
 $('muteCallButton').firstChild.nodeValue='🎙️';
 $('muteCallButton').classList.remove('muted');
 if(notifyServer&&id){try{await voicePost('/api/calls/hangup',{call_id:id});}catch(e){}}
}

async function pollVoiceCalls(){
 if(!token||voicePollBusy)return;
 voicePollBusy=true;
 try{
  if(!voiceCallId){
   const incoming=await api('/api/calls/incoming');
   if(incoming.call&&(!pendingIncomingCall||pendingIncomingCall.call_id!==incoming.call.call_id)){
    const c=incoming.call;
    pendingIncomingCall=c;
    if(c.from_id&&contacts.some(x=>x.id===c.from_id)){
     await openChat(c.from_id);
    }
    const person=contacts.find(x=>x.id===c.from_id)||{name:c.from_name,nick:c.from_nick};
    showCallWindow(person,'Входящий звонок','Вам звонят…');
    $('activeCallActions').classList.add('hidden');
    $('incomingCallActions').classList.remove('hidden');
   }
  }else{
   const state=await api('/api/calls/state?call_id='+encodeURIComponent(voiceCallId));
   if(typeof state.remote_camera_on==='boolean')setRemoteCameraState(state.remote_camera_on);
   if(state.status==='ended'||state.status==='declined'||state.status==='missed'){
    $('callWindowStatus').textContent=state.status==='declined'?'Собеседник отклонил звонок.':'Звонок завершён.';
    await cleanupVoice(false);
   }
  }
 }catch(e){
  // Temporary network errors are retried on the next normal poll.
 }finally{
  voicePollBusy=false;
 }
}

async function startup(){
 if(token){
  await boot();
 }
}

startup();
</script>
</body>
</html>"""


# ============================================================
# БАЗА ДАННЫХ
# ============================================================

def connect():
    con = sqlite3.connect(DB_PATH, timeout=30)
    con.row_factory = sqlite3.Row
    con.execute("PRAGMA foreign_keys=ON")
    con.execute("PRAGMA journal_mode=WAL")
    return con


def init_db():
    # Старые таблицы и данные не удаляем.
    with db_lock, connect() as c:
        c.executescript("""
        CREATE TABLE IF NOT EXISTS users(
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          nick TEXT UNIQUE COLLATE NOCASE NOT NULL,
          password_hash TEXT NOT NULL,
          salt TEXT NOT NULL,
          name TEXT NOT NULL,
          avatar TEXT,
          created TEXT NOT NULL
        );

        CREATE TABLE IF NOT EXISTS sessions(
          token_hash TEXT PRIMARY KEY,
          user_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
          created TEXT NOT NULL
        );

        CREATE TABLE IF NOT EXISTS contacts(
          user_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
          contact_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
          created TEXT NOT NULL,
          PRIMARY KEY(user_id,contact_id),
          CHECK(user_id != contact_id)
        );

        CREATE TABLE IF NOT EXISTS messages(
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          sender_id INTEGER NOT NULL REFERENCES users(id),
          receiver_id INTEGER NOT NULL REFERENCES users(id),
          kind TEXT NOT NULL,
          text TEXT NOT NULL DEFAULT '',
          filename TEXT,
          stored_name TEXT,
          created TEXT NOT NULL
        );

        CREATE INDEX IF NOT EXISTS idx_messages_pair
        ON messages(sender_id,receiver_id,id);

        CREATE TABLE IF NOT EXISTS message_hides(
          message_id INTEGER NOT NULL REFERENCES messages(id) ON DELETE CASCADE,
          user_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
          PRIMARY KEY(message_id,user_id)
        );

        CREATE TABLE IF NOT EXISTS upload_usage(
          user_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
          day TEXT NOT NULL,
          kind TEXT NOT NULL,
          count INTEGER NOT NULL DEFAULT 0,
          PRIMARY KEY(user_id,day,kind)
        );
        """)


# ============================================================
# ПАРОЛИ И АВТОРИЗАЦИЯ
# ============================================================

def hash_password(password, salt=None):
    salt = salt or secrets.token_bytes(16)

    digest = hashlib.pbkdf2_hmac(
        "sha256",
        password.encode("utf-8"),
        salt,
        310000
    )

    return digest.hex(), salt.hex()


def get_user_by_token(token):
    if not token:
        return None

    token_hash = hashlib.sha256(token.encode()).hexdigest()

    with db_lock, connect() as c:
        row = c.execute(
            """SELECT u.* FROM sessions s
               JOIN users u ON u.id=s.user_id
               WHERE s.token_hash=?""",
            (token_hash,)
        ).fetchone()

    return dict(row) if row else None


def get_client_ip(handler):
    return handler.client_address[0]


def rate_allowed(ip, action, limit, window):
    now = time.monotonic()
    key = (ip, action)

    with rate_lock:
        attempts = rate_data.get(key, [])
        attempts = [t for t in attempts if now - t < window]

        if len(attempts) >= limit:
            rate_data[key] = attempts
            return False

        attempts.append(now)
        rate_data[key] = attempts
        return True


# ============================================================
# ЛИМИТЫ ЗАГРУЗОК
# ============================================================

def reserve_upload(user_id, kind):
    today = date.today().isoformat()
    limit = DAILY_AVATAR_LIMIT if kind == "avatar" else DAILY_FILE_LIMIT

    with db_lock, connect() as c:
        c.execute("BEGIN IMMEDIATE")

        c.execute(
            """INSERT INTO upload_usage(user_id,day,kind,count)
               VALUES(?,?,?,1)
               ON CONFLICT(user_id,day,kind)
               DO UPDATE SET count=count+1
               WHERE count < ?""",
            (user_id, today, kind, limit)
        )

        row = c.execute(
            """SELECT count FROM upload_usage
               WHERE user_id=? AND day=? AND kind=?""",
            (user_id, today, kind)
        ).fetchone()

        if not row or row["count"] > limit:
            c.rollback()
            return False

    return True


def release_upload(user_id, kind):
    today = date.today().isoformat()

    with db_lock, connect() as c:
        c.execute(
            """UPDATE upload_usage
               SET count=CASE WHEN count>0 THEN count-1 ELSE 0 END
               WHERE user_id=? AND day=? AND kind=?""",
            (user_id, today, kind)
        )


# ============================================================
# CLAMAV
# ============================================================

def scan_file(path):
    if not CLAMSCAN.is_file():
        raise RuntimeError(
            "ClamAV не найден. Проверь расположение clamscan.exe."
        )

    if not CLAM_DB.is_dir():
        raise RuntimeError(
            "Не найдена база ClamAV. Проверь C:\\ProgramData\\ClamAV."
        )

    try:
        result = subprocess.run(
            [
                str(CLAMSCAN),
                "--database=" + str(CLAM_DB),
                "--no-summary",
                str(path)
            ],
            capture_output=True,
            text=True,
            timeout=900,
            creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0)
        )

    except subprocess.TimeoutExpired:
        raise RuntimeError(
            "Проверка файла заняла слишком много времени. Загрузка отклонена."
        )

    except OSError:
        raise RuntimeError("Не удалось запустить ClamAV.")

    if result.returncode == 0:
        return True

    if result.returncode == 1:
        raise ValueError(
            "ClamAV обнаружил угрозу. Файл не был отправлен."
        )

    raise RuntimeError(
        "ClamAV не смог проверить файл. Загрузка отклонена."
    )


# ============================================================
# MULTIPART: ПОТОКОВАЯ ЗАГРУЗКА
# ============================================================

def parse_multipart_stream(handler, content_type, content_length):
    disposition, options = parse_options_header(
        content_type.encode("latin-1")
    )

    if disposition.lower() != b"multipart/form-data":
        raise ValueError("Ожидалась multipart-загрузка.")

    boundary = options.get(b"boundary")

    if not boundary:
        raise ValueError("Не найдена граница multipart.")

    state = {
        "headers": {},
        "header_name": bytearray(),
        "header_value": bytearray(),
        "field": None,
        "filename": None,
        "mime": "application/octet-stream",
        "file": None,
        "temp_path": None,
        "fields": {},
        "file_size": 0
    }

    def on_part_begin():
        state["headers"] = {}
        state["header_name"] = bytearray()
        state["header_value"] = bytearray()
        state["field"] = None
        state["filename"] = None
        state["mime"] = "application/octet-stream"

    def on_header_field(data, start, end):
        state["header_name"].extend(data[start:end])

    def on_header_value(data, start, end):
        state["header_value"].extend(data[start:end])

    def on_header_end():
        name = bytes(state["header_name"]).decode(
            "latin-1"
        ).lower().strip()

        value = bytes(state["header_value"]).decode(
            "latin-1"
        ).strip()

        if name:
            state["headers"][name] = value

        state["header_name"] = bytearray()
        state["header_value"] = bytearray()

    def on_headers_finished():
        cd = state["headers"].get("content-disposition", "")
        disp, params = parse_options_header(cd.encode("latin-1"))

        field_name = params.get(b"name", b"").decode(
            "utf-8", "replace"
        )

        filename = params.get(b"filename")
        state["field"] = field_name

        if filename is not None:
            original = filename.decode("utf-8", "replace")
            original = original.replace("\\", "/")
            original = original.split("/")[-1]
            original = original.strip()

            state["filename"] = original[:240] or "file"

            state["mime"] = state["headers"].get(
                "content-type",
                "application/octet-stream"
            ).lower()

            temp = tempfile.NamedTemporaryFile(
                prefix="upload_",
                suffix=".tmp",
                dir=QUARANTINE_DIR,
                delete=False
            )

            state["file"] = temp
            state["temp_path"] = Path(temp.name)

    def on_part_data(data, start, end):
        chunk = data[start:end]

        if state["filename"] is not None:
            state["file_size"] += len(chunk)

            if state["file_size"] > MAX_FILE_BYTES:
                raise ValueError("Файл должен быть меньше 2 ГБ.")

            state["file"].write(chunk)

        else:
            field = state["field"]

            if not field:
                return

            old = state["fields"].get(field, b"")

            if len(old) + len(chunk) > 4096:
                raise ValueError("Слишком большое поле формы.")

            state["fields"][field] = old + chunk

    def on_part_end():
        if state["file"]:
            state["file"].flush()
            state["file"].close()
            state["file"] = None

    callbacks = {
        "on_part_begin": on_part_begin,
        "on_header_field": on_header_field,
        "on_header_value": on_header_value,
        "on_header_end": on_header_end,
        "on_headers_finished": on_headers_finished,
        "on_part_data": on_part_data,
        "on_part_end": on_part_end
    }

    parser = MultipartParser(
        boundary,
        callbacks,
        max_size=MAX_REQUEST_BYTES
    )

    remaining = content_length

    while remaining > 0:
        chunk = handler.rfile.read(min(64 * 1024, remaining))

        if not chunk:
            raise ValueError("Соединение прервалось во время загрузки.")

        parser.write(chunk)
        remaining -= len(chunk)

    parser.finalize()

    if state["file"]:
        state["file"].close()
        state["file"] = None

    if not state["temp_path"] or not state["temp_path"].is_file():
        raise ValueError("Файл не был получен.")

    if state["file_size"] < 1:
        raise ValueError("Пустые файлы загружать нельзя.")

    return {
        "temp_path": state["temp_path"],
        "filename": state["filename"] or "file",
        "mime": state["mime"],
        "fields": state["fields"],
        "size": state["file_size"]
    }


# ============================================================
# ПРОВЕРКА ИЗОБРАЖЕНИЙ
# ============================================================

def detect_image_type(path):
    with open(path, "rb") as f:
        header = f.read(16)

    if header.startswith(b"\x89PNG\r\n\x1a\n"):
        return "image", ".png", "image/png"

    if header.startswith(b"\xff\xd8\xff"):
        return "image", ".jpg", "image/jpeg"

    if header.startswith((b"GIF87a", b"GIF89a")):
        return "gif", ".gif", "image/gif"

    if (
        len(header) >= 12
        and header[:4] == b"RIFF"
        and header[8:12] == b"WEBP"
    ):
        return "image", ".webp", "image/webp"

    return None


def validate_avatar(path, filename):
    ext = image_extension(filename)

    if not ext:
        raise ValueError(
            "Аватарка должна быть PNG, JPG, GIF или WEBP."
        )

    with open(path, "rb") as f:
        header = f.read(16)

    valid = False

    if ext == ".png":
        valid = header.startswith(b"\x89PNG\r\n\x1a\n")

    elif ext in (".jpg", ".jpeg"):
        valid = header.startswith(b"\xff\xd8\xff")

    elif ext == ".gif":
        valid = header.startswith((b"GIF87a", b"GIF89a"))

    elif ext == ".webp":
        valid = (
            len(header) >= 12
            and header[:4] == b"RIFF"
            and header[8:12] == b"WEBP"
        )

    if not valid:
        raise ValueError(
            "Файл не похож на настоящее изображение."
        )

    return ext


# ============================================================
# HTTP
# ============================================================

def json_bytes(data):
    return json.dumps(
        data,
        ensure_ascii=False
    ).encode("utf-8")


def _get_voice_call(call_id):
    with call_lock:
        return voice_calls.get(str(call_id))


def _is_call_member(call, user_id):
    return bool(call and user_id in (call["caller"], call["receiver"]))


async def _close_voice_call(call_id):
    with call_lock:
        call = voice_calls.get(str(call_id))
        if not call:
            return
        pcs = list(call.get("pcs", {}).values())
        call["pcs"] = {}
        call["tracks"] = {}
        call["senders"] = {}
        call["closed_at"] = time.time()
    for pc in pcs:
        try:
            await pc.close()
        except Exception:
            pass


async def _create_voice_peer(call_id, user_id, offer_sdp, offer_type):
    call = _get_voice_call(call_id)
    if not _is_call_member(call, user_id):
        raise ValueError("Звонок не найден или у вас нет доступа.")
    if call["status"] not in ("ringing", "accepted", "connecting", "active"):
        raise ValueError("Этот звонок уже завершён.")
    if user_id == call["receiver"] and call["status"] == "ringing":
        raise ValueError("Сначала примите входящий звонок.")

    with call_lock:
        old_pc = call["pcs"].get(user_id)
    if old_pc:
        try:
            await old_pc.close()
        except Exception:
            pass

    ice_servers = []
    for item in voice_ice_servers():
        try:
            ice_servers.append(RTCIceServer(
                urls=item["urls"],
                username=item.get("username"),
                credential=item.get("credential")
            ))
        except (KeyError, TypeError, ValueError) as e:
            print("DimaNet Voice: пропущена некорректная ICE-запись:", e, flush=True)

    if not ice_servers:
        ice_servers = [RTCIceServer(urls="stun:stun.l.google.com:19302")]

    config = RTCConfiguration(iceServers=ice_servers)
    pc = RTCPeerConnection(configuration=config)
    audio_transceiver = pc.addTransceiver("audio", direction="sendrecv")
    video_transceiver = pc.addTransceiver("video", direction="sendrecv")

    @pc.on("track")
    def on_track(track):
        if track.kind not in ("audio", "video"):
            return

        async def route_media():
            current = _get_voice_call(call_id)
            if not current:
                return
            with call_lock:
                current["tracks"][(user_id, track.kind)] = track
                other_id = current["receiver"] if user_id == current["caller"] else current["caller"]
                other_sender = current["senders"].get(other_id, {}).get(track.kind)
            if other_sender:
                other_sender.replaceTrack(voice_relay.subscribe(track))

        asyncio.create_task(route_media())

    with call_lock:
        call["pcs"][user_id] = pc
        call["senders"][user_id] = {
            "audio": audio_transceiver.sender,
            "video": video_transceiver.sender
        }
        other_id = call["receiver"] if user_id == call["caller"] else call["caller"]
        other_audio = call["tracks"].get((other_id, "audio"))
        other_video = call["tracks"].get((other_id, "video"))

    if other_audio:
        audio_transceiver.sender.replaceTrack(voice_relay.subscribe(other_audio))
    if other_video:
        video_transceiver.sender.replaceTrack(voice_relay.subscribe(other_video))

    await pc.setRemoteDescription(RTCSessionDescription(sdp=offer_sdp, type=offer_type))
    answer = await pc.createAnswer()
    await pc.setLocalDescription(answer)

    with call_lock:
        current = voice_calls.get(str(call_id))
        if current:
            current["status"] = "connecting"

    return {"type": pc.localDescription.type, "sdp": pc.localDescription.sdp}


class Handler(BaseHTTPRequestHandler):

    def setup(self):
        super().setup()
        self.request.settimeout(300)

    def log_message(self, fmt, *args):
        print(
            "%s - %s" % (
                self.address_string(),
                fmt % args
            ),
            flush=True
        )

    def send_json(self, data, status=200):
        raw = json_bytes(data)

        self.send_response(status)
        self.send_header(
            "Content-Type",
            "application/json; charset=utf-8"
        )
        self.send_header("Content-Length", str(len(raw)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.end_headers()

        self.wfile.write(raw)

    def read_json(self):
        try:
            size = int(self.headers.get("Content-Length", "0"))
        except ValueError:
            raise ValueError("Некорректный размер запроса.")

        if size < 1 or size > 100000:
            raise ValueError("Некорректный размер запроса.")

        raw = self.rfile.read(size)

        if len(raw) != size:
            raise ValueError("Запрос получен не полностью.")

        try:
            return json.loads(raw.decode("utf-8"))
        except (json.JSONDecodeError, UnicodeDecodeError):
            raise ValueError("Некорректный JSON.")

    def auth_user(self):
        header = self.headers.get("Authorization", "")
        token = header[7:] if header.startswith("Bearer ") else ""
        return get_user_by_token(token)

    def require_user(self):
        user = self.auth_user()

        if not user:
            self.send_json({
                "success": False,
                "error": "Требуется войти в аккаунт."
            }, 401)
            return None

        return user

    def serve_upload(self, path):
        user = self.require_user()

        if not user:
            return

        relative = Path(unquote(path[len("/uploads/"):]))

        if relative.is_absolute() or ".." in relative.parts:
            self.send_json({
                "success": False,
                "error": "Некорректный путь."
            }, 400)
            return

        target = (UPLOAD_DIR / relative).resolve()

        if UPLOAD_DIR.resolve() not in target.parents:
            self.send_json({
                "success": False,
                "error": "Файл не найден."
            }, 404)
            return

        if not target.is_file():
            self.send_json({
                "success": False,
                "error": "Файл не найден."
            }, 404)
            return

        relative_url = "/" + path.lstrip("/")
        allowed = False

        with db_lock, connect() as c:
            if relative.parts and relative.parts[0] == "files":
                stored = target.name

                allowed = bool(c.execute(
                    """SELECT 1 FROM messages
                       WHERE stored_name=?
                       AND (sender_id=? OR receiver_id=?)
                       LIMIT 1""",
                    (stored, user["id"], user["id"])
                ).fetchone())

            elif relative.parts and relative.parts[0] == "avatars":
                avatar_row = c.execute(
                    "SELECT id FROM users WHERE avatar=?",
                    (relative_url,)
                ).fetchone()

                if avatar_row:
                    owner_id = avatar_row["id"]

                    allowed = (
                        owner_id == user["id"]
                        or bool(c.execute(
                            """SELECT 1 FROM contacts
                               WHERE (user_id=? AND contact_id=?)
                                  OR (user_id=? AND contact_id=?)
                               LIMIT 1""",
                            (
                                user["id"], owner_id,
                                owner_id, user["id"]
                            )
                        ).fetchone())
                    )

        if not allowed:
            self.send_json({
                "success": False,
                "error": "Нет доступа к этому файлу."
            }, 403)
            return

        mime = mimetypes.guess_type(target.name)[0]

        if not mime:
            mime = "application/octet-stream"

        try:
            size = target.stat().st_size

            self.send_response(200)
            self.send_header("Content-Type", mime)
            self.send_header("Content-Length", str(size))
            self.send_header("X-Content-Type-Options", "nosniff")
            self.send_header("Cache-Control", "private, no-store")
            self.end_headers()

            with open(target, "rb") as f:
                shutil.copyfileobj(f, self.wfile, 64 * 1024)

        except (OSError, BrokenPipeError):
            return

    def do_GET(self):
        parsed = urlparse(self.path)
        path = parsed.path

        if path == "/":
            raw = HTML.encode("utf-8")

            self.send_response(200)
            self.send_header(
                "Content-Type",
                "text/html; charset=utf-8"
            )
            self.send_header("Content-Length", str(len(raw)))
            self.send_header("X-Content-Type-Options", "nosniff")
            self.end_headers()
            self.wfile.write(raw)
            return

        if path.startswith("/uploads/"):
            self.serve_upload(path)
            return

        if path == "/status":
            self.send_json({
                "success": True,
                "status": "online"
            })
            return

        if not path.startswith("/api/"):
            self.send_json({
                "success": False,
                "error": "Not Found"
            }, 404)
            return

        user = self.require_user()

        if not user:
            return

        if path == "/api/calls/ice":
            self.send_json({"success": True, "iceServers": voice_ice_servers()})
            return

        if path == "/api/calls/incoming":
            found = None
            now = time.time()
            with call_lock:
                for call in list(voice_calls.values()):
                    if call["receiver"] == user["id"] and call["status"] == "ringing":
                        if now - call["created"] > 50:
                            continue
                        found = {
                            "call_id": call["id"],
                            "from_id": call["caller"],
                            "from_name": call["caller_name"],
                            "from_nick": call["caller_nick"]
                        }
                        break
            self.send_json({"success": True, "call": found})
            return

        if path == "/api/calls/state":
            call_id = parse_qs(parsed.query).get("call_id", [""])[0]
            call = _get_voice_call(call_id)
            if not _is_call_member(call, user["id"]):
                self.send_json({"success": False, "error": "Звонок не найден."}, 404)
                return
            if call["status"] == "ringing" and time.time() - call["created"] > 50:
                with call_lock:
                    call["status"] = "missed"
                run_rtc(_close_voice_call(call_id), timeout=15)
            other_id = call["receiver"] if user["id"] == call["caller"] else call["caller"]
            with call_lock:
                remote_camera_on = bool(call.get("camera_on", {}).get(other_id, False))
                call_status = call["status"]
            self.send_json({
                "success": True,
                "status": call_status,
                "remote_camera_on": remote_camera_on
            })
            return

        if path == "/api/me":
            self.send_json({
                "success": True,
                "user": {
                    "id": user["id"],
                    "nick": user["nick"],
                    "name": user["name"],
                    "avatar": user["avatar"]
                }
            })
            return

        if path == "/api/contacts":
            with db_lock, connect() as c:
                rows = c.execute(
                    """SELECT u.id,u.nick,u.name,u.avatar
                       FROM contacts x
                       JOIN users u ON u.id=x.contact_id
                       WHERE x.user_id=?
                       ORDER BY u.name COLLATE NOCASE""",
                    (user["id"],)
                ).fetchall()

            self.send_json({
                "success": True,
                "contacts": [dict(r) for r in rows]
            })
            return

        if path == "/api/messages":
            try:
                peer = int(
                    parse_qs(parsed.query).get("with", ["0"])[0]
                )

                if peer <= 0:
                    raise ValueError

            except ValueError:
                self.send_json({
                    "success": False,
                    "error": "Не выбран контакт."
                }, 400)
                return

            with db_lock, connect() as c:
                allowed = c.execute(
                    """SELECT 1 FROM contacts
                       WHERE user_id=? AND contact_id=?""",
                    (user["id"], peer)
                ).fetchone()

                if not allowed:
                    self.send_json({
                        "success": False,
                        "error": "Контакт не найден."
                    }, 404)
                    return

                rows = c.execute(
                    """SELECT * FROM messages
                       WHERE ((sender_id=? AND receiver_id=?)
                           OR (sender_id=? AND receiver_id=?))
                       AND id NOT IN (
                           SELECT message_id FROM message_hides
                           WHERE user_id=?
                       )
                       ORDER BY id LIMIT 500""",
                    (
                        user["id"], peer,
                        peer, user["id"],
                        user["id"]
                    )
                ).fetchall()

            messages = []

            for row in rows:
                messages.append({
                    "id": row["id"],
                    "kind": row["kind"],
                    "text": row["text"],
                    "name": row["filename"],
                    "url": (
                        "/uploads/files/" + row["stored_name"]
                        if row["stored_name"] else None
                    ),
                    "time": row["created"],
                    "mine": row["sender_id"] == user["id"]
                })

            self.send_json({
                "success": True,
                "messages": messages
            })
            return

        self.send_json({
            "success": False,
            "error": "Not Found"
        }, 404)

    def do_POST(self):
        path = urlparse(self.path).path

        if path in ("/api/upload", "/api/avatar"):
            self.handle_upload(path)
            return

        if path == "/api/register":
            self.handle_register()
            return

        if path == "/api/login":
            self.handle_login()
            return

        user = self.require_user()

        if not user:
            return

        # ВЫХОД ИЗ АККАУНТА
        # Удаляем только текущую сессию, остальные устройства
        # остаются авторизованными.
        if path == "/api/logout":
            header = self.headers.get("Authorization", "")
            token = header[7:] if header.startswith("Bearer ") else ""

            if not token:
                self.send_json({
                    "success": False,
                    "error": "Сессия не найдена."
                }, 401)
                return

            token_hash = hashlib.sha256(token.encode()).hexdigest()

            with db_lock, connect() as c:
                c.execute(
                    "DELETE FROM sessions WHERE token_hash=?",
                    (token_hash,)
                )

            self.send_json({"success": True})
            return

        # DimaNet Voice API
        if path == "/api/calls/start":
            try:
                data = self.read_json()
                peer_id = int(data.get("to", 0))
                if peer_id <= 0 or peer_id == user["id"]:
                    raise ValueError("Неверный собеседник.")
                with db_lock, connect() as c:
                    allowed = c.execute(
                        "SELECT 1 FROM contacts WHERE user_id=? AND contact_id=?",
                        (user["id"], peer_id)
                    ).fetchone()
                    peer = c.execute(
                        "SELECT name,nick FROM users WHERE id=?",
                        (peer_id,)
                    ).fetchone()
                if not allowed or not peer:
                    raise ValueError("Сначала добавьте собеседника в контакты.")
                with call_lock:
                    now = time.time()
                    for old_id, old_call in list(voice_calls.items()):
                        if old_call.get("status") in ("ended", "declined", "missed") and now - old_call.get("closed_at", old_call.get("created", now)) > 180:
                            voice_calls.pop(old_id, None)
                    busy = any(
                        user["id"] in (x["caller"], x["receiver"])
                        and x["status"] in ("ringing", "accepted", "connecting", "active")
                        for x in voice_calls.values()
                    )
                    if busy:
                        raise ValueError("Вы уже участвуете в другом звонке.")
                    call_id = secrets.token_urlsafe(18)
                    voice_calls[call_id] = {
                        "id": call_id,
                        "caller": user["id"],
                        "receiver": peer_id,
                        "caller_name": user["name"],
                        "caller_nick": user["nick"],
                        "status": "ringing",
                        "created": time.time(),
                        "pcs": {},
                        "tracks": {},
                        "senders": {},
                        "camera_on": {user["id"]: False, peer_id: False}
                    }
                self.send_json({"success": True, "call_id": call_id})
            except (ValueError, TypeError) as e:
                self.send_json({"success": False, "error": str(e)}, 400)
            return

        if path in ("/api/calls/accept", "/api/calls/decline", "/api/calls/hangup"):
            try:
                data = self.read_json()
                call_id = str(data.get("call_id", ""))
                call = _get_voice_call(call_id)
                if not _is_call_member(call, user["id"]):
                    raise ValueError("Звонок не найден.")
                if path.endswith("/accept"):
                    if call["receiver"] != user["id"] or call["status"] != "ringing":
                        raise ValueError("Нельзя принять этот звонок.")
                    with call_lock:
                        call["status"] = "accepted"
                    self.send_json({"success": True})
                else:
                    final_status = "declined" if path.endswith("/decline") else "ended"
                    with call_lock:
                        call["status"] = final_status
                    run_rtc(_close_voice_call(call_id), timeout=15)
                    self.send_json({"success": True})
            except (ValueError, TypeError) as e:
                self.send_json({"success": False, "error": str(e)}, 400)
            except Exception as e:
                self.send_json({"success": False, "error": "Ошибка завершения звонка: " + str(e)}, 500)
            return

        if path == "/api/calls/camera-state":
            try:
                data = self.read_json()
                call_id = str(data.get("call_id", ""))
                enabled = data.get("enabled")
                if not isinstance(enabled, bool):
                    raise ValueError("Некорректное состояние камеры.")
                call = _get_voice_call(call_id)
                if not _is_call_member(call, user["id"]):
                    raise ValueError("Звонок не найден.")
                if call["status"] not in ("accepted", "connecting", "active"):
                    raise ValueError("Звонок ещё не подключён.")
                with call_lock:
                    call.setdefault("camera_on", {})[user["id"]] = enabled
                self.send_json({"success": True, "enabled": enabled})
            except (ValueError, TypeError) as e:
                self.send_json({"success": False, "error": str(e)}, 400)
            return

        if path == "/api/calls/offer":
            try:
                data = self.read_json()
                call_id = str(data.get("call_id", ""))
                sdp = str(data.get("sdp", ""))
                offer_type = str(data.get("type", "offer"))
                if len(sdp) > 200000 or not sdp or offer_type != "offer":
                    raise ValueError("Некорректное описание аудиосоединения.")
                answer = run_rtc(
                    _create_voice_peer(call_id, user["id"], sdp, offer_type),
                    timeout=40
                )
                self.send_json({"success": True, **answer})
            except ValueError as e:
                self.send_json({"success": False, "error": str(e)}, 400)
            except Exception as e:
                self.send_json({"success": False, "error": "Не удалось установить аудио- и видеосоединение: " + str(e)}, 500)
            return

        try:
            data = self.read_json()

            if path == "/api/contacts":
                nick = str(
                    data.get("nick", "")
                ).strip().lstrip("@")

                if not USERNAME_RE.fullmatch(nick):
                    raise ValueError("Некорректный никнейм.")

                now = datetime.now().isoformat(timespec="seconds")

                with db_lock, connect() as c:
                    peer = c.execute(
                        """SELECT id FROM users
                           WHERE nick=? COLLATE NOCASE""",
                        (nick,)
                    ).fetchone()

                    if not peer:
                        raise ValueError(
                            "Пользователь с таким ником не найден."
                        )

                    if peer["id"] == user["id"]:
                        raise ValueError(
                            "Нельзя добавить самого себя."
                        )

                    c.execute(
                        """INSERT OR IGNORE INTO contacts
                           (user_id,contact_id,created)
                           VALUES(?,?,?)""",
                        (user["id"], peer["id"], now)
                    )

                    c.execute(
                        """INSERT OR IGNORE INTO contacts
                           (user_id,contact_id,created)
                           VALUES(?,?,?)""",
                        (peer["id"], user["id"], now)
                    )

                self.send_json({"success": True})
                return

            if path == "/api/messages":
                peer = int(data.get("to", 0))
                text = str(data.get("text", "")).strip()

                if not text or len(text) > 4000:
                    raise ValueError(
                        "Сообщение пустое или слишком длинное."
                    )

                with db_lock, connect() as c:
                    allowed = c.execute(
                        """SELECT 1 FROM contacts
                           WHERE user_id=? AND contact_id=?""",
                        (user["id"], peer)
                    ).fetchone()

                    if not allowed:
                        raise ValueError(
                            "Сначала добавьте контакт."
                        )

                    c.execute(
                        """INSERT INTO messages
                           (sender_id,receiver_id,kind,text,created)
                           VALUES(?,?,'text',?,?)""",
                        (
                            user["id"],
                            peer,
                            text,
                            datetime.now().strftime("%H:%M")
                        )
                    )

                self.send_json({"success": True})
                return

            if path == "/api/profile":
                name = str(data.get("name", "")).strip()

                if not name or len(name) > 40:
                    raise ValueError(
                        "Имя должно содержать от 1 до 40 символов."
                    )

                with db_lock, connect() as c:
                    c.execute(
                        "UPDATE users SET name=? WHERE id=?",
                        (name, user["id"])
                    )

                self.send_json({"success": True})
                return

            self.send_json({
                "success": False,
                "error": "Not Found"
            }, 404)

        except (ValueError, sqlite3.Error) as e:
            self.send_json({
                "success": False,
                "error": str(e)
            }, 400)

    # --------------------------------------------------------
    # РЕГИСТРАЦИЯ
    # --------------------------------------------------------

    def handle_register(self):
        ip = get_client_ip(self)

        if not rate_allowed(
            ip, "register", REGISTER_LIMIT, REGISTER_WINDOW
        ):
            self.send_json({
                "success": False,
                "error": "Слишком много регистраций. Попробуйте позже."
            }, 429)
            return

        try:
            data = self.read_json()

            nick = str(data.get("nick", "")).strip()
            password = str(data.get("pass", ""))
            name = str(data.get("name", "")).strip()

            if not USERNAME_RE.fullmatch(nick):
                raise ValueError(
                    "Ник: 3–24 символа, латиница, цифры и _."
                )

            if (
                len(password) < 8
                or len(password) > 128
                or re.search(r"[А-Яа-яЁё]", password)
            ):
                raise ValueError(
                    "Пароль: минимум 8 символов, русские буквы запрещены."
                )

            if not name or len(name) > 40:
                raise ValueError(
                    "Укажи имя длиной от 1 до 40 символов."
                )

            password_hash, salt = hash_password(password)

            with db_lock, connect() as c:
                c.execute(
                    """INSERT INTO users
                       (nick,password_hash,salt,name,created)
                       VALUES(?,?,?,?,?)""",
                    (
                        nick,
                        password_hash,
                        salt,
                        name,
                        datetime.now().isoformat(timespec="seconds")
                    )
                )

            self.send_json({"success": True})

        except sqlite3.IntegrityError:
            self.send_json({
                "success": False,
                "error": "Этот ник уже занят."
            }, 409)

        except ValueError as e:
            self.send_json({
                "success": False,
                "error": str(e)
            }, 400)

    # --------------------------------------------------------
    # ВХОД
    # --------------------------------------------------------

    def handle_login(self):
        ip = get_client_ip(self)

        if not rate_allowed(
            ip, "login", LOGIN_LIMIT, LOGIN_WINDOW
        ):
            self.send_json({
                "success": False,
                "error": "Слишком много попыток входа. Подождите 10 минут."
            }, 429)
            return

        try:
            data = self.read_json()

            nick = str(data.get("nick", "")).strip()
            password = str(data.get("pass", ""))

            if len(nick) > 24 or len(password) > 128:
                raise ValueError("Неверный ник или пароль.")

            with db_lock, connect() as c:
                row = c.execute(
                    """SELECT * FROM users
                       WHERE nick=? COLLATE NOCASE""",
                    (nick,)
                ).fetchone()

            if not row:
                raise ValueError("Неверный ник или пароль.")

            password_hash, _ = hash_password(
                password,
                bytes.fromhex(row["salt"])
            )

            if not hmac.compare_digest(
                password_hash,
                row["password_hash"]
            ):
                raise ValueError("Неверный ник или пароль.")

            token = secrets.token_urlsafe(32)
            token_hash = hashlib.sha256(token.encode()).hexdigest()

            with db_lock, connect() as c:
                c.execute(
                    """INSERT INTO sessions(token_hash,user_id,created)
                       VALUES(?,?,?)""",
                    (
                        token_hash,
                        row["id"],
                        datetime.now().isoformat(timespec="seconds")
                    )
                )

            self.send_json({
                "success": True,
                "token": token
            })

        except ValueError as e:
            self.send_json({
                "success": False,
                "error": str(e)
            }, 401)

    # --------------------------------------------------------
    # ЗАГРУЗКА ФАЙЛОВ И АВАТАРОК
    # --------------------------------------------------------

    def handle_upload(self, path):
        user = self.require_user()

        if not user:
            return

        is_avatar = path == "/api/avatar"
        quota_kind = "avatar" if is_avatar else "file"

        temp_path = None
        saved_path = None
        reserved = False

        try:
            try:
                length = int(
                    self.headers.get("Content-Length", "0")
                )
            except ValueError:
                raise ValueError("Некорректный размер запроса.")

            if length < 1:
                raise ValueError("Пустой запрос.")

            if length > MAX_REQUEST_BYTES:
                raise ValueError("Файл должен быть меньше 2 ГБ.")

            content_type = self.headers.get("Content-Type", "")

            parsed = parse_multipart_stream(
                self,
                content_type,
                length
            )

            temp_path = parsed["temp_path"]
            filename = parsed["filename"]
            mime = parsed["mime"]
            fields = parsed["fields"]

            if parsed["size"] >= 2 * 1024**3:
                raise ValueError("Файл должен быть меньше 2 ГБ.")

            recipient = None

            if not is_avatar:
                raw_to = fields.get("to", b"")

                try:
                    recipient = int(
                        raw_to.decode("utf-8").strip()
                    )
                except (ValueError, UnicodeDecodeError):
                    raise ValueError("Не выбран контакт.")

                if recipient <= 0:
                    raise ValueError("Не выбран контакт.")

                with db_lock, connect() as c:
                    allowed = c.execute(
                        """SELECT 1 FROM contacts
                           WHERE user_id=? AND contact_id=?""",
                        (user["id"], recipient)
                    ).fetchone()

                if not allowed:
                    raise ValueError("Сначала добавьте контакт.")

            if not reserve_upload(user["id"], quota_kind):
                limit = (
                    DAILY_AVATAR_LIMIT
                    if is_avatar
                    else DAILY_FILE_LIMIT
                )

                raise ValueError(
                    f"Достигнут дневной лимит: {limit} загрузок."
                )

            reserved = True

            scan_file(temp_path)

            # АВАТАРКА
            if is_avatar:
                ext = validate_avatar(temp_path, filename)

                stored = (
                    f"avatar_{user['id']}_{uuid.uuid4().hex}{ext}"
                )

                saved_path = AVATAR_DIR / stored
                relative_url = "/uploads/avatars/" + stored

                os.replace(temp_path, saved_path)
                temp_path = None

                with db_lock, connect() as c:
                    c.execute(
                        "UPDATE users SET avatar=? WHERE id=?",
                        (relative_url, user["id"])
                    )

                self.send_json({
                    "success": True,
                    "avatar": relative_url
                })
                return

            # ОБЫЧНЫЙ ФАЙЛ ИЛИ ИЗОБРАЖЕНИЕ
            detected = detect_image_type(temp_path)

            if detected:
                kind, real_ext, real_mime = detected
                ext = real_ext
            else:
                kind = "file"
                ext = Path(filename).suffix.lower()[:12]

                if not re.fullmatch(r"\.[a-z0-9]{1,11}", ext):
                    ext = ""

            stored = f"file_{uuid.uuid4().hex}{ext}"
            saved_path = FILE_DIR / stored

            os.replace(temp_path, saved_path)
            temp_path = None

            # СОХРАНЕНИЕ СООБЩЕНИЯ В БАЗУ
            try:
                with db_lock, connect() as c:
                    c.execute(
                        """INSERT INTO messages
                           (sender_id,receiver_id,kind,text,
                            filename,stored_name,created)
                           VALUES(?,?,?,'',?,?,?)""",
                        (
                            user["id"],
                            recipient,
                            kind,
                            filename,
                            stored,
                            datetime.now().strftime("%H:%M")
                        )
                    )

            except Exception:
                if saved_path.exists():
                    saved_path.unlink(missing_ok=True)
                raise

            self.send_json({"success": True})

        except ValueError as e:
            if saved_path and saved_path.exists():
                saved_path.unlink(missing_ok=True)

            if reserved:
                release_upload(user["id"], quota_kind)

            self.send_json({
                "success": False,
                "error": str(e)
            }, 400)

        except (RuntimeError, OSError, sqlite3.Error) as e:
            if saved_path and saved_path.exists():
                saved_path.unlink(missing_ok=True)

            if reserved:
                release_upload(user["id"], quota_kind)

            self.send_json({
                "success": False,
                "error": str(e) or "Ошибка обработки файла."
            }, 500)

        finally:
            if temp_path and temp_path.exists():
                try:
                    temp_path.unlink()
                except OSError:
                    pass

    # --------------------------------------------------------
    # ИЗМЕНЕНИЕ СООБЩЕНИЙ
    # --------------------------------------------------------

    def do_PATCH(self):
        parsed = urlparse(self.path)

        match = re.fullmatch(
            r"/api/messages/(\d+)",
            parsed.path
        )

        if not match:
            self.send_json({
                "success": False,
                "error": "Сообщение не найдено."
            }, 404)
            return

        user = self.require_user()

        if not user:
            return

        try:
            message_id = int(match.group(1))
            data = self.read_json()
            text = str(data.get("text", "")).strip()

            if not text or len(text) > 4000:
                raise ValueError(
                    "Сообщение должно содержать от 1 до 4000 символов."
                )

            with db_lock, connect() as c:
                row = c.execute(
                    """SELECT sender_id,kind
                       FROM messages WHERE id=?""",
                    (message_id,)
                ).fetchone()

                if not row:
                    raise ValueError("Сообщение не найдено.")

                if row["sender_id"] != user["id"]:
                    raise ValueError(
                        "Можно изменять только свои сообщения."
                    )

                if row["kind"] != "text":
                    raise ValueError(
                        "Можно изменять только текстовые сообщения."
                    )

                c.execute(
                    "UPDATE messages SET text=? WHERE id=?",
                    (text, message_id)
                )

            self.send_json({"success": True})

        except ValueError as e:
            self.send_json({
                "success": False,
                "error": str(e)
            }, 400)

    # --------------------------------------------------------
    # УДАЛЕНИЕ СООБЩЕНИЙ
    # --------------------------------------------------------

    def do_DELETE(self):
        parsed = urlparse(self.path)

        match = re.fullmatch(
            r"/api/messages/(\d+)",
            parsed.path
        )

        if not match:
            self.send_json({
                "success": False,
                "error": "Сообщение не найдено."
            }, 404)
            return

        user = self.require_user()

        if not user:
            return

        try:
            message_id = int(match.group(1))
            mode = parse_qs(parsed.query).get("mode", ["me"])[0]
            stored_name = None

            with db_lock, connect() as c:
                row = c.execute(
                    """SELECT sender_id,receiver_id,stored_name
                       FROM messages WHERE id=?""",
                    (message_id,)
                ).fetchone()

                if not row:
                    raise ValueError("Сообщение не найдено.")

                if user["id"] not in (
                    row["sender_id"],
                    row["receiver_id"]
                ):
                    raise ValueError(
                        "Нет доступа к этому сообщению."
                    )

                if mode == "all":
                    if row["sender_id"] != user["id"]:
                        raise ValueError(
                            "Можно удалить у всех только своё сообщение."
                        )

                    stored_name = row["stored_name"]

                    c.execute(
                        "DELETE FROM messages WHERE id=?",
                        (message_id,)
                    )

                elif mode == "me":
                    c.execute(
                        """INSERT OR IGNORE INTO message_hides
                           (message_id,user_id) VALUES(?,?)""",
                        (message_id, user["id"])
                    )

                else:
                    raise ValueError("Неизвестный режим удаления.")

            if stored_name:
                file_path = FILE_DIR / stored_name

                if file_path.exists():
                    try:
                        file_path.unlink()
                    except OSError:
                        pass

            self.send_json({"success": True})

        except ValueError as e:
            self.send_json({
                "success": False,
                "error": str(e)
            }, 400)

    # --------------------------------------------------------
    # OPTIONS
    # --------------------------------------------------------

    def do_OPTIONS(self):
        self.send_response(204)
        self.send_header(
            "Allow",
            "GET, POST, PATCH, DELETE, OPTIONS"
        )
        self.send_header("Content-Length", "0")
        self.end_headers()


# ============================================================
# АДМИН-КОНСОЛЬ
# ============================================================

def admin_console():
    print("\nКоманды: help | users | stats | stop")

    while True:
        try:
            cmd = input("DimaNet admin> ").strip().lower()

            if cmd == "help":
                print(
                    "users — список аккаунтов\n"
                    "stats — статистика\n"
                    "stop — подсказка по остановке"
                )

            elif cmd == "users":
                with db_lock, connect() as c:
                    for row in c.execute(
                        """SELECT id,nick,name,created
                           FROM users ORDER BY id"""
                    ):
                        print(
                            f'ID {row["id"]} | @{row["nick"]} | '
                            f'{row["name"]} | {row["created"]}'
                        )

            elif cmd == "stats":
                with db_lock, connect() as c:
                    users_count = c.execute(
                        "SELECT COUNT(*) FROM users"
                    ).fetchone()[0]

                    messages_count = c.execute(
                        "SELECT COUNT(*) FROM messages"
                    ).fetchone()[0]

                    files_count = c.execute(
                        "SELECT COUNT(*) FROM messages "
                        "WHERE stored_name IS NOT NULL"
                    ).fetchone()[0]

                print(
                    "Аккаунтов:", users_count,
                    "| Сообщений:", messages_count,
                    "| Файлов:", files_count
                )

            elif cmd == "stop":
                print(
                    "Для остановки сервера закрой окно DimaNet."
                )

            elif cmd:
                print("Неизвестная команда. Введи help.")

        except (EOFError, KeyboardInterrupt):
            return

        except Exception as e:
            print("Ошибка:", e)


# ============================================================
# ЗАПУСК
# ============================================================

if __name__ == "__main__":
    init_db()

    print("================================")
    print("       DIMANET MESSENGER")
    print("================================")
    print("Папка данных:", DATA_DIR)
    print(f"Адрес: http://127.0.0.1:{PORT}/")
    print("Лимит файлов в день:", DAILY_FILE_LIMIT)
    print("Лимит аватарок в день:", DAILY_AVATAR_LIMIT)
    print("Максимальный размер: меньше 2 ГБ")
    print("Проверка ClamAV:", CLAMSCAN)
    print("DimaNet Voice: серверный WebRTC-аудиорелей включён")
    print("================================")

    Thread(
        target=admin_console,
        daemon=True
    ).start()

    server = ThreadingHTTPServer(
        (HOST, PORT),
        Handler
    )

    try:
        server.serve_forever()

    except KeyboardInterrupt:
        print("\nDimaNet остановлен.")

    finally:
        server.server_close()
