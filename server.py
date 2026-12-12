#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""searchmcp — 面向人类的中文搜索 MCP 服务（纯标准库，零第三方依赖）

  python server.py --http --port 8766            SSE + 无状态 HTTP，供 ESP32 设备使用
  python server.py --http --host 0.0.0.0 --port 8766
  python server.py                                stdio 传输（本地 MCP 客户端）

接口：
  GET  /sse       MCP SSE 传输（首个事件 endpoint=/messages?session_id=...）
  POST /messages  带 session 的 JSON-RPC，响应从 SSE 推送
  POST /mcp       无状态 JSON-RPC，直接返回 JSON
  GET  /health

工具：bing_search / crawl_webpage / answer
"""

import argparse
import gzip
import html as _html
import ipaddress
import json
import queue
import re
import socket
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
import zlib
from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

VERSION = "2.0.0"
SERVER_INFO = {"name": "searchmcp", "version": VERSION}
PROTO = "2025-06-18"

UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36")

SEARCH_TIMEOUT = 8
CRAWL_TIMEOUT = 12
MAX_HTML = 900 * 1024
MAX_TEXT = 6000

_PRIVATE = tuple(ipaddress.ip_network(n) for n in (
    "0.0.0.0/8", "10.0.0.0/8", "100.64.0.0/10", "127.0.0.0/8",
    "169.254.0.0/16", "172.16.0.0/12", "192.168.0.0/16", "224.0.0.0/4",
    "::1/128", "fc00::/7", "fe80::/10",
))

_WS = re.compile("[ \t\r\n\f\v\u00a0\u2002\u2003\u3000]+")
_TAG = re.compile(r"<[^>]+>")
_DROP = re.compile(r"<(script|style|noscript|iframe|svg|form|nav|footer|aside|header|"
                   r"button|select|textarea|template)[^>]*>.*?</\1>", re.S | re.I)
_VOID = re.compile(r"<(input|img|source|track|embed|area|base|link|meta)\b[^>]*>", re.I)
_HR = re.compile(r"<(hr|br)\b[^>]*>", re.I)
_BREAK = re.compile(r"</(p|div|li|ul|ol|h[1-6]|tr|td|th|blockquote|pre|section|article|"
                    r"dd|dt|figcaption|table)\s*>", re.I)
_COMMENT = re.compile(r"<!--.*?-->", re.S)
_CHARSET = re.compile(rb'charset=["\']?([\w-]+)', re.I)
_ITEM = re.compile(r"<item>(.*?)</item>", re.S)
_RSS_T = re.compile(r"<title>(.*?)</title>", re.S)
_RSS_L = re.compile(r"<link>(.*?)</link>", re.S)
_RSS_D = re.compile(r"<description>(.*?)</description>", re.S)
_H2A = re.compile(r"<h2[^>]*>\s*<a[^>]*href=\"(.*?)\"[^>]*>(.*?)</a>", re.S)
_CAP = re.compile(r'<div class="b_caption"[^>]*>(.*?)</div>', re.S)
_BLOCK = re.compile(r"<(/?)(div|section|article|main)\b[^>]*>", re.I)
_TRACK = re.compile(r"(utm_[a-z]+|from|spm|share|ref|source|src|fr|_t)=", re.I)
_SENT = re.compile(r"[。！？!?；;\n]")
_JUNK = ("登录", "注册", "首页", "客户端", "扫码", "下载APP", "隐私政策", "用户协议")

_SNIP = {}
_SNIP_MAX = 400
_SNIP_LOCK = threading.Lock()


class FetchError(Exception):
    pass


def _fetch(url, tmo=SEARCH_TIMEOUT, limit=MAX_HTML, referer=None):
    h = {
        "User-Agent": UA,
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "zh-CN,zh;q=0.9,en;q=0.6",
        "Accept-Encoding": "gzip, deflate",
        "Connection": "close",
    }
    if referer:
        h["Referer"] = referer
    req = urllib.request.Request(url, headers=h)
    try:
        r = urllib.request.urlopen(req, timeout=tmo)
    except urllib.error.HTTPError as e:
        return e.code, e.headers, b""
    except Exception:
        return None, None, b""
    try:
        with r:
            raw = r.read(limit)
            enc = (r.headers.get("Content-Encoding") or "").lower()
            if enc == "gzip":
                try:
                    raw = gzip.decompress(raw)
                except Exception:
                    pass
            elif enc == "deflate":
                try:
                    raw = zlib.decompress(raw)
                except Exception:
                    pass
            return r.status, r.headers, raw
    except Exception:
        return None, None, b""


def _decode(raw, headers):
    cs = None
    try:
        if headers is not None:
            cs = headers.get_content_charset()
    except Exception:
        cs = None
    if not cs:
        m = _CHARSET.search(raw[:4096])
        if m:
            cs = m.group(1).decode("ascii", "ignore")
    for c in (cs, "utf-8", "gb18030"):
        if not c:
            continue
        try:
            return raw.decode(c)
        except Exception:
            pass
    return raw.decode("utf-8", "replace")


def _safe_url(u):
    p = urllib.parse.urlsplit(u or "")
    if p.scheme not in ("http", "https"):
        return False
    host = p.hostname or ""
    if not host or host == "localhost" or host.endswith(".local"):
        return False
    try:
        for info in socket.getaddrinfo(host, None):
            ip = ipaddress.ip_address(info[4][0])
            for net in _PRIVATE:
                if ip in net:
                    return False
    except Exception:
        return False
    return True


def _clean(s):
    if not s:
        return ""
    s = _html.unescape(s)
    s = _TAG.sub(" ", s)
    s = _WS.sub(" ", s).strip()
    s = re.sub(r"(阅读更多|查看更多|展开全文)$", "", s).strip()
    return s


def _norm_url(u):
    u = (u or "").strip()
    p = urllib.parse.urlsplit(u)
    qs = [kv for kv in p.query.split("&") if kv and not _TRACK.match(kv)]
    return urllib.parse.urlunsplit((p.scheme.lower(), p.netloc.lower(),
                                    p.path.rstrip("/") or "/", "&".join(qs), ""))


def _snip_put(url, text):
    if not text:
        return
    k = _norm_url(url)
    with _SNIP_LOCK:
        if len(_SNIP) >= _SNIP_MAX:
            try:
                _SNIP.pop(next(iter(_SNIP)))
            except Exception:
                pass
        _SNIP[k] = text


def _snip_get(url):
    with _SNIP_LOCK:
        return _SNIP.get(_norm_url(url))


def _rss_search(q):
    u = "https://cn.bing.com/search?format=rss&mkt=zh-CN&q=" + urllib.parse.quote(q)
    code, hd, raw = _fetch(u, SEARCH_TIMEOUT, 256 * 1024)
    if code != 200 or not raw:
        return []
    x = _decode(raw, hd)
    out = []
    for it in _ITEM.findall(x):
        t = _RSS_T.search(it)
        l = _RSS_L.search(it)
        d = _RSS_D.search(it)
        if not t or not l:
            continue
        out.append({
            "title": _clean(t.group(1)),
            "url": _html.unescape(l.group(1)).strip(),
            "snippet": _clean(d.group(1)) if d else "",
        })
    return out


def _clean_t(s):
    if not s:
        return ""
    s = _html.unescape(s)
    s = _TAG.sub("", s)
    s = _WS.sub(" ", s).strip()
    return re.sub(r"(阅读更多|查看更多|展开全文)$", "", s).strip()


def _parse_algo(x):
    out = []
    for b in re.split(r'<li class="b_algo"', x)[1:]:
        m = _H2A.search(b)
        if not m:
            continue
        cap = _CAP.search(b)
        out.append({
            "title": _clean_t(m.group(2)),
            "url": _html.unescape(m.group(1)).strip(),
            "snippet": _clean_t(cap.group(1)) if cap else "",
        })
    return out


def _search_html(url):
    code, hd, raw = _fetch(url, SEARCH_TIMEOUT, MAX_HTML)
    if code != 200 or not raw:
        return []
    return _parse_algo(_decode(raw, hd))


def _html_search(q, count):
    u = ("https://cn.bing.com/search?mkt=zh-CN&count=%d&q=" % min(20, count)) + urllib.parse.quote(q)
    return _search_html(u)


def _prepare(items, count):
    seen_u = set()
    seen_t = set()
    out = []
    for it in items:
        u = it.get("url") or ""
        t = (it.get("title") or "").strip()
        if not t or len(t) < 3:
            continue
        if not u.startswith(("http://", "https://")):
            continue
        host = urllib.parse.urlsplit(u).hostname or ""
        if "bing.com" in host or "bingj.com" in host:
            continue
        nu = _norm_url(u)
        if nu in seen_u:
            continue
        nt = re.sub(r"\s+", "", t.lower())[:60]
        if nt in seen_t:
            continue
        seen_u.add(nu)
        seen_t.add(nt)
        sn = it.get("snippet") or ""
        _snip_put(u, sn)
        out.append({
            "title": t,
            "url": u,
            "displayUrl": host,
            "snippet": sn,
            "uuid": uuid.uuid5(uuid.NAMESPACE_URL, u).hex,
        })
        if len(out) >= count:
            break
    return out


_STOPS = ("是谁", "是什么", "什么是", "怎么样", "怎么", "如何", "为什么", "多少", "有多",
          "请问", "介绍一下", "介绍", "一下", "吗", "呢", "的")
_NUMHEAD = re.compile(r"^([0-9]{3,4}年|[0-9]+月|[0-9]+日|[0-9]+)[\u4e00-\u9fa5]{2,}")


def _core(q):
    s = q.strip()
    for k in _STOPS:
        s = s.replace(k, "")
    s = re.sub(r"[？?！!。，,、\s\"“”']", "", s)
    return s or q.strip()


def _variants(q):
    core = _core(q)
    vs = [q]
    if core != q:
        vs.append(core)
    m = _NUMHEAD.match(core)
    if m:
        head = m.group(1)
        vs.append(core[len(head):] + " " + re.sub(r"[年月日]", "", head))
    return vs[:3]


def _relevance(it, cg):
    if not cg:
        return 0.0
    tg = _grams(it.get("title") or "")
    sg = _grams(it.get("snippet") or "")
    return 2.0 * len(cg & tg) / len(cg) + len(cg & sg) / len(cg)


def _batch(v, cg):
    try:
        rs = _rss_search(v)
    except Exception:
        return []
    for it in rs:
        it["_s"] = _relevance(it, cg)
    return rs


_MORE_SUFFIX = ("是什么", "原理", "教程", "介绍", "最新")
_TAIL_ASK = ("多长时间", "多久", "多远", "多大", "多高", "多重", "多少", "几年",
             "是谁", "是什么", "什么是", "怎么样", "怎么", "如何", "为什么",
             "介绍一下", "介绍", "一下", "吗", "呢", "的")


def _more_core(q):
    s = q.strip()
    changed = True
    while changed:
        changed = False
        for k in _TAIL_ASK:
            if s.endswith(k) and len(s) > len(k):
                s = s[:-len(k)].strip()
                changed = True
    s = re.sub(r"[？?！!。，,、\s\"“”']", "", s)
    return s or q.strip()


def _more_queries(q):
    out = []
    for v in _variants(q)[1:]:
        if v not in out:
            out.append(v)
    core = _more_core(q)
    if core and core != q.strip() and core not in out:
        out.append(core)
    sufs = _MORE_SUFFIX if len(core) <= 10 else ("是什么", "最新")
    for suf in sufs:
        v = (core + " " + suf).strip()
        if v != q.strip() and v not in out:
            out.append(v)
    return out


def _page(q, count, with_rss=True):
    rs = _html_search(q, count)
    if not with_rss:
        return rs
    extra = _rss_search(q)
    if not rs:
        return extra
    have = set(_norm_url(it.get("url") or "") for it in rs)
    for it in extra:
        nu = _norm_url(it.get("url") or "")
        if nu and nu not in have:
            have.add(nu)
            rs.append(it)
    return rs


def _cover(rs, cg):
    if not cg:
        return 0.0
    best = 0.0
    for it in rs:
        g = _grams(it.get("title") or "") | _grams(it.get("snippet") or "")
        c = len(cg & g) / len(cg)
        if c > best:
            best = c
    return best


_PICK = {}
_SUG = {}
_SEEN = {}
_EXP = {}


def _best_page(q, count):
    rs = _page(q, count)
    cg = _grams(_core(q))
    cov = _cover(rs, cg)
    used = q
    vs = _variants(q)[1:]
    if cov >= 0.5 or not vs:
        return rs, used
    for v in vs:
        r2 = _page(v, count)
        c2 = _cover(r2, cg)
        if c2 > cov + 0.05:
            rs, cov, used = r2, c2, v
        if cov >= 0.6:
            break
    return rs, used


def _suggest(q):
    u = "https://api.bing.com/osjson.aspx?query=" + urllib.parse.quote(q)
    code, hd, raw = _fetch(u, 6, 64 * 1024)
    if code != 200 or not raw:
        return []
    try:
        d = json.loads(_decode(raw, hd))
        return [s.strip() for s in d[1] if isinstance(s, str) and s.strip()]
    except Exception:
        return []


def _fresh(q, count, page):
    base = _PICK.get(q) or q
    seen = _SEEN.get(q)
    if seen is None:
        seen = set()
        _SEEN[q] = seen
    core = _grams(_core(base))
    cands = _SUG.get(q)
    if cands is None:
        s = _suggest(base)
        cands = [c for c in s if c.lower() != base.strip().lower()]
        if len(cands) > 24:
            cands = cands[:24]
        _SUG[q] = cands
    out = []
    idx = page - 1
    tries = 0
    expanded = q in _EXP
    t0 = time.time()
    while len(out) < count and tries < 4 and time.time() - t0 < 4.0:
        if idx >= len(cands):
            if expanded:
                break
            expanded = True
            _EXP[q] = 1
            extra = []
            for s in cands[:4]:
                for c in _suggest(s):
                    if c not in cands and len(core & _grams(c)) >= len(core) * 0.6:
                        extra.append(c)
            cands.extend(extra[:16])
            if idx >= len(cands):
                break
        v = cands[idx]
        idx += 1
        tries += 1
        rs = _page(v, count, False)
        if _cover(rs, core) < 0.3:
            continue
        for it in rs:
            nu = _norm_url(it.get("url") or "")
            if not nu or nu in seen:
                continue
            seen.add(nu)
            out.append(it)
            if len(out) >= count:
                break
    if out:
        return out
    mq = [v for v in _more_queries(base) if v != base]
    if not mq:
        return []
    start = min(page - 1, len(mq) - 1)
    for v in mq[start:start + 2]:
        rs = _page(v, count, False)
        if _cover(rs, core) < 0.3:
            continue
        for it in rs:
            nu = _norm_url(it.get("url") or "")
            if not nu or nu in seen:
                continue
            seen.add(nu)
            out.append(it)
            if len(out) >= count:
                break
        if out:
            return out
    return []


def search_raw(q, count=10, offset=0):
    page = max(0, offset // 10)
    if len(_PICK) > 64:
        _PICK.clear()
        _SUG.clear()
        _SEEN.clear()
        _EXP.clear()
    if page == 0:
        rs, used = _best_page(q, count)
        _PICK[q] = used
        out = _prepare(rs, count)
        _SEEN[q] = set(_norm_url(it["url"]) for it in out)
        return out
    return _prepare(_fresh(q, count, page), count)


def _ranked(q, count=10):
    vs = _variants(q)
    cg = _grams(_core(q))
    items = []
    with ThreadPoolExecutor(max_workers=len(vs)) as ex:
        futs = [ex.submit(_batch, v, cg) for v in vs]
        for i, f in enumerate(futs):
            for pos, it in enumerate(f.result()):
                it["_v"] = i
                it["_p"] = pos
                items.append(it)
    top = max((it["_s"] for it in items), default=0.0)
    for n in range(2):
        if top >= 0.5:
            break
        rs = _batch(_core(q), cg)
        if not rs:
            break
        for pos, it in enumerate(rs):
            it["_v"] = len(vs) + n
            it["_p"] = pos
            items.append(it)
        top = max(top, max(it["_s"] for it in rs))
    if not items:
        items = _html_search(q, count)
    seen = set()
    uniq = []
    for it in items:
        u = it["url"]
        if u in seen:
            continue
        seen.add(u)
        it.setdefault("_s", 0.0)
        uniq.append(it)
    uniq.sort(key=lambda it: (-it["_s"], it["_v"], it["_p"]))
    if uniq:
        floor = max(uniq[0]["_s"] * 0.35, 0.1)
        keep = [it for it in uniq if it["_s"] >= floor]
        if len(keep) < 5:
            ids = set(id(it) for it in keep)
            keep += [it for it in uniq[:5] if id(it) not in ids]
        uniq = keep
    return _prepare(uniq, count)


def _spans(h):
    stack = []
    out = []
    for m in _BLOCK.finditer(h):
        if not m.group(1):
            stack.append(m.end())
        elif stack:
            out.append((stack.pop(), m.start()))
    return out


def _main_html(h):
    arts = re.findall(r"<article\b[^>]*>(.*?)</article>", h, re.S | re.I)
    if arts:
        a = max(arts, key=len)
        if len(_TAG.sub("", a)) > 300:
            return a, True
    m = re.search(r"<main\b[^>]*>(.*?)</main>", h, re.S | re.I)
    if m and len(_TAG.sub("", m.group(1))) > 300:
        return m.group(1), True
    best = None
    bestsc = 0
    for s, e in sorted(_spans(h), key=lambda t: t[1] - t[0], reverse=True)[:8]:
        if e - s < 800:
            continue
        seg = h[s:e]
        tl = len(_TAG.sub("", seg))
        if tl < 300:
            continue
        ll = sum(len(_TAG.sub("", a)) for a in re.findall(r"<a\b.*?</a>", seg, re.S | re.I))
        sc = tl - 2 * ll
        if sc > bestsc:
            bestsc = sc
            best = seg
    if best:
        return best, True
    return h, False


_LINK = re.compile(r"<a\b[^>]*>(.*?)</a>", re.S | re.I)
_PUNCT = ("。", "！", "？", "，", "；", "：", "、", "”", "…")


def _drop_links(h):
    def rep(m):
        t = _WS.sub(" ", _html.unescape(_TAG.sub("", m.group(1)))).strip()
        if len(t) <= 12 and not any(c in t for c in _PUNCT):
            return " "
        return m.group(0)
    return _LINK.sub(rep, h)


def _lines(text, loose=False):
    out = []
    seen = set()
    for ln in text.split("\n"):
        ln = _WS.sub(" ", ln).strip()
        if not ln or ln in seen:
            continue
        if " > " in ln or "›" in ln or "»" in ln or "|" in ln and len(ln) < 20:
            continue
        if len(ln) < 6 and not ln.endswith(("。", "！", "？", "：", "”")):
            if not (loose and len(ln) >= 2 and " " not in ln
                    and not any(k in ln for k in _JUNK)):
                continue
        if len(ln) < 14 and any(k in ln for k in _JUNK):
            continue
        seen.add(ln)
        out.append(ln)
    return "\n".join(out)


def extract(h):
    h = _COMMENT.sub(" ", h)
    h = _DROP.sub(" ", h)
    h = _VOID.sub(" ", h)
    h = _drop_links(h)
    h, boxed = _main_html(h)
    h = _DROP.sub(" ", h)
    h = _drop_links(h)
    h = _HR.sub("\n", h)
    h = _BREAK.sub("\n", h)
    h = _TAG.sub("", h)
    return _lines(_html.unescape(h), boxed)


def crawl(url, limit=MAX_TEXT):
    if not _safe_url(url):
        raise FetchError("不支持的地址")
    code, hd, raw = _fetch(url, CRAWL_TIMEOUT, MAX_HTML, referer="https://cn.bing.com/")
    if code is None:
        raise FetchError("连接失败或超时")
    if code != 200:
        raise FetchError("HTTP %d" % code)
    if not raw:
        raise FetchError("空响应")
    ct = ""
    try:
        ct = (hd.get("Content-Type") or "").lower()
    except Exception:
        pass
    if ct and not any(k in ct for k in ("text/", "xml", "json")):
        raise FetchError("不支持的内容类型")
    txt = _decode(raw, hd)
    body = extract(txt) if ("html" in ct or "<html" in txt[:2000].lower()) else _lines(txt)
    body = body.strip()
    if len(body) < 80:
        raise FetchError("正文过短")
    return body[:limit]


def _sentences(t):
    out = []
    for s in _SENT.split(t):
        s = s.strip()
        if 10 <= len(s) <= 220:
            out.append(s)
    return out


def _grams(s):
    s = re.sub(r"\s+", "", (s or "").lower())
    return set(s[i:i + 2] for i in range(len(s) - 1))


_W_KEYS = ("天气", "气温", "温度", "下雨", "降雨", "降雪", "下雪", "空气质量",
           "多少度", "冷不冷", "热不热", "带伞")
_W_STRIP = ("今天", "明天", "后天", "现在", "实时", "当前", "怎么样", "如何", "查询",
            "一下", "请问", "预报", "天气", "气温", "温度", "多少度", "空气质量", "的")


def _weather_city(q):
    if not any(k in q for k in _W_KEYS):
        return None
    s = q
    for k in _W_STRIP:
        s = s.replace(k, "")
    return re.sub(r"[^\u4e00-\u9fa5A-Za-z]", "", s)


def _weather_answer(q):
    city = _weather_city(q)
    if city is None:
        return None
    url = "https://wttr.in/%s?format=j1&lang=zh-cn" % urllib.parse.quote(city)
    code, hd, raw = _fetch(url, 8, 512 * 1024)
    if code != 200 or not raw:
        return None
    try:
        d = json.loads(_decode(raw, hd))
        cur = d["current_condition"][0]
        day = d["weather"][0]
        area = d["nearest_area"][0]["areaName"][0]["value"]
        name = city if re.search(r"[\u4e00-\u9fa5]", city) else (area if city else "本地")
        desc = ""
        for k in ("lang_zh-cn", "lang_zh"):
            v = cur.get(k)
            if v:
                desc = v[0].get("value") or ""
                break
        if not desc:
            desc = (cur.get("weatherDesc") or [{"value": ""}])[0]["value"]
        rain = 0
        for hh in day.get("hourly") or []:
            try:
                rain = max(rain, int(hh.get("chanceofrain") or 0))
            except Exception:
                pass
        parts = ["%s %s %s℃（体感 %s℃）" % (name, desc, cur.get("temp_C"), cur.get("FeelsLikeC")),
                 "今日 %s~%s℃" % (day.get("mintempC"), day.get("maxtempC"))]
        if rain:
            parts.append("降水概率 %d%%" % rain)
        parts.append("湿度 %s%%" % cur.get("humidity"))
        parts.append("风 %skm/h" % cur.get("windspeedKmph"))
        ans = "，".join(parts)
    except Exception:
        return None
    return {
        "answer": ans,
        "source": {"title": "%s 实时天气" % name, "url": url.replace("?format=j1&lang=zh-cn", "")},
        "results": [],
    }


_LEAD = re.compile(r"^(导读|导语|摘要|前言|总结|小编|编辑|原标题|来源|本文|此文章|这篇文章|接下来|下面|首先|【|\[|\(|（)")
_NUMINT = ("多高", "多重", "多大", "多少", "几", "几年", "多远", "多久", "多长时间", "什么时候")
_DIGIT = re.compile(r"[0-9０-９]")


_DEF = re.compile(r"^.{0,55}(是|指的是|出生于|简称)")


def answer(q, count=3):
    w = _weather_answer(q)
    if w:
        return w
    rs = _ranked(q, max(count, 5))
    if not rs:
        return None
    cands = rs[:3]
    qg = _grams(_core(q))
    want_num = any(k in q for k in _NUMINT)
    want_book = "《" in q
    def_intent = any(k in q for k in ("是谁", "是什么", "什么是", "介绍", "定义", "含义", "是指"))
    best = None

    def _pick(s, r, pos, real):
        nonlocal best
        sc = (len(qg & _grams(s)) / max(1, len(qg))) if qg else 0
        sc += 0.12 if pos < 3 else 0
        sc += 0.06 if real else 0
        if _LEAD.match(s):
            sc -= 0.2
        if "《" in s and not want_book:
            sc -= 0.3
        if want_num and _DIGIT.search(s):
            sc += 0.15
        if _DEF.match(s):
            sc += 0.25
        if len(s) < 12:
            sc -= 0.1
        if best is None or sc > best[0]:
            best = (sc, s, r)

    if def_intent:
        for r in cands:
            for pos, s in enumerate(_sentences(r.get("snippet") or "")):
                _pick(s, r, pos, False)
    else:
        with ThreadPoolExecutor(max_workers=3) as ex:
            futs = [(ex.submit(crawl, r["url"], 2000), r) for r in cands]
            for fut, r in futs:
                try:
                    body = fut.result(timeout=CRAWL_TIMEOUT + 2)
                except Exception:
                    body = ""
                real = bool(body)
                if not body:
                    body = r.get("snippet") or ""
                for pos, s in enumerate(_sentences(body)):
                    _pick(s, r, pos, real)
    if best is None or best[0] < 0.25:
        r = rs[0]
        sn = (r.get("snippet") or "").strip()
        if sn:
            return {"answer": sn[:300], "source": r, "results": rs[:5]}
        if best is None:
            return None
    txt = best[1]
    if len(txt) > 360:
        txt = txt[:360] + "…"
    return {"answer": txt, "source": best[2], "results": rs[:5]}


def _tool_err(msg):
    return {"content": [{"type": "text", "text": msg}], "isError": True}


def _tool_search(args):
    q = str(args.get("query") or "").strip()
    if not q:
        return _tool_err("缺少 query")
    try:
        count = int(args.get("count") or 10)
    except Exception:
        count = 10
    count = max(1, min(20, count))
    try:
        offset = int(args.get("offset") or 0)
    except Exception:
        offset = 0
    offset = max(0, min(200, offset))
    rs = search_raw(q, count, offset)
    if not rs:
        return _tool_err("没有搜到结果")
    lines = []
    for i, r in enumerate(rs, 1):
        lines.append("%d. %s" % (i, r["title"]))
        lines.append("   %s" % r["url"])
        if r["snippet"]:
            lines.append("   %s" % r["snippet"])
    return {"content": [{"type": "text", "text": "\n".join(lines)}],
            "structuredContent": {"query": q, "totalResults": len(rs),
                                  "offset": offset, "results": rs}}


def _tool_crawl(args):
    urls = args.get("urls") or []
    if isinstance(urls, str):
        urls = [urls]
    uid_map = args.get("urlMap") or {}
    for u in args.get("uuids") or []:
        if isinstance(u, str) and u in uid_map:
            urls.append(uid_map[u])
    urls = [u.strip() for u in urls if isinstance(u, str) and u.strip()]
    if not urls:
        return _tool_err("缺少 urls")
    parts = []
    ok = 0
    for u in urls[:3]:
        try:
            body = crawl(u)
            parts.append("【%s】\n%s" % (u, body))
            ok += 1
        except FetchError as e:
            sn = _snip_get(u)
            if sn:
                parts.append("【%s】\n（站点限制访问，以下为搜索摘要）\n%s" % (u, sn))
                ok += 1
            else:
                parts.append("【%s】\n抓取失败：%s" % (u, e))
    if not ok:
        return _tool_err("抓取失败：" + parts[0].split("\n", 1)[-1])
    return {"content": [{"type": "text", "text": "\n\n".join(parts)}]}


def _tool_answer(args):
    q = str(args.get("query") or "").strip()
    if not q:
        return _tool_err("缺少 query")
    r = answer(q)
    if not r:
        return _tool_err("没有搜到结果")
    src = r["source"]
    txt = "答：%s\n来源：%s\n%s" % (r["answer"], src.get("title"), src.get("url"))
    return {"content": [{"type": "text", "text": txt}],
            "structuredContent": {"query": q, "answer": r["answer"],
                                  "source": {"title": src.get("title"), "url": src.get("url")},
                                  "results": r["results"]}}


TOOLS = [
    {"name": "bing_search", "description": "中文网页搜索，按 Bing 原始顺序返回结果，不做筛选；offset 用于翻取更多结果",
     "inputSchema": {"type": "object", "properties": {
         "query": {"type": "string"},
         "count": {"type": "integer", "minimum": 1, "maximum": 20, "default": 10},
         "offset": {"type": "integer", "minimum": 0, "default": 0}},
         "required": ["query"]}},
    {"name": "crawl_webpage", "description": "抓取网页正文（自动去广告导航）",
     "inputSchema": {"type": "object", "properties": {
         "urls": {"type": "array", "items": {"type": "string"}}},
         "required": ["urls"]}},
    {"name": "answer", "description": "直接回答问题：搜索+读正文，返回一段答案和来源",
     "inputSchema": {"type": "object", "properties": {
         "query": {"type": "string"},
         "count": {"type": "integer", "minimum": 1, "maximum": 5, "default": 3}},
         "required": ["query"]}},
]

_CALLS = {"bing_search": _tool_search, "crawl_webpage": _tool_crawl, "answer": _tool_answer}


def _ok(mid, result):
    return {"jsonrpc": "2.0", "id": mid, "result": result}


def handle(msg):
    if not isinstance(msg, dict):
        return {"jsonrpc": "2.0", "id": None,
                "error": {"code": -32600, "message": "invalid request"}}
    mid = msg.get("id")
    method = msg.get("method") or ""
    params = msg.get("params") or {}
    if mid is None:
        return None
    if method == "initialize":
        return _ok(mid, {"protocolVersion": params.get("protocolVersion") or PROTO,
                         "capabilities": {"tools": {"listChanged": False}},
                         "serverInfo": SERVER_INFO})
    if method == "ping":
        return _ok(mid, {})
    if method == "tools/list":
        return _ok(mid, {"tools": TOOLS})
    if method == "tools/call":
        name = params.get("name") or ""
        fn = _CALLS.get(name)
        if not fn:
            return _ok(mid, _tool_err("未知工具：%s" % name))
        t0 = time.time()
        try:
            res = fn(params.get("arguments") or {})
        except Exception as e:
            res = _tool_err("工具执行失败：%s" % e)
        _log("%s %.0fms" % (name, (time.time() - t0) * 1000))
        return _ok(mid, res)
    if method == "resources/list":
        return _ok(mid, {"resources": []})
    if method == "prompts/list":
        return _ok(mid, {"prompts": []})
    return {"jsonrpc": "2.0", "id": mid,
            "error": {"code": -32601, "message": "method not found: %s" % method}}


def _log(s):
    try:
        sys.stderr.write("[searchmcp] %s\n" % s)
        sys.stderr.flush()
    except Exception:
        pass


_SESS = {}
_SESS_LOCK = threading.Lock()
_T0 = time.time()


def _work(q, msg):
    try:
        resp = handle(msg)
    except Exception as e:
        resp = {"jsonrpc": "2.0", "id": msg.get("id"),
                "error": {"code": -32603, "message": str(e)}}
    if resp is None:
        return
    try:
        q.put(json.dumps(resp, ensure_ascii=False))
    except Exception:
        pass


class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, *a):
        pass

    def _json(self, code, obj, extra=None):
        b = json.dumps(obj, ensure_ascii=False).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(b)))
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Expose-Headers", "Mcp-Session-Id")
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.send_header("Connection", "close")
        self.end_headers()
        self.wfile.write(b)
        self.close_connection = True

    def _empty(self, code, extra=None):
        self.send_response(code)
        self.send_header("Content-Length", "0")
        self.send_header("Access-Control-Allow-Origin", "*")
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.send_header("Connection", "close")
        self.end_headers()
        self.close_connection = True

    def _base(self):
        proto = self.headers.get("X-Forwarded-Proto") or "http"
        h = (self.headers.get("X-Forwarded-Host") or self.headers.get("Host")
             or "%s:%d" % self.server.server_address[:2])
        return proto + "://" + h

    def do_OPTIONS(self):
        self._empty(204, {"Access-Control-Allow-Methods": "GET, POST, DELETE, OPTIONS",
                          "Access-Control-Allow-Headers": "Content-Type, Accept, "
                          "Mcp-Session-Id, Mcp-Protocol-Version, Authorization",
                          "Access-Control-Max-Age": "600"})

    def do_DELETE(self):
        p = urllib.parse.urlsplit(self.path)
        if p.path in ("/mcp", "/mcp/"):
            self._empty(204)
            return
        self._json(404, {"error": "not found"})

    def do_GET(self):
        p = urllib.parse.urlsplit(self.path)
        if p.path in ("/sse", "/sse/"):
            self._sse()
            return
        if p.path in ("/health", "/healthz", "/"):
            with _SESS_LOCK:
                n = len(_SESS)
            self._json(200, {"ok": True, "name": SERVER_INFO["name"],
                             "version": VERSION, "sessions": n,
                             "uptime": int(time.time() - _T0)})
            return
        if p.path in ("/mcp", "/mcp/"):
            self._json(405, {"error": "method not allowed, use POST"},
                       {"Allow": "POST, DELETE, OPTIONS"})
            return
        self._json(404, {"error": "not found"})

    def _sse(self):
        sid = uuid.uuid4().hex[:10]
        q = queue.Queue(maxsize=128)
        with _SESS_LOCK:
            _SESS[sid] = (q, time.time())
        try:
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream; charset=utf-8")
            self.send_header("Cache-Control", "no-cache, no-store")
            self.send_header("X-Accel-Buffering", "no")
            self.send_header("Connection", "close")
            self.end_headers()
            self.close_connection = True
            self.wfile.write(("event: endpoint\ndata: %s/messages?session_id=%s\n\n"
                              % (self._base(), sid)).encode())
            self.wfile.flush()
            last = time.time()
            while True:
                try:
                    msg = q.get(timeout=1.0)
                except queue.Empty:
                    if time.time() - last > 15:
                        self.wfile.write(b": ping\n\n")
                        self.wfile.flush()
                        last = time.time()
                    continue
                if msg is None:
                    break
                self.wfile.write(("event: message\ndata: %s\n\n" % msg).encode())
                self.wfile.flush()
                last = time.time()
        except Exception:
            pass
        finally:
            with _SESS_LOCK:
                _SESS.pop(sid, None)

    def do_POST(self):
        p = urllib.parse.urlsplit(self.path)
        try:
            n = int(self.headers.get("Content-Length") or 0)
        except Exception:
            n = 0
        body = self.rfile.read(n) if n > 0 else b""
        if p.path in ("/mcp", "/mcp/"):
            try:
                msg = json.loads(body.decode("utf-8") or "null")
            except Exception:
                self._json(400, {"error": "bad json"})
                return
            if isinstance(msg, list):
                resp = [r for r in (handle(m) for m in msg) if r is not None]
                self._json(200, resp)
                return
            resp = handle(msg)
            if resp is None:
                self._empty(202)
            else:
                sid = self.headers.get("Mcp-Session-Id") or uuid.uuid4().hex[:16]
                self._json(200, resp, {"Mcp-Session-Id": sid,
                                        "Mcp-Protocol-Version": PROTO})
            return
        if p.path in ("/messages", "/messages/"):
            sid = (urllib.parse.parse_qs(p.query).get("session_id") or [None])[0]
            with _SESS_LOCK:
                sess = _SESS.get(sid)
            if not sess:
                self._json(404, {"error": "session not found"})
                return
            try:
                msg = json.loads(body.decode("utf-8") or "null")
            except Exception:
                self._json(400, {"error": "bad json"})
                return
            self._empty(202)
            threading.Thread(target=_work, args=(sess[0], msg), daemon=True).start()
            return
        self._json(404, {"error": "not found"})


def serve(host, port):
    srv = ThreadingHTTPServer((host, port), Handler)
    srv.daemon_threads = True
    _log("HTTP %s:%d  /sse  /mcp  /health" % (host, port))
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass


def stdio():
    try:
        sys.stdin.reconfigure(encoding="utf-8")
        sys.stdout.reconfigure(encoding="utf-8")
    except Exception:
        pass
    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        try:
            msg = json.loads(line)
        except Exception:
            continue
        resp = handle(msg)
        if resp is not None:
            sys.stdout.write(json.dumps(resp, ensure_ascii=False) + "\n")
            sys.stdout.flush()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--http", action="store_true")
    ap.add_argument("--host", default="0.0.0.0")
    ap.add_argument("--port", type=int, default=8766)
    a = ap.parse_args()
    if a.http:
        serve(a.host, a.port)
    else:
        stdio()


if __name__ == "__main__":
    main()