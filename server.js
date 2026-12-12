#!/usr/bin/env node
'use strict';

const http = require('http');
const https = require('https');
const zlib = require('zlib');
const dns = require('dns');
const crypto = require('crypto');
const {URL} = require('url');

const VERSION = '2.0.0';
const SERVER_INFO = {name: 'searchmcp', version: VERSION};
const PROTO = '2025-06-18';

const UA = 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 '
  + '(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36';

const SEARCH_TIMEOUT = 8000;
const CRAWL_TIMEOUT = 12000;
const MAX_HTML = 900 * 1024;
const MAX_TEXT = 6000;

const WS = /[ \t\r\n\f\v\u00a0\u2002\u2003\u3000]+/g;
const TAG = /<[^>]+>/g;
const DROP = /<(script|style|noscript|iframe|svg|form|nav|footer|aside|header|button|select|textarea|template)[^>]*>[\s\S]*?<\/\1>/gi;
const VOID = /<(input|img|source|track|embed|area|base|link|meta)\b[^>]*>/gi;
const HR = /<(hr|br)\b[^>]*>/gi;
const BREAK = /<\/(p|div|li|ul|ol|h[1-6]|tr|td|th|blockquote|pre|section|article|dd|dt|figcaption|table)\s*>/gi;
const COMMENT = /<!--[\s\S]*?-->/g;
const ITEM = /<item>([\s\S]*?)<\/item>/g;
const RSS_T = /<title>([\s\S]*?)<\/title>/;
const RSS_L = /<link>([\s\S]*?)<\/link>/;
const RSS_D = /<description>([\s\S]*?)<\/description>/;
const H2A = /<h2[^>]*>\s*<a[^>]*href="([^"]*)"[^>]*>([\s\S]*?)<\/a>/i;
const CAP = /<div class="b_caption"[^>]*>([\s\S]*?)<\/div>/i;
const BLOCK = /<(\/?)(div|section|article|main)\b[^>]*>/gi;
const TRACK = /(utm_[a-z]+|from|spm|share|ref|source|src|fr|_t)=/i;
const SENT = /[。！？!?；;\n]/;
const JUNK = ['登录', '注册', '首页', '客户端', '扫码', '下载APP', '隐私政策', '用户协议'];
const LINK = /<a\b[^>]*>([\s\S]*?)<\/a>/gi;
const PUNCT = ['。', '！', '？', '，', '；', '：', '、', '”', '…'];
const LEAD = /^(导读|导语|摘要|前言|总结|小编|编辑|原标题|来源|本文|此文章|这篇文章|接下来|下面|首先|【|\[|\(|（)/;
const DEF = /^.{0,55}(是|指的是|出生于|简称)/;
const DIGIT = /[0-9０-９]/;
const NUMHEAD = /^([0-9]{3,4}年|[0-9]+月|[0-9]+日|[0-9]+)[\u4e00-\u9fa5]{2,}/;

const STOPS = ['是谁', '是什么', '什么是', '怎么样', '怎么', '如何', '为什么', '多少', '有多',
  '请问', '介绍一下', '介绍', '一下', '吗', '呢', '的'];
const MORE_SUFFIX = ['是什么', '原理', '教程', '介绍', '最新'];
const TAIL_ASK = ['多长时间', '多久', '多远', '多大', '多高', '多重', '多少', '几年',
  '是谁', '是什么', '什么是', '怎么样', '怎么', '如何', '为什么', '介绍一下', '介绍', '一下', '吗', '呢', '的'];
const W_KEYS = ['天气', '气温', '温度', '下雨', '降雨', '降雪', '下雪', '空气质量',
  '多少度', '冷不冷', '热不热', '带伞'];
const W_STRIP = ['今天', '明天', '后天', '现在', '实时', '当前', '怎么样', '如何', '查询',
  '一下', '请问', '预报', '天气', '气温', '温度', '多少度', '空气质量', '的'];
const NUMINT = ['多高', '多重', '多大', '多少', '几', '几年', '多远', '多久', '多长时间', '什么时候'];

const SNIP = new Map();
const SNIP_MAX = 400;
const PICK = new Map();
const SUG = new Map();
const SEEN = new Map();
const EXP = new Set();
const SESS = new Map();
const T0 = Date.now();

class FetchError extends Error {}

function log(s) {
  try {
    process.stderr.write('[searchmcp] ' + s + '\n');
  } catch (e) {}
}

function unesc(s) {
  return (s || '').replace(/&(#x?[0-9a-fA-F]+|[a-zA-Z]+);/g, (m, g) => {
    if (g[0] === '#') {
      const n = g[1] === 'x' || g[1] === 'X'
        ? parseInt(g.slice(2), 16)
        : parseInt(g.slice(1), 10);
      return Number.isFinite(n) ? String.fromCodePoint(n) : m;
    }
    const map = {
      amp: '&', lt: '<', gt: '>', quot: '"', apos: "'",
      nbsp: ' ', ensp: ' ', emsp: ' ', thinsp: ' ', shy: '',
      ldquo: '“', rdquo: '”', lsquo: '‘', rsquo: '’', laquo: '«', raquo: '»',
      mdash: '—', ndash: '–', hellip: '…', middot: '·', bull: '•',
      copy: '©', reg: '®', trade: '™', deg: '°', plusmn: '±', times: '×', divide: '÷',
      euro: '€', pound: '£', yen: '¥', cent: '¢', sect: '§', para: '¶',
      rarr: '→', larr: '←', uarr: '↑', darr: '↓', harr: '↔',
    };
    return map[g] !== undefined ? map[g] : m;
  });
}

function clean(s) {
  if (!s) return '';
  s = unesc(s).replace(TAG, ' ').replace(WS, ' ').trim();
  return s.replace(/(阅读更多|查看更多|展开全文)$/, '').trim();
}

function cleanT(s) {
  if (!s) return '';
  s = unesc(s).replace(TAG, '').replace(WS, ' ').trim();
  return s.replace(/(阅读更多|查看更多|展开全文)$/, '').trim();
}

function normUrl(u) {
  let p;
  try {
    p = new URL((u || '').trim());
  } catch (e) {
    return u || '';
  }
  const qs = p.search.replace(/^\?/, '').split('&')
    .filter(kv => kv && !TRACK.test(kv.split('=')[0] + '='));
  const path = p.pathname.replace(/\/+$/, '') || '/';
  return p.protocol + '//' + p.host.toLowerCase() + path + (qs.length ? '?' + qs.join('&') : '');
}

function isPrivateIp(ip) {
  if (!ip) return true;
  if (/^\d+\.\d+\.\d+\.\d+$/.test(ip)) {
    const o = ip.split('.').map(Number);
    if (o[0] === 0 || o[0] === 10 || o[0] === 127) return true;
    if (o[0] === 169 && o[1] === 254) return true;
    if (o[0] === 172 && o[1] >= 16 && o[1] <= 31) return true;
    if (o[0] === 192 && o[1] === 168) return true;
    if (o[0] === 100 && o[1] >= 64 && o[1] <= 127) return true;
    if (o[0] >= 224) return true;
    return false;
  }
  const v6 = ip.toLowerCase();
  return v6 === '::1' || v6.startsWith('fc') || v6.startsWith('fd')
    || v6.startsWith('fe8') || v6.startsWith('fe9') || v6.startsWith('fea') || v6.startsWith('feb');
}

async function safeUrl(u) {
  let p;
  try {
    p = new URL(u || '');
  } catch (e) {
    return false;
  }
  if (p.protocol !== 'http:' && p.protocol !== 'https:') return false;
  const host = p.hostname || '';
  if (!host || host === 'localhost' || host.endsWith('.local')) return false;
  if (isPrivateIp(host)) return false;
  try {
    const r = await dns.promises.lookup(host);
    if (isPrivateIp(r.address)) return false;
  } catch (e) {
    return false;
  }
  return true;
}

function decodeBuf(buf, headers) {
  let cs = null;
  const ct = (headers && headers['content-type']) || '';
  const m = /charset=["']?([\w-]+)/i.exec(ct);
  if (m) cs = m[1];
  if (!cs) {
    const mm = /charset=["']?([\w-]+)/i.exec(buf.slice(0, 4096).toString('latin1'));
    if (mm) cs = mm[1];
  }
  for (const c of [cs, 'utf-8', 'gb18030']) {
    if (!c) continue;
    try {
      return new TextDecoder(c).decode(buf);
    } catch (e) {}
  }
  return buf.toString('utf8');
}

function fetchRawLegacy(url, h, timeout, limit) {
  return new Promise(resolve => {
    const mod = url.startsWith('https:') ? https : http;
    let req;
    try {
      req = mod.request(url, {method: 'GET', headers: h}, res => {
        const chunks = [];
        let total = 0;
        res.on('data', c => {
          if (total < limit) {
            chunks.push(c);
            total += c.length;
          }
        });
        res.on('end', () => {
          let buf = Buffer.concat(chunks);
          const enc = String(res.headers['content-encoding'] || '').toLowerCase();
          try {
            if (enc === 'gzip') buf = zlib.gunzipSync(buf);
            else if (enc === 'deflate') buf = zlib.inflateSync(buf);
          } catch (e) {}
          resolve({status: res.statusCode, headers: res.headers, buf: buf.slice(0, limit)});
        });
      });
    } catch (e) {
      resolve({status: null, headers: {}, buf: Buffer.alloc(0)});
      return;
    }
    req.setTimeout(timeout, () => req.destroy());
    req.on('error', () => resolve({status: null, headers: {}, buf: Buffer.alloc(0)}));
    req.end();
  });
}

async function fetchRaw(url, opts) {
  opts = opts || {};
  const timeout = opts.timeout || SEARCH_TIMEOUT;
  const limit = opts.limit || MAX_HTML;
  const h = {
    'User-Agent': UA,
    'Accept': 'text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8',
    'Accept-Language': 'zh-CN,zh;q=0.9,en;q=0.6',
    'Accept-Encoding': 'gzip, deflate',
  };
  if (opts.referer) h['Referer'] = opts.referer;
  if (typeof fetch !== 'function') return fetchRawLegacy(url, h, timeout, limit);
  const ctrl = new AbortController();
  const timer = setTimeout(() => ctrl.abort(), timeout);
  try {
    const r = await fetch(url, {headers: h, signal: ctrl.signal, redirect: 'follow'});
    const buf = Buffer.from(await r.arrayBuffer());
    const headers = {};
    r.headers.forEach((v, k) => {
      headers[k.toLowerCase()] = v;
    });
    return {status: r.status, headers, buf: buf.slice(0, limit)};
  } catch (e) {
    return {status: null, headers: {}, buf: Buffer.alloc(0)};
  } finally {
    clearTimeout(timer);
  }
}

function snipPut(url, text) {
  if (!text) return;
  const k = normUrl(url);
  if (SNIP.size >= SNIP_MAX) {
    const first = SNIP.keys().next();
    if (!first.done) SNIP.delete(first.value);
  }
  SNIP.set(k, text);
}

function snipGet(url) {
  return SNIP.get(normUrl(url));
}

async function rssSearch(q) {
  const u = 'https://cn.bing.com/search?format=rss&mkt=zh-CN&q=' + encodeURIComponent(q);
  const r = await fetchRaw(u, {timeout: SEARCH_TIMEOUT, limit: 256 * 1024});
  if (r.status !== 200 || !r.buf.length) return [];
  const x = decodeBuf(r.buf, r.headers);
  const out = [];
  ITEM.lastIndex = 0;
  let it;
  while ((it = ITEM.exec(x)) !== null) {
    const body = it[1];
    const t = RSS_T.exec(body);
    const l = RSS_L.exec(body);
    const d = RSS_D.exec(body);
    if (!t || !l) continue;
    out.push({
      title: clean(t[1]),
      url: unesc(l[1]).trim(),
      snippet: d ? clean(d[1]) : '',
    });
  }
  return out;
}

function parseAlgo(x) {
  const out = [];
  const parts = x.split('<li class="b_algo"');
  for (let i = 1; i < parts.length; i++) {
    const b = parts[i];
    const m = H2A.exec(b);
    if (!m) continue;
    const cap = CAP.exec(b);
    out.push({
      title: cleanT(m[2]),
      url: unesc(m[1]).trim(),
      snippet: cap ? cleanT(cap[1]) : '',
    });
  }
  return out;
}

async function searchHtml(url) {
  const r = await fetchRaw(url, {timeout: SEARCH_TIMEOUT, limit: MAX_HTML});
  if (r.status !== 200 || !r.buf.length) return [];
  return parseAlgo(decodeBuf(r.buf, r.headers));
}

function htmlSearch(q, count) {
  const u = 'https://cn.bing.com/search?mkt=zh-CN&count=' + Math.min(20, count)
    + '&q=' + encodeURIComponent(q);
  return searchHtml(u);
}

function grams(s) {
  s = (s || '').toLowerCase().replace(/\s+/g, '');
  const set = new Set();
  for (let i = 0; i < s.length - 1; i++) set.add(s.slice(i, i + 2));
  return set;
}

function core(q) {
  let s = (q || '').trim();
  for (const k of STOPS) s = s.split(k).join('');
  s = s.replace(/[？?！!。，,、\s"“”']/g, '');
  return s || (q || '').trim();
}

function variants(q) {
  const c = core(q);
  const vs = [q];
  if (c !== q) vs.push(c);
  const m = NUMHEAD.exec(c);
  if (m) {
    const head = m[1];
    vs.push(c.slice(head.length) + ' ' + head.replace(/[年月日]/g, ''));
  }
  return vs.slice(0, 3);
}

function relevance(it, cg) {
  if (!cg || !cg.size) return 0.0;
  const tg = grams(it.title || '');
  const sg = grams(it.snippet || '');
  let ti = 0;
  let si = 0;
  for (const g of cg) {
    if (tg.has(g)) ti++;
    if (sg.has(g)) si++;
  }
  return 2.0 * ti / cg.size + si / cg.size;
}

function moreCore(q) {
  let s = (q || '').trim();
  let changed = true;
  while (changed) {
    changed = false;
    for (const k of TAIL_ASK) {
      if (s.endsWith(k) && s.length > k.length) {
        s = s.slice(0, -k.length).trim();
        changed = true;
      }
    }
  }
  s = s.replace(/[？?！!。，,、\s"“”']/g, '');
  return s || (q || '').trim();
}

function moreQueries(q) {
  const out = [];
  for (const v of variants(q).slice(1)) {
    if (!out.includes(v)) out.push(v);
  }
  const c = moreCore(q);
  if (c && c !== q.trim() && !out.includes(c)) out.push(c);
  const sufs = c.length <= 10 ? MORE_SUFFIX : ['是什么', '最新'];
  for (const suf of sufs) {
    const v = (c + ' ' + suf).trim();
    if (v !== q.trim() && !out.includes(v)) out.push(v);
  }
  return out;
}

async function page(q, count, withRss) {
  const rs = await htmlSearch(q, count);
  if (withRss === false) return rs;
  const extra = await rssSearch(q);
  if (!rs.length) return extra;
  const have = new Set(rs.map(it => normUrl(it.url || '')));
  for (const it of extra) {
    const nu = normUrl(it.url || '');
    if (nu && !have.has(nu)) {
      have.add(nu);
      rs.push(it);
    }
  }
  return rs;
}

function cover(rs, cg) {
  if (!cg || !cg.size) return 0.0;
  let best = 0.0;
  for (const it of rs) {
    const g = grams(it.title || '');
    for (const x of grams(it.snippet || '')) g.add(x);
    let c = 0;
    for (const x of cg) if (g.has(x)) c++;
    const r = c / cg.size;
    if (r > best) best = r;
  }
  return best;
}

function prepare(items, count) {
  const seenU = new Set();
  const seenT = new Set();
  const out = [];
  for (const it of items) {
    const u = it.url || '';
    const t = (it.title || '').trim();
    if (!t || t.length < 3) continue;
    if (!/^https?:\/\//.test(u)) continue;
    let host = '';
    try {
      host = new URL(u).hostname;
    } catch (e) {
      continue;
    }
    if (host.includes('bing.com') || host.includes('bingj.com')) continue;
    const nu = normUrl(u);
    if (seenU.has(nu)) continue;
    const nt = t.toLowerCase().replace(/\s+/g, '').slice(0, 60);
    if (seenT.has(nt)) continue;
    seenU.add(nu);
    seenT.add(nt);
    const sn = it.snippet || '';
    snipPut(u, sn);
    out.push({
      title: t,
      url: u,
      displayUrl: host,
      snippet: sn,
      uuid: crypto.createHash('sha1').update(u).digest('hex').slice(0, 32),
    });
    if (out.length >= count) break;
  }
  return out;
}

async function suggest(q) {
  const u = 'https://api.bing.com/osjson.aspx?query=' + encodeURIComponent(q);
  const r = await fetchRaw(u, {timeout: 6000, limit: 64 * 1024});
  if (r.status !== 200 || !r.buf.length) return [];
  try {
    const d = JSON.parse(decodeBuf(r.buf, r.headers));
    return (d[1] || []).filter(s => typeof s === 'string' && s.trim()).map(s => s.trim());
  } catch (e) {
    return [];
  }
}

async function bestPage(q, count) {
  let rs = await page(q, count, true);
  const cg = grams(core(q));
  let cov = cover(rs, cg);
  let used = q;
  const vs = variants(q).slice(1);
  if (cov >= 0.5 || !vs.length) return {rs, used};
  for (const v of vs) {
    const r2 = await page(v, count, true);
    const c2 = cover(r2, cg);
    if (c2 > cov + 0.05) {
      rs = r2;
      cov = c2;
      used = v;
    }
    if (cov >= 0.6) break;
  }
  return {rs, used};
}

async function fresh(q, count, pageno) {
  const base = PICK.get(q) || q;
  let seen = SEEN.get(q);
  if (!seen) {
    seen = new Set();
    SEEN.set(q, seen);
  }
  const cg = grams(core(base));
  let cands = SUG.get(q);
  if (!cands) {
    const s = await suggest(base);
    cands = s.filter(c => c.toLowerCase() !== base.trim().toLowerCase());
    if (cands.length > 24) cands = cands.slice(0, 24);
    SUG.set(q, cands);
  }
  const out = [];
  let idx = pageno - 1;
  let tries = 0;
  let expanded = EXP.has(q);
  const t0 = Date.now();
  while (out.length < count && tries < 4 && Date.now() - t0 < 4000) {
    if (idx >= cands.length) {
      if (expanded) break;
      expanded = true;
      EXP.add(q);
      const extra = [];
      for (const s of cands.slice(0, 4)) {
        for (const c of await suggest(s)) {
          if (!cands.includes(c) && cg.size
              && intersection(cg, grams(c)).length >= cg.size * 0.6) {
            extra.push(c);
          }
        }
      }
      cands.push(...extra.slice(0, 16));
      if (idx >= cands.length) break;
    }
    const v = cands[idx];
    idx++;
    tries++;
    const rs = await page(v, count, false);
    if (cover(rs, cg) < 0.3) continue;
    for (const it of rs) {
      const nu = normUrl(it.url || '');
      if (!nu || seen.has(nu)) continue;
      seen.add(nu);
      out.push(it);
      if (out.length >= count) break;
    }
  }
  if (out.length) return out;
  const mq = moreQueries(base).filter(v => v !== base);
  if (!mq.length) return [];
  const start = Math.min(pageno - 1, mq.length - 1);
  for (const v of mq.slice(start, start + 2)) {
    const rs = await page(v, count, false);
    if (cover(rs, cg) < 0.3) continue;
    for (const it of rs) {
      const nu = normUrl(it.url || '');
      if (!nu || seen.has(nu)) continue;
      seen.add(nu);
      out.push(it);
      if (out.length >= count) break;
    }
    if (out.length) return out;
  }
  return [];
}

function intersection(a, b) {
  const r = [];
  for (const x of a) if (b.has(x)) r.push(x);
  return r;
}

async function searchRaw(q, count, offset) {
  const pageno = Math.max(0, Math.floor(offset / 10));
  if (PICK.size > 64) {
    PICK.clear();
    SUG.clear();
    SEEN.clear();
    EXP.clear();
  }
  if (pageno === 0) {
    const {rs, used} = await bestPage(q, count);
    PICK.set(q, used);
    const out = prepare(rs, count);
    SEEN.set(q, new Set(out.map(it => normUrl(it.url))));
    return out;
  }
  return prepare(await fresh(q, count, pageno), count);
}

async function ranked(q, count) {
  const vs = variants(q);
  const cg = grams(core(q));
  let items = [];
  const batches = await Promise.all(vs.map(v => rssSearch(v).catch(() => [])));
  batches.forEach((rs, i) => {
    rs.forEach((it, pos) => {
      it._s = relevance(it, cg);
      it._v = i;
      it._p = pos;
      items.push(it);
    });
  });
  let top = items.reduce((m, it) => Math.max(m, it._s || 0), 0.0);
  for (let n = 0; n < 2; n++) {
    if (top >= 0.5) break;
    const rs = await rssSearch(core(q)).catch(() => []);
    if (!rs.length) break;
    rs.forEach((it, pos) => {
      it._s = relevance(it, cg);
      it._v = vs.length + n;
      it._p = pos;
      items.push(it);
    });
    top = Math.max(top, rs.reduce((m, it) => Math.max(m, it._s || 0), 0));
  }
  if (!items.length) items = await htmlSearch(q, count);
  const seen = new Set();
  let uniq = [];
  for (const it of items) {
    if (seen.has(it.url)) continue;
    seen.add(it.url);
    if (it._s === undefined) it._s = 0.0;
    uniq.push(it);
  }
  uniq.sort((a, b) => (b._s - a._s) || (a._v - b._v) || (a._p - b._p));
  if (uniq.length) {
    const floor = Math.max(uniq[0]._s * 0.35, 0.1);
    let keep = uniq.filter(it => it._s >= floor);
    if (keep.length < 5) {
      const ids = new Set(keep);
      for (const it of uniq.slice(0, 5)) if (!ids.has(it)) keep.push(it);
    }
    uniq = keep;
  }
  return prepare(uniq, count);
}

function spans(h) {
  const stack = [];
  const out = [];
  BLOCK.lastIndex = 0;
  let m;
  while ((m = BLOCK.exec(h)) !== null) {
    if (!m[1]) stack.push(m.index + m[0].length);
    else if (stack.length) out.push([stack.pop(), m.index]);
  }
  return out;
}

function textLen(s) {
  return s.replace(TAG, '').length;
}

function mainHtml(h) {
  const arts = [...h.matchAll(/<article\b[^>]*>([\s\S]*?)<\/article>/gi)].map(m => m[1]);
  if (arts.length) {
    const a = arts.reduce((x, y) => (y.length > x.length ? y : x));
    if (textLen(a) > 300) return {h: a, boxed: true};
  }
  const mm = /<main\b[^>]*>([\s\S]*?)<\/main>/i.exec(h);
  if (mm && textLen(mm[1]) > 300) return {h: mm[1], boxed: true};
  let best = null;
  let bestsc = 0;
  const cand = spans(h).sort((a, b) => (b[1] - b[0]) - (a[1] - a[0])).slice(0, 8);
  for (const [s, e] of cand) {
    if (e - s < 800) continue;
    const seg = h.slice(s, e);
    const tl = textLen(seg);
    if (tl < 300) continue;
    let ll = 0;
    for (const m of seg.matchAll(/<a\b[\s\S]*?<\/a>/gi)) ll += textLen(m[0]);
    const sc = tl - 2 * ll;
    if (sc > bestsc) {
      bestsc = sc;
      best = seg;
    }
  }
  if (best) return {h: best, boxed: true};
  return {h, boxed: false};
}

function dropLinks(h) {
  return h.replace(LINK, (m, inner) => {
    const t = unesc(inner.replace(TAG, '')).replace(WS, ' ').trim();
    if (t.length <= 12 && !PUNCT.some(c => t.includes(c))) return ' ';
    return m;
  });
}

function lines(text, loose) {
  const out = [];
  const seen = new Set();
  for (let ln of text.split('\n')) {
    ln = ln.replace(WS, ' ').trim();
    if (!ln || seen.has(ln)) continue;
    if (ln.includes(' > ') || ln.includes('›') || ln.includes('»')
        || (ln.includes('|') && ln.length < 20)) continue;
    if (ln.length < 6 && !/[。！？：”]$/.test(ln)) {
      const ok = loose && ln.length >= 2 && !ln.includes(' ')
        && !JUNK.some(k => ln.includes(k));
      if (!ok) continue;
    }
    if (ln.length < 14 && JUNK.some(k => ln.includes(k))) continue;
    seen.add(ln);
    out.push(ln);
  }
  return out.join('\n');
}

function extract(h) {
  h = h.replace(COMMENT, ' ');
  h = h.replace(DROP, ' ');
  h = h.replace(VOID, ' ');
  h = dropLinks(h);
  const r = mainHtml(h);
  h = r.h;
  h = h.replace(DROP, ' ');
  h = dropLinks(h);
  h = h.replace(HR, '\n');
  h = h.replace(BREAK, '\n');
  h = h.replace(TAG, '');
  return lines(unesc(h), r.boxed);
}

async function crawl(url, limit) {
  limit = limit || MAX_TEXT;
  if (!await safeUrl(url)) throw new FetchError('不支持的地址');
  const r = await fetchRaw(url, {
    timeout: CRAWL_TIMEOUT, limit: MAX_HTML, referer: 'https://cn.bing.com/',
  });
  if (r.status === null) throw new FetchError('连接失败或超时');
  if (r.status !== 200) throw new FetchError('HTTP ' + r.status);
  if (!r.buf.length) throw new FetchError('空响应');
  const ct = (r.headers['content-type'] || '').toLowerCase();
  if (ct && !['text/', 'xml', 'json'].some(k => ct.includes(k))) {
    throw new FetchError('不支持的内容类型');
  }
  const txt = decodeBuf(r.buf, r.headers);
  let body = (ct.includes('html') || txt.slice(0, 2000).toLowerCase().includes('<html'))
    ? extract(txt)
    : lines(txt, false);
  body = body.trim();
  if (body.length < 80) throw new FetchError('正文过短');
  return body.slice(0, limit);
}

function sentences(t) {
  const out = [];
  for (let s of t.split(SENT)) {
    s = s.trim();
    if (s.length >= 10 && s.length <= 220) out.push(s);
  }
  return out;
}

function weatherCity(q) {
  if (!W_KEYS.some(k => q.includes(k))) return null;
  let s = q;
  for (const k of W_STRIP) s = s.split(k).join('');
  return s.replace(/[^\u4e00-\u9fa5A-Za-z]/g, '');
}

async function weatherAnswer(q) {
  const city = weatherCity(q);
  if (city === null) return null;
  const url = 'https://wttr.in/' + encodeURIComponent(city) + '?format=j1&lang=zh-cn';
  const r = await fetchRaw(url, {timeout: 8000, limit: 512 * 1024});
  if (r.status !== 200 || !r.buf.length) return null;
  try {
    const d = JSON.parse(decodeBuf(r.buf, r.headers));
    const cur = d.current_condition[0];
    const day = d.weather[0];
    const area = d.nearest_area[0].areaName[0].value;
    const name = /[\u4e00-\u9fa5]/.test(city) ? city : (city ? area : '本地');
    let desc = '';
    for (const k of ['lang_zh-cn', 'lang_zh']) {
      const v = cur[k];
      if (v && v.length) {
        desc = v[0].value || '';
        break;
      }
    }
    if (!desc) desc = (cur.weatherDesc || [{value: ''}])[0].value;
    let rain = 0;
    for (const hh of day.hourly || []) {
      const n = parseInt(hh.chanceofrain || '0', 10);
      if (Number.isFinite(n)) rain = Math.max(rain, n);
    }
    const parts = [
      `${name} ${desc} ${cur.temp_C}℃（体感 ${cur.FeelsLikeC}℃）`,
      `今日 ${day.mintempC}~${day.maxtempC}℃`,
    ];
    if (rain) parts.push(`降水概率 ${rain}%`);
    parts.push(`湿度 ${cur.humidity}%`);
    parts.push(`风 ${cur.windspeedKmph}km/h`);
    return {
      answer: parts.join('，'),
      source: {title: name + ' 实时天气', url: url.replace('?format=j1&lang=zh-cn', '')},
      results: [],
    };
  } catch (e) {
    return null;
  }
}

async function answer(q, count) {
  count = count || 3;
  const w = await weatherAnswer(q);
  if (w) return w;
  const rs = await ranked(q, Math.max(count, 5));
  if (!rs.length) return null;
  const cands = rs.slice(0, 3);
  const qg = grams(core(q));
  const wantNum = NUMINT.some(k => q.includes(k));
  const wantBook = q.includes('《');
  const defIntent = ['是谁', '是什么', '什么是', '介绍', '定义', '含义', '是指'].some(k => q.includes(k));
  let best = null;

  function pick(s, r, pos, real) {
    let sc = qg.size ? intersection(qg, grams(s)).length / qg.size : 0;
    if (pos < 3) sc += 0.12;
    if (real) sc += 0.06;
    if (LEAD.test(s)) sc -= 0.2;
    if (s.includes('《') && !wantBook) sc -= 0.3;
    if (wantNum && DIGIT.test(s)) sc += 0.15;
    if (DEF.test(s)) sc += 0.25;
    if (s.length < 12) sc -= 0.1;
    if (best === null || sc > best.sc) best = {sc, s, r};
  }

  if (defIntent) {
    for (const r of cands) {
      sentences(r.snippet || '').forEach((s, pos) => pick(s, r, pos, false));
    }
  } else {
    const bodies = await Promise.all(cands.map(r => crawl(r.url, 2000).catch(() => '')));
    bodies.forEach((body, i) => {
      const r = cands[i];
      const real = !!body;
      if (!body) body = r.snippet || '';
      sentences(body).forEach((s, pos) => pick(s, r, pos, real));
    });
  }
  if (best === null || best.sc < 0.25) {
    const r = rs[0];
    const sn = (r.snippet || '').trim();
    if (sn) return {answer: sn.slice(0, 300), source: r, results: rs.slice(0, 5)};
    if (best === null) return null;
  }
  let txt = best.s;
  if (txt.length > 360) txt = txt.slice(0, 360) + '…';
  return {answer: txt, source: best.r, results: rs.slice(0, 5)};
}

function toolErr(msg) {
  return {content: [{type: 'text', text: msg}], isError: true};
}

async function toolSearch(args) {
  const q = String(args.query || '').trim();
  if (!q) return toolErr('缺少 query');
  let count = parseInt(args.count, 10);
  if (!Number.isFinite(count)) count = 10;
  count = Math.max(1, Math.min(20, count));
  let offset = parseInt(args.offset, 10);
  if (!Number.isFinite(offset)) offset = 0;
  offset = Math.max(0, Math.min(200, offset));
  const rs = await searchRaw(q, count, offset);
  if (!rs.length) return toolErr('没有搜到结果');
  const linesOut = [];
  rs.forEach((r, i) => {
    linesOut.push(`${i + 1}. ${r.title}`);
    linesOut.push('   ' + r.url);
    if (r.snippet) linesOut.push('   ' + r.snippet);
  });
  return {
    content: [{type: 'text', text: linesOut.join('\n')}],
    structuredContent: {query: q, totalResults: rs.length, offset, results: rs},
  };
}

async function toolCrawl(args) {
  let urls = args.urls || [];
  if (typeof urls === 'string') urls = [urls];
  const uidMap = args.urlMap || {};
  for (const u of args.uuids || []) {
    if (typeof u === 'string' && uidMap[u]) urls.push(uidMap[u]);
  }
  urls = urls.filter(u => typeof u === 'string' && u.trim()).map(u => u.trim());
  if (!urls.length) return toolErr('缺少 urls');
  const parts = [];
  let ok = 0;
  for (const u of urls.slice(0, 3)) {
    try {
      const body = await crawl(u);
      parts.push(`【${u}】\n${body}`);
      ok++;
    } catch (e) {
      const sn = snipGet(u);
      if (sn) {
        parts.push(`【${u}】\n（站点限制访问，以下为搜索摘要）\n${sn}`);
        ok++;
      } else {
        parts.push(`【${u}】\n抓取失败：${e.message}`);
      }
    }
  }
  if (!ok) return toolErr('抓取失败：' + parts[0].split('\n').slice(1).join('\n'));
  return {content: [{type: 'text', text: parts.join('\n\n')}]};
}

async function toolAnswer(args) {
  const q = String(args.query || '').trim();
  if (!q) return toolErr('缺少 query');
  const r = await answer(q);
  if (!r) return toolErr('没有搜到结果');
  const src = r.source;
  const txt = `答：${r.answer}\n来源：${src.title}\n${src.url}`;
  return {
    content: [{type: 'text', text: txt}],
    structuredContent: {
      query: q,
      answer: r.answer,
      source: {title: src.title, url: src.url},
      results: r.results,
    },
  };
}

const TOOLS = [
  {
    name: 'bing_search',
    description: '中文网页搜索，按 Bing 原始顺序返回结果，不做筛选；offset 用于翻取更多结果',
    inputSchema: {
      type: 'object',
      properties: {
        query: {type: 'string'},
        count: {type: 'integer', minimum: 1, maximum: 20, default: 10},
        offset: {type: 'integer', minimum: 0, default: 0},
      },
      required: ['query'],
    },
  },
  {
    name: 'crawl_webpage',
    description: '抓取网页正文（自动去广告导航）',
    inputSchema: {
      type: 'object',
      properties: {urls: {type: 'array', items: {type: 'string'}}},
      required: ['urls'],
    },
  },
  {
    name: 'answer',
    description: '直接回答问题：搜索+读正文，返回一段答案和来源',
    inputSchema: {
      type: 'object',
      properties: {
        query: {type: 'string'},
        count: {type: 'integer', minimum: 1, maximum: 5, default: 3},
      },
      required: ['query'],
    },
  },
];

const CALLS = {bing_search: toolSearch, crawl_webpage: toolCrawl, answer: toolAnswer};

function ok(mid, result) {
  return {jsonrpc: '2.0', id: mid, result};
}

async function handle(msg) {
  if (!msg || typeof msg !== 'object' || Array.isArray(msg)) {
    return {jsonrpc: '2.0', id: null, error: {code: -32600, message: 'invalid request'}};
  }
  const mid = msg.id;
  const method = msg.method || '';
  const params = msg.params || {};
  if (mid === undefined || mid === null) return null;
  if (method === 'initialize') {
    return ok(mid, {
      protocolVersion: params.protocolVersion || PROTO,
      capabilities: {tools: {listChanged: false}},
      serverInfo: SERVER_INFO,
    });
  }
  if (method === 'ping') return ok(mid, {});
  if (method === 'tools/list') return ok(mid, {tools: TOOLS});
  if (method === 'tools/call') {
    const name = params.name || '';
    const fn = CALLS[name];
    if (!fn) return ok(mid, toolErr('未知工具：' + name));
    const t0 = Date.now();
    let res;
    try {
      res = await fn(params.arguments || {});
    } catch (e) {
      res = toolErr('工具执行失败：' + e.message);
    }
    log(`${name} ${Date.now() - t0}ms`);
    return ok(mid, res);
  }
  if (method === 'resources/list') return ok(mid, {resources: []});
  if (method === 'prompts/list') return ok(mid, {prompts: []});
  return {jsonrpc: '2.0', id: mid, error: {code: -32601, message: 'method not found: ' + method}};
}

async function work(sess, msg) {
  let resp;
  try {
    resp = await handle(msg);
  } catch (e) {
    resp = {jsonrpc: '2.0', id: msg && msg.id, error: {code: -32603, message: e.message}};
  }
  if (resp === null) return;
  const line = JSON.stringify(resp);
  if (sess.res && !sess.res.writableEnded) {
    sess.res.write(`event: message\ndata: ${line}\n\n`);
  } else {
    sess.buf.push(line);
  }
}

function cors(res) {
  res.setHeader('Access-Control-Allow-Origin', '*');
  res.setHeader('Access-Control-Expose-Headers', 'Mcp-Session-Id');
}

function sendJson(res, code, obj, extra) {
  const b = Buffer.from(JSON.stringify(obj), 'utf8');
  res.statusCode = code;
  res.setHeader('Content-Type', 'application/json; charset=utf-8');
  res.setHeader('Content-Length', String(b.length));
  cors(res);
  for (const k of Object.keys(extra || {})) res.setHeader(k, extra[k]);
  res.setHeader('Connection', 'close');
  res.end(b);
}

function sendEmpty(res, code, extra) {
  res.statusCode = code;
  res.setHeader('Content-Length', '0');
  cors(res);
  for (const k of Object.keys(extra || {})) res.setHeader(k, extra[k]);
  res.setHeader('Connection', 'close');
  res.end();
}

function baseUrl(req) {
  const proto = req.headers['x-forwarded-proto'] || 'http';
  const host = req.headers['x-forwarded-host'] || req.headers.host
    || ('127.0.0.1:' + (req.socket.localPort || 8766));
  return proto + '://' + host;
}

function readBody(req) {
  return new Promise(resolve => {
    const chunks = [];
    req.on('data', c => chunks.push(c));
    req.on('end', () => resolve(Buffer.concat(chunks)));
    req.on('error', () => resolve(Buffer.alloc(0)));
  });
}

function startSse(req, res) {
  const sid = crypto.randomBytes(5).toString('hex');
  res.statusCode = 200;
  res.setHeader('Content-Type', 'text/event-stream; charset=utf-8');
  res.setHeader('Cache-Control', 'no-cache, no-store');
  res.setHeader('X-Accel-Buffering', 'no');
  res.setHeader('Connection', 'keep-alive');
  cors(res);
  res.write(`event: endpoint\ndata: ${baseUrl(req)}/messages?session_id=${sid}\n\n`);
  const sess = {res, buf: [], t: Date.now()};
  SESS.set(sid, sess);
  const ping = setInterval(() => {
    if (!res.writableEnded) res.write(': ping\n\n');
  }, 15000);
  req.on('close', () => {
    clearInterval(ping);
    SESS.delete(sid);
  });
}

function createServer() {
  return http.createServer(async (req, res) => {
    const u = new URL(req.url, 'http://x');
    const path = u.pathname;

    if (req.method === 'OPTIONS') {
      sendEmpty(res, 204, {
        'Access-Control-Allow-Methods': 'GET, POST, DELETE, OPTIONS',
        'Access-Control-Allow-Headers': 'Content-Type, Accept, Mcp-Session-Id, Mcp-Protocol-Version, Authorization',
        'Access-Control-Max-Age': '600',
      });
      return;
    }

    if (req.method === 'DELETE') {
      if (path === '/mcp' || path === '/mcp/') sendEmpty(res, 204);
      else sendJson(res, 404, {error: 'not found'});
      return;
    }

    if (req.method === 'GET') {
      const accept = String(req.headers.accept || '');
      if (path === '/sse' || path === '/sse/' || path === '/events') {
        return startSse(req, res);
      }
      if ((path === '/' || path === '/mcp' || path === '/mcp/')
          && accept.includes('text/event-stream')) {
        return startSse(req, res);
      }
      if (path === '/health' || path === '/healthz' || path === '/') {
        sendJson(res, 200, {
          ok: true, name: SERVER_INFO.name, version: VERSION,
          sessions: SESS.size, uptime: Math.floor((Date.now() - T0) / 1000),
        });
        return;
      }
      if (path === '/mcp' || path === '/mcp/') {
        sendJson(res, 405, {error: 'method not allowed, use POST'},
          {Allow: 'POST, DELETE, OPTIONS'});
        return;
      }
      sendJson(res, 404, {error: 'not found'});
      return;
    }

    if (req.method === 'POST') {
      const body = await readBody(req);
      if (path === '/mcp' || path === '/mcp/' || path === '/' || path === '/sse') {
        let msg;
        try {
          msg = JSON.parse(body.toString('utf8') || 'null');
        } catch (e) {
          sendJson(res, 400, {error: 'bad json'});
          return;
        }
        if (Array.isArray(msg)) {
          const out = [];
          for (const m of msg) {
            const r = await handle(m);
            if (r !== null) out.push(r);
          }
          sendJson(res, 200, out);
          return;
        }
        const resp = await handle(msg);
        if (resp === null) sendEmpty(res, 202);
        else {
          const sid = req.headers['mcp-session-id']
            || crypto.randomBytes(8).toString('hex');
          sendJson(res, 200, resp, {
            'Mcp-Session-Id': sid,
            'Mcp-Protocol-Version': PROTO,
          });
        }
        return;
      }
      if (path === '/messages' || path === '/messages/') {
        const sid = u.searchParams.get('session_id');
        const sess = SESS.get(sid);
        if (!sess) {
          sendJson(res, 404, {error: 'session not found'});
          return;
        }
        let msg;
        try {
          msg = JSON.parse(body.toString('utf8') || 'null');
        } catch (e) {
          sendJson(res, 400, {error: 'bad json'});
          return;
        }
        sendEmpty(res, 202);
        work(sess, msg);
        return;
      }
      sendJson(res, 404, {error: 'not found'});
      return;
    }

    sendJson(res, 405, {error: 'method not allowed'});
  });
}

function stdio(exitOnEnd) {
  log(`stdio ready pid=${process.pid} node=${process.version}`);
  let buf = '';
  process.stdin.setEncoding('utf8');
  process.stdin.on('data', chunk => {
    buf += chunk;
    let i;
    while ((i = buf.indexOf('\n')) >= 0) {
      const line = buf.slice(0, i).trim();
      buf = buf.slice(i + 1);
      if (!line) continue;
      let msg;
      try {
        msg = JSON.parse(line);
      } catch (e) {
        continue;
      }
      handle(msg).then(resp => {
        if (resp !== null) process.stdout.write(JSON.stringify(resp) + '\n');
      }).catch(e => {
        log('handler error: ' + e.message);
      });
    }
  });
  process.stdin.on('end', () => {
    log('stdin closed');
    if (exitOnEnd) process.exit(0);
  });
  process.stdin.resume();
}

function main() {
  const argv = process.argv.slice(2);
  let forceHttp = false;
  let forceStdio = false;
  let host = '0.0.0.0';
  let port = null;
  for (let i = 0; i < argv.length; i++) {
    if (argv[i] === '--http') forceHttp = true;
    else if (argv[i] === '--stdio') forceStdio = true;
    else if (argv[i] === '--host' && argv[i + 1]) host = argv[++i];
    else if (argv[i] === '--port' && argv[i + 1]) port = parseInt(argv[++i], 10);
  }
  const envPort = parseInt(process.env.PORT || process.env.MCP_PORT || '', 10);
  if (Number.isFinite(envPort)) port = envPort;
  if (process.env.MCP_TRANSPORT === 'http') forceHttp = true;
  if (process.env.MCP_TRANSPORT === 'stdio') forceStdio = true;
  if (port === null) port = 8766;

  const wantHttp = !forceStdio && (forceHttp || Number.isFinite(envPort));
  if (wantHttp) {
    const srv = createServer();
    srv.on('error', e => log('http listen failed: ' + e.message));
    srv.listen(port, host, () => log(`HTTP ${host}:${port}  /sse  /mcp  /health`));
  }
  stdio(!wantHttp);
}

if (require.main === module) main();

module.exports = {handle, searchRaw, crawl, answer};