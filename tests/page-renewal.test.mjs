// A stored page past its time: served at once, and made again once it has left (worker/entry.ts afterAnswer, claim, madeMeanwhile).
// Run: node --experimental-strip-types --no-warnings --test tests/page-renewal.test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { runInNewContext } from "node:vm";
import ts from "typescript";

const source = ts.transpile(readFileSync(new URL("../worker/entry.ts", import.meta.url), "utf8"), { module: ts.ModuleKind.CommonJS, esModuleInterop: true, target: ts.ScriptTarget.ES2022 });
const ORIGIN = "https://lefttosolve.com", WORD = Symbol.for("lts.marks");
const PERSON = { "User-Agent": "Mozilla/5.0" };

/** One build of the Worker on a shared page cache. */
function worker(stored, { assets = "a.js", env = {}, at = () => Date.now(), answer = (p) => ({ body: `${assets} ${p}` }) } = {}) {
  const renders = [], queued = [], module = { exports: {} };
  const handler = { fetch: async (req) => {
    const p = new URL(req.url).pathname, a = answer(p);
    renders.push(p);
    if (a.wait) await a.wait;
    return new Response(a.status === 308 ? null : `<html>${a.body}`, { status: a.status ?? 200, headers: { "Content-Type": "text/html", "Cache-Control": "no-store", "x-vinext-cache": "MISS", ...a.headers } });
  } };
  const cache = {
    async match(req) {
      const h = stored.get(req.url);
      if (!h || at() >= h.gone) return undefined;
      return new Response(h.body, { headers: h.headers });
    },
    async put(req, res) {
      const headers = Object.fromEntries(res.headers), life = Number(/max-age=(\d+)/.exec(headers["cache-control"])[1]);
      stored.set(req.url, { body: await res.text(), headers, gone: at() + life * 1000 });
    },
    async delete(req) { return stored.delete(req.url); },
  };
  class Clock extends Date { static now() { return at(); } }
  const box = { exports: module.exports, module, Headers, Request, Response, URL, setTimeout, console: { error() {}, log() {} }, Date: Clock, TransformStream, TextDecoder, TextEncoder,
    caches: { default: cache }, process: { env }, require: (name) => (name === "vinext/server/fetch-handler" ? handler : { js: assets }) };
  Object.defineProperty(box, WORD, { get: () => globalThis[WORD], set: (v) => { globalThis[WORD] = v; } });
  runInNewContext(source, box);
  const get = async (p, headers = PERSON, wait = true) => {
    const res = await module.exports.default.fetch(new Request(ORIGIN + p, { headers }), {}, { waitUntil: (x) => queued.push(x) });
    const seen = { status: res.status, body: await res.text(), cache: res.headers.get("x-page-cache"), headers: res.headers };
    if (wait) while (queued.length) await Promise.all(queued.splice(0));
    return seen;
  };
  return { get, renders, settle: async () => { while (queued.length) await Promise.all(queued.splice(0)); } };
}
test("a stored page past its time leaves before its render begins; two visits, one render", async () => {
  let now = Date.parse("2026-12-24T12:00:00Z");
  const stored = new Map(), one = worker(stored, { at: () => now });
  await one.get("/board");
  now += 130_000;
  assert.equal((await one.get("/board", PERSON, false)).cache, "STALE");
  assert.equal((await one.get("/board", PERSON, false)).cache, "STALE");
  assert.equal(one.renders.length, 1);
  await one.settle();
  assert.equal(one.renders.length, 2);
  assert.equal((await one.get("/board")).cache, "HIT");
});

test("a renewal that was cut off does not stop the next ones, and a page another isolate made is not made twice", async () => {
  let now = Date.parse("2026-12-24T12:00:00Z"), wait = null;
  const stored = new Map(), at = () => now, one = worker(stored, { at, answer: (p) => ({ body: p, wait }) }), pause = () => new Promise((r) => setTimeout(r, 500));
  await one.get("/board");
  now += 130_000;
  wait = new Promise(() => {}); // (Cloudflare cancels it: it never ends)
  assert.equal((await one.get("/board", PERSON, false)).cache, "STALE");
  await pause();
  assert.equal(one.renders.length, 2);
  wait = null;
  now += 61_000;
  assert.equal((await one.get("/board", PERSON, false)).cache, "STALE");
  await pause();
  assert.equal(one.renders.length, 3, "made again");
  assert.equal((await one.get("/board", PERSON, false)).cache, "HIT");
  now += 130_000;
  const a = worker(stored, { at }), b = worker(stored, { at });
  assert.equal((await b.get("/board", PERSON, false)).cache, "STALE");
  stored.clear();
  await a.get("/board"); // (stored while b waits)
  await b.settle();
  assert.deepEqual([a.renders.length, b.renders.length], [1, 0]);
});

test("a problem's page, its click and its brief are not kept when they say that the steps could not be read", async () => {
  let now = Date.parse("2026-12-24T12:00:00Z"), body = "good";
  const stored = new Map(), rsc = { ...PERSON, rsc: "1" };
  const one = worker(stored, { at: () => now, answer: () => ({ body, headers: { "x-vinext-cache": "MISS" } }) });
  const click = worker(stored, { at: () => now, answer: () => ({ body, headers: { "Content-Type": "text/x-component" } }) });
  await one.get("/p/x");
  now += 200_000;
  body = '<div id="reductions" data-unread="steps">';
  assert.match((await one.get("/p/x")).body, /good/);
  assert.match((await one.get("/p/x")).body, /good/, "the last good copy stays");
  assert.match((await one.get("/p/y", { "User-Agent": "Googlebot/2.1" })).body, /unread/);
  body = "  Reduction steps: they could not be read just now, there may be some.";
  await one.get("/p/x/agent.txt");
  body = '1:["$","div",null,{"id":"reductions","data-unread":"steps"}]';
  await click.get("/p/z?_rsc=1", rsc);
  assert.deepEqual([...stored.keys()].filter((k) => !k.endsWith("/p/x")), []);
  body = '1:["$","p",null,{"children":"a statement that says data-unread"}]';
  await click.get("/p/z?_rsc=1", rsc);
  assert.equal([...stored.keys()].filter((k) => k.endsWith("/p/z")).length, 1);
});

test("/api/problems/<id>: an answer marked no-store is not kept, the next one is", async () => {
  const stored = new Map(), headers = { "Content-Type": "application/json" };
  let cc = "no-store";
  const one = worker(stored, { answer: () => ({ body: "", headers: { ...headers, "Cache-Control": cc } }) });
  await one.get("/api/problems/x");
  assert.equal(stored.size, 0);
  cc = "public, s-maxage=15";
  await one.get("/api/problems/x");
  await one.get("/api/problems/x");
  assert.deepEqual([stored.size, one.renders.length], [1, 2]);
});

test("the home page's copy from before Monday 00:00 UTC is never served, fresh or stale; other pages and other days are as before", async () => {
  // (2027-01-04 is a Monday)
  let now = Date.parse("2027-01-03T23:59:30Z");
  const stored = new Map(), one = worker(stored, { at: () => now });
  await one.get("/");
  await one.get("/board");
  assert.equal((await one.get("/")).cache, "HIT", "Sunday: the copy is served");
  now = Date.parse("2027-01-04T00:00:10Z");   // (the copy is 40 s old: still fresh by its time)
  const monday = await one.get("/");
  assert.notEqual(monday.cache, "HIT");
  assert.notEqual(monday.cache, "STALE");
  assert.equal(one.renders.filter((p) => p === "/").length, 2, "made again on Monday");
  now = Date.parse("2027-01-04T00:00:40Z");
  await one.get("/");
  assert.equal(one.renders.filter((p) => p === "/").length, 3, "a copy stored in the week's first minute is not trusted either");
  now = Date.parse("2027-01-04T00:01:30Z");
  await one.get("/");
  assert.equal(one.renders.filter((p) => p === "/").length, 4);
  now += 10_000;
  assert.equal((await one.get("/")).cache, "HIT", "a copy of this week is served as any other");
  assert.equal(one.renders.filter((p) => p === "/").length, 4);
  // A day without a visit across Monday: the old copy is not served stale.
  const quiet = new Map(), two = worker(quiet, { at: () => now });
  now = Date.parse("2027-01-10T20:00:00Z");
  await two.get("/");
  await two.get("/board");
  now = Date.parse("2027-01-11T06:00:00Z");
  const late = await two.get("/", PERSON, false);
  assert.notEqual(late.cache, "STALE");
  assert.equal(two.renders.filter((p) => p === "/").length, 2);
  assert.equal((await two.get("/board", PERSON, false)).cache, "STALE", "another page is still served stale across Monday");
  await two.settle();
  // Midweek: the home page is served stale as before.
  const mid = new Map(), three = worker(mid, { at: () => now });
  now = Date.parse("2027-01-06T10:00:00Z");
  await three.get("/");
  now += 3_600_000;
  assert.equal((await three.get("/", PERSON, false)).cache, "STALE");
  await three.settle();
});

test("the home page of an earlier week that vinext still holds, or that was rendered across Monday 00:00 UTC: never stored, and shown without its week", async () => {
  // (2027-01-04 is a Monday; the page carries its week's Monday: components/HomePeople.tsx data-week)
  const page = (day) => `<div class="home-people" data-week="${day}">the week</div><script>self.__next_f.push([1,"{\\"data-week\\":\\"${day}\\"}"])</script>`;
  const OLD = "2026-12-28", NEW = "2027-01-04", gone = (body) => !body.includes(OLD) && body.includes('data-week="0000-00-00"') && body.includes('\\"data-week\\":\\"0000-00-00\\"');
  let now = Date.parse("2027-01-04T00:00:20Z"), reply = { body: page(OLD), headers: { "x-vinext-cache": "HIT" } };
  const stored = new Map(), one = worker(stored, { at: () => now, answer: () => reply });
  // vinext's own copy, fresh by its minute (HIT) or old (STALE), on Monday's first visits
  for (const state of ["HIT", "STALE"]) {
    reply = { body: page(OLD), headers: { "x-vinext-cache": state } };
    const seen = await one.get("/");
    assert.ok(gone(seen.body), `${state}: last week's ranking is not shown as this week's`);
    assert.equal(seen.body.length, `<html>${page(OLD)}`.length, "the same length");
    assert.equal(stored.size, 0, `${state}: not stored`);
  }
  // a render that began on Sunday and ends on Monday: vinext calls it new (MISS), and it is last week's
  reply = { body: page(OLD), headers: { "x-vinext-cache": "MISS" } };
  assert.ok(gone((await one.get("/")).body));
  assert.equal(stored.size, 0, "a render across midnight is not stored");
  // (nor later, under a new time: the week is read from the page as it leaves, not from the clock of a grace period)
  for (const at of ["2027-01-04T00:01:05Z", "2027-01-04T00:04:59.999Z", "2027-01-04T00:05:00Z", "2027-01-04T00:05:00.001Z", "2027-01-04T03:00:00Z"]) {
    now = Date.parse(at);
    assert.ok(gone((await one.get("/")).body), at);
    assert.equal(stored.size, 0, at);
  }
  now = Date.parse("2027-01-04T00:01:05Z");
  // this week's page: as it is, stored, and served from the store
  reply = { body: page(NEW), headers: { "x-vinext-cache": "MISS" } };
  const fresh = await one.get("/");
  assert.equal(fresh.body, `<html>${page(NEW)}`);
  assert.equal(stored.size, 1);
  now += 10_000;
  const hit = await one.get("/");
  assert.deepEqual([hit.cache, hit.body], ["HIT", `<html>${page(NEW)}`]);
  // midweek: an isolate that last made the page last week answers with it once (STALE); a page without a week, and other pages, are untouched
  now = Date.parse("2027-01-06T10:00:00Z");
  const quiet = new Map(), two = worker(quiet, { at: () => now, answer: (p) => reply });
  reply = { body: page(OLD), headers: { "x-vinext-cache": "STALE" } };
  assert.ok(gone((await two.get("/", PERSON, false)).body));
  reply = { body: page(NEW), headers: { "x-vinext-cache": "STALE" } };
  assert.equal((await two.get("/", PERSON, false)).body, `<html>${page(NEW)}`);
  reply = { body: page(OLD), headers: { "x-vinext-cache": "STALE" } };
  assert.equal((await two.get("/board", PERSON, false)).body, `<html>${page(OLD)}`, "only the home page has a week");
  reply = { body: "no week here", headers: { "x-vinext-cache": "STALE" } };
  assert.equal((await two.get("/", PERSON, false)).body, "<html>no week here");
  await two.settle();
  // a signed-in visitor's page is not stored at all, and gets the same care
  reply = { body: page(OLD), headers: { "x-vinext-cache": "STALE" } };
  assert.ok(gone((await two.get("/", { ...PERSON, Cookie: "s=1" }, false)).body));
  await two.settle();
});

