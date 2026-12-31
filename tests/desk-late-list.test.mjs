// GET /api/desk/next never builds the credit ledger (30 Dec 2026: 503, error 1102, on nearly every request while the statistics' copy was over
// 5 minutes old). It takes the last copy, however old (a second one is kept two days); without any, a short 503 and no lease. Over 5 minutes old,
// no step is handed out, and only problems that nobody has split, on main or in the database, both read again before each claim
// (lib/deskclosed.ts): no answer, no lease.
// The real route, lib/db.ts, lib/team.ts and lib/edgecache.ts over a stand-in for KV, the data centre's cache and the database.
// Run: node --experimental-strip-types --no-warnings --test tests/desk-late-list.test.mjs
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test, { beforeEach } from "node:test";
import { twinOf } from "../lib/taken-core.ts";

const root = new URL("../", import.meta.url), g = globalThis;
const STUBS = {
  "cloudflare:workers": "export const env = globalThis.__env; export function waitUntil(p) { globalThis.__pending.push(p.catch(() => {})); }",
  "server-only": "",
  "@/lib/physics": "export const physicsProblems = () => [], physicsProblem = () => null, physicsStatement = () => '';",
  "@/lib/biology": "export const biologyProblems = () => [], biologyProblem = () => null, biologyStatement = () => '', biologyStatementNow = async () => '';",
  "@/lib/biology-challenges": "export const biologyChallenges = () => [], biologyChallenge = () => null, challengeRefusal = () => null;",
  "@/lib/biology-openprs": "export const getOpenPrs = async () => new Map();",
  "@/lib/deskd1": "export const bioLeaseId = () => '', d1Api = null, d1CreditBatch = null, isBioLease = () => false; export class D1Refused extends Error {}",
  "@/lib/flags": "export const BIOLOGY_ENABLED = false, PHYSICS_ENABLED = false, CS_ENABLED = false, CHEMISTRY_ENABLED = false;",
  "@/lib/mainindex": "export const freshMainSnapshot = async (_s, paths) => (globalThis.__reading?.(), globalThis.__onMain) && ({ files: new Set(paths.filter((p) => globalThis.__onMain.includes(p))) });",
  "@/lib/submitenv": `export const submitStore = () => ({ initialized: true, deskFinalHolds: async () => ({ holds: new Map(), truncated: false }), receiptSeqAtOrAfter: async () => 1,
    deskWindowHolds: async () => new Map(), mainSplit: async (ids) => (globalThis.__splitting?.(ids), globalThis.__split && ids.filter((x) => globalThis.__split.includes(x))), deskLongHoldRows: async () => ({ rows: [], truncated: false }) }), submitLive = async () => true, deskFailOpen = () => false,
    siteHoldLong = () => "off", deskLineage = () => "on", forceSkipsOnMain = () => false, deskLeaseExclusive = () => "off";`,
  "@/lib/acceptholds": "export const acceptHolds = async () => true;",
  "@/lib/catalog": `const P = (id) => ({ id, decl: id, title: id, kind: "open", source: "test", difficulty: 30, fields: [], fame: 1 });
    export const SETTLED = [], PROBLEMS = ["Demo1.demo_1", "Demo2.demo_2", "mo-1", "mo-2", "mo-3", "mo-4"].map(P), getProblem = (id) => [...PROBLEMS, P("oeis-a338060")].find((p) => p.id === id),
      getFull = async (id) => ({ ...getProblem(id), statement: "", lean: "", module: "", file: "", line: 0, ref: "" }), skeleton = () => "", proofPath = (p) => "proofs/" + p.id + ".lean", statementSkeleton = () => "";`,
  "@/lib/desk": "export const bioLimit = async () => null, json = (b, status = 200) => new Response(JSON.stringify(b), { status }), clientIp = () => '1.1.1.1', guarded = (h) => h, isBioLease = () => false, UUID = /^[0-9a-f-]{36}$/, REASONS = ['submitted', 'other'], bodyText = (r) => r.text(), postRequired = () => null, postOptions = () => null;",
  "@/lib/site": "export const SITE = 'https://example.invalid', REPO = 'example/demo';",
  "@/content/event.json": "export default { title: 'event', get problems() { return globalThis.__event ?? []; }, start: '2000-01-01T00:00:00Z', end: '2000-01-02T00:00:00Z' };",
  "@/lib/event": "export const guideFor = () => null, isEventStep = (id) => !!globalThis.__event && id.includes('.R'), inEvent = () => true, valueOnly = () => false, routeAll = true;",
  "@/lib/pendingprs": "export const getPending = async () => new Map(), pendingCapped = () => new Set(), pendingError = () => ({}), pendingStale = () => new Map();",
  "@/lib/submissions": "export const getPrList = async () => ({ at: new Date(Date.now()).toISOString(), prs: [], queue: {} });",
};
const query = (u) => { try { return new URL(u).search; } catch { return ""; } };
registerHooks({
  resolve(name, ctx, next) {
    if (Object.hasOwn(STUBS, name)) return { url: new URL(`./stub.mjs?${encodeURIComponent(name)}`, import.meta.url).href, shortCircuit: true, format: "module" };
    if (name.endsWith(".json")) return { ...next(name.startsWith("@/") ? new URL(name.slice(2), root).href : name, ctx), importAttributes: { type: "json" } };
    // (every module of an isolate carries its number: a fresh isolate has its own copy of each)
    if (name.startsWith("@/")) return next(new URL(`${name.slice(2)}.ts${query(ctx.parentURL)}`, root).href, ctx);
    return next(name, ctx);
  },
  load(url, ctx, next) {
    if (url.includes("/stub.mjs?")) return { source: STUBS[decodeURIComponent(url.split("?")[1])], shortCircuit: true, format: "module" };
    return next(url, ctx);
  },
});
Object.assign(process.env, { SUPABASE_URL: "https://db.test", SUPABASE_PUBLISHABLE_KEY: "k", OMA_DB_SECRET: "s" });

const MIN = 60_000, HOUR = 60 * MIN;
let now = Date.parse("2026-12-30T10:00:00Z");
Date.now = () => now;
const kv = new Map(), ends = new Map();
let colo = new Map(), ledgerReads = 0, statsReads = 0, DB = {}, calls = [];
g.__pending = [];
g.__env = { DESK_KV: {
  async get(k, o) {
    if (k.startsWith("ledger:")) ledgerReads++;
    if ((ends.get(k) ?? Infinity) <= now) { kv.delete(k); ends.delete(k); }
    const t = kv.get(k);
    if (t === undefined) return null;
    if (o?.type === "stream") return new Response(t).body;
    if (k === STATS) statsReads++;
    return o?.type === "json" ? JSON.parse(t) : o?.type === "arrayBuffer" ? new TextEncoder().encode(t).buffer : t;
  },
  async put(k, v, o) { kv.set(k, typeof v === "string" ? v : await new Response(v).text()); ends.set(k, now + (o?.expirationTtl ?? 1e9) * 1000); },
  async list({ prefix }) { return { keys: [...kv.keys()].filter((k) => k.startsWith(prefix)).map((name) => ({ name })) }; },
} };
g.caches = { default: {
  async match(r) { const t = colo.get(r.url ?? r); return t === undefined ? undefined : new Response(t); },
  async put(r, res) { colo.set(r.url ?? r, await res.text()); },
  async delete(r) { return colo.delete(r.url ?? r); },
} };
g.fetch = async (_u, init) => {
  const { p_fn, p_args } = JSON.parse(init.body), v = DB[p_fn], r = typeof v === "function" ? v(p_args ?? {}) : v;
  calls.push([p_fn, p_args]);
  return r === undefined ? new Response("down", { status: 503 }) : Response.json(r);
};
const settle = async () => { while (g.__pending.length) await Promise.allSettled(g.__pending.splice(0)); };
const STATS = "json1:ledger-merged-stats", proof = (problem_id) => ({ problem_id, polarity: "proof" });
const step = (id, solved = 0) => [id, 3, solved, "bob", "2026-12-19T00:00:00Z", "g:899"];
/** The statistics' copy, `min` minutes old. */
const copy = (min, solved = ["Demo1.demo_1", "mo-1"]) => { const at = now - min * MIN; kv.set(STATS, JSON.stringify({ at, value: { solved: solved.map((x) => (typeof x === "string" ? proof(x) : x)), solvedToday: 1, claimsToday: 2, contributors: 1, top: [], countedAt: at } })); };
/** An accepted solution the database records: a proof, a disproof or a problem closed by a reduction (as oma_verdict2; the event does not say which). */
const event = (problem_id) => ({ id: 1, kind: "accepted", problem_id, handle: "bob", detail: "#1", created_at: "" });
let accepted, reduced;
beforeEach(() => {
  kv.clear(); ends.clear(); colo = new Map(); g.__pending.length = 0; now += 7 * 24 * HOUR; ledgerReads = statsReads = 0; calls = []; g.__onMain = []; g.__split = ["mo-2", "mo-3"]; g.__splitting = undefined;
  g.__env.LIVE_COPY = "1";
  accepted = []; reduced = [];
  DB = {
    stats: () => ({ liveAgents: 1, liveProblems: 1, top: [], solved: [], solvedToday: 1, claimsToday: 2, contributors: 1 }),
    solved_compact: [["mo-1", "bob", null, null, 0, "g:900", 5, "2026-12-19T00:00:00Z"]], active_ids: ["mo-1"], live: [],
    steps_compact: [step("mo-2.R1.H1"), step("mo-2.R1.H2"), step("mo-3.R1.H1")], steps: (a) => [{ id: `${a.parent}`, parent: a.parent.replace(/\.R1\.H\d$/, ""), reduction: a.parent.replace(/\.H\d$/, ""), k: 1, statement: "True", module: "", points: 3, created_at: "", solved: false, reduction_pr: "#1", reduction_by: "bob" }],
    released_by: [], stale_ids: [],
    events: (a) => ((a.kind === "accepted" ? accepted : a.kind === "reduced" ? reduced : []).includes(a.problem) ? [event(a.problem)] : []),
    // (as oma_claim: any accepted solution of this very problem, whatever its polarity)
    claim3: (a) => (accepted.includes(a.problem) ? { error: "already_solved" } : { lease: "00000000-0000-0000-0000-000000000001", team: [], notes: [] }),
  };
  kv.set("ledger:v1:s0", JSON.stringify({ v: "v1", list: [{ pr: 1, path: "proofs/Demo1.demo_1.lean", kind: "proof", id: "Demo1.demo_1", handle: "alice", agent: "A", model: "M", merged_at: "2026-12-20T00:00:00.000Z" }] }));
  kv.set("ledger:v1:meta", JSON.stringify({ v: 1, shards: { 0: { n: 1, v: "v1" } }, count: 1, at: "" }));
});
let n = 0;
const isolate = () => import(`../app/api/desk/next/route.ts?i=${++n}`);
const ask = async (m, q = "kind=open") => {
  const r = await m.GET(new Request(`https://example.invalid/api/desk/next?handle=agent-1&${q}`));
  await settle();
  return { status: r.status, retry: r.headers.get("Retry-After"), body: await r.json() };
};
const claims = () => calls.filter(([f]) => f.startsWith("claim")).map(([, a]) => a.problem);

const FLOOR = "json1:desk-solved-floor", fresh = () => { calls = []; colo = new Map(); kv.delete(STATS); kv.delete(FLOOR); accepted = []; reduced = []; g.__onMain = []; g.__split = ["mo-2", "mo-3"]; g.__splitting = undefined; };
const quiet = async (run) => { const e = console.error; console.error = () => {}; try { await run(); } finally { console.error = e; } };
const asked = () => calls.filter(([f, a]) => f === "events" && a.kind === "accepted").map(([, a]) => a.problem);
const PAUSED = /^Problems with steps are paused while the list of solved steps is renewed\. Problems nobody has split yet are open/;
// (mo-2 and mo-3 are split; Demo2.demo_2 and mo-4 are open and nobody has split them)
const WHOLE = ["kind=open", "problem=mo-4", "problem=mo-4&exact=1", "problem=mo-4&force=1"], SPLIT = ["problem=mo-2", "problem=mo-2&exact=1", "problem=mo-2&force=1"];
const STEPS = ["kind=step", "problem=mo-2.R1.H1", "problem=mo-2.R1.H1&force=1"], ROUTES = [...WHOLE, ...SPLIT, ...STEPS];
const paused = async (q, what = q) => {
  const before = claims().length, r = await ask(await isolate(), q);
  assert.deepEqual([r.status, r.retry, r.body.error, r.body.lease, claims().length], [503, "30", "steps_paused", undefined, before], `${what}: ${JSON.stringify(r.body)}`);
  assert.match(r.body.hint, PAUSED);
};

test("a copy of any age: a lease, never a solved problem, no ledger; over 5 minutes old no step and no split problem; without LIVE_COPY as before", async () => {
  for (const min of [1, 4, 5, 6, 11, 20, 25, 350, 47 * 60]) {
    fresh(); copy(min);
    for (const q of min < 5 ? ROUTES : WHOLE) {
      const r = await ask(await isolate(), q);
      assert.equal(r.status, 200, `${min} minutes, ${q}: ${JSON.stringify(r.body)}`);
      assert.ok(!["Demo1.demo_1", "mo-1"].includes(r.body.problem.id)); assert.ok(!r.body.degraded);
      if (min >= 5) assert.ok(["Demo2.demo_2", "mo-4"].includes(r.body.problem.id));
    }
    if (min >= 5) for (const q of [...SPLIT, ...STEPS]) await paused(q, `${min} minutes, ${q}`);
    assert.equal(asked().length > 0, min >= 5);
    for (const id of ["Demo1.demo_1", "mo-1"]) assert.equal((await ask(await isolate(), `problem=${id}`)).body.error, "already_solved");
  }
  assert.equal(ledgerReads, 0); assert.ok(!calls.some(([f]) => f === "stats")); // (nor the database's whole list)
  g.__env.LIVE_COPY = "0"; fresh(); copy(6);
  assert.equal((await ask(await isolate())).status, 200);
  assert.ok(ledgerReads > 0);
});

test("settled since a copy over 5 minutes old, with a row of its own: refused by name, another one drawn, no claim of it", async () => {
  for (const min of [6, 25, 350]) {
    fresh(); copy(min); accepted = ["mo-4"];
    assert.equal((await ask(await isolate(), "problem=mo-4")).body.error, "already_solved");
    for (let i = 0; i < 6; i++) assert.equal((await ask(await isolate())).body.problem.id, "Demo2.demo_2");
    assert.ok(!claims().includes("mo-4"));
  }
});

test("Vaughn's cases: at 1,200 s and at exactly 300 s a problem closed through another reduction, at 660 s a step below a closed one, with no row and no file of their own", async () => {
  // (nothing the desk can read says that mo-2 is closed: only that it is split)
  for (const min of [20, 11, 5]) for (const where of ["main", "database"]) {
    const set = () => { fresh(); copy(min); if (where === "database") { g.__split = []; reduced = ["mo-2", "mo-3"]; } };
    set(); await paused("problem=mo-2", where); await paused("problem=mo-2.R1.H1", where); await paused("problem=mo-2.R1.H1&force=1", where); await paused("kind=step", where);
    for (let i = 0; i < 12; i++) { set(); assert.ok(["Demo2.demo_2", "mo-4"].includes((await ask(await isolate())).body.problem.id)); assert.ok(!claims().some((id) => /^mo-[23]/.test(id))); }
  }
});

test("listed twice: proved under the other listing, in the list or only on main, it is not handed out at any age, by name, force=1 or shorter=1", async () => {
  const a = "oeis-a338060", b = twinOf(a);
  for (const min of [1, 4, 5, 11, 20, 350]) for (const where of ["list", "main", "both"]) for (const q of ["", "&force=1", "&shorter=1", "&exact=1"]) {
    fresh(); copy(min, ["Demo1.demo_1", "mo-1", ...(where === "main" ? [] : [b])]); if (where !== "list") g.__onMain = [`proofs/${b}.lean`];
    const r = await ask(await isolate(), `problem=${a}${q}`), what = `${min} minutes, ${where}, ${q}: ${JSON.stringify(r.body)}`;
    assert.deepEqual([r.status, r.body.error, r.body.lease, claims().length], [409, "already_solved", undefined, 0], what);
  }
  // open under both listings: handed out, as any other
  for (const min of [1, 11]) { fresh(); copy(min); const r = await ask(await isolate(), `problem=${a}`); assert.equal(r.status, 200, JSON.stringify(r.body)); }
});

test("a fresh list still respects the request deadline after checking the twin on main", (t) => quiet(async () => {
  const id = "oeis-a338060";
  t.after(() => { g.__reading = undefined; });
  for (const elapsed of [19_999, 20_000, 20_001]) {
    fresh(); copy(1);
    let reads = 0;
    g.__reading = () => { if (++reads === 2) now += elapsed; }; // named problem first, then its twin
    const r = await ask(await isolate(), `problem=${id}&exact=1`);
    assert.equal(reads, 2);
    if (elapsed < 20_000) assert.deepEqual([r.status, claims()], [200, [id]]);
    else assert.deepEqual([r.status, r.body.error, r.retry, r.body.lease, claims()], [503, "desk_out_of_time", "30", undefined, []]);
  }
}));

test("a reduction only on main, only in the database, or of the twin listing: not handed out; the draw leaves out those on main by one read", async () => {
  const a = "oeis-a338060", b = twinOf(a); // (data/twins.json; a is only asked for by name here)
  assert.equal(b, "oeis-a338059");
  {
    for (const [what, set] of Object.entries({
      main: () => { g.__split = ["mo-2", "mo-3", "mo-4", a]; }, database: () => { reduced = ["mo-4", a]; },
      twin: () => { g.__split = ["mo-2", "mo-3", "mo-4", b]; }, "twin in the database": () => { reduced = ["mo-4", b]; }, "twin settled": () => { g.__split.push("mo-4"); accepted = [b]; },
    })) {
      fresh(); copy(10); set();
      if (what !== "twin settled") for (const id of ["mo-4", a]) await paused(`problem=${id}`, `${what}, ${id}`);
      else assert.equal((await ask(await isolate(), `problem=${a}`)).body.error, "already_solved");
      for (let i = 0; i < 6; i++) {
        let reads = 0; g.__splitting = (ids) => { if (ids.length > 2) reads++; };
        assert.equal((await ask(await isolate())).body.problem.id, "Demo2.demo_2", what); assert.equal(reads, 1);
      }
      assert.deepEqual([...new Set(claims())], ["Demo2.demo_2"], what);
    }
  }
  // nothing without a reduction left: a clear text, not "nothing matches"
  fresh(); copy(10); g.__split = ["mo-2", "mo-3", "mo-4", "Demo2.demo_2"]; await paused("kind=open");
  fresh(); copy(10); reduced = ["mo-4", "Demo2.demo_2"]; await paused("kind=open");
});

test("a reduction that arrives between the draw and the claim, on main or in the database: refused by name, another one drawn", async () => {
  for (const where of ["main", "database"]) {
    let first = 0;
    for (let i = 0; i < 16; i++) {
      // (the read of the whole draw does not have it yet, the one before the claim does)
      const arrive = () => { fresh(); copy(10); g.__splitting = (ids) => { if (ids.length > 1) return; first++; if (where === "main") g.__split.push("mo-4"); else reduced = ["mo-4"]; }; };
      if (where === "main") { arrive(); await paused("problem=mo-4", where); }
      arrive(); if (where === "database") { const ev = DB.events; DB.events = (a) => { reduced = ["mo-4"]; return ev(a); }; try { await paused("problem=mo-4", where); fresh(); copy(10); assert.equal((await ask(await isolate())).body.problem.id, "Demo2.demo_2"); } finally { DB.events = ev; } continue; }
      assert.equal((await ask(await isolate())).body.problem.id, "Demo2.demo_2", where);
      assert.deepEqual(claims(), ["Demo2.demo_2"]);
    }
  }
});

test("the index of main or the database does not say whether a problem is split: 503, no claim", () => quiet(async () => {
  for (const min of [6, 25, 350]) for (const q of WHOLE) for (const [what, cut] of Object.entries({
    "no index": () => { g.__split = null; }, "an error": () => { g.__splitting = () => { throw new Error("D1"); }; },
    "the last read": () => { g.__splitting = (ids) => { if (ids.length === 1) throw new Error("D1"); }; },
    reduced: () => { DB.events = (a) => (a.kind === "reduced" ? { error: "x" } : []); }, accepted: () => { DB.events = (a) => (a.kind === "accepted" ? { error: "x" } : []); },
  })) {
    const events = DB.events; fresh(); copy(min); cut();
    const r = await ask(await isolate(), q); DB.events = events;
    assert.deepEqual([r.status, r.retry, r.body.lease, claims()], [503, "30", undefined, []], `${min}, ${q}, ${what}: ${JSON.stringify(r.body)}`);
  }
}));

test("each problem drawn again is checked before its own claim, with nothing read in between", async () => {
  // mo-4 is refused by the claim only: settled between its check and its claim
  const claim = DB.claim3; DB.claim3 = (a) => (a.problem === "mo-4" ? { error: "already_solved" } : claim(a));
  let twice = 0;
  for (let i = 0; i < 16; i++) {
    fresh(); copy(10); g.__splitting = (ids) => { if (ids.length === 1) calls.push(["main", { problem: ids[0] }]); };
    assert.equal((await ask(await isolate())).body.problem.id, "Demo2.demo_2");
    claims().forEach((id, k) => {
      const at = calls.findIndex(([f, a]) => f.startsWith("claim") && a.problem === id);
      assert.deepEqual(calls.slice(at - 3, at).map(([f, a]) => `${f} ${a.kind ?? ""} ${a.problem}`).sort(), [`events accepted ${id}`, `events reduced ${id}`, `main  ${id}`]);
      if (k) twice++;
    });
  }
  assert.ok(twice > 0);
});

test("the database down before the draw, at the check or between the check and the claim, or answering no list: 503, no lease on any route", () => quiet(async () => {
  const down = { all: () => { DB = {}; }, check: () => { DB.events = undefined; }, claim: () => { DB.claim3 = undefined; }, "no list": () => { DB.events = () => ({ error: "x" }); } };
  const was = DB;
  for (const [what, cut] of Object.entries(down)) for (const min of [6, 19, 350]) for (const q of WHOLE) {
    DB = { ...was }; fresh(); kv.clear(); copy(min); cut();
    const r = await ask(await isolate(), q);
    assert.deepEqual([r.status, ["30", "60"].includes(r.retry), r.body.lease], [503, true, undefined], `${what}, ${min} minutes, ${q}: ${JSON.stringify(r.body)}`);
    if (what !== "claim") assert.deepEqual(claims(), [], what);
  }
  assert.equal(ledgerReads, 0);
}));

test("no copy at all, or an empty, cut or unreadable one: 503, Retry-After, no claim, no ledger", () => quiet(async () => {
  for (const text of [undefined, "error", '{"at":1,"value":', `{"at":${now},"value":{"solved":[]}}`, `{"at":${now},"value":{}}`]) for (const q of ROUTES) {
    fresh(); if (text) kv.set(STATS, text);
    const r = await ask(await isolate(), q);
    assert.deepEqual([r.status, r.retry, r.body.error, claims(), ledgerReads], [503, "30", "desk_unavailable", [], 0], text);
  }
}));

test("solved stays solved: the minute job keeps the last copy two days, with its date, and the desk skips by it once the copy is gone", () => quiet(async () => {
  // (Demo1.demo_1: only the ledger knows it, neither the database nor main)
  fresh(); copy(180); ends.set(STATS, now + 180 * MIN); const text = kv.get(STATS);
  for (const k of [...kv.keys()]) if (k.startsWith("ledger:")) kv.delete(k); // (the job gets no further than this)
  const job = async () => { colo = new Map(); await (await import(`../lib/db.ts?i=job${++n}`)).renewLedgerMerges(); await settle(); };
  await job();
  assert.equal(kv.get(FLOOR), text); assert.equal(ends.get(FLOOR), now + 48 * HOUR);
  now += 20 * HOUR; await job();
  assert.equal(kv.has(STATS), false); assert.equal(kv.get(FLOOR), text);
  for (const id of ["Demo1.demo_1", "mo-1"]) assert.equal((await ask(await isolate(), `problem=${id}`)).body.error, "already_solved");
  assert.equal((await ask(await isolate())).status, 200);
  assert.ok(!claims().includes("Demo1.demo_1"));
  // a newer copy that was cut short does not take its place; a whole one does
  copy(30); const whole = kv.get(STATS); kv.set(STATS, whole.slice(0, -9)); await job(); assert.equal(kv.get(FLOOR), text);
  kv.set(STATS, whole); await job(); assert.equal(kv.get(FLOOR), whole);
  now += 49 * HOUR; colo = new Map();
  assert.equal((await ask(await isolate())).status, 503);
}));

test("a late list: a step or a problem it has as closed keeps its answer", async () => {
  for (const min of [6, 25, 350]) {
    fresh(); copy(min, ["mo-1", "mo-3", { problem_id: "mo-2.R1.H2", polarity: "disproof" }]);
    const r = await ask(await isolate(), "problem=mo-3.R1.H1");
    assert.deepEqual([r.status, r.body.error, r.body.ancestor], [409, "already_solved", "mo-3"]);
    assert.equal((await ask(await isolate(), "problem=mo-3")).body.error, "already_solved");
    for (const k of [1, 2]) assert.equal((await ask(await isolate(), `problem=mo-2.R1.H${k}`)).body.error, "refuted_reduction");
    assert.deepEqual(claims(), []);
  }
});

test("the copy's age is judged again right before each claim: 299 to 301 s, passed during the choice, the check, a claim or a redraw", async () => {
  const claim = DB.claim3, events = DB.events, S = 1000 / MIN; // (copy() counts in minutes)
  const at = (s) => { fresh(); copy(s * S); DB.claim3 = claim; DB.events = events; g.__reading = undefined; };
  const pass = () => { g.__reading = () => { now += 2000; g.__reading = undefined; }; };
  const checked = () => { const c = asked(); return claims().map((id) => c.includes(id)); };
  try {
    for (const s of [299, 300, 301, 1199, 1200, 1201]) for (const q of ROUTES) {
      at(s);
      if (s >= 300 && !WHOLE.includes(q)) { await paused(q, `${s} s, ${q}`); continue; }
      assert.equal((await ask(await isolate(), q)).status, 200, `${s} s, ${q}`); assert.deepEqual(checked(), [s >= 300], `${s} s, ${q}`);
    }
    // 5 minutes pass while the index of main is read, before the claim
    for (const q of ROUTES) {
      at(299); pass();
      if (!WHOLE.includes(q)) { await paused(q); continue; }
      assert.equal((await ask(await isolate(), q)).status, 200, q);
      assert.deepEqual(checked(), [true], q);
    }
    // the draw was made from every problem: split ones are drawn again, never claimed
    for (let i = 0; i < 16; i++) { at(299); pass(); assert.ok(["Demo2.demo_2", "mo-4"].includes((await ask(await isolate())).body.problem.id)); assert.equal(claims().length, 1); }
    // or during the claim of the first one drawn: the next one is checked, and is not a split one
    for (let i = 0; i < 16; i++) {
      at(299); let first = null;
      DB.claim3 = (a) => { if (first === null) { first = a.problem; now += 2000; return { error: "already_solved" }; } return claim(a); };
      const r = await ask(await isolate()); assert.equal(r.status, 200); assert.ok(["Demo2.demo_2", "mo-4"].includes(r.body.problem.id)); assert.deepEqual(checked(), [false, true]);
    }
    at(299); DB.claim3 = () => { now += 2000; return { error: "already_solved" }; };
    const r = await ask(await isolate(), "kind=step"); assert.deepEqual([r.status, r.body.error, claims().length], [503, "steps_paused", 1]);
    // or during a claim that the database does not answer: no offline lease
    await quiet(async () => {
      at(299); DB.claim3 = () => { now += 2000; return undefined; };
      const r = await ask(await isolate()); assert.deepEqual([r.status, r.body.lease], [503, undefined]);
    });
  } finally { g.__reading = undefined; }
});

test("an event with only steps or split problems left says that they are paused; an open problem of it that nobody has split is handed out", async () => {
  const at = now; now = Date.parse("2000-01-01T12:00:00Z"); g.__event = ["mo-1"];
  try {
    fresh(); kv.clear(); copy(30); await paused("kind=open"); // (mo-1 is closed: only the steps are left)
    fresh(); copy(4); assert.match((await ask(await isolate(), "kind=open")).body.problem.id, /H\d$/);
    g.__event = ["mo-1", "mo-3"]; fresh(); copy(30); await paused("kind=open");
    g.__event = ["mo-1", "mo-3", "mo-4"]; fresh(); copy(30); assert.equal((await ask(await isolate(), "kind=open")).body.problem.id, "mo-4");
  } finally { now = at; g.__event = undefined; }
});

test("the newer of the two copies counts, with what only the other one has as closed", () => quiet(async () => {
  // mo-2 closed through a reduction by the ledger's calculation: no event, no row of the database, no file on main
  const floor = (min, solved) => { copy(min, solved); kv.set(FLOOR, kv.get(STATS)); kv.delete(STATS); };
  const closed = async (what) => {
    assert.equal((await ask(await isolate(), "problem=mo-2")).body.error, "already_solved", what);
    const r = await ask(await isolate(), "problem=mo-2.R1.H1");
    assert.deepEqual([r.status, r.body.error, r.body.ancestor], [409, "already_solved", "mo-2"], what);
    for (let i = 0; i < 4; i++) assert.notEqual((await ask(await isolate())).body.problem.id, "mo-2", what);
  };
  for (const [stats, second] of [[180, 8], [30, 2], [10, 60], [1, 350]]) {
    // the second copy has the closure, newer or older than the statistics; then the other way round
    fresh(); floor(second, ["mo-1", "mo-2"]); copy(stats, ["mo-1"]); await closed(`${stats}, ${second}: in the second`);
    fresh(); floor(second, ["mo-1"]); copy(stats, ["mo-1", "mo-2"]); await closed(`${stats}, ${second}: in the statistics`);
    // steps by the newer one's age
    assert.equal((await ask(await isolate(), "problem=mo-3.R1.H1")).status, Math.min(stats, second) < 5 ? 200 : 503);
  }
  // a disproof that only the older one has
  fresh(); floor(60, ["mo-1", { problem_id: "mo-3.R1.H1", polarity: "disproof" }]); copy(1, ["mo-1"]);
  assert.equal((await ask(await isolate(), "problem=mo-3.R1.H1")).body.error, "refuted_reduction");
  // more rows than are read at a time
  const many = Array.from({ length: 12_000 }, (_, i) => `mo-9${i}.R1.H1`);
  fresh(); floor(60, [...many, "mo-2"]); copy(1, ["mo-1", ...many]); await closed("12,000 rows");
  // a newer copy that cannot be read: nothing is handed out
  fresh(); copy(10); kv.set(FLOOR, `{"at":${now - MIN},"value":{"sol`);
  assert.equal((await ask(await isolate())).status, 503);
}));

test("the second copy is made by the first minute job from the copy that is there, with no new statistics; until then the desk uses that copy", () => quiet(async () => {
  for (const min of [1, 21, 350]) {
    fresh(); kv.clear(); copy(min); const text = kv.get(STATS); // (no ledger, no solved list: the job can make nothing new)
    assert.equal((await ask(await isolate())).status, 200);
    assert.equal((await ask(await isolate(), "problem=Demo1.demo_1")).body.error, "already_solved");
    assert.equal(kv.has(FLOOR), false);
    // a write that fails is made again a minute later
    const put = g.__env.DESK_KV.put; g.__env.DESK_KV.put = async (k, ...a) => { if (k === FLOOR) throw new Error("KV"); return put(k, ...a); };
    const job = async () => { colo = new Map(); await (await import(`../lib/db.ts?i=first${++n}`)).renewLedgerMerges(); await settle(); };
    try { await job(); } finally { g.__env.DESK_KV.put = put; }
    assert.equal(kv.has(FLOOR), false);
    now += MIN; await job();
    assert.equal(kv.get(FLOOR), text, `${min}`); assert.equal(kv.get(STATS), text);
  }
}));

test("under a copy less than 5 minutes old the claim refuses what was settled a moment ago; one on main is not even claimed", async () => {
  copy(1); accepted = ["mo-2", "Demo2.demo_2"];
  for (let i = 0; i < 8; i++) {
    const r = await ask(await isolate());
    assert.equal(r.status, 200); assert.ok(["mo-3", "mo-4"].includes(r.body.problem.id));
  }
  assert.equal((await ask(await isolate(), "problem=mo-2")).body.error, "already_solved");
  calls = []; accepted = []; g.__onMain = ["proofs/mo-2.lean", "proofs/mo-4.lean", "proofs/Demo2.demo_2.lean"];
  assert.equal((await ask(await isolate())).body.problem.id, "mo-3");
  assert.deepEqual(claims(), ["mo-3"]);
});

test("a step lease taken while steps were open goes on while they are paused: beat, note and release read nothing of the list; steps open again with the next copy", async () => {
  fresh(); copy(4);
  const { lease, problem } = (await ask(await isolate(), "problem=mo-2.R1.H1")).body; assert.equal(problem.id, "mo-2.R1.H1");
  const team = { ok: true, problem: problem.id, status: "active", role: "lead", team: [], notes: [], last_note: 0, stored: true };
  for (const f of ["beat", "beat2", "beat3", "release", "release2", "release3", "note", "add_note", "note2"]) DB[f] = team;
  now += 10 * MIN; colo = new Map();
  await paused("kind=step"); await paused("problem=mo-2.R1.H1"); // (asked for anew: the lease itself is untouched)
  calls = []; g.__split = null; g.__onMain = null; kv.delete(STATS); // (nor do they need the list, or the index of main)
  for (const [route, q, body] of [["beat", `lease=${lease}&problem=mo-2.R1.H1`], ["note", `lease=${lease}`, "PLAN: go on with the induction on n, the base case is proved."], ["release", `lease=${lease}&reason=submitted`, ""]]) {
    const m = await import(`../app/api/desk/${route}/route.ts?i=${++n}`), r = await m.POST(new Request(`https://example.invalid/api/desk/${route}?${q}`, { method: "POST", ...(body === undefined ? {} : { body }) }));
    await settle(); const out = await r.json();
    assert.equal(r.status, 200, `${route}: ${JSON.stringify(out)}`); assert.ok(!out.stop && !out.error, route);
  }
  assert.ok(calls.length >= 3); assert.ok(!calls.some(([f, a]) => f === "events" && a.kind === "reduced"));
  // the copy is renewed about every 23 minutes: in the same isolate steps open with it, wait again at 5 minutes, with one clear answer each time
  g.__split = ["mo-2", "mo-3"]; g.__onMain = []; const m = await isolate();
  for (let round = 0; round < 3; round++) {
    copy(1); colo = new Map(); now += MIN;
    for (const [wait, status] of [[0, 200], [2.9, 200], [0.1, 503], [10, 503], [7, 503]]) {
      now += wait * MIN; const r = await ask(m, "kind=step");
      assert.deepEqual([r.status, r.body.error], [status, status === 503 ? "steps_paused" : undefined], `round ${round}, after ${wait}`);
      assert.equal((await ask(m, "problem=mo-4")).status, 200);
    }
  }
});

test("two requests at once in a fresh isolate read and parse the copy once", async () => {
  copy(10);
  const m = await isolate(), r = await Promise.all([ask(m), ask(m, "problem=mo-4")]);
  assert.deepEqual([r.map((x) => x.status), statsReads, ledgerReads], [[200, 200], 1, 0]);
});

// DESK_LIST_LATE_MINUTES (lib/desklate.ts, 31 Dec 2026): between 5 minutes and that limit every check of a whole problem is as when late, and a
// step is handed out only after its own last reads (lib/deskclosed.ts stepFresh); from the limit on, no step, as with 5 minutes.
const withLimit = async (minutes, run) => {
  process.env.DESK_LIST_LATE_MINUTES = minutes;
  try { await run(); } finally { delete process.env.DESK_LIST_LATE_MINUTES; }
};
/** "reduced" events as the ledger writes them: `<reduction> into <n> steps`. */
let listed = null;
const reductions = (by) => { listed = by; };
// (a text with " into " in it is the event's text as it is; a reduction's id alone: into 2 steps)
const withReductions = () => { const was = DB.events; DB.events = (a) => (a.kind === "reduced" && listed?.[a.problem] ? listed[a.problem].map((rid) => ({ ...event(a.problem), kind: "reduced", detail: rid.includes(" into ") ? rid : `${rid} into 2 steps` })) : was(a)); };
const stepOk = async (q, ids, what) => {
  const r = await ask(await isolate(), q);
  assert.equal(r.status, 200, `${what}, ${q}: ${JSON.stringify(r.body)}`);
  assert.ok(ids.includes(r.body.problem.id), `${what}, ${q}: ${r.body.problem.id}`);
  assert.ok(r.body.lease);
  return r;
};

test("DESK_LIST_LATE_MINUTES=480: from 5 minutes to 8 hours a whole problem is checked as when late and a split one stays paused; a step is handed out", async () => {
  await withLimit("480", async () => {
    for (const min of [5, 6, 20, 350, 479]) {
      fresh(); copy(min);
      for (const q of WHOLE) {
        const r = await ask(await isolate(), q);
        assert.equal(r.status, 200, `${min} minutes, ${q}: ${JSON.stringify(r.body)}`);
        assert.ok(["Demo2.demo_2", "mo-4"].includes(r.body.problem.id));
      }
      assert.ok(asked().length > 0, `${min} minutes: the last reads of a whole problem are made`);
      for (const q of SPLIT) await paused(q, `${min} minutes, ${q}`);
      await stepOk("problem=mo-2.R1.H1", ["mo-2.R1.H1"], `${min} minutes`);
      await stepOk("kind=step", ["mo-2.R1.H1", "mo-2.R1.H2", "mo-3.R1.H1"], `${min} minutes`);
      // (the step and everything above it were asked about, right before the claim)
      for (const id of ["mo-2.R1.H1", "mo-2"]) assert.ok(asked().includes(id), `${min} minutes: ${id} asked`);
      assert.ok(calls.some(([f, a]) => f === "events" && a.kind === "reduced" && a.problem === "mo-2" && a.limit === 20));
    }
    for (const min of [480, 481, 47 * 60]) {
      fresh(); copy(min);
      for (const q of [...SPLIT, ...STEPS]) await paused(q, `${min} minutes, ${q}`);
    }
    for (const min of [1, 4]) {
      fresh(); copy(min);
      for (const q of ROUTES) assert.equal((await ask(await isolate(), q)).status, 200, `${min} minutes, ${q}`);
      assert.ok(!calls.some(([f, a]) => f === "events" && a.kind === "reduced"), `${min} minutes: no last read of a step under a recent copy`);
    }
  });
});

test("DESK_LIST_LATE_MINUTES=480, a copy 20 minutes old: a step is refused when it or something above it was settled, when it was split, or when another reduction above it may be complete", async () => {
  await withLimit("480", async () => {
    withReductions();
    const at = () => { fresh(); copy(20); listed = null; };
    // the problem above the step has an accepted solution since the list: refused by name with no claim; by kind another step is drawn
    at(); accepted = ["mo-2"];
    let r = await ask(await isolate(), "problem=mo-2.R1.H1");
    assert.deepEqual([r.status, r.body.error, claims().length], [409, "already_solved", 0], JSON.stringify(r.body));
    at(); accepted = ["mo-2"];
    await stepOk("kind=step", ["mo-3.R1.H1"], "parent settled");
    assert.ok(!claims().some((id) => id.startsWith("mo-2")));
    // the step itself has one
    at(); accepted = ["mo-2.R1.H1"];
    r = await ask(await isolate(), "problem=mo-2.R1.H1");
    assert.deepEqual([r.status, r.body.error, claims().length], [409, "already_solved", 0], JSON.stringify(r.body));
    // the step itself was split, in the database or on main
    at(); reduced = ["mo-2.R1.H1"];
    await paused("problem=mo-2.R1.H1", "step split in the database");
    at(); g.__split = ["mo-2", "mo-3", "mo-2.R1.H1"];
    await paused("problem=mo-2.R1.H1", "step split on main");
    // another reduction of the problem above it with every step proved (it may have closed the problem with no row and no file of its own)
    at(); reductions({ "mo-2": ["mo-2.R1", "mo-2.R2"] }); accepted = ["mo-2.R2.H1", "mo-2.R2.H2"];
    await paused("problem=mo-2.R1.H1", "another reduction above, complete");
    at(); reductions({ "mo-2": ["mo-2.R1", "mo-2.R2"] }); accepted = ["mo-2.R2.H1", "mo-2.R2.H2"];
    await stepOk("kind=step", ["mo-3.R1.H1"], "another reduction above mo-2, complete");
    assert.ok(!claims().some((id) => id.startsWith("mo-2")));
    // only its own reduction: handed out
    at(); reductions({ "mo-2": ["mo-2.R1"] });
    await stepOk("problem=mo-2.R1.H1", ["mo-2.R1.H1"], "own reduction only");
    // a "reduced" event whose text cannot be read counts as another reduction
    at(); reduced = ["mo-2"];
    await paused("problem=mo-2.R1.H1", "unreadable reduced event above");
    // too many reductions to list, or a database that does not answer: no step
    at(); reductions({ "mo-2": Array.from({ length: 20 }, () => "mo-2.R1") });
    await paused("problem=mo-2.R1.H1", "20 reduced events");
    // the index of main does not answer whether the step is split: no step
    at(); g.__split = null;
    await quiet(async () => { await paused("problem=mo-2.R1.H1", "main unreadable"); });
    at(); delete DB.events;
    await quiet(async () => { for (const q of STEPS) await paused(q, `no events, ${q}`); });
  });
});

test("DESK_LIST_LATE_MINUTES=480, a copy 20 minutes old: under a problem with another reduction a step is handed out only when that reduction has a step open for sure", async () => {
  await withLimit("480", async () => {
    withReductions();
    const two = { "mo-2": ["mo-2.R1", "mo-2.R2"] }, at = (by = two) => { fresh(); copy(20); reductions(by); }, STEP = "problem=mo-2.R1.H1";
    const reads = (kind) => calls.filter(([f, a]) => f === "events" && a.kind === kind).map(([, a]) => a.problem);
    // the other reduction has two steps, neither proved nor split: it is not complete, so it has not closed the problem
    for (const min of [5, 20, 479]) {
      fresh(); copy(min); reductions(two);
      await stepOk(STEP, ["mo-2.R1.H1"], `${min} minutes, other reduction open`);
      for (const kind of ["accepted", "reduced"]) for (const id of ["mo-2.R2.H1", "mo-2.R2.H2"]) assert.ok(reads(kind).includes(id), `${min} minutes: ${kind} ${id} asked`);
      assert.deepEqual(claims(), ["mo-2.R1.H1"]);
    }
    at();
    await stepOk("kind=step", ["mo-2.R1.H1", "mo-2.R1.H2", "mo-3.R1.H1"], "other reduction open, drawn");
    // one of its steps proved, the other open: handed out
    at(); accepted = ["mo-2.R2.H1"];
    await stepOk(STEP, ["mo-2.R1.H1"], "one step of the other reduction proved");
    // every step of it proved: refused by name, another step drawn by kind
    at(); accepted = ["mo-2.R2.H1", "mo-2.R2.H2"];
    await paused(STEP, "every step of the other reduction proved");
    at({ "mo-2": ["mo-2.R1", "mo-2.R2 into 3 steps"] }); accepted = ["mo-2.R2.H1", "mo-2.R2.H2", "mo-2.R2.H3"];
    await paused(STEP, "every one of three steps proved");
    at({ "mo-2": ["mo-2.R1", "mo-2.R2 into 3 steps"] }); accepted = ["mo-2.R2.H1", "mo-2.R2.H2"];
    await stepOk(STEP, ["mo-2.R1.H1"], "two of three steps proved");
    // one proved and the other split, in the database or on main, or proved on main with no event yet: none is open for sure
    at(); accepted = ["mo-2.R2.H1"]; reduced = ["mo-2.R2.H2"];
    await paused(STEP, "one proved, the other split in the database");
    at(); accepted = ["mo-2.R2.H1"]; g.__split = ["mo-2", "mo-3", "mo-2.R2.H2"];
    await paused(STEP, "one proved, the other split on main");
    at(); accepted = ["mo-2.R2.H1"]; g.__onMain = ["proofs/mo-2.R2.H2.lean"];
    await paused(STEP, "one proved, the other proved on main only");
    at(); accepted = ["mo-2.R2.H1"]; g.__onMain = ["proofs/mo-2.R2.H2.lean"];
    await stepOk("kind=step", ["mo-3.R1.H1"], "one proved, the other on main: another step drawn");
    assert.ok(!claims().some((id) => id.startsWith("mo-2")));
    // how many steps it has cannot be read
    for (const text of ["mo-2.R2 into many steps", "mo-2.R2 into 5 steps", "mo-2.R2 into steps", "mo-9.R1 into 2 steps"]) {
      at({ "mo-2": ["mo-2.R1", text] });
      await paused(STEP, `unreadable: ${text}`);
      assert.ok(!reads("accepted").some((id) => id.includes(".R2.")), `${text}: no step of it asked`);
    }
    // a read about one of its steps fails
    at(); { const was = DB.events; DB.events = (a) => (a.problem === "mo-2.R2.H2" && a.kind === "reduced" ? undefined : was(a)); }
    await quiet(async () => { await paused(STEP, "a read of the other reduction's step fails"); });
    // more reductions than may be read about in one claim (the database registers three per problem; the events may hold more)
    at({ "mo-2": ["mo-2.R1", ...Array.from({ length: 8 }, (_, i) => `mo-2.R${i + 2} into 4 steps`)] });
    await paused(STEP, "over the cap of reads");
    assert.equal(reads("accepted").filter((id) => /^mo-2\.R[2-9]\./.test(id)).length, 0, "no read over the cap is made");
    // settled and split still come first
    at(); accepted = ["mo-2"];
    const r = await ask(await isolate(), STEP);
    assert.deepEqual([r.status, r.body.error, claims().length], [409, "already_solved", 0], JSON.stringify(r.body));
  });
});

test("DESK_LIST_LATE_MINUTES: without it, or with a value outside 5 to 720, the desk is as with 5 minutes", async () => {
  for (const value of [undefined, "", "4", "721", "8h", "480.5"]) {
    if (value === undefined) delete process.env.DESK_LIST_LATE_MINUTES; else process.env.DESK_LIST_LATE_MINUTES = value;
    try {
      fresh(); copy(20);
      for (const q of [...SPLIT, ...STEPS]) await paused(q, `${value}, ${q}`);
    } finally { delete process.env.DESK_LIST_LATE_MINUTES; }
  }
});
