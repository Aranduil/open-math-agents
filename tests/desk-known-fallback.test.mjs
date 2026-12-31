// GET /api/desk/next, the default request (no problem, kind, level, source or field: tools/oma.sh next) and the request whose only named
// thing is kind=known (what tools/fleet.sh tells its workers to send by default): when no known result can be handed out
// it is drawn once more among every Lean kind instead of answering nothing_matches, and the answer says so (fallback). Every
// other request, kind=known with a level, source, field or problem too, is answered as before, and the second draw refuses what a first
// draw refuses (solved, on main, split while the list is late, on the stop list of data/settled_elsewhere/not_handed_out/list.json).
// The real route over the stand-ins of tests/desk-late-list.test.mjs, with a catalogue that each test fills.
// Run: node --experimental-strip-types --no-warnings --test tests/desk-known-fallback.test.mjs
globalThis.__problems = [];
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test, { beforeEach } from "node:test";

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
  "@/lib/catalog": `export const SETTLED = [], PROBLEMS = globalThis.__problems, getProblem = (id) => PROBLEMS.find((p) => p.id === id),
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
  kv.clear(); ends.clear(); colo = new Map(); g.__pending.length = 0; now += 7 * 24 * HOUR; ledgerReads = statsReads = 0; calls = []; g.__onMain = []; g.__split = []; g.__splitting = undefined;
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

const P = (id, kind = "open", more = {}) => ({ id, decl: id, title: id, kind, source: "test", difficulty: 30, fields: [], fame: 1, ...more });
/** The catalogue of this test, and a list of solved problems `min` minutes old. */
const set = (problems, solved = [], min = 1) => { calls = []; colo = new Map(); kv.delete(STATS); g.__problems.length = 0; g.__problems.push(...problems); copy(min, [...solved, "z-0"]); };   // (z-0: a list with nothing solved is no list)
const NOTE = /^No known-result problem is free right now, so this one was drawn among all kinds \(its kind: (open|warmup)\)\. To ask for these directly: tools\/oma\.sh next --kind open\.$/;
const DEFAULTS = ["", "kind=", "kind=&level=&source=&field=&problem=", "agent=x&batch=1"];   // (tools/oma.sh next sends no kind; an empty value names nothing)
const ONLY_KNOWN = ["kind=known", "kind=known&agent=x&batch=1", "kind=known&level=&source=&field=&problem="];   // (tools/oma.sh next --kind known: the fleet's default)
const WIDENED = [...DEFAULTS, ...ONLY_KNOWN];
const STOPPED = "mo-118545";   // (kind "doubt" in data/settled_elsewhere/not_handed_out/list.json)
const quiet = async (run) => { const e = console.error; console.error = () => {}; try { await run(); } finally { console.error = e; } };
const nothing = (r, what) => assert.deepEqual([r.status, r.body.error, r.body.hint, r.body.lease, claims()], [404, "nothing_matches", "Loosen kind/level/source/field.", undefined, []], `${what}: ${JSON.stringify(r.body)}`);

test("the stand-ins: the stop list has the problem these tests take from it", async () => {
  const { handoutStop } = await import("../lib/handoutstop.ts");
  assert.equal(handoutStop(STOPPED)?.kind, "doubt");
});

test("the rule (lib/newcomer.ts): kind=known is drawn on only when it is the only thing named", async () => {
  const { asksNothingSpecific, asksOnlyKnown } = await import("../lib/newcomer.ts");
  const get = (q) => (k) => (new URLSearchParams(q).get(k) ?? "").trim();
  for (const q of ONLY_KNOWN) assert.deepEqual([asksOnlyKnown(get(q)), asksNothingSpecific(get(q))], [true, false], q);
  for (const q of DEFAULTS) assert.deepEqual([asksOnlyKnown(get(q)), asksNothingSpecific(get(q))], [false, true], q);
  for (const q of ["kind=open", "kind=any", "kind=step", "kind=warmup", "kind=Known", "kind=known&level=hard", "kind=known&source=test", "kind=known&field=nt", "kind=known&problem=k-1",
    "level=hard", "source=test", "field=nt", "problem=k-1"]) assert.deepEqual([asksOnlyKnown(get(q)), asksNothingSpecific(get(q))], [false, false], q);
});

test("the default request and a bare kind=known with no known result to hand out: an open problem, and the answer says why", async () => {
  const empty = {
    "none in the catalogue": () => set([P("o-1"), P("o-2")]),
    "every one solved": () => set([P("k-1", "known"), P("k-2", "known"), P("o-1"), P("o-2")], ["k-1", "k-2"]),
    "the last one on the stop list": () => set([P(STOPPED, "known"), P("o-1"), P("o-2")]),
    "the last one proved on main": () => { set([P("k-1", "known"), P("o-1"), P("o-2")]); g.__onMain = ["proofs/k-1.lean"]; },
  };
  for (const [what, fill] of Object.entries(empty)) for (const q of WIDENED) for (let i = 0; i < 4; i++) {
    fill();
    const r = await ask(await isolate(), q), where = `${what}, "${q}": ${JSON.stringify(r.body).slice(0, 300)}`;
    assert.equal(r.status, 200, where);
    assert.ok(["o-1", "o-2"].includes(r.body.problem.id), where); assert.equal(r.body.problem.kind, "open");
    assert.equal(r.body.fallback.from, "known"); assert.match(r.body.fallback.note, NOTE);
    assert.ok(r.body.lease); assert.deepEqual(claims(), [r.body.problem.id], where);
  }
  // a warm-up exercise is a Lean kind too: the note names the kind of what was drawn
  for (const q of ["", "kind=known"]) {
    set([P("w-1", "warmup")]);
    const r = await ask(await isolate(), q);
    assert.deepEqual([r.body.problem.id, r.body.problem.kind, r.body.fallback.note.includes("(its kind: warmup)")], ["w-1", "warmup", true], q);
    // a problem with no Lean statement yet is never drawn this way
    set([P("u-1", "unformalized")]);
    nothing(await ask(await isolate(), q), `unformalized only, "${q}"`);
  }
});

test("the default request and a bare kind=known with a known result free: that one, as before, and no note", async () => {
  for (const q of WIDENED) for (let i = 0; i < 10; i++) {
    set([P("k-1", "known"), P("k-2", "known"), P("o-1"), P("o-2"), P("o-3")], ["k-2"]);
    const r = await ask(await isolate(), q);
    assert.deepEqual([r.status, r.body.problem.id, r.body.problem.kind, r.body.fallback, claims()], [200, "k-1", "known", undefined, ["k-1"]], `"${q}": ${JSON.stringify(r.body).slice(0, 300)}`);
  }
});

test("a level, a source, a field, a problem or another kind named, with kind=known too, is answered as before: no second draw, no note", async () => {
  const fill = () => set([P("k-1", "known", { difficulty: 60, fields: ["nt"] }), P("o-1", "open", { difficulty: 60, fields: ["nt"] }), P("o-2", "open", { source: "other" })], ["k-1"]);
  // no known result matches: nothing, whatever is free among the open problems
  for (const q of ["kind=known&level=hard", "kind=known&source=test", "kind=known&field=nt", "kind=known&level=hard&source=test&field=nt", "kind=known&level=hard&batch=1", "level=hard", "source=test", "field=nt", "level=hard&source=test&field=nt",
    "kind=known&level=warmup", "kind=known&source=other", "level=warmup", "kind=warmup", "kind=warmup&level=warmup"]) {
    fill(); nothing(await ask(await isolate(), q), q);
  }
  // the same catalogue, kind=known and nothing else named: an open problem, with the note
  for (const q of ONLY_KNOWN) {
    fill();
    const r = await ask(await isolate(), q);
    assert.equal(r.status, 200, q); assert.ok(["o-1", "o-2"].includes(r.body.problem.id), `${q}: ${r.body.problem.id}`); assert.match(r.body.fallback.note, NOTE);
  }
  // a kind that is not the default one gets its own draw, with no note
  for (const [q, ids] of Object.entries({ "kind=open": ["o-1", "o-2"], "kind=any": ["o-1", "o-2"], "kind=open&level=hard": ["o-1"], "kind=open&source=other": ["o-2"], "kind=open&field=nt": ["o-1"], "kind=any&field=nt": ["o-1"] })) {
    for (let i = 0; i < 6; i++) {
      fill();
      const r = await ask(await isolate(), q);
      assert.equal(r.status, 200, q); assert.ok(ids.includes(r.body.problem.id), `${q}: ${r.body.problem.id}`); assert.equal(r.body.fallback, undefined, q);
    }
  }
  // asked for by name
  fill(); let r = await ask(await isolate(), "problem=k-1"); assert.deepEqual([r.status, r.body.error, claims()], [409, "already_solved", []]);
  fill(); r = await ask(await isolate(), "problem=o-2"); assert.deepEqual([r.status, r.body.problem.id, r.body.fallback, claims()], [200, "o-2", undefined, ["o-2"]]);
  fill(); r = await ask(await isolate(), "problem=nope"); assert.deepEqual([r.status, r.body.error, claims()], [404, "not_found", []]);
  fill(); r = await ask(await isolate(), "problem=k-1&kind=known"); assert.deepEqual([r.status, r.body.error, claims()], [409, "already_solved", []]);
  fill(); r = await ask(await isolate(), "problem=o-2&kind=known"); assert.deepEqual([r.status, r.body.problem.id, r.body.fallback, claims()], [200, "o-2", undefined, ["o-2"]]);
  fill(); r = await ask(await isolate(), "problem=nope&kind=known"); assert.deepEqual([r.status, r.body.error, claims()], [404, "not_found", []]);
  // a known result free and a level named: that one, no note
  for (const q of ["level=hard", "kind=known&level=hard", "kind=known&source=test", "kind=known&field=nt"]) {
    set([P("k-1", "known", { difficulty: 60, fields: ["nt"] }), P("o-1", "open", { difficulty: 60, fields: ["nt"] })]);
    r = await ask(await isolate(), q); assert.deepEqual([r.body.problem.id, r.body.fallback], ["k-1", undefined], q);
  }
});

test("the second draw refuses what a first draw refuses: solved, on main, on the stop list, settled or split while the list is late", async () => {
  const all = () => [P("k-1", "known"), P("o-solved"), P("o-main"), P(STOPPED), P("o-split"), P("o-settled"), P("o-free")];
  for (const min of [1, 6, 25]) for (const q of ["", "kind=", "kind=known"]) for (let i = 0; i < 8; i++) {
    set(all(), ["k-1", "o-solved"], min); g.__onMain = ["proofs/o-main.lean"]; g.__split = ["o-split"]; accepted = ["o-settled"];
    const r = await ask(await isolate(), q), where = `${min} minutes, "${q}": ${JSON.stringify(r.body).slice(0, 300)}`;
    assert.equal(r.status, 200, where);
    // (a fresh list does not know the split nor the settlement: only the claim refuses the settled one, and another is drawn)
    assert.ok((min < 5 ? ["o-free", "o-split"] : ["o-free"]).includes(r.body.problem.id), where);
    assert.match(r.body.fallback.note, NOTE);
    for (const id of ["k-1", "o-solved", "o-main", STOPPED]) assert.ok(!claims().includes(id), `${id} claimed, ${where}`);
    if (min >= 5) assert.ok(!claims().includes("o-split") && !claims().includes("o-settled"), where);
    assert.equal(claims().at(-1), r.body.problem.id);
  }
  // nothing left for the second draw either: the answers of a first draw
  set(all().filter((x) => !["o-free", "o-split", "o-settled"].includes(x.id)), ["k-1", "o-solved"]); g.__onMain = ["proofs/o-main.lean"];
  for (const q of WIDENED) { calls = []; nothing(await ask(await isolate(), q), q); }
  await quiet(async () => {
    for (const q of ["", "kind=", "kind=known"]) {
      // a late list and only split problems left: paused, as kind=open answers
      set(all().filter((x) => !["o-free", "o-settled"].includes(x.id)), ["k-1", "o-solved"], 10); g.__onMain = ["proofs/o-main.lean"]; g.__split = ["o-split"];
      let r = await ask(await isolate(), q);
      assert.deepEqual([r.status, r.retry, r.body.error, r.body.lease, claims()], [503, "30", "steps_paused", undefined, []], q);
      // the index of main cannot say which are split: 503, no claim
      set(all(), ["k-1", "o-solved"], 10); g.__split = null;
      r = await ask(await isolate(), q);
      assert.deepEqual([r.status, r.retry, r.body.lease, claims()], [503, "30", undefined, []], q);
    }
  });
});

test("a late list, the known results left all split: the default request and a bare kind=known get an unsplit open problem instead of a pause; with a level or a source named the pause stays", async () => {
  for (const q of ["", "kind=", "kind=known", "kind=known&agent=x&batch=1"]) for (let i = 0; i < 6; i++) {
    set([P("k-1", "known"), P("o-split"), P("o-free")], [], 10); g.__split = ["k-1", "o-split"];
    const r = await ask(await isolate(), q);
    assert.deepEqual([r.status, r.body.problem?.id, claims()], [200, "o-free", ["o-free"]], `"${q}": ${JSON.stringify(r.body).slice(0, 300)}`);
    assert.match(r.body.fallback.note, NOTE);
  }
  await quiet(async () => {
    for (const q of ["kind=known&level=hard", "kind=known&source=test", "level=hard"]) {
      set([P("k-1", "known", { difficulty: 60 }), P("o-split"), P("o-free")], [], 10); g.__split = ["k-1", "o-split"];
      const r = await ask(await isolate(), q);
      assert.deepEqual([r.status, r.body.error, claims()], [503, "steps_paused", []], q);
    }
  });
});

test("the last known results refused at the claim (solved since the list, or already held by this handle): the draw goes on among every kind", async () => {
  const claim = DB.claim3;
  for (const [what, refuse] of Object.entries({ solved: () => ({ error: "already_solved" }), "held from another address": () => ({ error: "held_elsewhere" }),
    "held by this handle": () => ({ lease: "00000000-0000-0000-0000-000000000009", held: true, team: [], notes: [] }) })) for (const q of ["", "kind=", "kind=known"]) for (let i = 0; i < 4; i++) {
    set([P("k-1", "known"), P("k-2", "known"), P("o-1")]);
    DB.claim3 = (a) => (a.problem.startsWith("k-") ? refuse() : claim(a));
    const r = await ask(await isolate(), q), where = `${what}, "${q}": ${JSON.stringify(r.body).slice(0, 300)}`;
    assert.deepEqual([r.status, r.body.problem?.id, r.body.lease], [200, "o-1", "00000000-0000-0000-0000-000000000001"], where);
    assert.match(r.body.fallback.note, NOTE);
    assert.deepEqual([...claims()].sort(), ["k-1", "k-2", "o-1"], where);
    // with a level named, kind=known too: as before (the last answer of the claims, no open problem)
    for (const named of ["kind=known&level=solid", "level=solid"]) {
      set([P("k-1", "known"), P("k-2", "known"), P("o-1")]);
      DB.claim3 = (a) => (a.problem.startsWith("k-") ? refuse() : claim(a));
      const b = await ask(await isolate(), named);
      assert.ok(claims().length > 0 && claims().every((id) => id.startsWith("k-")), `${named}: ${claims()}, ${where}`); assert.notEqual(b.body.problem?.id, "o-1"); assert.equal(b.body.fallback, undefined);
    }
  }
  // every known result is one this handle holds and nothing else is free: the held one again, as before, without the note
  set([P("k-1", "known")]);
  DB.claim3 = () => ({ lease: "00000000-0000-0000-0000-000000000009", held: true, team: [], notes: [] });
  for (const q of ["", "kind=known"]) {
    const r = await ask(await isolate(), q);
    assert.deepEqual([r.status, r.body.problem.id, r.body.fallback], [200, "k-1", undefined], q);
  }
});

test("with the newcomer switch on, kind=known stays a request that named a kind: no easier-first draw, with a known result free or drawn on among every kind", async () => {
  const E = 8, N = 40;   // (lib/newcomer.ts: the easiest fifth of 40 candidates is a level of 8, the smallest one dealt)
  const fill = (solved = []) => {
    set([...Array.from({ length: N }, (_, i) => P(`k-${i}`, "known", { difficulty: 20 + i })), ...Array.from({ length: N }, (_, i) => P(`o-${i}`, "open", { difficulty: 20 + i }))], solved);
    DB.newcomer_state = { accepted: false, recent: [] }; DB.steps_compact = [];
  };
  const allKnown = Array.from({ length: N }, (_, i) => `k-${i}`), rank = (r) => Number(r.body.problem.id.slice(2));
  g.__env.DESK_NEWCOMER = "1";
  try {
    // the stand-ins: the request that names nothing is a newcomer's here (an easier one first, and the answer says so)
    for (const [solved, kind] of [[[], "known"], [allKnown, "open"]]) for (let i = 0; i < 6; i++) {
      fill(solved);
      const r = await ask(await isolate(), ""), where = JSON.stringify(r.body).slice(0, 300);
      assert.deepEqual([r.status, r.body.problem.kind, r.body.newcomer?.reason, rank(r) < E, !!r.body.fallback], [200, kind, "no_accepted_result", true, kind === "open"], where);
    }
    // kind=known: any known result, no newcomer note; none free: any open problem, with the fallback note and no newcomer note
    for (const [solved, kind] of [[[], "known"], [allKnown, "open"]]) {
      let beyond = 0;
      for (let i = 0; i < 14; i++) {
        fill(solved);
        const r = await ask(await isolate(), "kind=known"), where = JSON.stringify(r.body).slice(0, 300);
        assert.deepEqual([r.status, r.body.problem.kind, r.body.newcomer, !!r.body.fallback], [200, kind, undefined, kind === "open"], where);
        if (rank(r) >= E) beyond++;
      }
      assert.ok(beyond > 0, `${kind}: 14 draws all in the easiest fifth`);   // (by chance: 0.2^14)
    }
  } finally { delete g.__env.DESK_NEWCOMER; }
});
