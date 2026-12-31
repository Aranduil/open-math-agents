// The merges with the ledger every problem page, brief and desk answer reads (stats, solved list, active ids) are made
// again by the cron before their 5 minutes are over (lib/db.ts renewLedgerMerges, worker/entry.ts scheduled), so requests
// do not build the whole ledger each. Real lib/db.ts, lib/ledger.ts and lib/edgecache.ts; KV, the data centres' caches and
// the database are in memory.
// Run: node --experimental-strip-types --no-warnings --test tests/ledger-renew.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test, { beforeEach } from "node:test";

const root = new URL("../", import.meta.url);
const STUBS = {
  "cloudflare:workers": "export const env = globalThis.__env; export function waitUntil(p) { globalThis.__pending.push(p.catch(() => {})); }",
  "server-only": "",
  "@/lib/biology": "export const biologyProblem = () => null;",
  "@/lib/deskd1": "export const bioLeaseId = () => '', d1Api = null, d1CreditBatch = null, isBioLease = () => false; export class D1Refused extends Error {}",
  "@/lib/catalog": "export const getProblem = (id) => { if (globalThis.__badgesFail && new Error().stack.includes('badgeinfo')) throw new Error('badges fail'); if (globalThis.__labsFail && new Error().stack.includes('labsmake')) throw new Error('labs fail'); return got(id); }; export const SETTLED = []; const got = (id) => (id.includes('.R') ? undefined : { id, kind: 'open', difficulty: 30 });",
  "@/lib/site": "export const REPO = 'example/demo';",
};
registerHooks({
  resolve(name, ctx, next) {
    if (Object.hasOwn(STUBS, name)) return { url: `stub:${name}`, shortCircuit: true, format: "module" };
    if (name.endsWith(".json")) {
      return { ...next(name.startsWith("@/") ? new URL(name.slice(2), root).href : name, ctx), importAttributes: { type: "json" } };
    }
    // every module of an isolate carries its number: a fresh isolate has its own copy of each
    if (name.startsWith("@/")) return next(new URL(`${name.slice(2)}.ts${new URL(ctx.parentURL).search}`, root).href, ctx);
    return next(name, ctx);
  },
  load(url, ctx, next) {
    if (url.startsWith("stub:")) return { source: STUBS[url.slice(5).split("?")[0]], shortCircuit: true, format: "module" };
    return next(url, ctx);
  },
});
process.env.NEXT_PUBLIC_RANKINGS = "1";
process.env.SUPABASE_URL = "https://db.test";
process.env.SUPABASE_PUBLISHABLE_KEY = "k";
process.env.OMA_DB_SECRET = "s";

let now = Date.parse("2026-12-23T18:00:00Z");
Date.now = () => now;
const kv = new Map(), reads = { ledger: 0, chunks: 0, down: false };
let colo = new Map();
let slicePuts = Infinity; // (a sweep of the profile slices is cut off after this many buckets)
const kvMeta = new Map();
globalThis.__pending = [];
globalThis.__env = { DESK_KV: {
  async get(k, o) {
    if (k === "ledger:v1:meta") {
      reads.ledger++;
      if (reads.down) throw new Error("KV is down");
    }
    if (/^pslice:v1:b\d/.test(k)) await reads.slices?.(k);
    await reads.before?.(k, o);
    const t = kv.get(k);
    if (t === undefined) return null;
    if (o?.type === "arrayBuffer") return new TextEncoder().encode(t).buffer;
    if (o?.type === "stream") {
      const bytes = new TextEncoder().encode(t);
      let i = 0;
      return new ReadableStream({ pull(c) { reads.chunks++; if (i >= bytes.length) c.close(); else c.enqueue(bytes.slice(i, (i += 16))); } }, { highWaterMark: 0 });
    }
    return o?.type === "json" ? JSON.parse(t) : t;
  },
  async put(k, v, o) {
    if (k.startsWith("pslice:v1:b") && slicePuts-- <= 0) throw new Error("cut off");
    kv.set(k, typeof v === "string" ? v : await new Response(v).text()); // (the solved list comes as bytes)
    kvMeta.set(k, o?.metadata);
  },
  async list({ prefix }) { return { keys: [...kv.keys()].filter((k) => k.startsWith(prefix)).map((name) => ({ name, metadata: kvMeta.get(name) })) }; },
} };
globalThis.caches = { default: {
  async match(r) { const t = colo.get(r.url); return t === undefined ? undefined : new Response(t); },
  async put(r, res) { colo.set(r.url, await res.text()); },
  async delete(r) { return colo.delete(r.url); },
} };
let DB = {};
globalThis.fetch = async (_url, init) => {
  const { p_fn } = JSON.parse(init.body);
  return p_fn in DB ? Response.json(DB[p_fn]) : new Response("down", { status: 503 });
};
const settle = async () => { while (globalThis.__pending.length) await Promise.allSettled(globalThis.__pending.splice(0)); };

const KEYS = ["ledger-merged-stats", "ledger-merged-solved:c1", "ledger-active-ids"].map((k) => `json1:${k}`);
const copyAt = (k) => Number(/^\{"at":(\d+)/.exec(kv.get(k) ?? "")?.[1] ?? 0);
const entry = (pr) => ({
  pr, path: `proofs/Demo${pr}.demo_${pr}.lean`, kind: "proof", id: `Demo${pr}.demo_${pr}`, handle: "alice", agent: "Agent", model: "Model",
  merged_at: "2026-12-20T00:00:00.000Z", polarity: "proof", hyps: null,
});
function ledger(prs, v) {
  kv.set("ledger:v1:s0", JSON.stringify({ v, list: prs.map(entry) }));
  kv.set("ledger:v1:meta", JSON.stringify({ v: 1, shards: { 0: { n: prs.length, v } }, count: prs.length, at: "" }));
}
beforeEach(() => {
  kv.clear();
  colo = new Map();
  globalThis.__pending.length = 0;
  Object.assign(reads, { ledger: 0, chunks: 0, down: false });
  DB = {
    stats: { liveAgents: 1, liveProblems: 1, top: [], solved: [{ problem_id: "mo-1", polarity: "proof" }], solvedToday: 1, claimsToday: 2, contributors: 1 },
    solved_compact: [["mo-1", "bob", null, null, 0, "g:900", 5, "2026-12-19T00:00:00Z"]],
    active_ids: ["mo-1", "mo-2"], steps_compact: [["mo-9.R1.H1", 3, 0, "bob", "2026-12-19T00:00:00Z", "g:899"]], live: [],
  };
  ledger([1, 2, 3], "v1");
  now += 86_400_000;
  slicePuts = Infinity;
});
let n = 0;
/** A fresh isolate in a data centre with nothing cached unless `place` is given. */
async function isolate(place = new Map()) {
  colo = place;
  return import(`../lib/db.ts?i=${++n}`);
}
/** What a page, a brief or /api/problems/<id> reads. */
async function answer(db, id = "Demo2.demo_2") {
  const r = { solved: await db.getSolvedNear(id), stats: await db.getStatsSolvedNear(id), active: await db.isActive(id) };
  await settle();
  return r;
}
async function cron(db) {
  const keys = await db.renewLedgerMerges();
  await settle();
  return keys;
}


test("LIVE_COPY: late statistics are made from the solved list's copy, without the ledger, and are those the ledger gives", async () => {
  Object.assign(globalThis.__env, { LIVE_COPY: "1", PROFILE_COPIES: "1" });
  const even = () => { now = Math.ceil((now + 1) / 120_000) * 120_000; };
  try {
    DB.leaderboard2 = [];
    even(); await cron(await isolate());
    const old = kv.get(KEYS[0]), oldAt = copyAt(KEYS[0]);
    ledger([1, 2, 3, 4], "v2"); even(); now += 600_000 + 60_000; // an odd minute: the ledger's run
    const n0 = reads.ledger; assert.ok((await cron(await isolate())).length > 1); assert.ok(reads.ledger > n0);
    const want = JSON.parse(kv.get(KEYS[0])).value, listAt = copyAt(KEYS[1]);
    assert.equal(want.solved.length, 5); assert.ok(listAt > oldAt);
    kv.set(KEYS[0], old); even(); // as if that run had been cut off before the statistics
    const n1 = reads.ledger;
    assert.deepEqual(await cron(await isolate()), ["ledger-merged-stats"]);
    assert.equal(reads.ledger, n1);
    const got = JSON.parse(kv.get(KEYS[0]));
    assert.equal(got.at, listAt); assert.equal(got.value.countedAt, listAt);
    const by = (v) => ({ ...v, countedAt: 0, solved: [...v.solved].sort((a, b) => (a.problem_id < b.problem_id ? -1 : 1)) });
    assert.deepEqual(by(got.value), by(want));
    // a list cut short: the ledger's run goes on. No answer of the database: the last copy stays
    const list = kv.get(KEYS[1]);
    kv.set(KEYS[0], old); kv.set(KEYS[1], list.slice(0, -5)); even();
    assert.ok((await cron(await isolate())).length > 1);
    kv.set(KEYS[0], old); for (const k of [...kv.keys()]) if (k.startsWith("v1:stats")) kv.delete(k);
    delete DB.stats; even();
    assert.ok(!(await cron(await isolate())).includes("ledger-merged-stats")); assert.equal(kv.get(KEYS[0]), old);
  } finally { delete globalThis.__env.LIVE_COPY; delete globalThis.__env.PROFILE_COPIES; }
});

test("LIVE_COPY: statistics made from an older list never replace a newer copy that another run stored meanwhile", async () => {
  Object.assign(globalThis.__env, { LIVE_COPY: "1", PROFILE_COPIES: "1" });
  const log = console.error;
  try {
    DB.leaderboard2 = [];
    now = Math.ceil((now + 1) / 120_000) * 120_000; await cron(await isolate());
    const list = kv.get(KEYS[1]), listAt = copyAt(KEYS[1]);
    kv.set(KEYS[0], kv.get(KEYS[0]).replace(/"at":\d+/, `"at":${listAt - 60_000}`)); now += 360_000;
    const newer = kv.get(KEYS[0]).replace(/"at":\d+/, `"at":${now - 1000}`);
    // (the other run stores its copy while this one reads the list; the ledger cannot be read, so nothing else writes)
    reads.before = (k, o) => { if (k === KEYS[1] && o?.type === "arrayBuffer") kv.set(KEYS[0], newer); };
    reads.down = true; console.error = () => {};
    await cron(await isolate());
    assert.equal(kv.get(KEYS[0]), newer); assert.equal(kv.get(KEYS[1]), list);
  } finally { console.error = log; reads.before = undefined; delete globalThis.__env.LIVE_COPY; delete globalThis.__env.PROFILE_COPIES; }
});
