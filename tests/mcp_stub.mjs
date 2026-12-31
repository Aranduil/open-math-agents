// The hosted MCP server for the tests (tests/mcp-tools.test.mjs, tests/mcp-write.test.mjs): the real MCP modules, the
// real routes behind them (app/api/desk/next, beat, release, app/api/submit, app/api/problems/[id]), the real catalogue
// code, join.txt and submission store, over a small list of problems. The databases are stubs: the desk below keeps the
// rules of oma_claim (supabase/migrations/007, 031) that the tools rely on; submissions are the real SQL on node:sqlite.
// Nothing here opens a connection: fetch throws.
import { registerHooks } from "node:module";
import { extend } from "./mcp_more_stub.mjs";

globalThis.fetch = async (u) => { throw new Error(`no network in this test: ${u}`); };

const SOURCES = ["OEIS", "Erdős Problems", "MathOverflow", "Wikipedia", "Erdős Problems (not formalized)", "MathOverflow data dump"], KINDS = ["open", "known", "warmup", "unformalized"];
// [id, title, source, kind, field list, difficulty, fame, level]
const L = (id, s, k, d) => [id, `EXAMPLE ONLY: ${id}`, s, k, 0, d, 50, 0];
const ROWS = [
  ...Array.from({ length: 29 }, (_, i) => L(`oeis-a${String(i).padStart(6, "0")}`, 0, 0, 10)), L("oeis-a000028-c2", 0, 0, 10),   // (-c2: the corrected statement of oeis-a000028)
  L("erdos-1", 1, 0, 20), L("erdos-2", 1, 0, 21), L("mo-1", 2, 0, 30), L("wiki-1", 3, 0, 40),
  L("known-1", 4, 1, 1), L("warm-1", 5, 2, 1), L("mo-draft", 2, 3, 30), L("crowded-1", 1, 0, 60), L("onmain-1", 1, 0, 61), L("Mixed.Case_1", 1, 0, 62),
];
const CARDS = [{ fieldLists: [["Number Theory"]], meta: { counts: { open: 36, known: 1, warmup: 1, unformalized: 1 }, total: ROWS.length, upstreamCommit: "0".repeat(40) }, sources: SOURCES, kinds: KINDS, corrections: ["oeis-a000028-c2"] },
  ROWS.map((r) => r[0]), ROWS.map((r) => r[1]), ROWS.flatMap((r) => r.slice(2, 8).concat(0)), Object.fromEntries(ROWS.map((r, i) => [i, [null, null, r[0]]]))].map((v) => JSON.stringify(v)).join("\n");

const LEASE_MS = 15 * 60_000;
export const desk = globalThis.__mcpDesk = {
  problems: ROWS.map((r) => r[0]), solved: [], disproved: [], onMain: [], leases: [], events: [], crowd: {}, down: false, reads: 0, failReads: [], textDown: false, marksUnread: false, searchDown: false, outcomes: {}, flagged: [], biology: [], calls: [], ip: null, submissions: { list: null, items: [] },
  claim(problem, handle, ip, agent = null) {
    if (this.down) throw new Error("down");
    const now = Date.now(), live = this.leases.filter((l) => l.status === "active" && now - l.beat < LEASE_MS), same = (l) => l.handle.toLowerCase() === handle.toLowerCase();
    this.calls.push(["claim", problem, handle, ip]);
    const mine = live.find((l) => same(l) && l.problem === problem);
    if (mine) return mine.ip === ip ? { lease: mine.id } : { error: "held_elsewhere" };
    if (live.filter(same).length >= 10) return { error: "too_many_leases", limit: 10 };
    const l = { id: crypto.randomUUID(), problem, handle, ip, beat: now, status: "active" };
    this.leases.push(l);
    this.event("claim", problem, handle, now, agent);
    return { lease: l.id };
  },
  event(kind, problem_id, handle, at = Date.now(), detail = null) { this.events.push({ id: this.events.length + 1, kind, problem_id, handle, detail, created_at: new Date(at).toISOString() }); },
  live() { const m = { ...this.crowd }; for (const l of this.leases) if (l.status === "active" && Date.now() - l.beat < LEASE_MS) m[l.problem] = (m[l.problem] ?? 0) + 1; return m; },
  beat(id) {
    const l = this.leases.find((x) => x.id === id);
    if (!l) return { error: "unknown_lease" };
    if (l.status !== "active") return { stop: true, status: l.status };
    l.beat = Date.now();
    return { ok: true, role: "lead", team: [], notes: [], last_note: 0, problem: l.problem };
  },
  release(id, reason) {
    const l = this.leases.find((x) => x.id === id);
    if (!l || l.status !== "active") return { error: "not_active" };
    l.status = "released";
    this.event(reason === "submitted" ? "submit" : "release", l.problem, l.handle);
    return { ok: true, problem: l.problem };
  },
  read(fn, a) {
    if (this.down) throw new Error("down");
    if (fn === "events" && this.failReads.includes(++this.reads)) throw new Error("one read failed");
    if (fn === "events") return this.events.filter((e) => e.problem_id === a.problem && (!a.kind || e.kind === a.kind)).slice(-a.limit).reverse();
    if (fn === "live") return Object.entries(this.live()).map(([problem_id, agents]) => ({ problem_id, agents }));
    throw new Error(`desk read ${fn}`);
  },
};
export const door = globalThis.__mcpDoor = { store: null, keys: new Map(), failOpen: false, seen: [] };

const D = "const D = globalThis.__mcpDesk;";
const STUBS = {
  "server-only": "",
  "cloudflare:workers": "export const env = (globalThis.__mcpEnv ??= {});",
  "next/server": `export class NextResponse extends Response { static json(b, i = {}) { const h = new Headers(i.headers); h.set("content-type", "application/json"); return new Response(JSON.stringify(b), { ...i, headers: h }); } }`,
  "@/data/gen/cards.txt": `export default ${JSON.stringify(CARDS)};`,
  "@/data/gen/variant_states.json": "export default {};",
  "@/data/placeholders.json": "export default {};",
  "@/data/status_overrides.json": "export default { entries: [] };",
  "@/data/elsewhere_cleared.json": "export default { entries: {} };",
  "@/data/utility.json": "export default {};",
  "@/content/prizes.json": "export default { prizes: {} };",
  "@/lib/easiest": "export const easiestHonest = () => false, staleForEasiest = async () => null;",
  "@/lib/flags": "export const PHYSICS_ENABLED = true, BIOLOGY_ENABLED = true, CS_ENABLED = false, CHEMISTRY_ENABLED = false, IMPACT_WORLD_ENABLED = false, TRIED_ENABLED = false;",
  "@/lib/outcome": `${D} export const outcomeOf = (k, id) => D.outcomes[id] ?? "open", reviewOf = () => null, communityCheckOf = () => null, statementUnderReview = (id) => id === "flagged-1" || D.flagged.includes(id), shownSolved = (s, k, id) => s.has(id) && !D.outcomes[id], isSolvedHere = (s, p) => s.has(p.id);
    export { outcomeText } from ${JSON.stringify(new URL("../lib/outcome.ts", import.meta.url).href)};`,
  "@/lib/d1": `${D}
    const full = (id) => id === "mo-draft" ? { statement: "EXAMPLE ONLY", lean: "", module: "", file: "", line: 0, ref: "https://example.org/q" }
      : { statement: "EXAMPLE ONLY: the statement of " + id, lean: "theorem x : True := sorry", module: "FormalConjectures.Example", file: "FormalConjectures/Example/1.lean", line: 3, ref: null };
    export const catalogSearch = async (q) => (D.searchDown ? [] : D.problems.filter((id) => id.includes(q.toLowerCase()))),
      catalogMatch = async () => { if (D.searchDown) throw new Error("D1 down"); return { ids: ["x"], full: false }; },
      problemDetail = async (p) => { if (D.textDown) throw new Error("D1 down"); return full(p.id ?? p); }, problemDetails = async (ps) => new Map(ps.map((p) => [p.id ?? p, full(p.id ?? p)])), excerpts = async () => new Map();`,
  "@/lib/db": `${D}
    export const deskCall = async (fn, args) => D.read(fn, args), deskScopeOf = () => "main", deskOnline = true, deskOnlineFor = () => true, deskDown = () => false, d1Backed = () => false, hashIp = (ip) => ip;
    export const getLiveMap = async () => new Map(Object.entries(D.live())), touchProblem = async () => {}, addNote = async (lease, note) => { D.note = note; return { ok: true, id: 1 }; };
    export const release = async (l, r) => D.release(l, r), beat = async (l) => D.beat(l), leaseInfo = async () => null, reportElsewhere = async () => true;
    export const getBioExisting = async () => new Set(), getBioPending = async () => new Map(), getElsewhereReports = async () => ({}), getNoRepeat = async () => null, getNewcomer = async () => null;
    const rows = () => D.solved.map((problem_id) => ({ problem_id, handle: "someone", agent: "a", model: "m", polarity: D.disproved.includes(problem_id) ? "disproof" : "proof", pr_url: "https://example.org/1", points: 1, created_at: "2026-12-01T00:00:00Z", contributors: null }));
    export const getStats = async () => ({ solved: D.marksUnread ? [] : [...rows(), { problem_id: "elsewhere-solved" }], liveAgents: 3, liveProblems: 2, top: [], solvedToday: 1, claimsToday: 2, contributors: 4 }), getStatsForPage = getStats, getStatsKept = getStats, statsAsOf = () => null, solvedAsOf = () => null;
    export const getSolvedNear = async () => rows(), getStatsSolvedNear = getSolvedNear, getSolvedWhere = async (keep) => rows().filter((r) => keep(r.problem_id)), getSolvedNearKept = async () => ({ rows: rows(), at: null, unread: false }), olderOf = () => null;
    const steps = (id) => (id === "erdos-2" ? Array.from({ length: 60 }, (_, i) => ({ id: "erdos-2.R1.H" + (i + 1), parent: "erdos-2", reduction: "erdos-2.R1", k: i + 1, module: "OMA.R_erdos_2_R1", statement: "EXAMPLE ONLY step " + (i + 1), solved: false, refuted: false, blocked: false })) : []);
    export const getSteps = async () => steps("erdos-2"), getStepRows = getSteps, getStepTree = async (id) => ({ steps: steps(id) }), getProfile = async () => null;`,
  "@/lib/onmainset": `${D} export const solvedWithMain = async (s) => s, provedOnMain = async (id) => (D.onMain.includes(id) ? { id } : null);`,
  "@/lib/stepinfo": `import { getSteps } from "@/lib/db"; export const rootProblem = (id) => (/^erdos-2\\./.test(id) ? "erdos-2" : null), findStep = async (id) => { const step = (await getSteps()).find((s) => s.id === id); return step ? { step, subtree: [] } : null; };`,
  "@/lib/team": `${D} export const getFeed = async () => ({ team: [], notes: [], boardOn: true }), boardOp = async () => null, BoardOff = class extends Error {}, deadEnds = async () => [],
    claimTeam = async (id, handle, agent, ip) => { const r = D.claim(id, handle, ip, agent); return r.lease ? { ...r, boardOn: false } : r; }, beatTeam = async (l) => D.beat(l);`,
  "@/lib/desk": `import { clientIpOf } from "@/lib/deskthrottle";
    export const bioLimit = async () => null, isBioLease = () => false, UUID = /^[0-9a-f]{8}(-[0-9a-f]{4}){3}-[0-9a-f]{12}$/i, REASONS = ["submitted", "reduced", "out_of_time", "statement_seems_false", "missing_lemma", "does_not_elaborate", "too_hard", "other"];
    export const json = (b, status = 200) => new Response(JSON.stringify(b), { status }), clientIp = (req) => clientIpOf(req.headers), bodyText = (r) => r.text(), postRequired = () => {}, postOptions = () => {};
    export const guarded = (h) => async (req) => { try { return await h(req); } catch (e) { return json({ error: "desk_unavailable", hint: "busy", why: String(e) }, 503); } };`,
  "@/lib/deskflag": "export const reviewFlag = () => null;",
  // "Report an error" (app/api/proposals/report): what the route was sent, and the answer the test chose.
  "@/app/api/proposals/report/route": `export const POST = async (req) => { const R = (globalThis.__mcpReports ??= { seen: [], answer: null });
    R.seen.push({ url: req.url, method: req.method, origin: req.headers.get("origin"), ip: req.headers.get("cf-connecting-ip"), body: await req.json() });
    const [status, body] = R.answer ?? [200, { ok: true }]; return new Response(JSON.stringify(body), { status, headers: { "content-type": "application/json" } }); };`,
  "@/lib/submitenv": `const E = globalThis.__mcpDoor;
    export const submitStore = () => E.store, submitLive = async () => true, submitFailOpen = () => E.failOpen, deskFailOpen = () => true, siteHoldLong = () => "off", deskLineage = () => "off", forceSkipsOnMain = () => false, deskLeaseExclusive = () => "off";
    export const githubKeys = async (h) => { E.seen.push(h); return E.keys.get(h.toLowerCase()) ?? []; }, submitRestoreGuard = async () => ({ closed: false, checkpoint: null }), submitSiteBytesPerDay = () => 2e9, submitDbMaxBytes = () => 7e9, submitSeqMark = undefined, mainIndexMaxAgeMs = () => 1800000;
    export const blobMirrorBound = () => false, submitBlobBackfill = () => ({ on: false }), submitBlobMirror = () => "off", submitBlobMode = () => "d1";`,
  "@/lib/sitewait": "export const siteWait = async () => null, siteWaitOn = () => false;",
  "@/lib/submissions": `${D} export const getPrList = async () => (D.prListDown ? null : { at: new Date().toISOString(), prs: [] }), submissionsOf = async () => ({ ledgerAvailable: true, ...D.submissions, now: null }), submissionMeaning = () => "";`,
  "@/lib/pendingprs": `export const getPending = async () => new Map(), pendingListed = () => globalThis.__mcpDesk?.more?.listed !== false, pendingCapped = () => new Set(), pendingError = (id) => ({ error: "proof_pending", id }), pendingStale = () => new Map();`,
  "@/lib/edgecache": `${D} export const cachedJSON = async (key, ttl, f) => f(), cachedIfOk = async (key, ttl, f) => { const r = await f(); (D.kept ??= {})[key] = r.ok; return r; }, inBackground = (p) => { p?.catch?.(() => {}); };`,
  "@/lib/acceptholds": "export const acceptHolds = async () => false;",
  "@/lib/biology-openprs": "export const getOpenPrs = async () => new Map();",
  "@/lib/biology-challenges": "export const biologyChallenges = () => [], biologyChallenge = () => null, challengeRefusal = () => null;",
  "@/lib/physics": `const P = [["phys-1", true], ["phys-2", undefined]].map(([id, s]) => ({ id, title: "EXAMPLE ONLY", status: "open", verify: "certified", fields: [], statement: "EXAMPLE ONLY", results: [{ problem: id, verify: "certified", outcome: "certified", by: ["someone"], pr: 1, date: "2026-12-01", summary: "EXAMPLE", key: "abc", ...(s ? { signed_off: true } : {}) }], reviews: [] }));
    export const physicsProblems = () => P, physicsProblem = (id) => P.find((p) => p.id === id) ?? null, physicsStatement = async () => null, physicsProved = () => undefined, physicsReading = () => null;`,
  "@/lib/chemistry-proved": "export const chemProvedKept = async () => ({ proved: new Set(), at: null, unread: false }), chemProvedOneKept = chemProvedKept, proofsRead = () => ({});",
  "@/lib/biology": `${D} export const biologyProblems = () => D.biology, biologyProblem = (id) => D.biology.find((p) => p.id === id) ?? null, biologyStatement = () => null, biologyStatementNow = async () => null, refreshBiology = async () => {};`,
  "@/lib/points": "export const points = () => 10, quotePoints = points, csPoints = points, utilityOf = () => 1;",
  "@/lib/deskoffline": `export const OFFLINE_LEASE = /^offline-/, notStored = () => ({}), countHandout = async () => {}, dbDown = () => false, DEGRADED_NEXT = {}, offlineLease = () => "x", offlineScores = async (m) => m, degradedBeat = () => ({});`,
};
extend(STUBS);
registerHooks({
  resolve(s, ctx, next) {
    if (Object.hasOwn(STUBS, s)) return { url: `stub:${s}`, shortCircuit: true, format: "module" };
    if (/^\.\.?\/.*\/route$/.test(s)) return next(`${s}.ts`, ctx);
    if (!s.startsWith("@/")) return next(s, ctx);
    const json = s.endsWith(".json"), r = next(new URL(`../${s.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, ctx);
    return json ? { ...r, importAttributes: { type: "json" } } : r;
  },
  load: (url, ctx, next) => (url.startsWith("stub:") ? { source: STUBS[url.slice(5)], shortCircuit: true, format: "module" } : next(url, ctx)),
});

export const route = await import("../app/api/mcp/route.ts");
let n = 0;
/** One JSON-RPC message through the HTTP route: { http, json, result, error, data, bytes } (data: the tool's answer). */
export async function rpc(method, params, { ip = "203.0.113.1", headers = {} } = {}) {
  const res = await route.POST(new Request("https://example.invalid/mcp", { method: "POST", headers: { "content-type": "application/json", accept: "application/json, text/event-stream", ...(ip ? { "cf-connecting-ip": ip } : {}), ...headers },
    body: typeof method === "string" ? JSON.stringify({ jsonrpc: "2.0", id: ++n, method, ...(params === undefined ? {} : { params }) }) : JSON.stringify(method) }));
  const text = await res.text(), json = text ? JSON.parse(text) : null, out = json?.result?.content?.[0]?.text;
  return { http: res.status, headers: res.headers, json, result: json?.result, error: json?.error, isError: json?.result?.isError === true, data: out === undefined ? undefined : JSON.parse(out), bytes: text.length };
}
export const tool = (name, args, o) => rpc("tools/call", { name, ...(args === undefined ? {} : { arguments: args }) }, o);
export const switches = (enabled, write, announced = "0") => { process.env.MCP_ANNOUNCED = announced; process.env.MCP_ENABLED = enabled; process.env.MCP_WRITE = write; };
