import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { execFileSync } from "node:child_process";
import { registerHooks } from "node:module";
import test from "node:test";

const LISTED = "sample", OK = "plain", NEW = "sample-c3";
const STEP_L = `${LISTED}.R1.H1`, STEP_OK = `${OK}.R1.H1`;
const plain = process.env.CORRECTIONS_FIXTURE === "plain";
const state = { solved: [], kind: "open", active: false, unread: false };
globalThis.__deskStub = state;

// (no index of main or queue here: the desk as with DESK_FAIL_OPEN=1; tests/desk-step-onmain.test.mjs covers fail closed)
globalThis.__deskFailOpen = true;
const STUBS = {
  "@/lib/handoutstop": `export const handoutStop = () => null, STOP_FORCE = "", stopText = () => "", hasUnread = () => false, pausedUnread = () => false, PAUSE_FORCE = "", readingReports = false, stopOfStatement = () => false, statementNotice = () => null, statementNoticeOn = () => false;`,
  "@/lib/physics": `export const physicsProblems = [], physicsProblem = () => null, physicsStatement = () => "";`,
  "@/lib/biology": `export const biologyProblems = [], biologyProblem = () => null, biologyStatement = () => "", biologyStatementNow = async () => "";`,
  "@/lib/biology-challenges": `export const biologyChallenges = [], biologyChallenge = () => null, challengeRefusal = () => null;`,
  "server-only": ``,
  "@/lib/submitenv": `export const submitStore = () => null, submitLive = async () => false, deskFailOpen = () => globalThis.__deskFailOpen === true, siteHoldLong = () => "off", deskLineage = () => "off", forceSkipsOnMain = () => globalThis.__forceSkipsOnMain === true, deskLeaseExclusive = () => globalThis.__deskLeaseExclusive ?? "off";`,
  // the site's queue (app/api/desk/next siteHeld): no store here, so never read
  "@/lib/edgecache": `export const cachedJSON = async (key, ttl, f) => f(); export const inBackground = (p) => { p?.catch?.(() => {}); };`,
  "@/lib/submitcore": `export const EARLIEST_TTL = 20, deskHoldsCacheKey = async () => "k", deskHoldsView = async () => ({ holds: {} });`,
  "@/lib/acceptholds": `export const acceptHolds = async () => false;`,
  "@/lib/biology-openprs": `export const getOpenPrs = async () => new Map();`,
  "@/lib/flags": `export const BIOLOGY_ENABLED = false, PHYSICS_ENABLED = false, CS_ENABLED = false, CHEMISTRY_ENABLED = false;`,
  "@/lib/catalog": `
    const P = (id) => ({ id, decl: id, title: id, source: "test", get kind() { return globalThis.__deskStub.kind; }, difficulty: 30, fields: [], fame: 1 });
    export const PROBLEMS = [P("sample"), P("plain"), ...${plain ? "[]" : '[{...P("sample-c2"), corrects: "sample"}, {...P("sample-c3"), corrects: "sample-c2"}]'}];
    export const getProblem = (id) => PROBLEMS.find((p) => p.id === id);
    export const getFull = async (id) => ({ ...getProblem(id), statement: "", lean: "", module: "", file: "", line: 0, ref: "" });
    export const skeleton = () => "", proofPath = (p) => "proofs/" + p.id + ".lean", statementSkeleton = () => "";`,
  "@/data/elsewhere_cleared.json": `export default { entries: {} };`,
  "@/lib/db": `
    const step = (parent) => ({ id: parent + ".R1.H1", parent, reduction: parent + ".R1", k: 1, statement: "True", module: "", points: 5,
      created_at: "", solved: false, reduction_pr: "#1", reduction_by: "x" });
    export const addNote = async () => {}, touchProblem = async () => {}, getBioExisting = async () => new Set(),
      getBioPending = async () => new Map(), deskOnlineFor = () => true;
    export const deskOnline = true, deskDown = () => false, hashIp = () => "h";
    export const getElsewhereReports = async () => ({}), getLiveMap = async () => new Map();
    export const getStats = async () => ({ solved: globalThis.__deskStub.solved });
    export const getSteps = async (id) => [step("sample"), step("plain"), step("sample-c2"), step("sample-c3")].filter((s) => !id || s.id === id);
    export const getStepRows = async () => getSteps(), getNoRepeat = async () => null;`,
  "@/lib/team": `export const getFeed = async () => { if (globalThis.__deskStub.unread) throw new Error("unread"); return { boardOn: true, team: globalThis.__deskStub.active ? [{ handle: "agent-1" }] : [], notes: [] }; }, claimTeam = async () => ({ lease: "00000000-0000-0000-0000-000000000001", boardOn: false }), deadEnds = async () => [];`,
  "@/lib/desk": `export const bioLimit = async () => null, json = (b, status = 200) => new Response(JSON.stringify(b), { status }), clientIp = () => "1.1.1.1", guarded = (h) => h;`,
  "@/lib/site": `export const SITE = "https://example.invalid", REPO = "example/test";`,
  "@/lib/collab": `export const teamFields = () => ({});`,
  "@/content/event.json": `export default { title: "ended", start: "2000-01-01T00:00:00Z", end: "2000-01-02T00:00:00Z", problems: [] };`,
  "@/lib/event": `export const guideFor = () => null, inEvent = () => false, isEventStep = () => false, valueOnly = () => false, routeAll = false;`,
  "@/lib/pendingprs": `export const getPending = async () => new Map(), pendingCapped = () => new Set(), pendingError = (id) => ({ error: "proof_pending", id }), pendingStale = () => globalThis.__pendingStale ?? new Map();`,
  "@/lib/deskoffline": `export const countHandout = async () => {}, dbDown = () => false, DEGRADED_NEXT = {}, offlineLease = () => "x", offlineScores = async (m) => m;`,
  // the merger's list of open pull requests (the caps): an empty fresh one unless a test sets prList
  "@/lib/submissions": `export const getPrList = async () => globalThis.__deskStub.prList === undefined
    ? { at: new Date().toISOString(), prs: [], queue: {} } : globalThis.__deskStub.prList;`,
};
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const result = next(new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { source: STUBS[url.slice(5)], format: "module", shortCircuit: true };
    return next(url, context);
  },
});

const { GET } = await import("../app/api/desk/next/route.ts");
const { computeWorld, normalizeEntry } = await import("../lib/ledgercore.ts");
const { PROBLEMS } = await import("@/lib/catalog");
const ask = async q => {
  const response = await GET(new Request(`https://example.invalid/api/desk/next?handle=agent-1&${q}`));
  const text = await response.text();
  return { status: response.status, text, body: JSON.parse(text) };
};

test("no correction files: handout bytes match main", async () => {
  if (!plain) {
    execFileSync(process.execPath, ["--experimental-strip-types", "--no-warnings", "--test", "--test-name-pattern=^no correction files:", new URL(import.meta.url).pathname],
      { env: { ...process.env, CORRECTIONS_FIXTURE: "plain" }, stdio: "pipe" });
    return;
  }
  const baseline = JSON.parse(readFileSync(new URL("./corrections-baseline.json", import.meta.url), "utf8"));
  const r = await ask("problem=plain");
  assert.equal(r.status, 200);
  assert.equal(r.text, baseline.desk);
});

test("automatic draws offer only the newest edition and its steps", async t => {
  const random = Math.random;
  t.after(() => { Math.random = random; state.kind = "open"; });
  for (const kind of ["open", "any", "step", "formalize"]) {
    state.kind = kind === "formalize" ? "unformalized" : "open";
    const seen = new Set();
    for (let i = 0; i < 12; i++) {
      Math.random = () => i % 2 ? 0.999999 : 0;
      const r = await ask(`kind=${kind}`);
      assert.equal(r.status, 200, r.text);
      seen.add(r.body.problem.id);
    }
    const allowed = kind === "step" ? ["plain.R1.H1", "sample-c3.R1.H1"] : ["plain", NEW];
    assert.ok([...seen].every(id => allowed.includes(id)), [...seen].join(", "));
  }
  state.kind = "open";
});

test("a fresh named request points to the newest edition", async () => {
  for (const id of [LISTED, "sample-c2", STEP_L]) {
    const r = await ask(`problem=${id}`);
    assert.equal(r.status, 409);
    assert.equal(r.body.error, "statement_corrected");
    assert.equal(r.body.correctedBy, NEW);
    assert.equal(r.body.lease, undefined);
  }
  assert.equal((await ask(`problem=${NEW}`)).status, 200);
});

test("existing leases and explicit continuations keep their original target", async () => {
  for (const id of [LISTED, "sample-c2", STEP_L]) {
    state.active = true;
    const active = await ask(`problem=${id}`);
    state.active = false;
    assert.equal(active.status, 200, active.text);
    assert.equal(active.body.problem.id, id);
    const continuation = await ask(`problem=${id}&force=1`);
    assert.equal(continuation.status, 200, continuation.text);
    assert.equal(continuation.body.problem.id, id);
  }
});

test("an unread team does not interrupt a named continuation", async () => {
  state.unread = true;
  try { assert.equal((await ask(`problem=${LISTED}`)).status, 200); }
  finally { state.unread = false; }
});

test("older proofs, reductions and steps keep exactly the same credit", () => {
  const entry = (pr, file, handle, hyps = null) => normalizeEntry({ pr, path: file, polarity: "proof", hyps, handle, merged_at: "2026-12-22T12:00:00Z" });
  const rows = [entry(1, "reductions/sample.R1.lean", "a", 2), entry(2, "proofs/sample.R1.H1.lean", "b"), entry(3, "proofs/sample.lean", "c")];
  const world = () => computeWorld(rows, id => PROBLEMS.find(p => p.id === id), new Map(), "example/demo");
  const paid = w => JSON.stringify([w.credits, [...w.firsts], [...w.byHandle]]);
  const before = world(), newer = PROBLEMS.splice(2);
  try { assert.equal(paid(before), paid(world())); }
  finally { PROBLEMS.push(...newer); }
  assert.ok(before.firsts.get(LISTED).points > 0);
  assert.ok(before.firsts.has(STEP_L));
});

