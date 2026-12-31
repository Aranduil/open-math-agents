// Settled on main (a proof or an OMA.disproof in proofs/<id>.lean), display only (27 Dec 2026, lib/onmain-core.ts): a problem or step whose proofs/<id>.lean is in main's index but
// which has no credit row yet is shown as settled, not "find a proof"; a step under a settled parent too; an index that cannot be read
// changes nothing (today's display). And the D1 store's mainProofIds: every proof id of the usable index, paged, null when stale.
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { proofIdOfPath, provedOnMainBy, withOnMain, selfAndAncestors, STEP_RE } from "../lib/onmain-core.ts";
import { D1SubmitStore } from "../lib/submitstore.ts";

test("STEP_RE is lib/steps.ts's", () => {
  assert.ok(readFileSync(new URL("../lib/steps.ts", import.meta.url), "utf8").includes(`export const STEP_RE = ${STEP_RE};`));
});

test("a result on main with no credit row: settled for the pages and the lists", () => {
  const solved = new Set(["mo-1"]);                    // credit rows
  const onMain = new Set(["mo-1", "mo-310005"]);       // main's index
  assert.equal(provedOnMainBy("mo-310005", onMain), "mo-310005");
  assert.equal(provedOnMainBy("mo-2", onMain), null);
  const all = withOnMain(solved, onMain);
  assert.ok(all.has("mo-310005") && all.has("mo-1") && !all.has("mo-2"));
  assert.ok(!solved.has("mo-310005"), "the credit set itself is untouched");
  assert.equal(proofIdOfPath("proofs/mo-310005.lean"), "mo-310005");
  assert.equal(proofIdOfPath("proofs/mo-1.R2.H3.lean"), "mo-1.R2.H3");
  assert.equal(proofIdOfPath("statements/mo-1.lean"), null);
});

test("steps: its own result on main, or any settled ancestor", () => {
  const onMain = new Set(["mo-470036", "mo-9.R1.H2"]);
  assert.equal(provedOnMainBy("mo-470036.R3.H1", onMain), "mo-470036");
  assert.equal(provedOnMainBy("mo-470036.R3.H1.R1.H4", onMain), "mo-470036");
  assert.equal(provedOnMainBy("mo-9.R1.H2", onMain), "mo-9.R1.H2");
  assert.equal(provedOnMainBy("mo-9.R1.H2.R4.H1", onMain), "mo-9.R1.H2");
  assert.deepEqual(selfAndAncestors("mo-9.R1.H2.R4.H1"), ["mo-9.R1.H2.R4.H1", "mo-9.R1.H2", "mo-9"]);
  assert.deepEqual(selfAndAncestors("mo-9"), ["mo-9"]);
  assert.equal(provedOnMainBy("mo-9.R1.H3", onMain), null, "a sibling step is still open");
  assert.equal(provedOnMainBy("mo-9", onMain), null, "a proved step does not prove its parent");
});

test("main's index unknown: exactly today's display", () => {
  const solved = new Set(["mo-1"]);
  for (const unknown of [null, undefined, new Set()]) {
    assert.equal(provedOnMainBy("mo-310005", unknown), null);
    assert.equal(withOnMain(solved, unknown), solved);
  }
});

let sqlite = null;
try { sqlite = await import("node:sqlite"); } catch { /* older Node: skipped */ }
function d1(db) {   // as tests/mainindex.test.mjs
  const withMeta = (r) => ({ ...r, meta: { changes: Number(r.changes ?? 0) } });
  const mk = (sql, args) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => withMeta(db.prepare(sql).run(...args)),
    _run: () => (/^\s*SELECT/i.test(sql) ? { results: db.prepare(sql).all(...args) } : withMeta(db.prepare(sql).run(...args))),
  });
  return { prepare: (sql) => mk(sql, []), async batch(stmts) { db.exec("BEGIN"); try { const out = stmts.map((s) => s._run()); db.exec("COMMIT"); return out; } catch (e) { db.exec("ROLLBACK"); throw e; } } };
}

test("the home page: its lists, its counts and its title leave out what is settled on main without a credit row yet", () => {
  const page = readFileSync(new URL("../app/page.tsx", import.meta.url), "utf8");
  assert.match(page, /const solved = await solvedWithMain\(solvedIds\(stats\.solved\)\);/);
  assert.match(page, /homeTally\(await solvedWithMain\(solvedIds\(stats\.solved\)\)\)/);
  assert.match(page, /const counted = homeTally\(solved\);/);
  assert.match(page, /const counted = tally\(PROBLEMS, solved\);/);
  assert.equal(page.split("solvedIds(stats.solved)").length - 1, 2, "no list from the credit rows alone");
});

test("mainProofIds (the lists) and mainSnapshot on an id's own paths (its page and brief): every proof id of the usable index (problems and steps, not statements); null when stale or unread", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const T0 = new Date("2026-12-27T10:00:00Z");
  assert.equal(await s.mainProofIds(T0), null, "no index yet");
  const n = 45_123;   // over two pages
  const added = [];
  for (let i = 0; i < n; i++) added.push({ path: `proofs/mo-${i}.lean`, blob: "a".repeat(40), normLen: 10, addedAt: null });
  added.push({ path: "proofs/mo-7.R1.H2.lean", blob: "b".repeat(40), normLen: 10, addedAt: null });
  added.push({ path: "statements/mo-1.lean", blob: "c".repeat(40), normLen: 10, addedAt: null });
  added.push({ path: "proofsx/mo-1.lean", blob: "c".repeat(40), normLen: 10, addedAt: null });
  const sync = { commit: "1".repeat(40), base: null, expect: null, expectSync: null, syncId: "sync-1-xxxx", seq: 1, more: false, added, removed: [], observedAt: T0.toISOString(), reset: true };
  assert.equal(await s.mainSync(sync, T0), "ok");
  const ids = await s.mainProofIds(T0);
  assert.equal(ids.length, n + 1);
  const set = new Set(ids);
  assert.ok(set.has("mo-0") && set.has(`mo-${n - 1}`) && set.has("mo-7.R1.H2") && !set.has("mo-1.lean"));
  assert.equal(provedOnMainBy("mo-7.R1.H2.R2.H1", set), "mo-7.R1.H2", "the nearest proved ancestor");
  // a page's read (lib/onmainset.ts provedOnMain): only the id's own paths, nearest settled one first
  const page = async (id) => { const chain = selfAndAncestors(id); const snap = await s.mainSnapshot(chain.map((x) => `proofs/${x}.lean`), T0, 3600_000); return snap ? chain.find((x) => snap.files.has(`proofs/${x}.lean`)) ?? null : null; };
  assert.equal(await page("mo-7.R1.H2.R2.H1"), "mo-7.R1.H2");
  assert.equal(await page("mo-1.R1.H1"), "mo-1");
  assert.equal(await page(`mo-${n + 5}`), null);
  assert.equal(await s.mainProofIds(new Date(T0.getTime() + 2 * 3600_000), 3600_000), null, "older than the limit: unknown");
  assert.equal(await s.mainSnapshot(["proofs/mo-1.lean"], new Date(T0.getTime() + 2 * 3600_000), 3600_000), null, "the page too");
  db.exec("DROP TABLE main_files");
  assert.equal(await s.mainProofIds(T0), null, "an error: unknown, never thrown");
});

test("display reads main's index up to 24 h old (the desk's refusals keep 1 h); an unknown set is never kept", async () => {
  const core = await import("../lib/onmain-core.ts");
  assert.equal(core.ON_MAIN_DISPLAY_MAX_AGE_MS, 24 * 3600_000);
  assert.deepEqual(core.settledOnMainJson("mo-310005"), { by: "mo-310005", title: "Already settled, on main.", text: "Credit being recorded.", stop: core.ON_MAIN_STOP });
  const set = readFileSync(new URL("../lib/onmainset.ts", import.meta.url), "utf8");
  assert.ok(!set.includes("ON_MAIN_MAX_AGE_MS"), "the pages never use the desk's 1 h limit");
  assert.equal(set.split("ON_MAIN_DISPLAY_MAX_AGE_MS)").length - 1, 2, "the lists' set and one page's read");
  assert.match(set, /cachedJSON<string\[\]>\("onmain-proofs:v2"/);
  assert.match(set, /if \(!Array\.isArray\(got\) \|\| !got\.length\) throw new Error\(UNKNOWN\);/, "thrown, so the data centre stores nothing");
  assert.match(set, /kept\.known \? ON_MAIN_SET_TTL_S : ON_MAIN_RETRY_S/);
  assert.match(set, /export const ON_MAIN_RETRY_S = 30;/);
  assert.match(set, /\}, \{ staleFor: ON_MAIN_SET_STALE_S, global: true \}\);/, "a failed or slow read serves the last set, never the counts without main");
  assert.match(set, /export const ON_MAIN_SET_STALE_S = 6 \* 3600;/);
  const desk = readFileSync(new URL("../lib/deskonmain.ts", import.meta.url), "utf8");
  assert.match(desk, /export const ON_MAIN_MAX_AGE_MS = 3600_000;/, "the desk's limit is unchanged");
});

test("settled on main: /api/problems/<id> and lts_get_problem say settledOnMain and give no skeleton; /map, /board and /programs count it", () => {
  const src = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8");
  const api = src("app/api/problems/[id]/route.ts");
  assert.match(api, /const by = !solution && !blocked \? await provedOnMain\(id\) : null;/);
  assert.equal(api.split("...(onMain?.settledOnMain ? { ...onMain, skeleton: null, disproofSkeleton: null, reductionSkeleton: null } : onMain ?? {}),").length - 1, 2, "a problem and a step");
  assert.match(api, /await settledBy\(withStatus\(step\)\.blocked\)/);
  const mcp = src("lib/mcp-tools.ts");
  assert.match(mcp, /const onMainBy = solution \? null : await provedOnMain\(p\.id\);/);
  assert.match(mcp, /\.\.\.\(onMainBy \? \{ settledOnMain: settledOnMainJson\(onMainBy\), skeleton: null, disproofSkeleton: null, reductionSkeleton: null \} : \{\}\),/);
  assert.match(src("app/api/map/route.ts"), /withOnMain\(new Set\(solved\.map\(\(s\) => s\.problem_id\)\), onMain\)/);
  assert.match(src("app/api/map/route.ts"), /"map-overlay:v2"/);
  assert.match(src("app/board/page.tsx"), /const solvedSet = withOnMain\(solvedIds\(stats\.solved\), onMain\);/);
  assert.match(src("app/board/page.tsx"), /!provedOnMainBy\(s\.id, onMain\)/);
  assert.match(src("app/programs/page.tsx"), /const s = await solvedWithMain\(solvedIds\(stats\.solved\)\);/);
  assert.match(src("app/programs/[source]/page.tsx"), /const t = tally\(ps, listed\);/);
});

test("/api/problems rows: a problem the desk does not hand out (a held proof of a flagged statement, any heldWhy) is not 'Open: find a proof'", () => {
  const src = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8");
  const route = src("app/api/problems/route.ts");
  assert.match(route, /const held = await import\("@\/lib\/find"\)\.then\(\(m\) => m\.heldRowMarks\(solved\)\)\.catch\(\(\) => null\);/);
  assert.match(route, /\.\.\.rowMarks\(solved, p\.kind, p\.id\),\n\s*\.\.\.\(held\?\.\(p\) \?\? \{\}\),/);
  const find = src("lib/find.ts");
  assert.match(find, /if \(state !== "held" && state !== "reported"\) return \{\};/);
  assert.match(find, /stateText: stateLabel\(state\), stateWhy: HELD_TEXT\[heldWhy\(p, k\) \?\? "statement"\]/);
  // and the row shows stateText in place of the kind (components/ProblemRow.tsx)
  assert.match(src("components/ProblemRow.tsx"), /\{p\.stateText \? <span className=\{`badge/);
});

test("testers (27 Dec): the home search keeps 'Not solved yet', and a phone's Mathematics tile keeps its link's words", async () => {
  const src = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8");
  const search = src("components/Search.tsx");
  assert.match(search, /searchCarry\(\{ kind, source, field, status \}\)\.map\(\(\[k, v\]\) => <input key=\{k\} type="hidden" name=\{k\} value=\{v\} \/>\)/);
  assert.match(search, /const UNSOLVED_STATE: Record<string, string> = \{ open: "open", unformalized: "unstated", known: "known" \};/);
  const words = src("lib/searchwords.ts");
  for (const s of ["open", "unstated", "known"]) assert.ok(words.includes(`["${s}", `), `/search has the state ${s}`);
  const { HOME_DOMAINS_PHONE_CSS: phone } = await import("../lib/home-phone-style.ts");
  const narrow = phone.split("@media (max-width:720px){")[1];
  assert.ok(narrow.indexOf(".domains .domain.math .go{display:block") > narrow.indexOf(".domains .domain p,.domains .domain .go{display:none}"), "after the rule that hides it");
});

test("a page's read with main's index unknown (no usable index, an error, too slow) is undefined, never null: an answer cached as known never says 'not on main' for an unread index", async () => {
  const set = readFileSync(new URL("../lib/onmainset.ts", import.meta.url), "utf8");
  for (const unknown of [": undefined;\n    } catch {\n      return undefined;", "setTimeout(() => res(undefined), ms)", "setTimeout(() => res(kept?.set ?? null), ms)"])
    assert.ok(set.includes(unknown), `unknown, not "none": ${unknown}`);
  const route = readFileSync(new URL("../app/api/problems/[id]/route.ts", import.meta.url), "utf8");
  assert.ok(route.includes(`if (by === undefined) return read.unread ? null : { unread: "proofs on main" };`), "/api/problems/<id> marks it unread (ok false, no-store)");
  assert.ok(readFileSync(new URL("../lib/mcp-tools.ts", import.meta.url), "utf8").includes(`onMainBy === undefined ? { unread: "proofs on main" }`), "lts_get_problem too");
  assert.ok(set.includes("Date.now() - reading.at <= READ_MAX_MS") && set.includes("const READ_MAX_MS = 15_000;"), "a read in flight older than 15 s is not joined");
});

test("main's index unknown on the brief, the page and the section briefs: never kept as 'open'", () => {
  const src = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8");
  assert.ok(src("lib/pack.ts").includes("if (onMain === undefined) L.push(`${MAIN_UNREAD_HERE}"), "agent.txt says main could not be read");
  assert.ok(src("app/p/[id]/agent.txt/route.ts").includes("text.includes(MAIN_UNREAD_HERE)) return"), "and is then no-store");
  assert.ok(src("app/p/[id]/page.tsx").includes("if (onMain === undefined) unstable_noStore();"), "the page is not kept for 180 s");
  assert.ok(src("lib/chemistry-proved.ts").includes("unread = !rows || by === undefined;"), "cs, chemistry and neurology Lean briefs: unread, so not kept");
  assert.ok(src("app/p/[id]/page.tsx").includes(`{onMain === undefined && <span hidden data-unread="main" />}`), "the page carries data-unread=main");
  // the Worker's own cache skips those copies (worker/entry.ts UNREAD, PROOFS_LATE)
  const entry = src("worker/entry.ts");
  const re = (name) => new RegExp(entry.match(new RegExp(`const ${name} = /(.+)/;`))[1]);
  for (const name of ["UNREAD", "PROOFS_LATE"]) {
    assert.ok(re(name).test('<span hidden="" data-unread="main"></span>'), `${name}: the page's HTML`);
    assert.ok(re(name).test('["$","span",null,{"hidden":true,"data-unread":"main"}]'), `${name}: the page's navigation payload`);
    assert.ok(re(name).test("NOTE: the proofs on main could not be read just now. This problem"), `${name}: the brief`);
  }
  for (const path of ["/p/mo-1/agent.txt", "/chemistry/p/x/agent.txt", "/cs/p/x/agent.txt", "/neurology/p/x/agent.txt", "/physics/p/x/agent.txt"])
    assert.ok(re("MAY_BE_UNREAD").test(path), `MAY_BE_UNREAD: ${path} (its unread copy is never stored)`);
});
