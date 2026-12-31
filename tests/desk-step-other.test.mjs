// lib/deskclosed.ts stepFresh: the last reads before a step is claimed under a list over 5 minutes old (DESK_LIST_LATE_MINUTES, lib/desklate.ts).
// A step whose problem above has ANOTHER reduction is handed out only when that reduction is shown not complete: one of its steps has no
// "accepted" event, no "reduced" event, no proof and no reduction in the index of main, under its id or a twin listing. Anything that cannot
// be read, and more than STEP_READS_MAX (60) "events" reads: not handed out.
// The real lib/deskclosed.ts, lib/steps.ts and lib/deskonmain.ts over a stand-in for the database, the index of main and the twin listings.
// Run: node --experimental-strip-types --no-warnings --test tests/desk-step-other.test.mjs
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test, { beforeEach } from "node:test";

const root = new URL("../", import.meta.url), g = globalThis;
const STUBS = {
  "@/lib/db": "export const deskAside = (fn, args, ms) => globalThis.__ask(fn, args, ms);",
  "@/lib/submitenv": "export const submitStore = () => globalThis.__store;",
  "@/lib/mainindex": "export const freshMainSnapshot = async (_store, paths) => globalThis.__snapshot(paths);",
  "@/lib/taken-core": "export const twinOf = (id) => globalThis.__twins[id];",
};
const query = (u) => { try { return new URL(u).search; } catch { return ""; } };
registerHooks({
  resolve(name, ctx, next) {
    if (Object.hasOwn(STUBS, name)) return { url: new URL(`./stub-step.mjs?${encodeURIComponent(name)}`, import.meta.url).href, shortCircuit: true, format: "module" };
    // (every copy of the module carries its number: what it remembers of main, SPLIT and WHOLE, is its own)
    if (name.startsWith("@/")) return next(new URL(`${name.slice(2)}.ts${query(ctx.parentURL)}`, root).href, ctx);
    return next(name, ctx);
  },
  load(url, ctx, next) {
    if (url.includes("/stub-step.mjs?")) return { source: STUBS[decodeURIComponent(url.split("?")[1])], shortCircuit: true, format: "module" };
    return next(url, ctx);
  },
});

const READS_MAX = 60;   // lib/deskclosed.ts STEP_READS_MAX
/** accepted: ids with an "accepted" event. reduced: problem -> the texts of its "reduced" events. split, onMain: reductions and proofs in the index of main. */
let accepted, reduced, split, onMain, calls, mainReads, bad;
beforeEach(() => {
  accepted = new Set(); reduced = {}; split = []; onMain = []; calls = []; mainReads = { split: 0, proofs: 0 }; bad = () => false;
  g.__twins = {};
  g.__ask = async (fn, a, ms) => {
    calls.push({ fn, ...a, ms });
    const b = bad(a);
    if (b === "throw") throw new Error("down");
    if (b) return b;
    assert.equal(fn, "events");
    const rows = a.kind === "accepted" ? (accepted.has(a.problem) ? [{ detail: "#1" }] : []) : a.kind === "reduced" ? (reduced[a.problem] ?? []).map((detail) => ({ detail })) : [];
    return rows.slice(0, a.limit);
  };
  g.__store = { mainSplit: async (ids) => { mainReads.split++; return split && ids.filter((id) => split.includes(id)); } };
  g.__snapshot = async (paths) => { mainReads.proofs++; return onMain && { files: new Set(paths.filter((p) => onMain.includes(p))) }; };
});
let n = 0;
const check = async (id, ms = 5000) => (await import(`../lib/deskclosed.ts?s=${++n}`)).stepFresh(id, Date.now() + ms);
const quiet = async (run) => { const e = console.error; console.error = () => {}; try { return await run(); } finally { console.error = e; } };
const events = () => calls.filter((c) => c.fn === "events");
const into = (rid, steps = 2) => `${rid} into ${steps} steps`;
const STEP = "X.R1.H1";

test("one reduction above, and none: handed out with the reads of before, nothing more asked of main", async () => {
  assert.equal(await check(STEP), "open");
  assert.equal(events().length, 4);
  reduced = { X: [into("X.R1")] }; calls = [];
  assert.equal(await check(STEP), "open");
  assert.deepEqual(events().map((c) => `${c.kind} ${c.problem} ${c.limit}`).sort(), ["accepted X 1", "accepted X.R1.H1 1", "reduced X 20", "reduced X.R1.H1 1"]);
  assert.deepEqual(mainReads, { split: 2, proofs: 0 });
});

test("another reduction with a step that is open for sure: handed out; each of its steps is asked about, accepted and reduced, and main once each", async () => {
  reduced = { X: [into("X.R1"), into("X.R2")] };
  assert.equal(await check(STEP), "open");
  assert.equal(events().length, 8);
  for (const s of ["X.R2.H1", "X.R2.H2"]) for (const kind of ["accepted", "reduced"]) assert.ok(events().some((c) => c.problem === s && c.kind === kind && c.limit === 1), `${kind} ${s}`);
  assert.ok(!events().some((c) => /^X\.R1\.H2$/.test(c.problem)), "the step's own reduction needs no such read");
  assert.deepEqual(mainReads, { split: 2, proofs: 1 });
  // one of its two steps proved, the other open: still not complete
  accepted = new Set(["X.R2.H1"]);
  assert.equal(await check(STEP), "open");
  // three and four steps, one open
  for (const steps of [3, 4]) {
    reduced = { X: [into("X.R1"), into("X.R2", steps)] }; accepted = new Set(Array.from({ length: steps - 1 }, (_, k) => `X.R2.H${k + 1}`)); calls = [];
    assert.equal(await check(STEP), "open", `${steps} steps`);
    assert.equal(events().length, 4 + 2 * steps);
  }
});

test("every step of the other reduction accepted: refused; one accepted and the other split, in the database or on main, or proved on main only: refused", async () => {
  reduced = { X: [into("X.R1"), into("X.R2")] };
  accepted = new Set(["X.R2.H1", "X.R2.H2"]);
  assert.equal(await check(STEP), "other");
  // (a disproof is an "accepted" event too: a refuted step is never the open one)
  accepted = new Set(["X.R2.H1"]); reduced["X.R2.H2"] = [into("X.R2.H2.R1")];
  assert.equal(await check(STEP), "other", "split in the database");
  delete reduced["X.R2.H2"]; split = ["X.R2.H2"];
  assert.equal(await check(STEP), "other", "split on main");
  split = []; onMain = ["proofs/X.R2.H2.lean"];
  assert.equal(await check(STEP), "other", "proved on main, no event yet");
  onMain = [];
  assert.equal(await check(STEP), "open");
  // both steps split and neither accepted: none is open for sure
  accepted = new Set(); reduced["X.R2.H1"] = [into("X.R2.H1.R1")]; reduced["X.R2.H2"] = [into("X.R2.H2.R1")];
  assert.equal(await check(STEP), "other", "both split");
});

test("two other reductions: each must have its own open step", async () => {
  reduced = { X: [into("X.R1"), into("X.R2"), into("X.R3", 3)] };
  assert.equal(await check(STEP), "open");
  accepted = new Set(["X.R3.H1", "X.R3.H2", "X.R3.H3"]);
  assert.equal(await check(STEP), "other");
  accepted = new Set(["X.R2.H1", "X.R2.H2", "X.R3.H1"]);
  assert.equal(await check(STEP), "other");
  accepted = new Set(["X.R2.H1", "X.R3.H1", "X.R3.H3"]);
  assert.equal(await check(STEP), "open");
});

test("another reduction higher up the line counts as one right above", async () => {
  const deep = "X.R1.H1.R2.H1.R1.H2";
  reduced = { X: [into("X.R1"), into("X.R3")], "X.R1.H1": [into("X.R1.H1.R2")], "X.R1.H1.R2.H1": [into("X.R1.H1.R2.H1.R1")] };
  assert.equal(await check(deep), "open");
  accepted = new Set(["X.R3.H1", "X.R3.H2"]);
  assert.equal(await check(deep), "other");
  accepted = new Set(); reduced["X.R1.H1"].push(into("X.R1.H1.R1", 4));
  assert.equal(await check(deep), "open");
  accepted = new Set(["X.R1.H1.R1.H1", "X.R1.H1.R1.H2", "X.R1.H1.R1.H3", "X.R1.H1.R1.H4"]);
  assert.equal(await check(deep), "other");
});

test("a text of a \"reduced\" event that cannot be read: refused, and no step of it is asked about", async () => {
  for (const text of ["X.R2 into many steps", "X.R2 into 5 steps", "X.R2 into 0 steps", "X.R2 into 12 steps", "X.R2 into 2 steps more", "X.R2", "#1", "", "Y.R1 into 2 steps", "X.R1.H2.R1 into 2 steps", "X into 2 steps", "X.R2  into 2 steps"]) {
    reduced = { X: [into("X.R1"), text] }; calls = [];
    assert.equal(await check(STEP), "other", JSON.stringify(text));
    assert.equal(events().length, 4, JSON.stringify(text));
  }
  // not a text at all
  g.__ask = async (fn, a) => (a.kind === "reduced" && a.problem === "X" ? [{ detail: into("X.R1") }, { detail: 7 }, {}] : []);
  assert.equal(await check(STEP), "other");
});

test("a read that fails, answers no list or does not answer in time, in the database or the index of main: not handed out", () => quiet(async () => {
  reduced = { X: [into("X.R1"), into("X.R2")] };
  for (const [kind, problem] of [["accepted", "X.R2.H1"], ["reduced", "X.R2.H2"], ["reduced", "X"], ["accepted", "X"]]) for (const how of ["throw", { error: "x" }]) {
    bad = (a) => a.kind === kind && a.problem === problem && how;
    assert.equal(await check(STEP), null, `${kind} ${problem} ${JSON.stringify(how)}`);
  }
  bad = () => false;
  assert.equal(await check(STEP), "open");
  // the index of main does not say whether the other reduction's steps are split, or proved
  split = null;
  assert.equal(await check(STEP), null, "main split unknown");
  split = []; onMain = null;
  assert.equal(await check(STEP), null, "main proofs unknown");
  onMain = []; g.__snapshot = () => new Promise(() => {});
  assert.equal(await check(STEP, 60), null, "main proofs: no answer in time");
  g.__snapshot = async () => { throw new Error("down"); };
  assert.equal(await check(STEP), null, "main proofs: an error");
  g.__store = {};
  assert.equal(await check(STEP), null, "no index of main");
  // out of time before the first read
  assert.equal(await check(STEP, 0), null);
  assert.equal(await check(STEP, -5), null);
}));

test("every read of both rounds ends by the same limit of 1.5 s, and by the request's", async () => {
  reduced = { X: [into("X.R1"), into("X.R2")] };
  assert.equal(await check(STEP, 60_000), "open");
  assert.ok(events().length === 8 && events().every((c) => c.ms > 0 && c.ms <= 1500), JSON.stringify(events().map((c) => c.ms)));
  calls = [];
  assert.equal(await check(STEP, 400), "open");
  assert.ok(events().every((c) => c.ms > 0 && c.ms <= 400));
  // the time runs out between the two rounds: no read of the second one, not handed out
  const real = Date.now;
  let t = real();
  try {
    Date.now = () => t;
    calls = [];
    const ask = g.__ask;
    g.__ask = async (fn, a, ms) => { const r = await ask(fn, a, ms); if (a.kind === "reduced" && a.problem === "X") t += 2000; return r; };
    assert.equal(await quiet(() => check(STEP, 60_000)), null);
    assert.equal(events().length, 4);
  } finally { Date.now = real; }
});

test("over 60 \"events\" reads: not handed out, and the reads over the cap are never made", async () => {
  // 12 deep, every problem above with two other reductions of four steps: 26 reads for the line, 192 for the rest
  let id = "X";
  reduced = {};
  for (let d = 0; d < 12; d++) { reduced[id] = [into(`${id}.R1`), into(`${id}.R2`, 4), into(`${id}.R3`, 4)]; id += ".R1.H1"; }
  assert.equal(await check(id), null);
  assert.equal(events().length, 26);
  assert.deepEqual(mainReads, { split: 1, proofs: 0 });
  // exactly at the cap: depth 8 (18 reads) with 21 other steps (42 reads) is 60: handed out; one step more is 62: not
  const line = (extra) => {
    let x = "X"; reduced = {};
    for (let d = 0; d < 8; d++) { reduced[x] = [into(`${x}.R1`)]; x += ".R1.H1"; }
    reduced.X.push(into("X.R2", 4), into("X.R3", 4)); reduced["X.R1.H1"].push(into("X.R1.H1.R2", 4), into("X.R1.H1.R3", 4));
    reduced["X.R1.H1.R1.H1"].push(into("X.R1.H1.R1.H1.R2", 3), into("X.R1.H1.R1.H1.R3", 2 + extra));
    return x;
  };
  calls = [];
  assert.equal(await check(line(0)), "open");
  assert.equal(events().length, READS_MAX);
  calls = [];
  assert.equal(await check(line(1)), null);
  assert.equal(events().length, 18);
});

test("how many \"events\" reads a claim makes: depth 3 with one other reduction, depth 8 with three", async () => {
  reduced = { X: [into("X.R1"), into("X.R2")], "X.R1.H1": [into("X.R1.H1.R1")], "X.R1.H1.R1.H1": [into("X.R1.H1.R1.H1.R1")] };
  assert.equal(await check("X.R1.H1.R1.H1.R1.H1"), "open");
  assert.equal(events().length, 12);   // 8 for the line, 4 for the two steps of X.R2
  assert.deepEqual(mainReads, { split: 2, proofs: 1 });
  let x = "X"; reduced = {};
  for (let d = 0; d < 8; d++) { reduced[x] = [into(`${x}.R1`)]; x += ".R1.H1"; }
  reduced.X.push(into("X.R2", 2)); reduced["X.R1.H1"].push(into("X.R1.H1.R2", 3)); reduced["X.R1.H1.R1.H1"].push(into("X.R1.H1.R1.H1.R2", 4));
  calls = []; mainReads = { split: 0, proofs: 0 };
  assert.equal(await check(x), "open");
  assert.equal(events().length, 36);   // 18 for the line, 2 for each of the 9 steps of the three other reductions
  assert.deepEqual(mainReads, { split: 2, proofs: 1 });
});

test("twin listings: of the other reduction's step, and of the problem above with a reduction of its own", async () => {
  // a twin listing of the other reduction's open step is accepted, split or proved on main: that step is not open
  reduced = { X: [into("X.R1"), into("X.R2")] }; accepted = new Set(["X.R2.H1"]);
  g.__twins = { "X.R2.H2": "T", T: "X.R2.H2" };
  assert.equal(await check(STEP), "open");
  assert.equal(events().length, 10);   // the twin listing is asked about too
  accepted.add("T");
  assert.equal(await check(STEP), "other", "twin accepted");
  accepted.delete("T"); reduced.T = [into("T.R1")];
  assert.equal(await check(STEP), "other", "twin split in the database");
  delete reduced.T; split = ["T"];
  assert.equal(await check(STEP), "other", "twin split on main");
  split = []; onMain = ["proofs/T.lean"];
  assert.equal(await check(STEP), "other", "twin proved on main");
  onMain = [];
  // the problem above is listed twice, and its other listing has a reduction: its steps are asked about like any other reduction's
  g.__twins = { X: "X2", X2: "X" }; accepted = new Set(); reduced = { X: [into("X.R1")], X2: [into("X2.R1")] };
  assert.equal(await check(STEP), "open");
  for (const s of ["X2.R1.H1", "X2.R1.H2"]) assert.ok(events().some((c) => c.problem === s && c.kind === "accepted"), s);
  accepted = new Set(["X2.R1.H1", "X2.R1.H2"]);
  assert.equal(await check(STEP), "other", "the twin listing's reduction is complete");
  accepted = new Set(["X2"]);
  assert.equal(await check(STEP), "settled", "the twin listing is settled");
});

test("the rules of before are as they were: settled and split come first, 20 reductions are too many, a line over 12 or a whole problem is not asked about", async () => {
  reduced = { X: [into("X.R1"), into("X.R2")] };
  for (const id of ["X", STEP]) { accepted = new Set([id, "X.R2.H1", "X.R2.H2"]); assert.equal(await check(STEP), "settled", id); }
  accepted = new Set(); reduced[STEP] = [into(`${STEP}.R1`)];
  assert.equal(await check(STEP), "split");
  delete reduced[STEP]; split = [STEP];
  assert.equal(await check(STEP), "split");
  split = []; reduced = { X: Array.from({ length: 20 }, () => into("X.R1")) };
  assert.equal(await check(STEP), null);
  reduced = { X: Array.from({ length: 19 }, () => into("X.R1")) };
  assert.equal(await check(STEP), "open");
  // the same other reduction listed many times is asked about once
  reduced = { X: [into("X.R1"), ...Array.from({ length: 18 }, () => into("X.R2"))] }; calls = [];
  assert.equal(await check(STEP), "open");
  assert.equal(events().length, 8);
  // listed with two counts: each is asked for, so the smaller one decides
  reduced = { X: [into("X.R1"), into("X.R2", 2), into("X.R2", 3)] }; accepted = new Set(["X.R2.H1", "X.R2.H2"]);
  assert.equal(await check(STEP), "other");
  accepted = new Set();
  assert.equal(await check("X"), null);
  assert.equal(await check("X" + ".R1.H1".repeat(13)), null);
  split = null;
  assert.equal(await quiet(() => check(STEP)), null);
});
