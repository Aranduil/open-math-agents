import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { mkdtempSync, readFileSync, writeFileSync, rmSync } from "node:fs";
import os from "node:os";
import path from "node:path";
import test, { after } from "node:test";

const dir = mkdtempSync(path.join(os.tmpdir(), "correction-cards-"));
after(() => rmSync(dir, { recursive: true, force: true }));
const bases = ["sample", "award", "ComplexityTheory.P_ne_NP"];
const ids = bases.flatMap(id => [id, `${id}-c2`, `${id}-c3`]).concat(["unmarked-c2"]);
const row = id => [id, "Example title", 0, 0, 0, 68, 55, 2, 0, null, null, id];
const rows = ids.map(row);
const text = [
  { fieldLists: [["Algebra"]], meta: {}, sources: ["Example source"], kinds: ["open"], corrections: ids.filter(id => /-c[23]$/.test(id) && id !== "unmarked-c2") },
  ids, rows.map(r => r[1]), rows.flatMap(r => r.slice(2, 9)), Object.fromEntries(rows.map((r, i) => [i, r.slice(9)])),
].map(v => JSON.stringify(v)).join("\n");
writeFileSync(path.join(dir, "cards.txt"), text);
const STUBS = {
  "server-only": "",
  "@/data/gen/cards.txt": `export default ${JSON.stringify(readFileSync(path.join(dir, "cards.txt"), "utf8"))};`,
  "@/data/gen/variant_states.json": "export default {};",
  "@/data/placeholders.json": "export default {};",
  "@/data/status_overrides.json": 'export default {entries: [{id: "sample", status: "claimed", summary: "Example claim", sources: [], date: "2026-12-01"}]};',
  "@/content/prizes.json": 'export default {prizes: {award: {usd: 250, label: "$250", by: "Example sponsor", claim: "Example terms", url: "https://example.invalid/prize"}}};',
  "@/data/utility.json": 'export default {sample: 97, award: 87};',
  "@/lib/outcome": 'export const outcomeOf = () => "open";',
  "@/lib/handoutstop": 'export const handoutStop = () => null, stopNote = () => null, setUnread = () => {}, stopOfStatement = () => false;',
  "@/lib/d1": 'export const catalogSearch = async () => [], problemDetail = async () => ({}), problemDetails = async () => new Map(), excerpts = async () => new Map();',
};
registerHooks({
  resolve(s, ctx, next) {
    if (s in STUBS) return { url: `stub:${s}`, format: "module", shortCircuit: true };
    return next(s.startsWith("@/") ? new URL(`../${s.slice(2)}.ts`, import.meta.url).href : s, ctx);
  },
  load(url, ctx, next) {
    return url.startsWith("stub:") ? { source: STUBS[url.slice(5)], format: "module", shortCircuit: true } : next(url, ctx);
  },
});
const { getProblem, getFull, toCard, prizeOf, prizeBoard, search, skeleton } = await import("../lib/catalog.ts");
const { points, quotePoints } = await import("../lib/points.ts");
const { statementCorrections } = await import("../lib/statement-corrections.ts");

test("cards and pages inherit external prizes and curated utility without altering the parent", async () => {
  for (const base of bases) {
    const parent = getProblem(base);
    for (const k of [2, 3]) {
      const id = `${base}-c${k}`, correction = getProblem(id);
      for (const key of ["title", "source", "fields", "difficulty", "fame", "prize", "kind", "level", "claim"])
        assert.deepEqual(correction[key], parent[key], `${id}.${key}`);
      assert.deepEqual(prizeOf(correction), prizeOf(parent));
      assert.equal(toCard(correction).prize, toCard(parent).prize);
      assert.equal(points(correction), points(parent));
      assert.equal(quotePoints(correction), quotePoints(parent));
      assert.equal((await getFull(id)).corrects, k === 2 ? base : `${base}-c2`);
    }
  }
  assert.equal(prizeBoard().clayCount, 1);
  assert.equal(prizeBoard().prizes, 2);
});

test("offered catalogue search excludes earlier editions while ordinary search keeps them", async () => {
  const offered = await search({ offered: true });
  assert.deepEqual(offered.items.map(p => p.id).sort(), ["award-c3", "ComplexityTheory.P_ne_NP-c3", "unmarked-c2"].sort());
  assert.deepEqual(await search({ offered: true, limit: 2 }), { total: 3, items: offered.items.slice(0, 2) });
  assert.deepEqual(await search({ offered: true, limit: 2 }, "hasMore"), { hasMore: true, items: offered.items.slice(0, 2) });
  assert.deepEqual(await search({ offered: true, offset: 1, limit: 2 }, "hasMore"), { hasMore: false, items: offered.items.slice(1) });
  assert.equal((await search({})).items.length, ids.length);
  assert.equal(statementCorrections.parent("unmarked-c2"), undefined);
  assert.equal(statementCorrections.newest("unmarked"), "unmarked");
});

test("each edition retains its own proof skeleton and target", () => {
  const p = getProblem("award-c3");
  const full = { ...p, decl: "OMA.S_award_c3.main", module: "OMAStatements.S_award_c3", file: "statements/award-c3.lean", line: 0 };
  assert.match(skeleton(full), /^import OMAStatements.S_award_c3/);
  assert.match(skeleton(full), /theorem OMA.solution : type_of% @OMA.S_award_c3.main/);
});
