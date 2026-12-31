// GET /api/solved written as a stream (lib/solvedjson.ts): the same bytes as the JSON.stringify of the whole object it
// replaced (which made the Worker exceed 128 MB, Error 1102, 12 Dec 2026), made a few hundred rows at a time and only
// as the client reads.
// Run: node --experimental-strip-types --no-warnings --test tests/solved-json.test.mjs
import assert from "node:assert/strict";
import test from "node:test";
import { jsonListChunks, streamJson } from "../lib/solvedjson.ts";
import { isSince, jsonIdChunks, sameETag, solvedETag, solvedView } from "../lib/solvedview.ts";

const head = {
  creditPolicy: "Solver of record = the GitHub account …",
  outcomes: "open = … \"quoted\" \\ back-slashed",
  count: 0,
  byOutcome: { open: 1, pending: 0, misstated: 0, known: 2, warmup: 0, step: 3 },
};
const row = (i) => ({
  problem_id: `Erdos470.erdos_470.R1.H${i}`, handle: i % 2 ? "someone" : "Ünïcödé", agent: i % 3 ? "codex" : null, model: null,
  polarity: i % 4 ? "proof" : "disproof", pr_url: `https://github.com/lefttosolve2/open-math-agents/pull/${i}#closed`, points: i,
  contributors: i % 5 ? null : ["a", "b"], created_at: "2026-12-12T11:08:33.008699+00:00",
});
const entry = (r) => ({ ...r, title: `Step H${r.points} of “x”`, step: true, pr_url: r.pr_url.replace(/#closed$/, ""), outcome: "step", variantOf: null, skipped: undefined });
const old = (rows) => JSON.stringify({ ...head, count: rows.length, solved: rows.map(entry) });
const chunked = (rows, every) => [...jsonListChunks({ ...head, count: rows.length }, "solved", rows, entry, every)].join("");

test("the same text as the whole object stringified, for empty, short and chunk-boundary lists", () => {
  for (const n of [0, 1, 2, 3, 4, 5, 1001]) {
    const rows = Array.from({ length: n }, (_, i) => row(i));
    for (const every of [1, 2, 500]) assert.equal(chunked(rows, every), old(rows), `n=${n} every=${every}`);
  }
});

test("an entry with no JSON form is written null, as in an array", () => {
  const rows = [1, 2];
  assert.equal([...jsonListChunks({ a: 1 }, "l", rows, (x) => (x === 1 ? undefined : x))].join(""), JSON.stringify({ a: 1, l: [undefined, 2] }));
});

test("pieces of at most `every` rows: the whole list is never one string", () => {
  const rows = Array.from({ length: 1200 }, (_, i) => row(i));
  const parts = [...jsonListChunks(head, "solved", rows, entry, 500)];
  assert.equal(parts.length, 1 + 3, "head, then 500 + 500 + 200 rows");
  const one = JSON.stringify(entry(rows[0])).length;
  for (const p of parts) assert.ok(p.length < 520 * (one + 20));
});

test("the stream makes rows only as they are read, and its bytes parse to the same object", async () => {
  const rows = Array.from({ length: 2000 }, (_, i) => row(i));
  let made = 0;
  const res = streamJson(jsonListChunks(head, "solved", rows, (r) => (made++, entry(r)), 500), { "Cache-Control": "public, s-maxage=60" });
  assert.equal(made, 0, "nothing built before the body is read");
  assert.equal(res.headers.get("content-type"), "application/json; charset=utf-8");
  assert.equal(res.headers.get("cache-control"), "public, s-maxage=60");
  const reader = res.body.getReader();
  await reader.read(); // the head
  assert.ok(made <= 1000, `at most the chunks asked for (and one ahead) are made, got ${made}`);
  const rest = [];
  for (let r = await reader.read(); !r.done; r = await reader.read()) rest.push(r.value);
  assert.equal(made, 2000);
  const again = streamJson(jsonListChunks(head, "solved", rows, entry, 500), {});
  assert.deepEqual(await again.json(), JSON.parse(JSON.stringify({ ...head, solved: rows.map(entry) })));
  assert.equal(await streamJson(jsonListChunks(head, "solved", rows, entry, 7), {}).text(), JSON.stringify({ ...head, solved: rows.map(entry) }));
});

test("a client that goes away stops the rows being made", async () => {
  const rows = Array.from({ length: 5000 }, (_, i) => row(i));
  let made = 0;
  const res = streamJson(jsonListChunks(head, "solved", rows, (r) => (made++, entry(r)), 500), {});
  const reader = res.body.getReader();
  await reader.read();
  await reader.cancel();
  const after = made;
  assert.ok(after < 5000);
  await new Promise((r) => setTimeout(r, 10));
  assert.equal(made, after);
});

test("the route opts out of vinext's cache-admission capture, which would read 16 MB of the stream before sending", async () => {
  const { readFileSync } = await import("node:fs");
  const src = readFileSync(new URL("../app/api/solved/route.ts", import.meta.url), "utf8");
  assert.match(src, /^export const dynamic = "force-dynamic";$/m);
  assert.match(src, /return streamJson\(/);
});

test("the ids by outcome: the same text as the whole object stringified, at every size of piece", () => {
  for (const groups of [{}, { open: [] }, { step: ["a", "b\"“x”", "c"], open: ["d"] }]) {
    for (const every of [1, 2, 3, 500]) {
      const out = [...jsonIdChunks({ count: 4, byOutcome: { open: 1 } }, new Map(Object.entries(groups)), every)].join("");
      assert.equal(out, JSON.stringify({ count: 4, byOutcome: { open: 1 }, ids: groups }));
    }
  }
});

test("the parameters of the smaller answers", () => {
  const of = (q) => solvedView(new URLSearchParams(q));
  assert.deepEqual(of(""), { ids: false, outcomes: null, since: null });
  assert.deepEqual(of("view=ids&outcome=open, step&since=2026-12-29"), { ids: true, outcomes: new Set(["open", "step"]), since: Date.UTC(2026, 11, 29) });
  const at = Date.UTC(2026, 11, 29, 10);
  for (const t of ["2026-12-29T10:00", "2026-12-29T10:00:00.000Z", "2026-12-29T10:00:00.000000+00:00", "2026-12-29T12:00:00%2B02:00", "2026-12-29T05:00:00-05:00"]) assert.equal(of(`since=${t}`).since, at, t);
  for (const t of ["x", "2026-13-01", "1766966400", "2026"]) assert.equal(of(`since=${t}`).error, "bad_since", t);
  assert.equal(of("outcome=open,solved").error, "bad_outcome");
  assert.deepEqual([isSince(at, "2026-12-29T10:00:00+00:00"), isSince(at, "2026-12-29T09:59:59.999Z"), isSince(at, "?"), isSince(null, "x")], [true, false, true, true]);
});

test("no ETag without everything it stands for; compared as weak ones", () => {
  const v = { solved: 5, steps: 6, dated: false }, tag = solvedETag("b", v);
  assert.equal(new Set([tag, solvedETag("c", v), solvedETag("b", { ...v, solved: 7 }), solvedETag("b", { ...v, steps: 7 }), solvedETag("b", { ...v, dated: true })]).size, 5);
  for (const [b, x] of [[undefined, v], ["", v], ["b", null], ["b", { ...v, steps: 0 }]]) assert.equal(solvedETag(b, x), null);
  assert.deepEqual([sameETag(tag, tag), sameETag(tag.slice(2), tag), sameETag(null, tag), sameETag(tag, null), sameETag(tag.slice(0, -2), tag)], [true, true, false, false, false]);
});
