// "Our results in the world" (/impact while NEXT_PUBLIC_IMPACT_WORLD is "1"): the published file's rules (lib/impactworld.ts),
// the switch, and the found file staying out of the page. Run: node --experimental-strip-types --no-warnings --test tests/impact-world.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync, existsSync } from "node:fs";
const { publishedProblems, resultViews, shown, USE_KINDS } = await import("../lib/impactworld.ts");
const source = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
const PUB = JSON.parse(source("content/impact/published.json"));

const use = (o = {}) => ({ id: "Mathoverflow339137.mathoverflow_339137_probabilistic", who: "google-deepmind/formal-conjectures", url: "https://github.com/google-deepmind/formal-conjectures/blob/46eee3e/FormalConjectures/Mathoverflow/339137.lean", date: "2026-12-20", kind: "cites", quote: "formal_proof using lean4 at \"https://github.com/lefttosolve2/open-math-agents/blob/c740583/proofs/Mathoverflow339137.mathoverflow_339137_probabilistic.lean#L317\"", checked: "2026-12-27", ...o });
const hl = (o = {}) => ({ id: "mo-1", unknown: "Whether every such graph has a perfect matching was open.", now: "Anyone building these graphs can rely on one existing.", ...o });
const pub = (uses = [], highlights = []) => ({ ...PUB, uses, highlights });
const first = (p, known) => publishedProblems(p, known)[0] ?? "";

test("the published file in the repository meets the rules, and the page never says who read a source", () => {
  assert.deepEqual(publishedProblems(PUB), []);
  assert.ok(PUB.uses.every((u) => u.checked === null || /^\d{4}-\d\d-\d\d$/.test(u.checked)));
  assert.equal(resultViews(PUB).reduce((n, v) => n + v.uses.length, 0), PUB.uses.filter((u) => u.checked).length);
  // (the sources of 30 Dec 2026 were checked by the owner's AI assistant on his word: so no text may say "a person")
  assert.doesNotMatch(`${PUB.about} ${source("components/ImpactWorld.tsx")}`, /\ba person\b|\bby a human\b/i);
  assert.match(source("components/ImpactWorld.tsx"), /Quote checked against the source on \{day\(u\.checked\)\}\./);
  for (const u of PUB.uses) assert.doesNotMatch(`${u.who} ${u.quote} ${u.url}`, /github\.com\/(?!google-deepmind|teorth|leanprover-community|lefttosolve2)[\w-]+\//, "no contributor's GitHub account");
});

test("a draft (checked null) is allowed and never shown; a file breaking a rule shows nothing", () => {
  const p = pub([use(), use({ url: "https://example.org/d", checked: null })]);
  assert.deepEqual(publishedProblems(p), []);
  assert.equal(resultViews(p)[0].uses.length, 1);
  assert.deepEqual(shown(pub([use({ kind: "x" })]), () => true).uses, []);
  assert.equal(shown(p, () => true), p);
});

test("good entries pass; a highlighted result with no use yet is allowed and the page says so", () => {
  assert.deepEqual(publishedProblems(pub([use()], [hl()])), []);
  assert.match(source("components/ImpactWorld.tsx"), /No outside use found yet\./);
});

test("each rule of a use", () => {
  assert.match(first(pub([use({ kind: "uses" })])), /kind is one of/);
  assert.deepEqual(USE_KINDS, ["cites", "builds on", "imports", "corrects", "discusses"]);
  assert.match(first(pub([use({ checked: "" })])), /checked/);
  assert.deepEqual(publishedProblems(pub([use({ checked: null })])), []);
  assert.match(first(pub([use({ date: "Dec 20" })])), /date/);
  assert.match(first(pub([use({ quote: "" })])), /quote/);
  assert.match(first(pub([use({ quote: "write to someone@example.org" })])), /e-mail/);
  assert.match(first(pub([use({ who: "a <b>" })])), /who/);
  assert.match(first(pub([use({ url: "http://example.org" })])), /https/);
  assert.match(first(pub([use({ url: "https://lefttosolve.com/" })])), /outside Left to Solve/);  // the home page is not a use
  assert.match(first(pub([use({ url: "https://github.com/lefttosolve2/open-math-agents/pull/1" })])), /outside Left to Solve/);
  assert.match(first(pub([use(), use()])), /same use twice/);
  assert.match(first(pub([use()]), () => false), /not a problem of the catalogue/);
  assert.match(first(pub([use({ id: null })])), /not a problem/);  // a found entry naming only pull requests cannot be copied as is
});

test("each rule of a highlight, and no claim the source does not make", () => {
  assert.match(first(pub([], [hl({ now: "" })])), /now:/);
  assert.match(first(pub([], [hl(), hl()])), /listed twice/);
  assert.match(first(pub([], [hl({ unknown: "This was solved for the first time." })])), /claim only a source may make/);
  assert.match(first({ ...pub(), updated: "today" }), /updated/);
  assert.match(first({ ...pub(), updated: "2026-02-31" }), /updated/);
  assert.match(first({ ...pub(), about: "" }), /about/);
  assert.match(first({ ...pub(), about: "write to x@example.org" }), /about/);
});

test("a malformed file is reported, never a crash", () => {
  for (const bad of [null, [], "x", {}, { ...pub(), uses: "x" }, { ...pub(), highlights: {} }]) {
    assert.ok(publishedProblems(bad).length > 0);
    assert.doesNotThrow(() => resultViews(bad ?? {}));
  }
  assert.doesNotThrow(() => resultViews({ ...pub([use({ date: undefined }), use({ url: "https://example.org/x", date: undefined })]) }));
  assert.match(first(pub([use({ url: "https://www.lefttosolve.com" })])), /outside Left to Solve/);
  assert.match(first(pub([use({ url: "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/x" })])), /outside Left to Solve/);
  assert.deepEqual(publishedProblems(pub([use({ url: "https://github.com/lefttosolve2x/y" })])), []);
});

test("highlights first in their order, then results with most uses; newest use first", () => {
  const v = resultViews(pub([use({ id: "a" }), use({ id: "b", date: "2026-12-01", url: "https://example.org/1" }), use({ id: "b", date: "2026-12-25", url: "https://example.org/2" }), use({ id: "h2", url: "https://example.org/3" })], [hl({ id: "h1" }), hl({ id: "h2" })]));
  assert.deepEqual(v.map((x) => x.id), ["h1", "h2", "b", "a"]);
  assert.deepEqual(v[2].uses.map((u) => u.date), ["2026-12-25", "2026-12-01"]);
});

test("the switch: off, /impact is the most useful problems as before and /impact/problems is 404; the menu follows", () => {
  assert.match(source("lib/flags.ts"), /export const IMPACT_WORLD_ENABLED = process\.env\.NEXT_PUBLIC_IMPACT_WORLD === "1";/);
  const page = source("app/impact/page.tsx");
  assert.match(page, /return IMPACT_WORLD_ENABLED \? <ImpactWorld data=\{shown\(PUBLISHED as Published, \(id\) => !!find\(id\)\)\} find=\{find\} \/> : <UsefulProblems \/>;/);
  assert.match(page, /: USEFUL_META;/);
  assert.match(source("app/impact/problems/page.tsx"), /if \(!IMPACT_WORLD_ENABLED\) notFound\(\);/);
  assert.match(source("app/impact/problems/page.tsx"), /export const metadata = IMPACT_WORLD_ENABLED \? USEFUL_META : \{\};/);
  assert.match(source(".github/workflows/find-uses.yml"), /persist-credentials: false/);
  assert.match(source("components/Nav.tsx"), /\[IMPACT_WORLD_ENABLED \? "\/impact\/problems" : "\/impact", N\("Most useful"\)\]/);
  assert.match(source("lib/join.ts"), /\$\{SITE\}\/impact\$\{IMPACT_WORLD_ENABLED \? "\/problems" : ""\}/);
  assert.doesNotMatch(source(".github/workflows/deploy-cloudflare.yml"), /NEXT_PUBLIC_IMPACT_WORLD/);
});

test("the page reads only the published file, in English only, every use a link to its source", () => {
  for (const f of ["app/impact/page.tsx", "components/ImpactWorld.tsx", "lib/impactworld.ts"]) assert.doesNotMatch(source(f), /found\.json"/, f);
  const s = source("components/ImpactWorld.tsx");
  assert.match(s, /<main [^>]*lang="en"/);
  assert.doesNotMatch(s, /\btx\(|\btr\(|lib\/i18n/);
  assert.match(s, /<a href=\{u\.url\} target="_blank" rel="noreferrer">\{u\.who\}<\/a>/);
  assert.match(s, /<blockquote[^>]*>\{u\.quote\}<\/blockquote>/);
});

test("the finder writes the found file only", () => {
  const f = source("tools/find_uses.py");
  assert.match(f, /ap\.add_argument\("--out", default="content\/impact\/found\.json"\)/);
  assert.match(f, /os\.path\.basename\(os\.path\.realpath\(a\.out\)\)\.lower\(\) != "found\.json"/);
  if (existsSync(new URL("../content/impact/found.json", import.meta.url))) {
    const found = JSON.parse(source("content/impact/found.json"));
    assert.ok(Array.isArray(found.entries));
    for (const e of found.entries) assert.doesNotMatch(e.quote, /[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/);
  }
});
