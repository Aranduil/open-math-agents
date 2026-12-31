// scripts/explain_cached.mjs writes the bytes that scripts/explain.mjs writes from a full checkout, whatever it keeps or reads.
// A small repository made here, a copy of it without any file's contents (as the deploy's short read leaves proofs/ and reductions/),
// and a stand-in for GitHub's raw host and REST API on 127.0.0.1. Needs git; no network, no npm package.
// Run: node --experimental-strip-types --no-warnings --test scripts/explain_cached.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import fs from "node:fs";
import http from "node:http";
import os from "node:os";
import path from "node:path";
import { build, digest } from "./explain.mjs";
import { blobId, CACHE_NAME, CODE_FILES, codeHash, listing, loadCache, run, saveCache, Unsupported } from "./explain_cached.mjs";

const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "explain-cached-"));
test.after(() => fs.rmSync(tmp, { recursive: true, force: true }));
const git = (dir, ...args) => execFileSync("git", ["-C", dir, "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false", ...args], { stdio: ["ignore", "pipe", "pipe"] }).toString().trim();
const REPO = "someone/somewhere";

// ---- a small repository ----------------------------------------------------------------------------------------------------------
const PROOF = (i, words) => `import OMAStatements.S_p${i}

/-!
# Proof ${i}
${words}
We first bound the sum by an integral, then the integral is computed by parts; the constant ${i} comes from the second step.
-/

/-- The key estimate: every term is at most the one before it. -/
lemma step_${i} (n : Nat) : n ≤ n + ${i} := by omega

-- uses the estimate above and an induction on the length
theorem OMA.solution : True := by
  induction 3 with
  | zero => trivial
  | succ n ih => by_contra h; exact h trivial
`;
const REDUCTION = (i) => `/- The reduction splits the problem in two: a bound for small values and a bound for the large ones, each simpler alone. -/
import Mathlib

/-- The small values: checked one by one up to the bound ${i}, which a computation settles at once. -/
def H1 : Prop := ∀ n < ${i}, n = n
/-- The large values follow from the growth of the function, by comparing two consecutive terms of it. -/
noncomputable def H2 : Prop := True
theorem OMA.reduction (h1 : H1) (h2 : H2) : True := trivial
`;
function files() {
  const f = {};
  for (let i = 0; i < 40; i++) f[`proofs/p${i}.lean`] = PROOF(i, `The argument number ${i} is an induction on the size of the set.`);
  for (let i = 0; i < 20; i++) f[`reductions/r${i}.lean`] = REDUCTION(i);
  f["proofs/123.lean"] = PROOF(123, "A name made of digits alone, which JavaScript keeps first in an object.");
  f["proofs/twin-a.lean"] = f["proofs/twin-b.lean"] = PROOF(7, "The same bytes under two names.");
  f["reductions/both.lean"] = f["proofs/both.lean"] = REDUCTION(99);   // one content, read as a proof and as a reduction
  f["proofs/p3-étape.lean"] = PROOF(3, "Un nom avec un accent, et un texte: on majore la somme par une intégrale.");
  f["proofs/long.lean"] = `/-!\n${"The proof bounds the sum 😀 by an integral, and then the integral is computed by parts. ".repeat(30)}\n-/\ntheorem OMA.solution : True := trivial\n`;
  f["proofs/empty.lean"] = "";
  f["proofs/hidden-one.lean"] = PROOF(5, "A text that the list of hidden texts keeps off the page for good reasons.");
  f["reductions/hidden-two.lean"] = REDUCTION(5);
  f["proofs/notes.lean"] = `theorem a : True := trivial\n/-- A first note on an intermediate result of this file. -/\nlemma b : True := trivial\n/-- A second note, on the way the bound is used later on. -/\nlemma c : True := trivial\ntheorem OMA.solution : True := trivial\n`;
  f["proofs/README.md"] = "not a Lean file\n";
  f["proofs/folder.lean/inside.lean"] = PROOF(1, "A folder whose name ends in .lean: not read, as in a checkout.");
  f["content/explain_hidden.json"] = JSON.stringify(["hidden-one", "hidden-two"]);
  f["README.md"] = "x\n";
  return f;
}
const BINARY = Buffer.concat([Buffer.from("/-! Bytes that are not UTF-8: "), Buffer.from([0xff, 0xfe, 0xc3, 0x28]), Buffer.from(" in the middle of a sentence about the proof. -/\ntheorem OMA.solution : True := trivial\n")]);

function origin(name) {
  const dir = path.join(tmp, name);
  fs.mkdirSync(dir);
  git(dir, "init", "-q", "-b", "main");
  git(dir, "config", "uploadpack.allowFilter", "true");
  git(dir, "config", "uploadpack.allowAnySHA1InWant", "true");
  for (const [p, text] of Object.entries(files())) { fs.mkdirSync(path.dirname(path.join(dir, p)), { recursive: true }); fs.writeFileSync(path.join(dir, p), text); }
  fs.writeFileSync(path.join(dir, "proofs", "binary.lean"), BINARY);
  commit(dir, "first");
  return dir;
}
function commit(dir, message) { git(dir, "add", "-A"); git(dir, "commit", "-q", "-m", message); return git(dir, "rev-parse", "HEAD"); }
let clones = 0;
/** The commit and its folders, no file's contents, and no way for Git to fetch one; proofs/ and reductions/ as the deploy leaves them:
 * each name, an empty file. */
function bare(from) {
  const dir = path.join(tmp, `clone${++clones}`);
  execFileSync("git", ["clone", "-q", "--filter=blob:none", "--no-checkout", `file://${from}`, dir], { stdio: "pipe" });
  git(dir, "remote", "set-url", "origin", path.join(tmp, "nowhere"));
  for (const p of git(dir, "ls-tree", "-r", "-z", "--name-only", "HEAD", "--", "proofs/", "reductions/").split("\0").filter(Boolean)) {
    fs.mkdirSync(path.dirname(path.join(dir, p)), { recursive: true }); fs.writeFileSync(path.join(dir, p), "");
  }
  fs.mkdirSync(path.join(dir, "content"), { recursive: true });
  fs.copyFileSync(path.join(from, "content", "explain_hidden.json"), path.join(dir, "content", "explain_hidden.json"));
  return dir;
}
/** What scripts/explain.mjs writes from the checkout `dir`: the answer every other way must give. */
function full(dir) { const out = fs.mkdtempSync(path.join(tmp, "full-")); const count = build(dir, out); return { count, digest: digest(out), out }; }
const outDir = () => fs.mkdtempSync(path.join(tmp, "out-"));
const cacheIn = (name) => path.join(tmp, name, CACHE_NAME);
const quiet = () => {};

// ---- a stand-in for GitHub -------------------------------------------------------------------------------------------------------
const hub = { from: null, raw: 0, rest: 0, rawWrong: false, restWrong: false, restStatus: 0, tokenToRaw: 0, restNoToken: 0 };
const server = http.createServer((req, res) => {
  const u = decodeURIComponent(new URL(req.url, "http://x").pathname);
  const send = (data, wrong) => { res.writeHead(200); res.end(wrong ? Buffer.concat([data, Buffer.from("?")]) : data); };
  try {
    let m;
    if ((m = /^\/raw\/someone\/somewhere\/([0-9a-f]{40})\/(.+)$/.exec(u))) {
      hub.raw++;
      if (req.headers.authorization) hub.tokenToRaw++;
      return send(execFileSync("git", ["-C", hub.from, "cat-file", "blob", `${m[1]}:${m[2]}`], { stdio: ["ignore", "pipe", "ignore"] }), hub.rawWrong);
    }
    if ((m = /^\/api\/repos\/someone\/somewhere\/git\/blobs\/([0-9a-f]{40})$/.exec(u))) {
      hub.rest++;
      if (req.headers.authorization !== "Bearer t0ken") hub.restNoToken++;
      if (hub.restStatus) { res.writeHead(hub.restStatus); return res.end("no"); }
      return send(execFileSync("git", ["-C", hub.from, "cat-file", "blob", m[1]], { stdio: ["ignore", "pipe", "ignore"] }), hub.restWrong);
    }
  } catch { /* 404 */ }
  res.writeHead(404); res.end("none");
});
await new Promise((ok) => server.listen(0, "127.0.0.1", ok));
test.after(() => server.close());
const base = `http://127.0.0.1:${server.address().port}`;
const ENV = { GITHUB_REPOSITORY: REPO, GH_TOKEN: "t0ken", OMA_RAW_URL: `${base}/raw`, GITHUB_API_URL: `${base}/api`, EXPLAIN_SPOT: "0" };
const reset = (from) => Object.assign(hub, { from, raw: 0, rest: 0, rawWrong: false, restWrong: false, restStatus: 0 });
const go = (root, cache, env = {}, more = {}) => run({ root, out: outDir(), cacheFile: cache, env: { ...ENV, ...env }, log: quiet, ...more });

const A = origin("a"), WANT = full(A);
/** How many answers a build of `dir` needs: one for each (folder, contents) of its *.lean files. */
const answers = (dir) => new Set(Object.entries(listing(dir)).flatMap(([d, l]) => (l ?? []).filter((e) => e.type === "blob" && e.name.endsWith(".lean")).map((e) => `${d} ${e.id}`))).size;

test("the small repository says something of every kind", () => {
  const c = WANT.count;
  assert.ok(c.text > 40 && c.notes >= 1 && c.hidden >= 1 && c.none >= 1 && c.hypotheses >= 40, JSON.stringify(c));
  assert.equal(c.failed, 1, "the folder named *.lean");
  assert.equal(fs.readdirSync(WANT.out).length, 4096);
  const all = fs.readdirSync(WANT.out).map((f) => fs.readFileSync(path.join(WANT.out, f), "utf8")).join("");
  assert.match(all, /"long":\{[^}]*😀[^}]*"x":1\}/u, "a long text, cut");
  assert.match(all, /"binary":\{"l":2,"r":0,"u":"","z":1\}/, "bytes that are not UTF-8: read as a checkout's file is, and the text is not let through");
});

test("same bytes with and without the kept file, from the files here and from GitHub", async () => {
  // 1. every file here, nothing kept (what the deploy does after a full read)
  reset(A);
  const cache = cacheIn("k1"), one = await go(A, cache);
  assert.equal(one.code, 0);
  assert.equal(one.digest, WANT.digest);
  assert.deepEqual(one.count, WANT.count);
  assert.equal(one.stats.kept, 0);
  assert.equal(one.stats.here, one.stats.read);
  assert.equal(hub.raw + hub.rest, 0, "nothing asked of GitHub when the files are here");
  // 2. the same, all kept: no file read
  const two = await go(A, cache);
  assert.deepEqual([two.code, two.digest, two.stats.read], [0, WANT.digest, 0]);
  assert.deepEqual(two.count, WANT.count);
  // 3. no file's contents here (the deploy's short read), all kept: nothing read, nothing asked
  const B = bare(A), three = await go(B, cache);
  assert.deepEqual([three.code, three.digest, three.stats.read, hub.raw + hub.rest], [0, WANT.digest, 0, 0]);
  // 4. no contents here, nothing kept: every file from GitHub's raw host, each checked
  const four = await go(B, cacheIn("k2"));
  assert.deepEqual([four.code, four.digest], [0, WANT.digest]);
  assert.deepEqual([four.stats.oneByOne, four.stats.here, four.stats.fromGit], [four.stats.read, 0, 0]);
  assert.equal(hub.raw, four.stats.read);
  assert.equal(hub.rest, 0);
  assert.deepEqual(fs.readFileSync(cacheIn("k2")), fs.readFileSync(cache), "the kept file is the same whichever way the files came");
  // 5. no kept file wanted at all
  const five = await go(A, null);
  assert.deepEqual([five.code, five.digest], [0, WANT.digest]);
});

test("a changed file is read again, a new one is read, a removed one is gone", async () => {
  const dir = origin("b"), cache = cacheIn("k3");
  reset(dir);
  assert.equal((await go(dir, cache)).digest, WANT.digest);
  fs.writeFileSync(path.join(dir, "proofs", "p4.lean"), PROOF(4, "A wholly different account: the set is split in three parts and each is counted."));
  fs.writeFileSync(path.join(dir, "reductions", "new.lean"), REDUCTION(1234));
  fs.rmSync(path.join(dir, "proofs", "p9.lean"));
  fs.rmSync(path.join(dir, "reductions", "r2.lean"));
  fs.renameSync(path.join(dir, "proofs", "p11.lean"), path.join(dir, "proofs", "p11-renamed.lean"));   // the same bytes: nothing to read
  commit(dir, "second");
  const want = full(dir);
  assert.notEqual(want.digest, WANT.digest);
  const before = loadCache(cache, codeHash());
  const got = await go(bare(dir), cache);
  assert.deepEqual([got.code, got.digest], [0, want.digest]);
  assert.deepEqual(got.count, want.count);
  assert.deepEqual([got.stats.read, got.stats.oneByOne, hub.raw], [2, 2, 2], "the changed file and the new one, no other");
  assert.equal(got.stats.dropped, 3, "the old p4, p9 and r2");
  const shards = fs.readdirSync(want.out).map((f) => fs.readFileSync(path.join(want.out, f), "utf8")).join("");
  assert.ok(!shards.includes('"p9"') && !shards.includes('"r2"') && shards.includes('"p11-renamed"') && shards.includes("split in three parts"));
  const after = loadCache(cache, codeHash()), gone = blobId(Buffer.from(PROOF(9, "The argument number 9 is an induction on the size of the set.")));
  assert.equal(after.why, null);
  assert.ok(before.P.has(gone) && !after.P.has(gone), "what a removed file said is not kept");
  assert.equal(after.P.size + after.R.size, before.P.size + before.R.size - 3 + 2);
});

test("a changed script: nothing kept is used", async () => {
  reset(A);
  const cache = cacheIn("k4");
  await go(A, cache);
  // each of the files an answer depends on, with one more line (under its own name, elsewhere): another code
  const changed = CODE_FILES.map((f, i) => {
    const copy = path.join(tmp, `code${i}`, path.basename(f));
    fs.mkdirSync(path.dirname(copy)); fs.writeFileSync(copy, fs.readFileSync(f, "utf8") + "\n// one more line\n");
    return CODE_FILES.map((g, j) => (j === i ? copy : g));
  });
  assert.equal(new Set([codeHash(), ...changed.map((files) => codeHash(files))]).size, CODE_FILES.length + 1);
  assert.equal(CODE_FILES.length, 4);
  const other = changed[1];
  assert.match(loadCache(cache, codeHash(other)).why, /other code/);
  const got = await go(A, cache, {}, { codeFiles: other });
  assert.deepEqual([got.code, got.digest, got.stats.kept, got.stats.read], [0, WANT.digest, 0, answers(A)]);
  assert.equal(answers(A), WANT.count.proofs + WANT.count.reductions - 2, "(two pairs of files with the same bytes)");
  assert.equal(loadCache(cache, codeHash(other)).why, null, "and the file is kept again, for the new code");
  // Without the contents here and with a limit on what is asked of GitHub: exit 3, the caller reads every file.
  const B = bare(A), stopped = await go(B, cache, { EXPLAIN_FETCH_MOST: "10" });
  assert.deepEqual([stopped.code, hub.raw + hub.rest], [3, 0]);
});

test("a damaged kept file is no kept file: the full way, the same bytes", async () => {
  reset(A);
  const good = cacheIn("k5");
  await go(A, good);
  const bytes = fs.readFileSync(good), nl = bytes.indexOf(10), code = codeHash();
  const flipped = Buffer.from(bytes); flipped[nl + 200] ^= 1;
  const head = JSON.parse(bytes.subarray(0, nl).toString());
  const damaged = {
    cut: bytes.subarray(0, bytes.length - 300), flipped, nothing: Buffer.alloc(0), noise: Buffer.from("\u0000\u0001 not a kept file \n\n\n"),
    "another format": Buffer.concat([Buffer.from(JSON.stringify({ ...head, v: 2 }) + "\n"), bytes.subarray(nl + 1)]),
    "a line too many": Buffer.concat([bytes, Buffer.from(`P ${"0".repeat(40)} {"l":1}\n`)]),
    "one line less": bytes.subarray(0, bytes.lastIndexOf(10, bytes.length - 2) + 1),
    "not JSON": Buffer.concat([Buffer.from("{oops\n"), bytes.subarray(nl + 1)]),
  };
  const B = bare(A);
  for (const [name, data] of Object.entries(damaged)) {
    const file = cacheIn(`k5-${name.replace(/ /g, "-")}`);
    fs.mkdirSync(path.dirname(file)); fs.writeFileSync(file, data);
    const seen = loadCache(file, code);
    assert.ok(seen.why && seen.P.size + seen.R.size === 0, `${name}: ${seen.why}`);
    // the deploy: no contents here and more to read than it asks of GitHub: exit 3, then every file here, and the same bytes
    const first = await go(B, file, { EXPLAIN_FETCH_MOST: "10" });
    assert.equal(first.code, 3, name);
    const then = await go(A, file, { EXPLAIN_FETCH_MOST: "0" });
    assert.deepEqual([then.code, then.digest, then.stats.kept], [0, WANT.digest, 0], name);
    assert.deepEqual(fs.readFileSync(file), bytes, `${name}: the kept file is whole again`);
  }
});

/** The kept file with one answer changed and its first line made right again, as someone who can write the file would do. */
function forged(from, to, secret) {
  const bytes = fs.readFileSync(from), nl = bytes.indexOf(10), head = JSON.parse(bytes.subarray(0, nl).toString());
  const p1 = blobId(Buffer.from(PROOF(1, "The argument number 1 is an induction on the size of the set.")));
  const lines = bytes.subarray(nl + 1).toString().split("\n"), at = lines.findIndex((l) => l.startsWith(`P ${p1} `));
  const e = JSON.parse(lines[at].slice(43)); e.t = "Words that the author never wrote, put here by someone else.";
  lines[at] = lines[at].slice(0, 43) + JSON.stringify(e);
  const body = Buffer.from(lines.join("\n"));
  head.sum = "sha256:" + createHash("sha256").update(`1\0${head.code}\0`).update(body).digest("hex");
  fs.mkdirSync(path.dirname(to), { recursive: true }); fs.writeFileSync(to, Buffer.concat([Buffer.from(JSON.stringify(head) + "\n"), body]));
  return lines[at].slice(2, 42);
}

test("a kept file that someone else wrote: refused with a key, found by the check of kept answers without one", async () => {
  reset(A);
  const sealed = cacheIn("k6");
  await go(A, sealed, { EXPLAIN_CACHE_KEY: "the deploy's secret" });
  assert.match(fs.readFileSync(sealed, "utf8").split("\n")[0], /"sum":"hmac:/);
  assert.equal(loadCache(sealed, codeHash(), "the deploy's secret").why, null);
  assert.match(loadCache(sealed, codeHash(), "another secret").why, /not sealed with this key/);
  assert.match(loadCache(sealed, codeHash()).why, /damaged/, "sealed with a key, read without one");
  // changed, with a first line that is right for a file without a key
  const bad = cacheIn("k6-forged");
  forged(sealed, bad, "");
  assert.match(loadCache(bad, codeHash(), "the deploy's secret").why, /not sealed with this key/);
  const withKey = await go(A, bad, { EXPLAIN_CACHE_KEY: "the deploy's secret" });
  assert.deepEqual([withKey.code, withKey.digest, withKey.stats.kept], [0, WANT.digest, 0], "nothing of it is used");
  // without a key the changed file is taken for a good one...
  const plain = cacheIn("k6-plain"), worse = cacheIn("k6-plain-forged");
  await go(A, plain);
  forged(plain, worse, "");
  assert.equal(loadCache(worse, codeHash()).why, null);
  const blind = await go(bare(A), worse);
  assert.equal(blind.code, 0);
  assert.notEqual(blind.digest, WANT.digest, "(this is the risk: wrong words on a page)");
  // ...until its answer is among those made again from their files: the file is dropped, exit 3, and the full way is right
  forged(plain, worse, "");
  const B = bare(A), caught = await go(B, worse, { EXPLAIN_SPOT: "100000" });
  assert.deepEqual([caught.code, caught.stats.wrong], [3, 1]);
  assert.ok(caught.stats.spotRead >= 60 && hub.raw >= 60, "the kept answers' files came from the raw host");
  assert.ok(!fs.existsSync(worse), "the wrong file is gone");
  const then = await go(A, worse, { EXPLAIN_FETCH_MOST: "0" });
  assert.deepEqual([then.code, then.digest], [0, WANT.digest]);
  // and a good file passes the same check
  const fine = await go(B, plain, { EXPLAIN_SPOT: "100000" });
  assert.deepEqual([fine.code, fine.digest, fine.stats.wrong], [0, WANT.digest, 0]);
  assert.equal(fine.stats.spot, fine.stats.spotRead);
  // the audit (every file here, each kept answer made again): exit 4 on the changed file, 0 on the good one, the bytes right both times
  forged(plain, worse, "");
  const audit = await go(A, worse, { EXPLAIN_AUDIT: "1" });
  assert.deepEqual([audit.code, audit.digest, audit.stats.wrong], [4, WANT.digest, 1]);
  assert.ok(fs.existsSync(worse), "an audit changes no kept file");
  const clean = await go(A, plain, { EXPLAIN_AUDIT: "1" });
  assert.deepEqual([clean.code, clean.digest, clean.stats.wrong], [0, WANT.digest, 0]);
  assert.equal((await go(B, plain, { EXPLAIN_AUDIT: "1" })).code, 3, "an audit without the files: not done");
});

test("what GitHub gives is used only with the right blob id", async () => {
  const B = bare(A);
  reset(A); hub.rawWrong = true;
  const rest = await go(B, cacheIn("k7"), { EXPLAIN_REST_MOST: "1000" });
  assert.deepEqual([rest.code, rest.digest], [0, WANT.digest], "the raw host gives other bytes: the REST API, by the id");
  assert.ok(hub.raw >= 3 && hub.raw <= 10, `three wrong answers and the raw host is left alone (8 at once): ${hub.raw}`);
  assert.equal(hub.rest, rest.stats.read);
  reset(A); hub.rawWrong = true; hub.restWrong = true;
  const none = await go(B, cacheIn("k8"), { EXPLAIN_REST_MOST: "1000" });
  assert.equal(none.code, 3, "both give other bytes: nothing is written from them");
  assert.ok(!fs.existsSync(cacheIn("k8")));
  reset(A); hub.rawWrong = true;
  assert.equal((await go(B, cacheIn("k9"), { EXPLAIN_REST_MOST: "5" })).code, 3, "more files than the REST API is asked for");
  assert.equal(hub.rest, 5);
  reset(A); hub.rawWrong = true; hub.restStatus = 429;
  assert.equal((await go(B, cacheIn("k10"), { EXPLAIN_REST_MOST: "1000" })).code, 3);
  assert.ok(hub.rest <= 8, `a refusal (429) ends the asking: ${hub.rest}`);
  reset(A);
  assert.equal((await go(B, cacheIn("k11"), { GITHUB_REPOSITORY: "" })).code, 3, "no repository named: nothing can be asked");
});

test("many new files: one Git read of exactly their contents, and one by one when Git is refused", async () => {
  reset(A);
  const B = bare(A);
  git(B, "remote", "set-url", "origin", `file://${A}`);
  const before = git(B, "count-objects", "-v");
  const got = await go(B, cacheIn("k16"), { EXPLAIN_GIT_FROM: "0", GITHUB_SERVER_URL: "https://git.example.invalid" });
  assert.deepEqual([got.code, got.digest], [0, WANT.digest]);
  assert.deepEqual([got.stats.fromGit, got.stats.here, got.stats.oneByOne, hub.raw + hub.rest], [answers(A), answers(A), 0, 0]);
  assert.notEqual(git(B, "count-objects", "-v"), before, "the contents are in the repository now");
  assert.equal(fs.readFileSync(path.join(B, "proofs", "p1.lean"), "utf8"), "", "and no file of the folders was written");
  // the remote does not answer: the same files one by one
  const C = bare(A), slow = await go(C, cacheIn("k17"), { EXPLAIN_GIT_FROM: "0" });
  assert.deepEqual([slow.code, slow.digest, slow.stats.fromGit, slow.stats.oneByOne, hub.raw], [0, WANT.digest, 0, answers(A), answers(A)]);
  // too many for that, too: exit 3
  reset(A);
  assert.equal((await go(C, cacheIn("k18"), { EXPLAIN_GIT_FROM: "0", EXPLAIN_FETCH_MOST: "20" })).code, 3);
  // more than a Git read is asked for (no kept file at all, in the real repository): exit 3 at once, nothing asked of GitHub
  const none = await go(B === C ? B : bare(A), cacheIn("k19"), { EXPLAIN_GIT_MOST: "10" });
  assert.deepEqual([none.code, hub.raw + hub.rest], [3, 0]);
});

test("enough new answers and the kept file is sent again (explain_save in GITHUB_OUTPUT)", async () => {
  const dir = origin("c"), cache = cacheIn("k12"), output = path.join(tmp, "github-output");
  reset(dir);
  const said = () => (fs.existsSync(output) ? fs.readFileSync(output, "utf8") : "");
  await go(dir, cache, { GITHUB_OUTPUT: output });
  assert.equal(said(), "explain_save=1\n", "no kept file before: sent");
  fs.rmSync(output);
  await go(dir, cache, { GITHUB_OUTPUT: output });
  assert.equal(said(), "", "nothing new: not sent");
  for (let i = 0; i < 3; i++) fs.writeFileSync(path.join(dir, "proofs", `more${i}.lean`), PROOF(500 + i, "One more proof, by a direct computation of both sides."));
  commit(dir, "three more");
  const few = await go(dir, cache, { GITHUB_OUTPUT: output, EXPLAIN_SAVE_MIN: "4" });
  assert.deepEqual([few.stats.read, said()], [3, ""], "three new answers, fewer than four: kept here, not sent");
  assert.equal(few.stats.saved, loadCache(cache, codeHash()).P.size + loadCache(cache, codeHash()).R.size);
  fs.writeFileSync(path.join(dir, "proofs", "more9.lean"), PROOF(509, "And another one, where the two sides are compared term by term."));
  commit(dir, "one more");
  const some = await go(dir, cache, { GITHUB_OUTPUT: output, EXPLAIN_SAVE_MIN: "1" });
  assert.deepEqual([some.stats.read, said(), some.digest], [1, "explain_save=1\n", full(dir).digest]);
});

test("where a checkout could write other bytes than Git holds, this way is refused", () => {
  const dir = origin("d");
  assert.ok(listing(dir).proofs.length > 40);
  fs.writeFileSync(path.join(dir, "proofs", ".gitattributes"), "*.lean text eol=crlf\n");
  commit(dir, "attributes");
  assert.throws(() => listing(dir), Unsupported);
  fs.rmSync(path.join(dir, "proofs", ".gitattributes")); fs.writeFileSync(path.join(dir, ".gitattributes"), "* text=auto\n");
  commit(dir, "attributes at the top");
  assert.throws(() => listing(dir), Unsupported);
  fs.rmSync(path.join(dir, ".gitattributes")); fs.symlinkSync("p1.lean", path.join(dir, "reductions", "link.lean"));
  commit(dir, "a link");
  assert.throws(() => listing(dir), /is a link/);
  fs.rmSync(path.join(dir, "reductions", "link.lean")); fs.rmSync(path.join(dir, "reductions"), { recursive: true });
  commit(dir, "no reductions");
  assert.equal(listing(dir).reductions, null);
});

test("no reductions/ at all, and the command itself", async () => {
  const dir = origin("e");
  fs.rmSync(path.join(dir, "reductions"), { recursive: true });
  commit(dir, "no reductions");
  reset(dir);
  const want = full(dir), got = await go(bare(dir), cacheIn("k13"));
  assert.deepEqual([got.code, got.digest, got.count.reductions], [0, want.digest, 0]);
  // The command, as the workflow runs it: in a copy of the scripts beside the small repository's folders.
  for (const f of CODE_FILES) { const to = path.join(dir, path.relative(path.resolve(path.dirname(CODE_FILES[0]), ".."), f)); fs.mkdirSync(path.dirname(to), { recursive: true }); fs.copyFileSync(f, to); }
  const node = (env) => {
    try { return { code: 0, out: execFileSync(process.execPath, ["--experimental-strip-types", "--no-warnings", path.join(dir, "scripts", "explain_cached.mjs")], { env: { PATH: process.env.PATH, ...ENV, ...env }, stdio: ["ignore", "pipe", "pipe"] }).toString() }; }
    catch (e) { return { code: e.status, out: String(e.stdout) + String(e.stderr) }; }
  };
  assert.match(node({}).out, /^explain: off/);
  const ran = node({ NEXT_PUBLIC_EXPLAIN: "1", EXPLAIN_CACHE_DIR: path.join(tmp, "k14") });
  assert.equal(ran.code, 0, ran.out);
  assert.ok(ran.out.includes(`explain: ${JSON.stringify(want.count)}\n`) && ran.out.includes(`explain digest: ${want.digest}\n`), ran.out);
  assert.equal(digest(path.join(dir, "public", "explain")), want.digest);
  fs.writeFileSync(path.join(dir, ".gitattributes"), "* text=auto\n");
  commit(dir, "attributes");
  assert.equal(node({ NEXT_PUBLIC_EXPLAIN: "1" }).code, 5);
});

test("the token went to the REST API alone", () => {
  assert.deepEqual([hub.tokenToRaw, hub.restNoToken], [0, 0]);
});

test("what is kept comes back as it was written, to the byte", () => {
  // (half an emoji where a text was cut, line ends that JSON leaves as they are, a name that an object treats in its own way)
  const odd = { l: 3, r: 0, u: "", t: "cut inside an emoji \ud83d", n: ["a\u2028b\u2029c", "nul \u0000 and \"quotes\" and a \\ and a\ttab", "é ∀ 😀"], x: 1, h: { 2: "second", 1: "first" } };
  const own = JSON.parse('{"__proto__":{"t":"x"},"constructor":"y","l":1}');
  const file = cacheIn("k15"), a = "a".repeat(40), b = "b".repeat(40);
  assert.equal(saveCache(file, "code", "", { P: new Map([[a, odd], [b, own]]), R: new Map([[a, {}]]) }), 3);
  const back = loadCache(file, "code");
  assert.equal(back.why, null);
  assert.equal(JSON.stringify(back.P.get(a)), JSON.stringify(odd));
  assert.equal(JSON.stringify(back.P.get(b)), JSON.stringify(own));
  assert.equal(JSON.stringify(back.R.get(a)), "{}");
  assert.equal(fs.readFileSync(file, "utf8").split("\n").length, 5, "one line for each answer, whatever its text holds");
});
