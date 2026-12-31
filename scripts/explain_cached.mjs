// "In plain words" without reading every Lean file at every deploy (the deploy's short read, .github/workflows/deploy-cloudflare.yml).
//
// scripts/explain.mjs reads proofs/ and reductions/ from a checkout: some 220,000 files, 5 GB, 4 to 10 minutes, after 14 minutes spent
// on reading them from GitHub. What it says of one file depends on that file's bytes alone, so this script keeps each answer under the
// Git id of the file's contents (its blob id) and reads only the files whose contents it has not seen:
//   the names and ids   from Git's own list of the two folders (git ls-tree HEAD: the checkout has no Lean file),
//   an answer           from the file kept by the last deploys (EXPLAIN_CACHE_DIR/explain-cache.v1), by blob id,
//   a new file          from this repository's own objects when they are here; else from GitHub: more than EXPLAIN_GIT_FROM (200)
//                       of them by one Git read of exactly these contents (as .github/read_tree.sh reads the statements), the
//                       others, or all when Git is refused, one by one from the raw host, then the REST API; what arrives one
//                       by one is used only when it has the blob id that Git lists (Git checks its own),
//   the shards          by the loop of scripts/explain.mjs itself (assemble): the same bytes as a full run.
// The kept file is used only when it was written by the same code (scripts/explain.mjs, explain_screen.mjs, this file,
// lib/explaincore.ts, and the version of Node), holds what its first line says, and, with EXPLAIN_CACHE_KEY, was sealed with that
// key. Anything else counts as no file. At each run a few kept answers (EXPLAIN_SPOT) are made again from their files and compared.
//
// Exit 0: public/explain is written. Exit 3: contents are missing (more than EXPLAIN_GIT_MOST files to read, 50,000: no kept file
// or another code; more than EXPLAIN_FETCH_MOST, 2,000, left to read one by one; GitHub gave some of them not; or a kept answer
// was wrong and the file was dropped): the caller reads every file into the repository (.github/read_tree.sh fill) and runs this again. Exit 4: EXPLAIN_AUDIT=1 found kept answers that differ from the files. Exit 5: this repository has
// something a checkout could change (.gitattributes, a link named *.lean): only scripts/explain.mjs on a full checkout is right there.
// Run: EXPLAIN_CACHE_DIR=<dir> NEXT_PUBLIC_EXPLAIN=1 node --experimental-strip-types --no-warnings scripts/explain_cached.mjs
// Tests: node --experimental-strip-types --no-warnings --test scripts/explain_cached.test.mjs
import { createHash, createHmac, randomInt } from "node:crypto";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { assemble, digest, explainProof, explainReduction } from "./explain.mjs";

export const FORMAT = 1, CACHE_NAME = "explain-cache.v1";
const HERE = path.dirname(fileURLToPath(import.meta.url));
/** The code an answer depends on. One byte of any of them changed: no kept answer is used. */
export const CODE_FILES = ["explain.mjs", "explain_screen.mjs", "explain_cached.mjs", "../lib/explaincore.ts"].map((f) => path.join(HERE, f));
const KINDS = { proofs: ["P", explainProof], reductions: ["R", explainReduction] };
const FAILED = Symbol("not read");   // (what explain.mjs counts as "failed": never kept, tried again at the next deploy)
const ID = /^[0-9a-f]{40}$/;

export class Unsupported extends Error {}

const number = (v, byDefault) => (/^\d+$/.test(v ?? "") ? Number(v) : byDefault);
export const blobId = (data) => createHash("sha1").update(`blob ${data.length}\0`).update(data).digest("hex");

export function codeHash(files = CODE_FILES) {
  const h = createHash("sha256").update(`explain-cache-v${FORMAT}\0${process.version}\0`);
  for (const f of files) h.update(`${path.basename(f)}\0`).update(fs.readFileSync(f)).update("\0");
  return h.digest("hex");
}

/** Git on this repository's own objects: a file that is not here is never asked of GitHub by Git itself. */
function git(root, args, input) {
  return execFileSync("git", ["-C", root, ...args], {
    input, maxBuffer: 2 ** 31 - 1, stdio: ["pipe", "pipe", "pipe"], env: { ...process.env, GIT_NO_LAZY_FETCH: "1", GIT_TERMINAL_PROMPT: "0" },
  });
}

function entries(raw) {
  return raw.toString("utf8").split("\0").filter(Boolean).map((line) => {
    const tab = line.indexOf("\t"), [mode, type, id] = line.slice(0, tab).split(" ");
    return { mode, type, id, name: line.slice(tab + 1) };
  });
}

/** proofs/ and reductions/ as Git lists them at HEAD: {proofs: [{mode, type, id, name}] | null, reductions: …}. */
export function listing(root) {
  const top = entries(git(root, ["ls-tree", "-z", "HEAD"])), out = {};
  if (top.some((e) => e.name === ".gitattributes")) throw new Unsupported(".gitattributes at the top: a checkout may write other bytes than Git holds");
  for (const dir of Object.keys(KINDS)) {
    const at = top.find((e) => e.name === dir);
    if (!at) { out[dir] = null; continue; }
    if (at.type !== "tree") throw new Unsupported(`${dir} is not a folder`);
    out[dir] = entries(git(root, ["ls-tree", "-z", `HEAD:${dir}`]));
    for (const e of out[dir]) {
      if (e.name === ".gitattributes") throw new Unsupported(`${dir}/.gitattributes: a checkout may write other bytes than Git holds`);
      if (e.mode === "120000" && e.name.endsWith(".lean")) throw new Unsupported(`${dir}/${e.name} is a link`);
    }
  }
  return out;
}

function seal(code, secret) {
  const start = `${FORMAT}\0${code}\0`;
  return secret
    ? { name: "hmac", h: createHmac("sha256", createHash("sha256").update(`oma-explain-cache\0${secret}`).digest()).update(start) }
    : { name: "sha256", h: createHash("sha256").update(start) };
}

/** The kept answers: {P: Map(blob id → entry), R: Map, why}. why says why nothing of the file is used (null: it is used). */
export function loadCache(file, code, secret = "") {
  const none = (why) => ({ P: new Map(), R: new Map(), why });
  if (!file || !fs.existsSync(file)) return none("no kept file");
  try {
    const buf = fs.readFileSync(file), nl = buf.indexOf(10);
    if (nl < 0) return none("kept file damaged (no first line)");
    const head = JSON.parse(buf.subarray(0, nl).toString("utf8"));
    if (head?.v !== FORMAT) return none("kept file of another format");
    if (head.code !== code) return none("kept file written by other code (a script or Node changed)");
    const body = buf.subarray(nl + 1), s = seal(code, secret);
    if (head.sum !== `${s.name}:${s.h.update(body).digest("hex")}`) return none(secret ? "kept file damaged, or not sealed with this key" : "kept file damaged");
    const got = none(null), lines = body.toString("utf8").split("\n");
    if (lines.pop() !== "" || lines.length !== head.n) return none("kept file damaged (lines)");
    for (const line of lines) {
      const k = line[0], id = line.slice(2, 42), e = JSON.parse(line.slice(43));
      if ((k !== "P" && k !== "R") || line[1] !== " " || line[42] !== " " || !ID.test(id) || !e || typeof e !== "object" || Array.isArray(e)) return none("kept file damaged (a line)");
      got[k].set(id, e);
    }
    return got;
  } catch (e) {
    return none(`kept file damaged (${String(e?.message ?? e).slice(0, 80)})`);
  }
}

export function saveCache(file, code, secret, have) {
  const chunks = [], s = seal(code, secret);
  let part = [], size = 0, n = 0;
  const flush = () => { if (part.length) { const c = Buffer.from(part.join(""), "utf8"); s.h.update(c); chunks.push(c); part = []; size = 0; } };
  // (in the order of the ids: the same answers give the same file, in whatever order their files were read)
  for (const k of ["P", "R"]) for (const [id, e] of [...have[k]].sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0))) {
    if (e === FAILED) continue;
    const line = `${k} ${id} ${JSON.stringify(e)}\n`;
    part.push(line); size += line.length; n++;
    if (size > 4e6) flush();
  }
  flush();
  fs.mkdirSync(path.dirname(file), { recursive: true });
  const tmp = `${file}.tmp`, fd = fs.openSync(tmp, "w");
  try {
    fs.writeSync(fd, `${JSON.stringify({ v: FORMAT, code, n, sum: `${s.name}:${s.h.digest("hex")}` })}\n`);
    for (const c of chunks) fs.writeSync(fd, c);
  } finally { fs.closeSync(fd); }
  fs.renameSync(tmp, file);
  return n;
}

/** The ids of the objects this repository holds itself. */
export function localIds(root) {
  return new Set(git(root, ["cat-file", "--batch-all-objects", "--batch-check=%(objectname)", "--unordered"]).toString("latin1").split("\n").filter(Boolean));
}

/** each(id, bytes) for the blobs `ids`, all of them here, a few dozen megabytes at a time. */
export function readLocal(root, ids, each) {
  if (!ids.length) return;
  const sizes = git(root, ["cat-file", "--batch-check=%(objectname) %(objecttype) %(objectsize)"], ids.join("\n") + "\n").toString("latin1").split("\n").filter(Boolean);
  if (sizes.length !== ids.length) throw new Error("git cat-file --batch-check: not one line for each id");
  let batch = [], total = 0;
  const go = () => {
    if (!batch.length) return;
    const raw = git(root, ["cat-file", "--batch"], batch.map((b) => b.id).join("\n") + "\n");
    let at = 0;
    for (const b of batch) {
      const nl = raw.indexOf(10, at), head = raw.subarray(at, nl).toString("latin1");
      if (nl < 0 || head !== `${b.id} blob ${b.size}`) throw new Error(`git cat-file --batch: ${head.slice(0, 80)} where ${b.id} was asked`);
      each(b.id, raw.subarray(nl + 1, nl + 1 + b.size));
      at = nl + 1 + b.size + 1;
    }
    batch = []; total = 0;
  };
  for (const [i, line] of sizes.entries()) {
    const [id, type, size] = line.split(" ");
    if (id !== ids[i] || type !== "blob" || !/^\d+$/.test(size)) throw new Error(`not a file's contents here: ${line.slice(0, 80)}`);
    if (batch.length && (total + Number(size) > 48e6 || batch.length >= 4000)) go();
    batch.push({ id, size: Number(size) }); total += Number(size);
  }
  go();
}

/** One Git read of exactly the contents `ids` from the repository's remote (a partial clone's own, as the deploy's short read makes
 * it), with the job's token for this server only, given by the environment as .github/read_tree.sh does. false: refused, or no remote. */
export function gitFetch(root, ids, env, log = () => {}) {
  try {
    git(root, ["config", "--get", "remote.origin.url"]);
    const auth = {};
    if (env.GH_TOKEN && env.GITHUB_SERVER_URL) {
      const basic = Buffer.from(`x-access-token:${env.GH_TOKEN}`).toString("base64");
      if (env.GITHUB_ACTIONS) console.log(`::add-mask::${basic}`);
      Object.assign(auth, { GIT_CONFIG_COUNT: "1", GIT_CONFIG_KEY_0: `http.${env.GITHUB_SERVER_URL.replace(/\/$/, "")}/.extraheader`, GIT_CONFIG_VALUE_0: `AUTHORIZATION: basic ${basic}` });
    }
    execFileSync("git", ["-C", root, "-c", "http.lowSpeedLimit=1", "-c", "http.lowSpeedTime=120", "-c", "gc.auto=0", "-c", "maintenance.auto=false", "-c", "fetch.negotiationAlgorithm=noop",
      "fetch", "--no-tags", "--no-recurse-submodules", "--filter=blob:none", "--no-write-fetch-head", "--stdin", "origin"], {
      input: ids.join("\n") + "\n", timeout: number(env.EXPLAIN_GIT_SECONDS, 300) * 1000, stdio: ["pipe", "pipe", "pipe"],
      env: { ...process.env, ...auth, GIT_TERMINAL_PROMPT: "0", GIT_NO_LAZY_FETCH: "1", GIT_LFS_SKIP_SMUDGE: "1", GIT_HTTP_MAX_RETRIES: "1" },
    });
    return true;
  } catch (e) {
    log(`explain cache: the Git read of ${ids.length} files was refused (${String(e?.stderr ?? e?.message ?? e).trim().split("\n").pop().slice(0, 160)})`);
    return false;
  }
}

/** The blobs of `want` ([{id, path}]) from GitHub, one by one: each(x, bytes) for those whose bytes have the id, as they arrive; gives
 * the ids that came. First the raw host, by the commit and the path, without a token (as .github/check_source.py does); then, for at
 * most restMost of them, the REST API by the id. */
export async function fetchBlobs(want, { commit, repo, rawBase, apiBase, token, restMost = 200, log = () => {} }, each) {
  const got = new Set(), take = (x, data) => { got.add(x.id); each(x, data); };
  if (!want.length || !repo || !ID.test(commit ?? "")) return got;
  let rawMisses = 0, rest = 0, restOff = false;
  const get = async (url, headers) => {
    const r = await fetch(url, { headers, redirect: "follow", signal: AbortSignal.timeout(30000) });
    if (!r.ok) { await r.body?.cancel(); return { status: r.status }; }
    return { status: r.status, data: Buffer.from(await r.arrayBuffer()) };
  };
  const one = async (x) => {
    const { id, path: p, rest: mayRest = true } = x;
    if (rawBase && rawMisses < 3) {
      try {
        const a = await get(`${rawBase.replace(/\/$/, "")}/${repo}/${commit}/${p.split("/").map(encodeURIComponent).join("/")}`, { "User-Agent": "oma-explain" });
        if (a.data && blobId(a.data) === id) return take(x, a.data);
      } catch { /* the next way */ }
      rawMisses++;
    }
    if (!mayRest || !apiBase || !token || restOff || rest >= restMost) return;
    rest++;
    for (let tries = 0; tries < 2; tries++) {
      try {
        const a = await get(`${apiBase.replace(/\/$/, "")}/repos/${repo}/git/blobs/${id}`, { "User-Agent": "oma-explain", Accept: "application/vnd.github.raw+json", Authorization: `Bearer ${token}` });
        if (a.data && blobId(a.data) === id) return take(x, a.data);
        if (a.status === 403 || a.status === 429) { restOff = true; log("explain cache: GitHub's REST API refuses (its limit): no more asked of it"); return; }
      } catch { /* once more */ }
    }
  };
  const queue = [...want];
  await Promise.all(Array.from({ length: 8 }, async () => { for (let x; (x = queue.shift()); ) await one(x); }));
  return got;
}

function sample(list, n) {
  if (n >= list.length) return [...list];
  const copy = [...list], out = [];
  while (out.length < n) { const i = randomInt(copy.length); out.push(copy[i]); copy[i] = copy[copy.length - 1]; copy.pop(); }
  return out;
}

/** One build. Returns {code, count?, digest?, stats}: code as the exit codes at the top of this file. */
export async function run({ root, out, cacheFile = null, env = process.env, codeFiles = CODE_FILES, log = console.log }) {
  const secret = env.EXPLAIN_CACHE_KEY || "", audit = env.EXPLAIN_AUDIT === "1";
  const fetchMost = number(env.EXPLAIN_FETCH_MOST, 2000), spotN = number(env.EXPLAIN_SPOT, 50), saveMin = number(env.EXPLAIN_SAVE_MIN, 2000);
  const gitFrom = number(env.EXPLAIN_GIT_FROM, 200), gitMost = number(env.EXPLAIN_GIT_MOST, 50000);
  const lists = listing(root), code = codeHash(codeFiles), cache = loadCache(cacheFile, code, secret);
  log(`explain cache: ${cache.why ?? `${cache.P.size + cache.R.size} answers kept`}`);

  // What this build needs: one answer for each (folder, contents) of a *.lean file.
  const have = { P: new Map(), R: new Map() }, need = new Map(), hits = [];
  for (const dir of Object.keys(KINDS)) for (const e of lists[dir] ?? []) {
    if (!e.name.endsWith(".lean") || e.type !== "blob") continue;   // (a folder named *.lean: "failed", as a checkout's)
    const k = KINDS[dir][0], x = { k, id: e.id, path: `${dir}/${e.name}` };
    if (have[k].has(e.id) || need.has(`${k} ${e.id}`)) continue;
    if (cache[k].has(e.id)) { have[k].set(e.id, cache[k].get(e.id)); hits.push(x); } else need.set(`${k} ${e.id}`, x);
  }
  // kept: answers taken from the kept file; read: files read now, of which here (in this repository, fromGit of them brought by one
  // Git read) and oneByOne (raw host, REST API); spot: kept answers made again, spotRead of them compared, wrong: that differ.
  const stats = { kept: hits.length, read: need.size, done: 0, here: 0, fromGit: 0, oneByOne: 0, spot: 0, spotRead: 0, wrong: 0, dropped: cache.P.size + cache.R.size - hits.length, saved: 0 };
  const again = audit ? hits : sample(hits, spotN);   // kept answers made once more from their files
  stats.spot = again.length;

  // Their contents: here, or from GitHub.
  const stop = (why) => { log(`explain cache: ${why}`); return { code: 3, stats }; };
  const say = (k, data) => { try { return KINDS[k === "P" ? "proofs" : "reductions"][1](data.toString("utf8")); } catch { return FAILED; } };
  const wrong = [];
  const answer = (x, data) => { have[x.k].set(x.id, say(x.k, data)); if (++stats.done % 20000 === 0) log(`explain cache: ${stats.done} of ${need.size} files read`); };
  const compare = (x, data) => {
    stats.spotRead++;
    const now = say(x.k, data);
    if (now === FAILED || JSON.stringify(now) !== JSON.stringify(have[x.k].get(x.id))) { wrong.push(x.path); if (now !== FAILED) have[x.k].set(x.id, now); }
  };
  let local = need.size || again.length ? localIds(root) : new Set();
  const notHere = (list) => list.filter((x) => !local.has(x.id));
  let away = notHere([...need.values()]);
  if (audit && (away.length || notHere(again).length)) return stop(`${away.length + notHere(again).length} files are not in this repository: an audit needs all of them here`);
  if (away.length > gitMost) return stop(`${away.length} files to read, more than ${gitMost} (EXPLAIN_GIT_MOST): all the files are needed here`);
  if (away.length > gitFrom && gitFetch(root, away.map((x) => x.id), env, log)) { stats.fromGit = away.length; local = localIds(root); away = notHere(away); }
  if (away.length > fetchMost) return stop(`${away.length} files to read one by one, more than ${fetchMost} (EXPLAIN_FETCH_MOST): all the files are needed here`);
  const net = { commit: git(root, ["rev-parse", "HEAD"]).toString("latin1").trim(), repo: env.GITHUB_REPOSITORY, token: env.GH_TOKEN,
    rawBase: env.OMA_RAW_URL || "https://raw.githubusercontent.com", apiBase: env.GITHUB_API_URL || "https://api.github.com", restMost: number(env.EXPLAIN_REST_MOST, 200), log };
  const awayAgain = new Set(notHere(again));
  await fetchBlobs([...away, ...[...awayAgain].map((x) => ({ ...x, rest: false, again: true }))], net, (x, data) => (x.again ? compare(x, data) : answer(x, data)));
  const missing = away.filter((x) => !have[x.k].has(x.id));
  if (missing.length) return stop(`GitHub did not give ${missing.length} of ${away.length} files (the first: ${missing[0].path}): all the files are needed here`);
  stats.oneByOne = away.length;
  const here = (list, each) => {   // each(x, bytes) for every x of list whose contents are in this repository
    const byId = new Map();
    for (const x of list) if (local.has(x.id)) byId.set(x.id, [...(byId.get(x.id) ?? []), x]);
    readLocal(root, [...byId.keys()], (id, data) => { for (const x of byId.get(id)) each(x, data); });
  };
  here([...need.values()].filter((x) => !have[x.k].has(x.id)), answer);
  stats.here = need.size - stats.oneByOne;
  here(again.filter((x) => !awayAgain.has(x)), compare);
  stats.wrong = wrong.length;
  if (wrong.length) {
    console.log(`::error::explain cache: ${wrong.length} of ${stats.spotRead} kept answers differ from their files (the first: ${wrong[0]}). The kept file is dropped.`);
    if (!audit) {
      if (cacheFile) fs.rmSync(cacheFile, { force: true });
      return stop("a kept answer was wrong: every file is read again, nothing kept is used");
    }
  }

  // The shards, by explain.mjs's own loop.
  const byName = Object.fromEntries(Object.keys(KINDS).map((dir) => [dir, new Map((lists[dir] ?? []).map((e) => [e.name, e]))]));
  const count = assemble(root, out, (dir) => (lists[dir] ? lists[dir].map((e) => e.name) : null), (dir, f) => {
    const e = byName[dir].get(f), v = e.type === "blob" ? have[KINDS[dir][0]].get(e.id) : FAILED;
    if (v === undefined || v === FAILED) throw new Error("not read");
    return v;
  });

  // Kept for the next deploy: the answers of the files that are there now. Sent only when enough of them are new (EXPLAIN_SAVE_MIN).
  if (cacheFile && !audit && (stats.read || stats.dropped || cache.why)) {
    stats.saved = saveCache(cacheFile, code, secret, have);
    if ((cache.why || stats.read >= saveMin) && env.GITHUB_OUTPUT) fs.appendFileSync(env.GITHUB_OUTPUT, "explain_save=1\n");
  }
  log(`explain cache: ${JSON.stringify(stats)}`);
  return { code: audit && wrong.length ? 4 : 0, count, digest: digest(out), stats };
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const root = path.resolve(HERE, "..");
  if (process.env.NEXT_PUBLIC_EXPLAIN !== "1") console.log("explain: off (NEXT_PUBLIC_EXPLAIN)");
  else {
    try {
      const r = await run({ root, out: process.env.EXPLAIN_OUT || path.join(root, "public", "explain"),
        cacheFile: process.env.EXPLAIN_CACHE_DIR ? path.join(process.env.EXPLAIN_CACHE_DIR, CACHE_NAME) : null });
      if (r.count) { console.log("explain:", JSON.stringify(r.count)); console.log("explain digest:", r.digest); }
      process.exitCode = r.code;
    } catch (e) {
      console.error(`explain cache: ${e?.message ?? e}`);
      process.exitCode = e instanceof Unsupported ? 5 : 1;
    }
  }
}
