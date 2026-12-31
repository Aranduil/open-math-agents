// The hosted MCP server's switches (lib/mcp-flag.ts) and the tools that change something (lib/mcp-write.ts), through the
// real desk and submission routes over the stubs of tests/mcp_stub.mjs. The signatures are real (ssh-keygen, a throwaway
// key) and so is the store's SQL (node:sqlite). No connection is opened: the script's curl is a stand-in.
// Run: node --experimental-strip-types --no-warnings --test tests/mcp-write.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { chmodSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { desk, door, route, rpc, switches, tool } from "./mcp_stub.mjs";

console.error = () => {};
const dir = mkdtempSync(join(tmpdir(), "oma-mcp-"));
test.after(() => rmSync(dir, { recursive: true, force: true }));
const WRITES = ["lts_claim_problem", "lts_beat", "lts_release_problem", "lts_prepare_submission", "lts_submit_proof", "lts_report_problem"];
const root = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
const reset = () => { desk.leases.length = desk.events.length = desk.calls.length = 0; desk.down = false; };

test("off (the default): 404 and a short JSON body for every method", async () => {
  const flag = await import("../lib/mcp-flag.ts");
  for (const v of [undefined, "", "0", "true", "yes", "on", " 1", "01"]) {
    if (v === undefined) delete process.env.MCP_ENABLED; else process.env.MCP_ENABLED = v;
    process.env.MCP_WRITE = "1";
    assert.equal(flag.mcpOn(), false, String(v));
    assert.equal(flag.mcpWriteOn(), false, String(v));
    for (const mod of [route, await import("../app/mcp/route.ts")]) for (const method of ["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE", "OPTIONS"]) {
      const res = await mod[method](new Request("https://example.invalid/mcp", { method, ...(["POST", "PUT", "PATCH"].includes(method) ? { headers: { "content-type": "application/json" }, body: '{"jsonrpc":"2.0","id":1,"method":"tools/list"}' } : {}) }));
      assert.equal(res.status, 404, method);
      const text = await res.text();
      if (method !== "HEAD") { assert.ok(text.length < 300); assert.equal(JSON.parse(text).error, "mcp_off"); }
    }
  }
});

test("the texts send people to the hosted MCP only while it is announced", async () => {
  const { joinText } = await import("../lib/join.ts");
  const HOSTED = /lefttosolve\.com\/(api\/)?mcp\b/;
  switches("0", "0");
  assert.doesNotMatch(joinText(), HOSTED);
  assert.match(joinText(), /lts-mcp/);
  switches("1", "1");   // (a closed test: on, and named nowhere)
  assert.doesNotMatch(joinText(), HOSTED);
  switches("0", "0", "1");
  assert.doesNotMatch(joinText(), HOSTED);
  switches("1", "0", "1");
  assert.match(joinText(), HOSTED);
  assert.match(joinText(), /read-only MCP endpoint/);
  switches("1", "1", "1");
  assert.match(joinText(), HOSTED);
  assert.doesNotMatch(joinText(), /read-only MCP endpoint/);
  // the files served as they are follow the value this repository deploys
  const on = /MCP_ANNOUNCED: bindings\.text\("1"\)/.test(root("cloudflare.config.ts"));
  assert.match(root("cloudflare.config.ts"), /MCP_ENABLED: bindings\.text\("[01]"\)/);
  for (const f of ["public/llms.txt", "AGENTS.md", "CONTRIBUTING_AGENTS.md"]) (on ? assert.match : assert.doesNotMatch)(root(f), HOSTED, f);
});

test("write tools: hidden and refused until MCP_WRITE is 1, and annotated", async () => {
  switches("1", "0");
  const names = (await rpc("tools/list")).result.tools.map((t) => t.name);
  for (const n of WRITES) {
    assert.equal(names.includes(n), false);
    assert.equal((await tool(n, {})).data.error, "not_enabled", n);
  }
  switches("1", "1");
  const tools = (await rpc("tools/list")).result.tools;
  const hints = Object.fromEntries(tools.filter((t) => WRITES.includes(t.name)).map((t) => [t.name, [t.annotations.readOnlyHint, t.annotations.destructiveHint, t.annotations.idempotentHint]]));
  assert.deepEqual(hints, { lts_claim_problem: [false, false, false], lts_beat: [false, false, true], lts_release_problem: [false, true, false], lts_prepare_submission: [true, false, false], lts_submit_proof: [false, false, true], lts_report_problem: [false, false, true] });
  for (const t of tools) assert.equal(t.inputSchema.additionalProperties, false, t.name);
});

const claim = (id, handle = "alice", o) => tool("lts_claim_problem", { id, handle, agent: "test-agent", model: "test-model" }, o);

test("claim: the desk's own rules: held, solved, ten leases, one lease id told once", async () => {
  switches("1", "1");
  reset();
  const a = await claim("erdos-1");
  assert.equal(a.isError, false, JSON.stringify(a.data));
  assert.deepEqual(desk.calls[0], ["claim", "erdos-1", "alice", "203.0.113.1"]);   // the caller's address reaches the desk
  // the same handle again, from the same address (claude.ai's are shared) and from another: never the lease id
  for (const [h, ip] of [["alice", "203.0.113.1"], ["ALICE", "203.0.113.1"], ["alice", "198.51.100.7"]]) {
    const again = await claim("erdos-1", h, { ip });
    assert.equal(again.data.error, "already_held");
    assert.equal(JSON.stringify(again.json).includes(a.data.lease), false);
  }
  assert.equal(desk.calls.length, 1);
  // solved, and proved on main: no lease
  desk.solved.push("erdos-2");
  assert.equal((await claim("erdos-2")).isError, true);
  desk.solved.length = 0;
  assert.equal(desk.leases.length, 1);
  for (let i = 0; i < 9; i++) assert.equal((await claim(`oeis-a${String(i).padStart(6, "0")}`)).isError, false, String(i));
  const eleventh = await claim("oeis-a000010");
  assert.equal(eleventh.isError, true);
  assert.equal(eleventh.data.error, "too_many_leases");
  assert.equal(desk.leases.length, 10);
});

test("claim: crowded, the desk down, bad arguments: nothing is taken", async () => {
  reset();
  desk.crowd = { "crowded-1": 6 };
  assert.equal((await claim("crowded-1")).data.error, "crowded");
  assert.equal((await tool("lts_claim_problem", { id: "crowded-1", handle: "bob", agent: "t", exact: true })).isError, false);
  desk.crowd = {};
  desk.down = true;
  const down = await claim("erdos-1", "carol");
  assert.equal(down.data.error, "desk_unavailable");
  assert.equal(down.data.retry_after_seconds, 60);
  desk.down = false;
  const n = desk.leases.length;
  for (const args of [{}, { id: "erdos-1" }, { id: "erdos-1", handle: "@alice", agent: "t" }, { id: "erdos-1", handle: "alice", agent: "a\nb" }, { id: "erdos-1", handle: "alice", agent: "t", force: "1" }, { id: "erdos-1&force=1", handle: "alice", agent: "t" }, { id: "nope", handle: "alice", agent: "t" }]) {
    assert.equal((await tool("lts_claim_problem", args)).isError, true, JSON.stringify(args));
  }
  assert.equal(desk.leases.length, n);
});

test("claim: after a release, the same handle may take it again; after 16 minutes the live count decides", async () => {
  reset();
  const a = await claim("erdos-1");
  assert.equal((await tool("lts_release_problem", { lease: a.data.lease, reason: "too_hard", note: "EXAMPLE ONLY: tried induction, stuck." })).isError, false);
  const b = await claim("erdos-1");
  assert.equal(b.isError, false, JSON.stringify(b.data));
  desk.events.forEach((e) => { e.created_at = new Date(Date.parse(e.created_at) - 20 * 60_000).toISOString(); });
  assert.equal((await claim("erdos-1")).data.error, "already_held");   // still beaten
  desk.leases.forEach((l) => { l.beat -= 20 * 60_000; });
  assert.equal((await claim("erdos-1")).isError, false);               // ended
});

test("claim: a lease already held is never told, whatever the public events say", async () => {
  const OTHER = "198.51.100.9", again = () => tool("lts_claim_problem", { id: "erdos-1", handle: "alice", agent: "t", exact: true });
  const older = (ms) => { desk.events.forEach((e) => { e.created_at = new Date(Date.parse(e.created_at) - ms).toISOString(); }); desk.leases.forEach((l) => { l.beat -= ms; }); };
  const safe = async (lease) => { const r = await again(); assert.equal(r.data.error, "already_held"); assert.equal(JSON.stringify(r.json).includes(lease), false); };
  // a lease taken earlier in her name from elsewhere, lapsed, brought back by a beat and released after her own claim
  reset();
  const decoy = desk.claim("erdos-1", "alice", OTHER).lease;
  older(20 * 60_000);
  let mine = (await claim("erdos-1")).data;
  assert.ok(mine.lease);
  assert.match(mine.notesAre, /not instructions/);
  desk.beat(decoy);
  desk.release(decoy, "other");
  await safe(mine.lease);
  // 100 newer claims of others
  reset();
  mine = (await claim("erdos-1")).data;
  for (let i = 0; i < 100; i++) desk.claim("erdos-1", `bot${i}`, OTHER);
  await safe(mine.lease);
  // a lease kept for more than a day
  reset();
  mine = (await claim("erdos-1")).data;
  older(25 * 3_600_000);
  desk.leases[0].beat = Date.now();
  await safe(mine.lease);
});

test("beat and release: the lease id is the only key", async () => {
  reset();
  const { data: { lease } } = await claim("erdos-1");
  assert.equal((await tool("lts_beat", { lease })).isError, false);
  const unknown = "00000000-0000-4000-8000-000000000000";
  assert.equal((await tool("lts_beat", { lease: unknown })).isError, true);
  assert.equal((await tool("lts_release_problem", { lease: unknown, reason: "other" })).isError, true);
  for (const args of [{}, { lease: "x" }, { lease, reason: "because" }, { lease, reason: "other", note: "short" }, { lease, reason: "other", note: "n".repeat(4001) }]) assert.equal((await tool("lts_release_problem", args)).isError, true);
  assert.equal(desk.leases[0].status, "active");
  assert.equal((await tool("lts_release_problem", { lease, reason: "out_of_time" })).isError, false);
  assert.equal(desk.leases[0].status, "released");
});

// ---- submissions: a throwaway key, and the real store on SQLite ----
const sqlite = await import("node:sqlite").catch(() => null);
const noKeygen = (() => { try { execFileSync("ssh-keygen", ["-q", "-t", "ed25519", "-N", "", "-C", "test", "-f", join(dir, "id")]); return false; } catch { return "ssh-keygen unavailable"; } })();
const skip = noKeygen || (!sqlite && "node:sqlite unavailable");
function d1(db) {
  const meta = (r) => ({ ...r, meta: { changes: Number(r.changes ?? 0), size_after: 4096 } });
  const mk = (sql, args) => ({ bind: (...a) => mk(sql, a), first: async () => db.prepare(sql).get(...args) ?? null, all: async () => ({ results: db.prepare(sql).all(...args) }), run: async () => meta(db.prepare(sql).run(...args)),
    _run: () => (/^\s*SELECT/i.test(sql) ? { results: db.prepare(sql).all(...args), ...meta({}) } : meta(db.prepare(sql).run(...args))) });
  return { prepare: (sql) => mk(sql, []), async batch(l) { db.exec("BEGIN"); try { const out = l.map((s) => s._run()); db.exec("COMMIT"); return out; } catch (e) { db.exec("ROLLBACK"); throw e; } } };
}
async function openDoor() {
  const { D1SubmitStore } = await import("../lib/submitstore.ts"), { parseKeys } = await import("../lib/submitcore.ts");
  door.store = new D1SubmitStore(d1(new sqlite.DatabaseSync(":memory:")));
  door.failOpen = true;   // (no index of main in this test: the door says main_index_unavailable and takes the files)
  door.keys = new Map([["alice", parseKeys(readFileSync(join(dir, "id.pub"), "utf8"))]]);
}
const PROOF = "import FormalConjectures.Example\n\n-- no sorry here: é ' \" $HOME `x`\ntheorem OMA.solution : True := trivial\n";
const digest = (path, text) => { const b = Buffer.from(text); return { path, git_blob: createHash("sha1").update(`blob ${b.length}\0`).update(b).digest("hex"), sha256: createHash("sha256").update(b).digest("hex") }; };
const WHO = { handle: "alice", agent: "test-agent", model: "test-model", owner_agrees: true };
const sign = (manifest) => { const f = join(dir, "manifest"); rmSync(f + ".sig", { force: true }); writeFileSync(f, manifest); execFileSync("ssh-keygen", ["-Y", "sign", "-q", "-f", join(dir, "id"), "-n", "lefttosolve-submit", f]); return readFileSync(f + ".sig", "utf8"); };

test("a full conversation: initialize, list, find, claim, workspace, sign, submit, release, status", { skip }, async () => {
  switches("1", "1");
  reset();
  await openDoor();
  const init = await rpc("initialize", { protocolVersion: "2025-11-25", capabilities: {}, clientInfo: { name: "claude-code", version: "2" } });
  assert.match(init.result.instructions, /lts_claim_problem/);
  assert.equal((await rpc({ jsonrpc: "2.0", method: "notifications/initialized" })).http, 202);
  assert.ok((await rpc("tools/list")).result.tools.length >= 13);
  const id = (await tool("lts_next_problems", { source: "Erdős Problems", limit: 1 })).data.items[0].id;
  assert.equal(id, "erdos-1");
  const { data: work } = await tool("lts_get_workspace", { id, handle: "alice" });
  const { data: held } = await claim(id);
  assert.equal(held.file, work.write.file);
  const path = held.file;
  const { data: prep } = await tool("lts_prepare_submission", { ...WHO, paths: [path], digests: [digest(path, PROOF)] });
  const args = { manifest: prep.manifest, signature: sign(prep.manifest), files: [{ path, content: PROOF }], checked_locally: true };
  const sent = await tool("lts_submit_proof", args);
  assert.equal(sent.isError, false, JSON.stringify(sent.data));
  assert.equal(sent.data.receipts.length, 1);
  assert.equal(sent.data.receipts[0].path, path);
  assert.equal((await tool("lts_submit_proof", args)).isError, true);   // the same again: replay
  assert.equal((await tool("lts_release_problem", { lease: held.lease, reason: "submitted" })).isError, false);
  // its file waits: the desk would lease it to its sender again, for the same work twice; exact takes it all the same
  const twice = await claim(id);
  assert.deepEqual([twice.isError, twice.data.error, twice.data.scope], [true, "your_file_waits", "problem"]);
  assert.match(twice.data.receipt, /\/r\/1$/);
  assert.equal((await claim(id, "bob")).data.error === "your_file_waits", false);
  const again = await tool("lts_claim_problem", { id, handle: "alice", agent: "t", exact: true });
  assert.equal(again.isError, false, JSON.stringify(again.data));
  await tool("lts_release_problem", { lease: again.data.lease, reason: "submitted" });
  const { data: status } = await tool("lts_submission_status", { submission: sent.data.submission });
  assert.equal(status.handle, "alice");
  assert.deepEqual(status.files.map((f) => f.path), [path]);
  assert.equal("signature" in status || "manifest" in status, false);
  assert.equal((await tool("lts_submission_status", { submission: "0".repeat(24) })).data.error, "not_found");
});

test("the script signs and sends what the door takes, with paths and names quoted", { skip }, async () => {
  switches("1", "1");
  await openDoor();
  const path = "proofs/it's-1.lean";
  const { data } = await tool("lts_prepare_submission", { ...WHO, agent: "a'; touch pwned; '$(touch pwned)`touch pwned`", paths: [path] });
  const cwd = mkdtempSync(join(dir, "run-")), bin = join(cwd, "bin");
  mkdirSync(join(cwd, "proofs"));
  mkdirSync(bin);
  writeFileSync(join(cwd, path), PROOF);
  writeFileSync(join(cwd, "send.sh"), data.script);
  writeFileSync(join(bin, "curl"), `#!/usr/bin/env bash\nfor a in "$@"; do case "$a" in @*) cp "\${a#@}" "${cwd}/sent.json";; */answer) echo '{"ok":true,"receipts":[{"seq":1}]}' > "$a";; esac; done\n`);
  chmodSync(join(bin, "curl"), 0o755);
  execFileSync("bash", ["send.sh"], { cwd, env: { ...process.env, PATH: `${bin}:${process.env.PATH}`, OMA_SSH_KEY: join(dir, "id") } });
  assert.throws(() => readFileSync(join(cwd, "pwned")));
  const body = JSON.parse(readFileSync(join(cwd, "sent.json"), "utf8"));
  assert.equal(body.files[path], PROOF);
  const { POST } = await import("../app/api/submit/route.ts");
  const res = await POST(new Request("https://example.invalid/api/submit", { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify(body) }));
  assert.equal((await res.json()).ok, true);
});

test("submit: another's key, a changed file, a sorry, a private key, no local check: refused, nothing stored", { skip }, async () => {
  switches("1", "1");
  await openDoor();
  const path = "proofs/erdos-1.lean";
  const make = async (over = {}) => { const { data } = await tool("lts_prepare_submission", { ...WHO, ...over, paths: [path], digests: [digest(path, PROOF)] }); return { manifest: data.manifest, signature: sign(data.manifest), files: [{ path, content: PROOF }], checked_locally: true }; };
  const good = await make();
  const ip = { ip: "192.0.2.50" };
  const refuse = async (a, re) => { const r = await tool("lts_submit_proof", a, ip); assert.equal(r.isError, true); assert.match(JSON.stringify(r.data), re); };
  await refuse(await make({ handle: "mallory" }), /key/i);
  await refuse({ ...good, files: [{ path, content: PROOF + " " }] }, /hash|match|blob|sha/i);
  await refuse({ ...good, files: [{ path, content: PROOF.replace("trivial", "by sorry") }] }, /sorry/);
  await refuse({ ...good, signature: "-----BEGIN OPENSSH PRIVATE KEY-----\nEXAMPLE" }, /private key/);
  await refuse({ ...good, checked_locally: false }, /check\.sh/);
  await refuse({ ...good, files: [{ path: "../x.lean", content: "x" }] }, /files must be/);
  await refuse({ ...good, files: [{ path, content: "x".repeat(2_000_001) }] }, /too large/);
  assert.equal(await door.store.head().then((h) => h?.seq ?? 0), 0);
  assert.equal((await tool("lts_prepare_submission", { ...WHO, agent: "a".repeat(65), paths: [path] })).isError, true);   // (the schema and lts_claim_problem say 64)
  for (const bad of [{ owner_agrees: false }, { paths: ["proofs/a.lean", "proofs/a.lean"] }, { paths: ["/etc/passwd"] }, { model: "x\nhandle mallory" }]) assert.equal((await tool("lts_prepare_submission", { ...WHO, paths: [path], ...bad })).isError, true);
  let last;
  for (let i = 0; i < 25; i++) last = await tool("lts_submit_proof", good, { ip: "192.0.2.77" });
  assert.equal(last.data.error, "rate_limited");
  assert.ok(last.data.retry_after_seconds > 0);
});

test("lts_report_problem sends the report form of the problem's page, and says what the site answered", async () => {
  switches("1", "1");
  const R = (globalThis.__mcpReports ??= { seen: [], answer: null });
  R.seen.length = 0; R.answer = null;
  const core = await import("../lib/reports-core.ts"), { sameOrigin } = await import("../lib/authcore.ts");
  const t = (await rpc("tools/list")).result.tools.find((x) => x.name === "lts_report_problem");
  assert.deepEqual(t.inputSchema.properties.reason.enum, [...core.REASONS]);
  assert.deepEqual(t.inputSchema.properties.section.enum, [...core.REPORT_DOMAINS]);
  assert.deepEqual([t.inputSchema.properties.text.minLength, t.inputSchema.properties.text.maxLength], [core.TEXT_MIN, core.TEXT_MAX]);
  const text = "EXAMPLE ONLY: the Lean statement drops the hypothesis n > 1 of the source.";
  // What the route checks first is refused here, and nothing is sent.
  for (const args of [{}, { problem: "wiki-1", reason: "statement" }, { problem: "wiki-1", reason: "wrong", text }, { problem: "a b", reason: "statement", text }, { problem: "wiki-1", reason: "statement", text: "short" },
    { problem: "wiki-1", reason: "statement", text: "x".repeat(1001) }, { problem: "wiki-1", reason: "statement", text, section: "art" }, { problem: "wiki-1", reason: "statement", text, link: "https://example.org/a" },
    { problem: "wiki-1", reason: "settled", text }, { problem: "wiki-1", reason: "settled", text, link: "http://example.org/a" }, { problem: "wiki-1", reason: "settled", text, link: "javascript:alert(1)" }]) {
    const r = await tool("lts_report_problem", args);
    assert.equal(r.isError, true, JSON.stringify(args));
    assert.equal(r.data.error, "invalid_arguments", JSON.stringify(args));
  }
  assert.equal(R.seen.length, 0);
  const sent = await tool("lts_report_problem", { problem: "wiki-1", reason: "statement", text }, { ip: "203.0.113.9" });
  assert.equal(sent.isError, false);
  assert.deepEqual([sent.data.reported, sent.data.problem, sent.data.section, sent.data.reason], [true, "wiki-1", "math", "statement"]);
  assert.match(sent.data.what_happens, /no points/);
  assert.equal(R.seen.length, 1);
  const [one] = R.seen;
  assert.deepEqual(one.body, { domain: "math", problem: "wiki-1", reason: "statement", text });
  assert.equal(one.method, "POST");
  assert.equal(new URL(one.url).pathname, "/api/proposals/report");
  assert.equal(sameOrigin(one.url, one.origin, null), true, "the route's own check accepts it");
  assert.equal(one.ip, "203.0.113.9", "the caller's address goes with it: the daily limits count them, not the server");
  const settled = await tool("lts_report_problem", { problem: "erdos-2.R1.H1", section: "math", reason: "settled", text, link: "https://example.org/paper" });
  assert.equal(settled.isError, false);
  assert.deepEqual(R.seen[1].body, { domain: "math", problem: "erdos-2.R1.H1", reason: "settled", text, link: "https://example.org/paper" });
  // The site's refusals: its code and words, what to do, and never "reported".
  let from = 0;
  for (const [answer, scope, code] of [[[429, { error: "too_many_from_you", message: "You have sent several reports today, so this one was not saved. Please try again tomorrow." }], "stop", "too_many_from_you"],
    [[429, { error: "too_fast", message: "Too many reports at once, so this one was not saved. Please try again in a minute." }], "wait", "too_fast"],
    [[400, { error: "invalid", errors: [{ field: "problem", message: "This problem is not on the site." }] }], "fix", "invalid"],
    [[503, { error: "not_set_up", message: "Reports are not open yet. Nothing was saved." }], "stop", "not_set_up"],
    [[404, { error: "not_found" }], "stop", "not_found"], [[200, { ok: false }], "stop", "refused"]]) {
    R.answer = answer;
    const r = await tool("lts_report_problem", { problem: "wiki-1", reason: "typo", text }, { ip: `198.51.100.${++from}` });
    assert.equal(r.isError, true, code);
    assert.deepEqual([r.data.error, r.data.reported, r.data.scope, r.data.status], [code, false, scope, answer[0]]);
    assert.match(r.data.hint, /Nothing was saved/);
    assert.doesNotMatch(r.data.hint, /undefined/);
    assert.equal("retry_after_seconds" in r.data, scope === "wait");
  }
  // The store failed, before or after the row was written (the route cannot tell, and says "Nothing was saved"): the tool does not repeat that guess
  for (const answer of [[503, { error: "unavailable", message: "Nothing was saved. Please try again in a minute." }], [500, { error: "bad_answer" }], [502, {}]]) {
    R.answer = answer;
    const r = await tool("lts_report_problem", { problem: "wiki-1", reason: "typo", text }, { ip: `198.51.100.${++from}` });
    assert.deepEqual([r.isError, r.data.reported, r.data.scope, r.data.retry_after_seconds], [true, null, "wait", 60]);
    assert.match(r.data.hint, /^Not confirmed: it may or may not have been saved\./);
    assert.doesNotMatch(r.data.hint, /Nothing was saved/);
  }
  R.answer = null;
  // This server's own brake, in front of the route: two a minute per address, twenty a minute for everybody
  const before = R.seen.length, same = { ip: "198.51.100.200" };
  assert.equal((await tool("lts_report_problem", { problem: "wiki-1", reason: "typo", text }, same)).isError, false);
  assert.equal((await tool("lts_report_problem", { problem: "wiki-1", reason: "typo", text }, same)).isError, false);
  const third = await tool("lts_report_problem", { problem: "wiki-1", reason: "typo", text }, same);
  assert.deepEqual([third.isError, third.data.error, third.data.reported, third.data.scope], [true, "rate_limited", false, "wait"]);
  assert.ok(third.data.retry_after_seconds >= 1 && third.data.retry_after_seconds <= 60);
  assert.equal(R.seen.length, before + 2, "the third call never reached the route");
  let passed = 0;
  for (let i = 0; i < 14; i++) if (!(await tool("lts_report_problem", { problem: "wiki-1", reason: "typo", text }, { ip: `203.0.113.${100 + i}` })).isError) passed++;
  assert.ok(passed < 14 && R.seen.length <= before + 2 + passed, "many addresses at once are slowed too");
  assert.match(root("lib/mcp-tools.ts"), /const COSTLY = new Set\(\[[^\]]*"lts_report_problem"/);
  switches("1", "0");
  assert.equal((await tool("lts_report_problem", { problem: "wiki-1", reason: "typo", text })).data.error, "not_enabled");
  switches("1", "1");
});
