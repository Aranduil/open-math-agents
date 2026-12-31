// The desk's lease routes answer programs and this site's own pages (lib/desk.ts guarded, { lease: true }): their answers
// carry no Access-Control-Allow-Origin, and a request made by a page of another site gets 403 before anything is read.
// The public reads (board, reviews, bundle, taken) stay open to every page.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { runInNewContext } from "node:vm";
import ts from "typescript";

const read = (path) => readFileSync(new URL("../" + path, import.meta.url), "utf8");
function load(path, imports) {
  const exports = {};
  runInNewContext(ts.transpile(read(path), { module: ts.ModuleKind.CommonJS, target: ts.ScriptTarget.ES2022 }), {
    exports, process: { env: {} }, URL, Request, Response, Headers, TextEncoder, TextDecoder, setTimeout, clearTimeout,
    console: { ...console, error: () => {} }, require: (name) => imports[name] ?? {},
  });
  return exports;
}
const desk = load("lib/desk.ts", { "next/server": { NextResponse: Response }, "@/lib/deskthrottle": { Throttle: class {} } });

const SITE = "https://desk.example";
const LEASE = "00000000-0000-4000-8000-000000000001";
const ask = (method, headers = {}, path = `/api/desk/x?lease=${LEASE}`) => new Request(SITE + path, { method, headers });
const OTHER = [
  { origin: "https://other.example" },
  { origin: "null" },
  { origin: "http://desk.example" },
  { "sec-fetch-site": "cross-site", "sec-fetch-mode": "no-cors", "sec-fetch-dest": "image" },
];
const OWN = [
  {},                                                              // curl, tools/oma.sh, Python
  { "sec-fetch-mode": "cors" },                                    // Node's fetch
  { origin: SITE, "sec-fetch-site": "same-origin" },               // this site's pages
  { "sec-fetch-site": "none", "sec-fetch-dest": "document" },      // an address typed in a browser
  { "sec-fetch-site": "cross-site", "sec-fetch-dest": "document" }, // a link opened in a tab
];
const open = (r) => r.headers.get("access-control-allow-origin");

test("a lease route answers programs and this site's pages, without a CORS header", async () => {
  let calls = 0;
  const h = desk.guarded(async () => { calls++; return desk.json({ lease: LEASE }); }, { lease: true });
  for (const headers of OWN) for (const method of ["GET", "POST"]) {
    const r = await h(ask(method, headers));
    assert.equal(r.status, 200, JSON.stringify(headers));
    assert.equal(open(r), null);
    assert.equal((await r.json()).lease, LEASE);
  }
  assert.equal(calls, OWN.length * 2);
});

test("a lease route refuses a page of another site before its handler runs", async () => {
  let calls = 0;
  const h = desk.guarded(async () => { calls++; return desk.json({ lease: LEASE }); }, { lease: true });
  for (const headers of OTHER) for (const method of ["GET", "POST"]) {
    const r = await h(ask(method, headers));
    assert.equal(r.status, 403, JSON.stringify(headers));
    assert.equal(open(r), null);
    assert.equal((await r.json()).error, "other_site");
  }
  assert.equal(calls, 0);
});

test("a lease route that fails still answers 503, without a CORS header", async () => {
  const r = await desk.guarded(async () => { throw new Error("down"); }, { lease: true })(ask("POST"));
  assert.equal(r.status, 503);
  assert.equal(r.headers.get("retry-after"), "60");
  assert.equal(open(r), null);
});

test("every other guarded route is unchanged: open to every page", async () => {
  const ok = desk.guarded(async () => desk.json({ ok: true })), ko = desk.guarded(async () => { throw new Error("down"); });
  for (const headers of [...OWN, ...OTHER]) {
    assert.equal((await ok(ask("GET", headers))).status, 200);
    assert.equal(open(await ok(ask("GET", headers))), "*");
    assert.equal(open(await ko(ask("GET", headers))), "*");
  }
});

// The real routes: without a usable lease or handle they stop at their own first check (400), so nothing else is needed.
const ROUTES = { next: ["GET", "POST"], beat: ["GET", "POST"], note: ["POST"], release: ["POST"], board: ["POST"], review: ["POST"], telemetry: ["POST"] };
for (const [name, methods] of Object.entries(ROUTES)) {
  test(`/api/desk/${name}: programs reach the route, pages of other sites do not`, async () => {
    const touched = [];
    const db = new Proxy({}, { get: (_, k) => (...a) => { touched.push(String(k)); return a.length ? null : false; } });
    const route = load(`app/api/desk/${name}/route.ts`, {
      "@/lib/desk": { ...desk, bioLimit: async () => null }, "@/lib/deskoffline": { OFFLINE_LEASE: /^offline-/ }, "@/lib/db": db,
      "@/lib/flags": { BIOLOGY_ENABLED: false }, "@/lib/deskonmain": { DeskUnknown: class extends Error {}, deskFailOpen: () => false },
      "@/content/impact.json": { default: { groups: [] } }, "@/content/event.json": { default: {} },
      "@/lib/deskholds": { queueBudget: () => ({}) }, "@/lib/deskthrottle": {},
    });
    for (const method of methods) {
      const path = `/api/desk/${name}?lease=bad&handle=-`;
      touched.length = 0;
      for (const headers of OTHER) {
        const r = await route[method](ask(method, headers, path));
        assert.equal(r.status, 403, `${method} ${JSON.stringify(headers)}`);
        assert.equal(open(r), null);
      }
      assert.deepEqual(touched, [], "nothing read or written");
      for (const headers of OWN) {
        const r = await route[method](ask(method, headers, path));
        assert.equal(r.status, 400, `${method} ${JSON.stringify(headers)}`);
        assert.match((await r.json()).error, /^bad_(lease|handle)$/);
        assert.equal(open(r), null);
      }
    }
  });
}

test("the public reads stay open; the calls from another origin that need a preflight get no permission", async () => {
  assert.match(read("app/api/desk/board/route.ts"), /^export const GET = guarded\(get\);$/m);
  assert.match(read("app/api/desk/review/route.ts"), /^export const GET = guarded\(get\);$/m);
  assert.match(read("app/api/desk/bundle/route.ts"), /^export const GET = guarded\(get\);$/m);
  assert.equal(open(desk.postOptions()), null);
});
