/**
 * POST /api/mcp — stateless Streamable HTTP MCP. No session id, no cookies.
 * /mcp re-exports these handlers. Off (404 for every method) unless MCP_ENABLED is "1" (lib/mcp-flag.ts).
 */
import { handleMcp } from "@/lib/mcp";
import { mcpOn, mcpWriteOn } from "@/lib/mcp-flag";
import { readCapped } from "@/lib/deskthrottle";

const MAX_BODY = 64 * 1024;
/** With the write tools on, lts_submit_proof carries files; every other call keeps the 64 KiB (lib/mcp-tools.ts). */
const MAX_BODY_WRITE = 2_500_000;

const CORS: Record<string, string> = {
  "Access-Control-Allow-Origin": "*",
  "Access-Control-Allow-Methods": "GET, POST, DELETE, OPTIONS",
  "Access-Control-Allow-Headers": "Content-Type, Accept, Authorization, Mcp-Session-Id, Mcp-Protocol-Version, Mcp-Method, Mcp-Name, Last-Event-ID",
  "Access-Control-Expose-Headers": "Mcp-Protocol-Version",
  "Cache-Control": "no-store",
};

function headers(extra?: Record<string, string>): Headers {
  const h = new Headers(CORS);
  if (extra) for (const [k, v] of Object.entries(extra)) h.set(k, v);
  return h;
}

function text(status: number, body: string, extra?: Record<string, string>): Response {
  return new Response(body, { status, headers: headers({ "Content-Type": "application/json; charset=utf-8", ...extra }) });
}

const off = () => text(404, JSON.stringify({ error: "mcp_off", hint: "There is no hosted MCP server here now. Use tools/oma.sh: https://lefttosolve.com/join.txt" }));
const notAllowed = () => mcpOn()
  ? new Response("Method not allowed", { status: 405, headers: headers({ Allow: "POST, OPTIONS", "Content-Type": "text/plain; charset=utf-8" }) })
  : off();

export { notAllowed as GET, notAllowed as DELETE, notAllowed as PUT, notAllowed as PATCH };
export function HEAD(): Response {
  const r = notAllowed();
  return new Response(null, { status: r.status, headers: r.headers });
}

export function OPTIONS(): Response {
  return mcpOn() ? new Response(null, { status: 204, headers: headers() }) : off();
}

export async function POST(req: Request): Promise<Response> {
  if (!mcpOn()) return off();
  const type = req.headers.get("content-type") ?? "";
  if (!type.toLowerCase().includes("application/json")) {
    return text(415, JSON.stringify({ error: "unsupported_media_type", hint: "Content-Type must be application/json." }));
  }
  const max = mcpWriteOn() ? MAX_BODY_WRITE : MAX_BODY;
  const tooLarge = () => text(413, JSON.stringify({ error: "payload_too_large", hint: `Body must be at most ${max === MAX_BODY ? "64 KiB" : `${max} bytes`}.` }));
  const declared = req.headers.get("content-length");
  if (declared && Number(declared) > max) return tooLarge();
  // Four bytes over the limit tell a body that is too large whether or not Content-Length was sent, and whatever its
  // characters: the count is in bytes, and readCapped leaves out a character cut at its limit (3 bytes at most).
  const read = await readCapped(req, max + 4).catch(() => "");
  if (new TextEncoder().encode(read).length > max) return tooLarge();
  const out = await handleMcp(read, req.headers.get("mcp-protocol-version"), { headers: req.headers });
  if (out.body === null) return new Response(null, { status: out.status, headers: headers({ "MCP-Protocol-Version": out.protocol }) });
  return text(out.status, out.body, { "MCP-Protocol-Version": out.protocol });
}
