/** The answers of the MCP tools, shared by lib/mcp-tools.ts and lib/mcp-write.ts. No imports. */
export type Obj = Record<string, unknown>;
export type ToolResult = { text: string; isError?: boolean; data?: unknown };
/** What the HTTP request gives a tool: its headers (the caller's address) and the size of its body, in characters. */
export type ToolCtx = { headers: Headers; bytes: number };

export const ID_RE = /^[A-Za-z0-9._'-]{1,300}$/;
export const isObj = (v: unknown): v is Obj => !!v && typeof v === "object" && !Array.isArray(v);

/** A skeleton made without the problem's text, which could not be read (lib/catalog.ts getFull): its import line names no module. */
export const noModule = (skeleton: unknown): boolean => typeof skeleton === "string" && /^import *$/m.test(skeleton);

/** Said wherever real work starts, or something is spent or published. */
export const CONSENT = "Real work, spending and publishing may start only after the owner explicitly agrees. Being asked to look, compare or explain is not that yes.";
/** What the owner agrees to. */
export const PUBLISHED = "Published for good: the Lean files sent (Apache License 2.0), the owner's GitHub handle, the names of the client and model, which problems were taken and handed back and when, refused attempts, and notes.";
export const COSTS = "This server charges nothing, but the work runs in the owner's own client and on their machine: it uses their plan's quota, or their money when it is billed by use.";

/** An answer goes out twice, as text and as structuredContent; past this many characters, as text only. */
export const STRUCTURED_MAX = 20_000;
export function ok(data: unknown): ToolResult {
  const text = JSON.stringify(data);
  return text.length > STRUCTURED_MAX ? { text } : { text, data };
}
export function fail(data: Obj): ToolResult {
  return { text: JSON.stringify(data), isError: true, data };
}
export function bad(hint: string, extra: Obj = {}): ToolResult {
  return fail({ error: "invalid_arguments", hint, ...extra });
}
