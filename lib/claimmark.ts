/**
 * The one-time mark of a claim made through the MCP server (lib/mcp-write.ts), at the end of the agent's name. The desk writes the
 * event of a claim, with that name, in the transaction that makes the lease, and writes none when it hands a live lease back: only
 * the call that finds its own mark made the lease. Never shown. No imports.
 */
const MARK = / mcp-[0-9a-f]{12}$/;
/** The name to claim with (the desk keeps 64 characters of it), and its mark. */
export function markedAgent(agent: string): { name: string; mark: string } {
  const mark = ` mcp-${[...crypto.getRandomValues(new Uint8Array(6))].map((x) => x.toString(16).padStart(2, "0")).join("")}`;
  return { name: agent.slice(0, 64 - mark.length) + mark, mark };
}
/** An agent's name as people see it. */
export const plainAgent = <T extends string | null | undefined>(s: T): T => (typeof s === "string" ? s.replace(MARK, "") as T : s);
