/**
 * The limit of the MCP tools that cost the most (lib/mcp-tools.ts COSTLY), per address and minute: they do the work of
 * /api/problems/<id> and /api/search inside this Worker, where the limits of those addresses (worker/entry.ts PROBLEM_RL, PAGE_RL)
 * do not see them. Counted by the binding MCP_COSTLY_RL (cloudflare.config.ts). No binding, no address or an error: no limit.
 */
import { clientIpOf } from "@/lib/deskthrottle";
import { addressKey } from "@/lib/addresskey";

type Limiter = { limit(o: { key: string }): Promise<{ success: boolean }> };
export async function overCostly(headers: Headers): Promise<boolean> {
  const ip = clientIpOf(headers);
  if (!ip) return false;
  try {
    const { env } = await import("cloudflare:workers");   // (here: the unit tests run without a Worker)
    const limiter = (env as unknown as { MCP_COSTLY_RL?: Limiter }).MCP_COSTLY_RL;
    return !!limiter && !(await limiter.limit({ key: addressKey(ip) })).success;
  } catch {
    return false;
  }
}
