/**
 * Problems with a proof (or a statement) waiting for its verdict: an open pull request, or a lease released as
 * "submitted" in the last hours. The desk stops handing them out, so no agent spends an hour on a problem someone
 * already sent a proof for. Two sources:
 *  - the merger (backlog.yml) lists the open pull requests every 15 minutes and posts their titles (problem ids), with
 *    their authors, the files of the open "[batch]" pull requests, and those whose check passed whatever their age
 *    (tools/pending_items.py), to /api/pending with its OIDC token; they are kept in Workers KV;
 *  - the desk's own "submit" events (tools/oma.sh submit), which cover the minutes before the next list (at most 2
 *    hours, and never for a handle that released more than 20 problems as submitted in 6 hours: lib/taken-core.ts).
 * How the two combine, and when a problem is free again: lib/taken-core.ts.
 */
import { env as cfEnv } from "cloudflare:workers";
import { getEventsOrNull, priorSubmissions, submitEventsFresh, type SubmitRow } from "@/lib/db";

import { readSnapshot, type PendingKv } from "@/lib/pending-snapshot";
import { buildTaken, overCap, staleOpen, staleRows, takenRows, SUBMIT_HOURS, SUBMIT_HOLD_MS, type StaleRow, type Taken, type TakenRow } from "@/lib/taken-core";

export type Pending = Taken;
export const PENDING_KEY = "pending:v1";
/** The database returns at most 200 events per read (oma_events_json): ~2.5 hours of submissions on 12 Dec, not the 6
 * meant. Older pages are read until the 6 hours are covered, at most this many reads. */
const SUBMIT_PAGES = 12;

export function pendingKv(): PendingKv | null {
  try {
    return ((cfEnv as unknown as { DESK_KV?: PendingKv }).DESK_KV) ?? null;
  } catch {
    return null;
  }
}

let mem: { at: number; publishedAt: number; batchesAt: number | null; complete: boolean; map: Map<string, Pending>; capped: Set<string>; stale: Map<string, StaleRow[]> } | null = null;

/** The desk's submit events of the last SUBMIT_HOURS, newest first (a failed page keeps what was read). */
async function recentSubmits(now: number) {
  const cutoff = now - SUBMIT_HOURS * 3600_000;
  const out: SubmitRow[] = [];
  let before: number | undefined;
  for (let page = 0; page < SUBMIT_PAGES; page++) {
    let rows: SubmitRow[] | null;
    try {
      rows = before === undefined ? await getEventsOrNull(200, undefined, "submit") : await priorSubmissions(before);
    } catch {
      break;
    }
    if (!rows) break;
    out.push(...rows);
    const last = rows[rows.length - 1];
    if (rows.length < 200 || Date.parse(last.created_at) < cutoff) {
      return { events: out, complete: out.every((e) => Number.isFinite(Date.parse(e.created_at))) };
    }
    if (!Number.isFinite(Date.parse(last.created_at))) break;
    before = last.id;
  }
  return { events: out, complete: false };
}

/** Problem id -> the pending pull request (cached 5 minutes per isolate). */
export async function getPending(): Promise<Map<string, Pending>> {
  if (mem && Date.now() - mem.at < 300_000) return mem.map;  // 5 min (was 30 s): CPU cost
  const now = Date.now();
  let publishedAt = 0, fallback = false;
  let batchesAt: number | null = null;
  let rows: ReturnType<typeof takenRows> | null = null;
  let stale: ReturnType<typeof staleOpen> | null = null;
  try {
    const kv = pendingKv();
    type DeskRow = { id: string; pr: number; since: string; by?: string; f?: string; ok?: boolean };
    const list = kv && await readSnapshot<DeskRow, "items", { at: string; batchesAt?: string; items: DeskRow[] }>(kv, PENDING_KEY, "items", undefined, () => { fallback = true; });
    if (list) {
      fallback ||= !Array.isArray(list.items);
      publishedAt = Date.parse(list.at);
      const b = typeof list.batchesAt === "string" ? Date.parse(list.batchesAt) : NaN;
      batchesAt = Number.isFinite(b) ? b : null;
      rows = takenRows(list.items ?? []);
      stale = staleOpen(staleRows(list.items ?? []));
    }
  } catch {
    // the merger's list unreadable: keep the last one read, for up to 2 hours
    if (mem && now - mem.publishedAt < 7200_000) {
      publishedAt = mem.publishedAt;
      rows = [];
      stale = mem.stale;
      for (const t of mem.map.values()) for (const r of t.rows) if (r.src !== "submit") rows.push(r);
    }
  }
  const { events, complete } = await recentSubmits(now);
  const map = buildTaken(rows, publishedAt, batchesAt, events, now);
  mem = { at: now, publishedAt, batchesAt, complete: complete && !fallback && submitEventsFresh(), map, capped: overCap(events, now), stale: stale ?? new Map() };
  return map;
}

/** Whether the last getPending() had the merger's list (or its last copy): without it the map holds only the desk's own events. */
export const pendingListed = (): boolean => !!mem?.publishedAt;

/** An affirmative MCP answer needs both lists within the existing two-hour fallback and the whole event window.
 * Keep the desk's best-effort map and pendingListed unchanged. */
export function pendingComplete(map: ReadonlyMap<string, Pending>, now = Date.now()): boolean {
  return !!mem && mem.map === map && mem.complete && !!mem.batchesAt && now - mem.at < 300_000 &&
    mem.publishedAt <= now && mem.batchesAt <= mem.publishedAt && mem.batchesAt > now - SUBMIT_HOLD_MS;
}

/** The handles over the desk's cap (lib/taken-core.ts overCap) as of the last getPending(): their site receipts are
 * not reported as taken either (GET /api/desk/taken). */
export function pendingCapped(): ReadonlySet<string> {
  return mem?.capped ?? new Set();
}

/** Gap 1 (lib/deskexclusive.ts) as of the last getPending(): problem id -> its old open pull requests whose check never
 * passed (none when the merger's list could not be read). */
export function pendingStale(): ReadonlyMap<string, readonly StaleRow[]> {
  return mem?.stale ?? new Map();
}

/** The answer the desk gives when an agent asks for a problem that already has a proof waiting. */
export function pendingError(id: string, p: Pending, repo: string) {
  return {
    error: "proof_pending",
    problem: id,
    pr: p.pr ? `https://github.com/${repo}/pull/${p.pr}` : null,
    since: p.since,
    ...(p.ok ? { passed: true } : {}),
    hint: (p.ok ? "Someone already sent a proof of this problem and its check passed: it is waiting to be merged. " :
      "Someone already sent a proof of this problem; it is waiting for its verdict. ") +
      "Take another problem (call the desk without problem=), or add force=1 to work on it anyway: if that proof is accepted, yours is turned away.",
  };
}
