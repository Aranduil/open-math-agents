/**
 * How old the desk's solved list may be before NO step at all is handed out (app/api/desk/next, the MCP's takeable: null).
 * 5 minutes unless the Worker variable DESK_LIST_LATE_MINUTES says otherwise: a whole number of minutes from 5 to 720;
 * anything else, or nothing, is 5 minutes, and the desk is then exactly as on 30 Dec 2026.
 * What does NOT move with it: from 5 minutes on (lib/deskclosed.ts LATE_MS) every whole problem still gets its last
 * reads before a claim, and a split one is not handed out. Between 5 minutes and this limit only steps change: one is
 * handed out when the reads of lib/deskclosed.ts stepFresh, made at the claim, all allow it; what cannot be read is refused.
 * Owner, 31 Dec 2026: 480 while the list is renewed only every few hours (its renewal runs out of memory). Back to
 * 5 minutes (remove the variable) once the list is renewed in time again.
 */
export function lateMs(): number {
  let raw: unknown;
  try { raw = process.env.DESK_LIST_LATE_MINUTES; } catch { raw = undefined; }
  const n = typeof raw === "string" && /^[1-9][0-9]{0,2}$/.test(raw) ? Number(raw) : 5;
  return (n >= 5 && n <= 720 ? n : 5) * 60_000;
}

/** Whether a list made at `at` (a time in ms, or an ISO date) is too old for a step. Nothing: not late. A date that cannot be read: late. */
export function tooLate(at: unknown): boolean {
  if (at === null || at === undefined || at === false || at === 0 || at === "") return false;
  const t = typeof at === "number" ? at : typeof at === "string" ? Date.parse(at) : NaN;
  return !Number.isFinite(t) || Date.now() - t >= lateMs();
}
