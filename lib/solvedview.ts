import type { Outcome } from "@/lib/outcome";

/**
 * The smaller answers of GET /api/solved (29 Dec 2026). The whole list is 107,000 rows, 46 MB of JSON (5 MB compressed): 65% of all the site
 * sent from 22 to 28 December, 27.5 MB a time, since most readers do not ask for compression. Without these parameters the answer is
 * the whole list, as before.
 *   view=ids      the ids only, by outcome: 4.5 MB, 0.7 MB compressed
 *   outcome=a,b   the rows (or ids) of those outcomes only
 *   since=<time>  the rows (or ids) dated at or after that time
 * And the ETag, which lets a reader who kept the last answer be told "the same" (304) without the list being read. Client-safe.
 */
export type SolvedView = { ids: boolean; outcomes: ReadonlySet<string> | null; since: number | null };

const OUTCOMES: Outcome[] = ["open", "pending", "misstated", "known", "warmup", "step"];
const TIME = /^\d{4}-\d\d-\d\d(T\d\d:\d\d(:\d\d(\.\d{1,9})?)?(Z|[+-]\d\d:\d\d)?)?$/;

/** The parameters, or what is wrong with them. An empty one, or a view that does not exist, is as none: the whole list. */
export function solvedView(sp: URLSearchParams): SolvedView | { error: string; hint: string } {
  const wanted = (sp.get("outcome") ?? "").split(",").map((s) => s.trim()).filter(Boolean);
  if (wanted.some((o) => !(OUTCOMES as string[]).includes(o))) return { error: "bad_outcome", hint: `outcome takes one or more of ${OUTCOMES.join(", ")}, with commas between them.` };
  // (a "+" that was not escaped in the address arrives as a space: 2026-12-29T10:00:00+00:00)
  const text = (sp.get("since") ?? "").trim().replace(/ (?=\d\d:\d\d$)/, "+");
  const since = !text ? null : TIME.test(text) ? Date.parse(/T.*(Z|[+-]\d\d:\d\d)$/.test(text) || !text.includes("T") ? text : `${text}Z`) : NaN;
  if (Number.isNaN(since)) return { error: "bad_since", hint: "since takes a time such as 2026-12-29T10:00:00Z, or a day such as 2026-12-29 (UTC)." };
  return { ids: sp.get("view") === "ids", outcomes: wanted.length ? new Set(wanted) : null, since };
}

/** Whether a row dated `at` is in an answer from `since` on. One whose date cannot be read is, rather than missed. */
export const isSince = (since: number | null, at: string) => since === null || !(Date.parse(at) < since);

/** What an answer is made from: the site's build (titles, reviews, code), when the two lists it reads were made, and whether it gives its date
 * (asOf, past 5 minutes). Null when one is not known. */
export type SolvedVersion = { solved: number; steps: number; dated: boolean } | null;

/** The same for two answers exactly when they are made from the same things. Weak: Cloudflare compresses the answer on its way, and drops or
 * weakens a strong one then. The address is not in it: an ETag is compared for one address only. */
export function solvedETag(build: string | undefined, v: SolvedVersion): string | null {
  if (!build || !v || !v.solved || !v.steps) return null;
  let h = 2166136261;
  for (let i = 0; i < build.length; i++) h = Math.imul(h ^ build.charCodeAt(i), 16777619) >>> 0;
  return `W/"${h.toString(36)}.${v.solved.toString(36)}.${v.steps.toString(36)}${v.dated ? ".d" : ""}"`;
}

/** Whether If-None-Match names this ETag (compared as weak ones; "*" is not taken). */
export const sameETag = (header: string | null, etag: string | null): boolean =>
  !!header && !!etag && header.split(",").some((t) => t.trim().replace(/^W\//, "") === etag.replace(/^W\//, ""));

/** The JSON text of `{ ...head, ids: { <group>: [...], ... } }`, in pieces of `every` ids. */
export function* jsonIdChunks(head: Record<string, unknown>, groups: ReadonlyMap<string, readonly string[]>, every = 5000): Generator<string> {
  yield `${JSON.stringify({ ...head, ids: {} }).slice(0, -2)}`;
  let first = true;
  for (const [name, ids] of groups) {
    yield `${first ? "" : ","}${JSON.stringify(name)}:[`;
    first = false;
    for (let i = 0; i < ids.length; i += every) yield (i ? "," : "") + JSON.stringify(ids.slice(i, i + every)).slice(1, -1);
    yield "]";
  }
  yield "}}";
}
