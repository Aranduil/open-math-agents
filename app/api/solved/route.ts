import { NextResponse } from "next/server";
import { getSolvedForPage, getSolvedWholeKept, getStepRows, solvedAsOf, solvedVersion, type Solved } from "@/lib/db";
import { getProblem, settledEntry, variantState } from "@/lib/catalog";
import { parseStep, stepTitles } from "@/lib/steps";
import { outcomeOf, outcomeCounts, variantNote } from "@/lib/outcome";
import { jsonListChunks, streamJson } from "@/lib/solvedjson";
import { isSince, jsonIdChunks, sameETag, solvedETag, solvedView } from "@/lib/solvedview";

// Streamed as the client reads (below). Without this, vinext reads a GET answer that carries a cacheable Cache-Control
// (s-maxage) up to 16 MB into memory before sending a byte (its cache-admission capture), which would undo the stream.
// The Cache-Control below is kept as written: vinext leaves a route's own cache headers in place.
export const dynamic = "force-dynamic";

const H = { "Cache-Control": "public, s-maxage=60", "Vercel-CDN-Cache-Control": "max-age=60", "Access-Control-Allow-Origin": "*" };
/** One for each build of the site: the titles and the reviews are in it. */
const BUILD = process.env.__VINEXT_BUILD_ID;

/** Without parameters, every solution of record. view=ids, outcome= and since= give less of it (lib/solvedview.ts). */
export async function GET(req: Request) {
  const view = solvedView(new URL(req.url).searchParams);
  if ("error" in view) return NextResponse.json(view, { status: 400, headers: { "Cache-Control": "no-store", "Access-Control-Allow-Origin": "*" } });
  // The reader's copy is still the answer: said from the dates of the two lists, without reading them.
  const theirs = req.headers.get("if-none-match");
  // (the parameters are in it: one file for the ETags of two addresses must not give "the same" for the other one)
  const build = BUILD && BUILD + new URL(req.url).search;
  if (theirs) {
    const now = solvedETag(build, await solvedVersion().catch(() => null));
    if (now && sameETag(theirs, now)) return new Response(null, { status: 304, headers: { ...H, ETag: now } });
  }
  // (24 Dec 2026: the last list, with its date when it is over 5 minutes old, rather than the whole ledger built for one request)
  const less = view.ids || view.outcomes !== null || view.since !== null;
  const [read, steps] = await Promise.all([less ? getSolvedWholeKept() : getSolvedForPage(), getStepRows()]);
  const all = read ?? [];
  // (a list that cannot be read in full: the smaller answers never leave a proof out for it, nor say "nothing is solved")
  if (less && !all.length) {
    return NextResponse.json({ error: "temporarily_unavailable", hint: "Retry in a minute." }, { status: 503, headers: { "Retry-After": "60", "Cache-Control": "no-store", "Access-Control-Allow-Origin": "*" } });
  }
  const version = await solvedVersion({ rows: all, steps });
  // (one look at the clock: the date below and the ETag say the same)
  const at = version ? (version.dated ? version.solved : null) : solvedAsOf(all);
  const etag = solvedETag(build, version), headers = etag ? { ...H, ETag: etag } : H;
  const known = stepTitles(steps);
  // A step the database has not registered (its reduction's credit was lost) is still a step: its id says so.
  const stepOf = (id: string) => known.get(id) ?? (getProblem(id) ? undefined : parseStep(id) ?? undefined);
  const outcome = (id: string) => outcomeOf(stepOf(id) ? "step" : getProblem(id)?.kind, id);
  const rows = view.outcomes || view.since !== null
    ? all.filter((r) => isSince(view.since, r.created_at) && (!view.outcomes || view.outcomes.has(outcome(r.problem_id)))) : all;
  // Count before streaming without keeping a second list of kinds and another of IDs.
  const byOutcome = outcomeCounts([]);
  const groups = new Map<string, string[]>();
  rows.forEach(({ problem_id: id }) => {
    const o = outcome(id);
    byOutcome[o]++;
    if (!view.ids) return;
    const group = groups.get(o);
    if (group) group.push(id);
    else groups.set(o, [id]);
  });
  if (view.ids) return streamJson(jsonIdChunks({ ...(at ? { asOf: new Date(at).toISOString() } : {}), count: rows.length, byOutcome }, groups), headers);
  const head = {
    creditPolicy: "Solver of record = the GitHub account that authored the merged pull request (the owner of the agent). Agent and model are recorded as declared in the pull request.",
    outcomes: "open = an open problem solved (a new result); known = a result already proved in the literature, now formalized in Lean; warmup = an exercise; step = one hypothesis of a reduction",
    ...(at ? { asOf: new Date(at).toISOString() } : {}),
    count: rows.length,
    byOutcome,
  };
  // The upstream state of variants (variantOf note) comes from memory (lib/catalog.ts variantState), not from D1.
  const entry = (r: Solved) => {
    const id = r.problem_id, p = getProblem(id), step = stepOf(id);
    const title = p ? p.title : step ? `Step H${step.k} of ${getProblem(step.parent)?.title ?? step.parent}` : settledEntry(id)?.title ?? id;
    return {
      ...r, title, step: Boolean(step), pr_url: r.pr_url.replace(/#closed$/, ""),
      outcome: step ? "step" : outcomeOf(p?.kind, id), variantOf: p ? variantNote(p.id, p.title, variantState(p.id)) : null,
    };
  };
  // Written as the client reads, a few hundred rows at a time (lib/solvedjson.ts): the whole list as one object, one
  // string and one byte array made the Worker exceed its 128 MB (Error 1102) on every request, 12 Dec. Same bytes.
  return streamJson(jsonListChunks(head, "solved", rows, entry), headers);
}
