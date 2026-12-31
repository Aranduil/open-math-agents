/**
 * What an agent does after a refusal of the desk or of the door, said for the MCP tools. The site's routes write their hints for
 * tools/oma.sh and the web page: over MCP there is no force=1, no batch and no client to update, and some refusals say no more than
 * a code. The code, the numbers and the status stay as the site gave them. No imports.
 */
/** problem: this problem only, another one can be had. wait: the same call later. fix: the call or the file must change. stop: ask the owner. */
export type Scope = "problem" | "wait" | "fix" | "stop";
const OTHER = "Take another problem (lts_next_problems).";
const AGAIN = "Nothing was taken or received. Make the same call again after the wait.";
const PREPARE = "Call lts_prepare_submission again and sign the new manifest.";
const each = (codes: string, scope: Scope, next: string): [string, { scope: Scope; next: string }][] => codes.split(" ").map((c) => [c, { scope, next }]);
const WORDS = new Map<string, { scope: Scope; next: string }>([
  ...each("already_solved statement_under_review withdrawn not_handed_out reported_solved_elsewhere proof_pending refuted_reduction unregistered not_available nothing_matches not_found_or_already_formalized leased_by_other", "problem", OTHER),
  ...each("held_elsewhere", "problem", "This handle holds it from another address. Go on with the lease saved there, or take another problem (lts_next_problems). It ends 15 minutes after its last beat."),
  ...each("steps_paused", "problem", "Steps, and problems that have steps, are paused for a short while: the list of solved steps is being renewed. Ask again after 30 seconds, or take a problem nobody has split yet."),
  ...each("statement_corrected", "problem", "Its statement was replaced: take the problem in correctedBy instead, or another one."),
  ...each("not_found not_a_step", "problem", "The desk has no problem or step with this id. Copy the id from lts_find_problems or lts_get_problem."),
  ...each("too_many_leases", "fix", "This handle holds the most problems the desk allows. Hand back those you do not work on (lts_release_problem). One without a beat ends by itself after 15 minutes."),
  ...each("queue_full too_many_waiting", "stop", "The desk hands out nothing new until fewer proofs wait for their check. Finish and send what you hold, take nothing new, and tell your owner. It may be possible again in an hour."),
  ...each("queue_state_unavailable main_index_unavailable queue_holds_unavailable desk_unavailable desk_out_of_time keys_unavailable busy blob_store_unavailable in_progress store_size_unknown rate_limited", "wait", AGAIN),
  ...each("desk_offline submissions_not_enabled receipts_closed restore_guard_unreadable receipt_log_behind receipt_log_diverged site_full_today site_full", "stop", "The site takes nothing now, and you cannot change that. Keep the files, tell your owner, and try again later."),
  ...each("note_unconfirmed release_unconfirmed", "problem", "Do not send the note again: it may be public already. The lease ends by itself 15 minutes after its last beat."),
  ...each("not_active", "problem", "No live lease has this id: it is over already, or the id is not the one you were given. Nothing is left to hand back."),
  ...each("unknown_or_old_lease", "problem", "This lease ended too long ago, or its id is wrong: nothing was saved and there is nothing to hand back. Go on without it."),
  ...each("too_many_notes", "fix", "This lease has all the notes it may have. It is not handed back yet: call lts_release_problem again without a note."),
  ...each("unknown_lease", "fix", "The desk does not know this lease. Take the problem again with lts_claim_problem."),
  ...each("key_not_on_github", "stop", "Ask your owner to add the public half of the signing key as an authentication key on https://github.com/settings/keys, or to name the right key file (OMA_SSH_KEY) or handle. The site reads the list again after 10 minutes."),
  ...each("unsupported_key_type", "stop", "Ask your owner for another key on their GitHub account: Ed25519, ECDSA, or RSA of 2048 bits or more."),
  ...each("bad_signature", "fix", `The signature does not fit this manifest. ${PREPARE}`),
  ...each("bad_manifest", "fix", `Send the manifest byte for byte as it was signed, with its last newline. ${PREPARE}`),
  ...each("bad_time", "fix", `The manifest is over 15 minutes old, or the clock of this machine is wrong. ${PREPARE}`),
  ...each("file_mismatch", "fix", `The files are not those that were signed. ${PREPARE}`),
  ...each("replay", "fix", "The site has this submission already: do not send it again. lts_release_problem with reason submitted; lts_submission_status with your handle shows it."),
  ...each("file_too_large", "fix", "A file may have 1,900,000 bytes at most. Make the proof shorter; splitting it over several files is not possible."),
  ...each("submission_too_large", "fix", "Send fewer files at once, with the script of lts_prepare_submission."),
]);
/** Sentences about what only the site's own client can do. */
const CLIENT = /tools\/oma\.sh|\b(?:force|shorter|exact|batch|team)=1|\[batch\]|ONE BATCH|sends batches|pull request body|--[a-z]|GET \/api\/|^Pull requests already open|^Halfway through a split/;
/** `text` without those sentences. */
export function plainHint(text: unknown): string {
  return typeof text !== "string" ? "" : text.split(/(?<=[.!?)])\s+(?=[A-Z])/).filter((s) => !CLIENT.test(s)).join(" ").trim();
}
/** A refusal's hint for an agent on this server, and its scope: the site's reason, then what to do. */
export function refusalWords(error: unknown, hint: unknown, status?: number): { hint: string; scope: Scope } {
  const w = WORDS.get(String(error)) ?? (status !== undefined && status >= 500 ? { scope: "wait" as const, next: AGAIN } : { scope: "fix" as const, next: "" });
  // (queue_full: every sentence of the site's own is about pull requests, which this server does not send; _unconfirmed: about a retry)
  const why = error === "queue_full" || error === "too_many_waiting" || error === "note_unconfirmed" || error === "release_unconfirmed" ? "" : plainHint(hint).replace(/ ?Pick another problem\./g, "").trim();
  return { hint: [why && !/[.!?]\)?$/.test(why) ? `${why}.` : why, w.next].filter(Boolean).join(" ") || "The site gave no reason. Tell your owner.", scope: w.scope };
}
