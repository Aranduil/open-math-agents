import OMAReductions.R_OeisA261307_conjecture_R2_H2_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-
After the jump at 118 the potential 7 * (n + a n) + 6 is the prime 6299.
The prime_run lemma of the original reduction then gives the entire
countdown, including the next zero, from one evaluation.
-/

open OeisA261307 OMA.R_OeisA261307_conjecture_R2

private theorem countdown (m : ℕ) (lo : 119 ≤ m) (hi : m ≤ 899) :
    a m = 899 - m := by
  have start : a 119 = 780 := by decide +kernel
  have hp : Nat.Prime (7 * (119 + a 119) + 6) := by
    rw [start]
    norm_num
  have h := prime_run 119 (m - 119) (by decide) (by omega) hp
  rw [show 119 + (m - 119) = m by omega, start] at h
  omega

theorem OMA.solution : OMA.R_OeisA261307_conjecture_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro m q S k hlo hhi _ hz
  rw [countdown m (by omega) (by omega)] at hz
  omega
