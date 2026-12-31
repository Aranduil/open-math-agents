import OMAReductions.R_OeisA261307_conjecture_R2_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @julianibarz (early_zeros, restart_value, unit_run, positive_step and prime_run)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/72063439923c4ee81c3b4d775ffff94db0f7865e/reductions/OeisA261307.conjecture.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/72063439923c4ee81c3b4d775ffff94db0f7865e/reductions/OeisA261307.conjecture.R2.H2.R1.H1.R1.H1.R1.lean
-- Credit: The Formal Conjectures Authors (statement and sequence)
-- Source: https://oeis.org/A261307

open OeisA261307 OMA.R_OeisA261307_conjecture_R2

-- After a gcd of 13 the potential becomes the prime 6299.
-- The entire interval up to the next zero is then a countdown.
private theorem countdown119 (m : ℕ) (lo : 119 ≤ m) (hi : m ≤ 899) :
    a m = 899 - m := by
  have h114 : a 114 = 797 := restart_value 113 (by decide) early_zeros.1
  have h118 : a 118 = 793 := by
    have h := unit_run 114 4 (by decide) (by omega) (by
      rw [h114]
      intro x hx hx'
      have : 794 ≤ x := by omega
      interval_cases x <;> rfl)
    rw [h114] at h
    exact h
  have h119 : a 119 = 780 := by
    have h := positive_step 118 (by decide) (by omega)
    rw [h118] at h
    exact h
  have hp : Nat.Prime (7 * (119 + a 119) + 6) := by
    rw [h119]
    norm_num
  have h := prime_run 119 (m - 119) (by decide) (by omega) hp
  rw [show 119 + (m - 119) = m by omega, h119] at h
  omega

theorem OMA.solution : OMA.R_OeisA261307_conjecture_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro m q S k hlo hhi _ hz
  exfalso
  have h := countdown119 m (by omega) (by omega)
  omega
