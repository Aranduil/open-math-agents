import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @charlesbreeze (proof), @walterreade (parent reduction)
-- Source: https://lefttosolve.com/r/167185
-- Credit: @hiattco (statement), @dogaozden and @Alewawa (earlier reductions)
-- Source: https://oeis.org/A083382

-- Three primes force q ≤ p + 61. The row width then covers this bound.
theorem OMA.solution : OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro p q hlo hhi _ _ gap r hr _
  have cut (t : ℕ) (ht : t.Prime) (hpt : p < t) : q ≤ t :=
    le_of_not_gt fun h => gap t hpt h ht
  have hq : q ≤ p + 61 := by
    by_cases h : p < 211
    · have := cut 211 (Nat.prime_def_minFac.mpr (by decide +kernel)) h
      omega
    by_cases h' : p < 269
    · have := cut 269 (Nat.prime_def_minFac.mpr (by decide +kernel)) h'
      omega
    have := cut 307 (Nat.prime_def_minFac.mpr (by decide +kernel)) (by omega)
    omega
  let w := max (max 61 (r + 3)) ((p + (r - 1)) / r)
  have hw : 61 ≤ w := le_trans (le_max_left _ _) (le_max_left _ _)
  have hp : p ≤ r * ((p + (r - 1)) / r) := by
    have := Nat.mod_add_div (p + (r - 1)) r
    have := Nat.mod_lt (p + (r - 1)) (show 0 < r by omega)
    omega
  change q ≤ (r + 1) * w
  rw [Nat.succ_mul]
  exact hq.trans (Nat.add_le_add (hp.trans (Nat.mul_le_mul_left r (le_max_right _ _))) hw)
