import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @charlesbreeze (proof), @walterreade (parent reduction)
-- Source: https://lefttosolve.com/r/167185
-- Credit: @hiattco (statement), @dogaozden and @Alewawa (earlier reductions)
-- Source: https://oeis.org/A083382

-- The prime 151 caps q even without a lower bound on the gap.
theorem OMA.solution : OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro p q hp _ _ hgap r hr _
  have hq : q ≤ 151 := le_of_not_gt fun h =>
    hgap 151 (by omega) h (by decide)
  have hmax : 61 ≤ max (max 61 (r + 3)) ((p + (r - 1)) / r) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  exact le_trans (show q ≤ 3 * 61 by omega) (Nat.mul_le_mul (by omega) hmax)
