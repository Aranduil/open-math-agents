import OMAReductions.R_oeis_a217729_R1
import Mathlib

/-!
# Splitting the even orbit lengths at 1000

Source: https://oeis.org/A217729

Step `oeis-a217729.R1.H1` asks that the trajectory of `40` under Collatz's map `f` does not return
to `40` after `k` steps, for even `k > 256` within the growth envelope. The range `256 < k < 1000` is a
finite kernel computation of the orbit, which does not need the envelope hypotheses. It is proved
in this file as `H1_holds`. The tail `k ≥ 1000` is the open part `H2`.
-/

namespace OMA.R_oeis_a217729_R1_H1_R1

open OMA.S_oeis_a217729 (f)
open scoped BigOperators

/-- The finite range `256 < k < 1000`. -/
def H1 : Prop := ∀ k : ℕ, 256 < k → k < 1000 → k % 2 = 0 →
    (∏ i ∈ Finset.range k, if (f^[i]) 40 % 3 = 0 then 16 else 31) ≤ 24^k →
    24^k ≤ (∏ i ∈ Finset.range k, if (f^[i]) 40 % 3 = 0 then 16 else 33) →
    (f^[k]) 40 ≠ 40

/-- The tail `k ≥ 1000`. -/
def H2 : Prop := ∀ k : ℕ, 1000 ≤ k → k % 2 = 0 →
    (∏ i ∈ Finset.range k, if (f^[i]) 40 % 3 = 0 then 16 else 31) ≤ 24^k →
    24^k ≤ (∏ i ∈ Finset.range k, if (f^[i]) 40 % 3 = 0 then 16 else 33) →
    (f^[k]) 40 ≠ 40

/-- The kernel orbit table. -/
lemma table : ∀ k < 743, (f^[k + 257]) 40 ≠ 40 := by
  set_option maxRecDepth 100000 in decide +kernel

theorem H1_holds : H1 := by
  intro k h1 h2 _ _ _
  have t := table (k - 257) (by omega)
  rwa [show k - 257 + 257 = k by omega] at t

theorem main : H1 → H2 → OMA.R_oeis_a217729_R1.H1 := by
  intro h1 h2 k hk hp lo hi
  by_cases hlt : k < 1000
  · exact h1 k hk hlt hp lo hi
  · exact h2 k (by omega) hp lo hi

end OMA.R_oeis_a217729_R1_H1_R1