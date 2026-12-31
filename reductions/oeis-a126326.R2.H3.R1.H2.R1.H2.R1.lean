import OMAReductions.R_oeis_a126326_R2_H3_R1_H2_R1

/-!
Refine H2 at n = 1264.
-/

namespace OMA.R_oeis_a126326_R2_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a126326
open PowerSeries

def H1 : Prop :=
  ∀ n : ℕ, 632 < n → n ≤ 1264 → Odd n →
    (a n : ℤ) = 2 * a (n - 2) + 4 * a (n - 4) - 2 * a (n - 6)

def H2 : Prop :=
  ∀ n : ℕ, 1264 < n → Odd n →
    (a n : ℤ) = 2 * a (n - 2) + 4 * a (n - 4) - 2 * a (n - 6)

theorem main : H1 → H2 → OMA.R_oeis_a126326_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1264
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a126326_R2_H3_R1_H2_R1_H2_R1
