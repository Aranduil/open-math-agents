import OMAReductions.R_oeis_a386928_R1_H3_R1_H2_R1_H1_R1

/-!
Bisect H1 band (60, 210] at n = 135.
-/

namespace OMA.R_oeis_a386928_R1_H3_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a386928
open Polynomial WeierstrassCurve.Affine.Point

def H1 : Prop :=
  ∀ n : ℕ, 60 < n → n ≤ 135 → n ≤ 87 → vals.getD (n-29) 0 = 2 →
    Module.rank ℤ (E n).toAffine.Point ≤ 2

def H2 : Prop :=
  ∀ n : ℕ, 135 < n → n ≤ 210 → n ≤ 87 → vals.getD (n-29) 0 = 2 →
    Module.rank ℤ (E n).toAffine.Point ≤ 2

theorem main : H1 → H2 → OMA.R_oeis_a386928_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 135
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a386928_R1_H3_R1_H2_R1_H1_R1_H1_R1
