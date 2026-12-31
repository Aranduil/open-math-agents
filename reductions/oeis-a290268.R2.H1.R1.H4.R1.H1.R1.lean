import OMAReductions.R_oeis_a290268_R2_H1_R1_H4_R1

/-!
Bisect H1 at D = 150.
-/

namespace OMA.R_oeis_a290268_R2_H1_R1_H4_R1_H1_R1

open Polynomial Finset

def H1 : Prop :=
  ∀ D q : ℕ, D ≤ 150 → 10 ≤ D →
    2*(D-1) * max (max 3200 (2*D))
      (Nat.clog 2 ((∏ k ∈ Ico (D-1) (2*(D-1)),
        (∏ j ∈ range k, (X + C (j+1) : Polynomial ℕ)).coeff (D-1))^3)) ≤ q →
    (∏ i ∈ range (2*D+q+1), (C (2*(D:ℚ)) + X - C (i:ℚ))).coeff D ≠ 0

def H2 : Prop :=
  ∀ D q : ℕ, 150 < D → D ≤ 300 → 10 ≤ D →
    2*(D-1) * max (max 3200 (2*D))
      (Nat.clog 2 ((∏ k ∈ Ico (D-1) (2*(D-1)),
        (∏ j ∈ range k, (X + C (j+1) : Polynomial ℕ)).coeff (D-1))^3)) ≤ q →
    (∏ i ∈ range (2*D+q+1), (C (2*(D:ℚ)) + X - C (i:ℚ))).coeff D ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a290268_R2_H1_R1_H4_R1.H1 := by
  intro h1 h2 D q hhi
  by_cases h : D ≤ 150
  · exact h1 D q h
  · exact h2 D q (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a290268_R2_H1_R1_H4_R1_H1_R1
