import OMAReductions.R_oeis_a201251_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a201251_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a201251

def H1 : Prop :=
  ∀ p q : ℕ, 600 < p → p ≤ 1200 → IsSeptStart p → IsSeptStart q → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ IsSeptStart r) → 88799 ≤ q →
    50 * (q - p) < Nat.log 3 q ^ 8

def H2 : Prop :=
  ∀ p q : ℕ, 1200 < p → IsSeptStart p → IsSeptStart q → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ IsSeptStart r) → 88799 ≤ q →
    50 * (q - p) < Nat.log 3 q ^ 8

theorem main : H1 → H2 → OMA.R_oeis_a201251_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p q hlo
  by_cases h : p ≤ 1200
  · exact h1 p q hlo h
  · exact h2 p q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a201251_R1_H2_R1_H1_R1_H2_R1_H2_R1
