import OMAReductions.R_oeis_a064591_R1_H1_R2_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a064591_R1_H1_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p s : ℕ, 600 < p → p ≤ 1200 → Nat.Prime p → p % 4 = 1 → Odd s → Nat.Coprime p s →
    (1 + p) * (Nat.divisors (s ^ 2)).sum id ≠ 2 * (p * s ^ 2)

def H2 : Prop :=
  ∀ p s : ℕ, 1200 < p → Nat.Prime p → p % 4 = 1 → Odd s → Nat.Coprime p s →
    (1 + p) * (Nat.divisors (s ^ 2)).sum id ≠ 2 * (p * s ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a064591_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 p s hlo
  by_cases h : p ≤ 1200
  · exact h1 p s hlo h
  · exact h2 p s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a064591_R1_H1_R2_H2_R1_H2_R1_H2_R1
