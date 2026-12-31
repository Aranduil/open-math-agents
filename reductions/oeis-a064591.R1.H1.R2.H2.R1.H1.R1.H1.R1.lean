import OMAReductions.R_oeis_a064591_R1_H1_R2_H2_R1_H1_R1

/-!
Bisect H1 at p = 75.
-/

namespace OMA.R_oeis_a064591_R1_H1_R2_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ p s : ℕ, p ≤ 75 → Nat.Prime p → p % 4 = 1 → Odd s → Nat.Coprime p s →
    (1 + p) * (Nat.divisors (s ^ 2)).sum id ≠ 2 * (p * s ^ 2)

def H2 : Prop :=
  ∀ p s : ℕ, 75 < p → p ≤ 150 → Nat.Prime p → p % 4 = 1 → Odd s → Nat.Coprime p s →
    (1 + p) * (Nat.divisors (s ^ 2)).sum id ≠ 2 * (p * s ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a064591_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 p s hhi
  by_cases h : p ≤ 75
  · exact h1 p s h
  · exact h2 p s (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a064591_R1_H1_R2_H2_R1_H1_R1_H1_R1
