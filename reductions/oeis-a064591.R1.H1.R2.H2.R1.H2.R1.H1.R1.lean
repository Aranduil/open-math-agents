import OMAReductions.R_oeis_a064591_R1_H1_R2_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_oeis_a064591_R1_H1_R2_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p s : ℕ, 300 < p → p ≤ 450 → Nat.Prime p → p % 4 = 1 → Odd s → Nat.Coprime p s →
    (1 + p) * (Nat.divisors (s ^ 2)).sum id ≠ 2 * (p * s ^ 2)

def H2 : Prop :=
  ∀ p s : ℕ, 450 < p → p ≤ 600 → Nat.Prime p → p % 4 = 1 → Odd s → Nat.Coprime p s →
    (1 + p) * (Nat.divisors (s ^ 2)).sum id ≠ 2 * (p * s ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a064591_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 p s hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p s hlo h
  · exact h2 p s (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a064591_R1_H1_R2_H2_R1_H2_R1_H1_R1
