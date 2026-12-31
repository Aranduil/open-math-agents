import OMAReductions.R_oeis_a110464_R1_H1_R1_H1_R1

/-!
Bisect H1 at p = 75.
-/

namespace OMA.R_oeis_a110464_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 75 → p.Prime → q.Prime → Odd p → Odd q → p ≠ q → ∀ a b : ℕ, ∀ t : ℝ, 0 < t →
    (p : ℝ) ^ t = (ArithmeticFunction.sigma 1 (p ^ (a + 1)) : ℝ) /
      (ArithmeticFunction.sigma 1 (p ^ a) : ℝ) →
    (q : ℝ) ^ t ≠ (ArithmeticFunction.sigma 1 (q ^ (b + 1)) : ℝ) /
      (ArithmeticFunction.sigma 1 (q ^ b) : ℝ)

def H2 : Prop :=
  ∀ p q : ℕ, 75 < p → p ≤ 150 → p.Prime → q.Prime → Odd p → Odd q → p ≠ q → ∀ a b : ℕ, ∀ t : ℝ, 0 < t →
    (p : ℝ) ^ t = (ArithmeticFunction.sigma 1 (p ^ (a + 1)) : ℝ) /
      (ArithmeticFunction.sigma 1 (p ^ a) : ℝ) →
    (q : ℝ) ^ t ≠ (ArithmeticFunction.sigma 1 (q ^ (b + 1)) : ℝ) /
      (ArithmeticFunction.sigma 1 (q ^ b) : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a110464_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 p q hhi
  by_cases h : p ≤ 75
  · exact h1 p q h
  · exact h2 p q (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a110464_R1_H1_R1_H1_R1_H1_R1
