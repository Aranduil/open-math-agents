import OMAStatements.S_oeis_a241605_c2

-- Reduction oeis-a241605-c2.R1 of A241605: a(n) = |{0 < k < sqrt(prime(n))*log(prime(n)) : k is not only a quadratic nonresidue modulo prime(n) but also a Fibonacci number}|
-- Credit: @adavidzh

namespace OMA.R_oeis_a241605_c2_R1
open OMA.S_oeis_a241605_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (c : ℝ), c < 0 → Real.logb 2 Real.goldenRatio < c →
    ∃ C : ℝ, ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
      ∃ i : ℕ, ¬ IsSquare ((Nat.fib i : ℕ) : ZMod p) ∧ (Nat.fib i : ℝ) ≤ C * (p : ℝ) ^ c

/-- Second half. -/
def H2 : Prop :=
  ∀ (c : ℝ), ¬ (c < 0) → Real.logb 2 Real.goldenRatio < c →
    ∃ C : ℝ, ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
      ∃ i : ℕ, ¬ IsSquare ((Nat.fib i : ℕ) : ZMod p) ∧ (Nat.fib i : ℝ) ≤ C * (p : ℝ) ^ c

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a241605_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro c
  by_cases hc : c < 0
  · exact @h1 c hc
  · exact @h2 c hc

end OMA.R_oeis_a241605_c2_R1
