import OMAStatements.S_oeis_a252503

-- Reduction oeis-a252503.R1 of A252503: Smallest prime p such that Phi_n(p) is also prime, where Phi is the cyclotomic polynomial, or 0 if no such p exists.
-- Credit: @adavidzh

namespace OMA.R_oeis_a252503_R1
open OMA.S_oeis_a252503

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → (∀ k : ℕ, 5 < k → n ≠ 2 ^ k) →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
        (Polynomial.cyclotomic n ℤ).eval (p : ℤ) = (q : ℤ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → (∀ k : ℕ, 5 < k → n ≠ 2 ^ k) →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
        (Polynomial.cyclotomic n ℤ).eval (p : ℤ) = (q : ℤ)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a252503.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a252503_R1
