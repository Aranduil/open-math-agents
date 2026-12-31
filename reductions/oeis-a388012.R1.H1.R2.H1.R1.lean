import OMAReductions.R_oeis_a388012_R1_H1_R2

-- Reduction oeis-a388012.R1.H1.R2.H1.R1 of step oeis-a388012.R1.H1.R2.H1
-- Credit: @Gonhog-Creator

/-!
Case split at b = 1 of the Diophantine non-equality
sigma(u^2) (13^(2b+1) - 1) =/= 180 * 13^(2b-1) u^2 in the
odd-abundant-number analysis of OEIS A388012. The b = 1 case
collapses the powers of 13 to the fixed identity
61 * sigma(u^2) =/= 65 * u^2 - the most constrained instance
(u^2 / gcd forces u^2 / g = 61). H2 keeps all b >= 2.
-/

namespace OMA.R_oeis_a388012_R1_H1_R2_H1_R1

open ArithmeticFunction
open OMA.R_oeis_a388012_R1 (sigma_mul_le sigma_five sigma_nine)

/-- The b = 1 case: 61 * sigma(u^2) =/= 65 * u^2. -/
def H1 : Prop := ∀ (u : ℕ), Odd u → ¬ 3 ∣ u → ¬ 5 ∣ u → ¬ 13 ∣ u →
  (∀ p : ℕ, p.Prime → p ∣ u → 17 ≤ p) →
  (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ u ∧ q ∣ u ∧ p ≠ q) →
  sigma 1 (u ^ 2) * (13 ^ (2 * 1 + 1) - 1) ≠ 180 * 13 ^ (2 * 1 - 1) * u ^ 2

/-- All exponents b >= 2. -/
def H2 : Prop := ∀ (u b : ℕ), 2 ≤ b → Odd u → ¬ 3 ∣ u → ¬ 5 ∣ u → ¬ 13 ∣ u →
  (∀ p : ℕ, p.Prime → p ∣ u → 17 ≤ p) →
  (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ u ∧ q ∣ u ∧ p ≠ q) →
  sigma 1 (u ^ 2) * (13 ^ (2 * b + 1) - 1) ≠ 180 * 13 ^ (2 * b - 1) * u ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a388012_R1_H1_R2.H1 := by
  intro h1 h2 u b hb hodd h3 h5 h13 h17 h2p
  by_cases hb1 : b = 1
  · subst hb1
    exact h1 u hodd h3 h5 h13 h17 h2p
  · exact h2 u b (by omega) hodd h3 h5 h13 h17 h2p

end OMA.R_oeis_a388012_R1_H1_R2_H1_R1
