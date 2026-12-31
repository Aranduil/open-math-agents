import OMAReductions.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_variants_general_modulus_R2_H1_R1_H1_R1

/-!
Refine H2 at q = 300.
-/

namespace OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_variants_general_modulus_R2_H1_R1_H1_R1_H2_R1

open Filter Topology

def H1 : Prop :=
  ∀ q a b : ℕ, 150 < q → q ≤ 300 → q ≤ 300 → 3 ≤ q → a.Coprime q → b.Coprime q →
    IsSquare (a : ZMod q) → ¬ IsSquare (b : ZMod q) →
    ∃ δ : ℝ, Set.HasLogDensity {n : ℕ | n.primeCountingMod q a < n.primeCountingMod q b} δ

def H2 : Prop :=
  ∀ q a b : ℕ, 300 < q → q ≤ 300 → 3 ≤ q → a.Coprime q → b.Coprime q →
    IsSquare (a : ZMod q) → ¬ IsSquare (b : ZMod q) →
    ∃ δ : ℝ, Set.HasLogDensity {n : ℕ | n.primeCountingMod q a < n.primeCountingMod q b} δ

theorem main : H1 → H2 → OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_variants_general_modulus_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 q a b hlo
  by_cases h : q ≤ 300
  · exact h1 q a b hlo h
  · exact h2 q a b (Nat.lt_of_not_ge h)

end OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_variants_general_modulus_R2_H1_R1_H1_R1_H2_R1
