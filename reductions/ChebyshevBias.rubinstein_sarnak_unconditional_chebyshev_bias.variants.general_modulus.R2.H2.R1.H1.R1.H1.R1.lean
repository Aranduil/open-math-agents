import OMAReductions.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_variants_general_modulus_R2_H2_R1_H1_R1

/-!
Bisect H1 at q = 75.
-/

namespace OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_variants_general_modulus_R2_H2_R1_H1_R1_H1_R1

open Filter Topology

def H1 : Prop :=
  ∀ q a b : ℕ, q ≤ 75 → 3 ≤ q → a.Coprime q → b.Coprime q →
    IsSquare (a : ZMod q) → ¬ IsSquare (b : ZMod q) →
    ∃ c : ℝ, 1 / 2 < c ∧ ∀ᶠ n : ℕ in atTop,
      c ≤ (∑ k ∈ (Finset.Iic n).filter
        (fun k : ℕ => k.primeCountingMod q a < k.primeCountingMod q b), (k : ℝ)⁻¹) / Real.log n

def H2 : Prop :=
  ∀ q a b : ℕ, 75 < q → q ≤ 150 → 3 ≤ q → a.Coprime q → b.Coprime q →
    IsSquare (a : ZMod q) → ¬ IsSquare (b : ZMod q) →
    ∃ c : ℝ, 1 / 2 < c ∧ ∀ᶠ n : ℕ in atTop,
      c ≤ (∑ k ∈ (Finset.Iic n).filter
        (fun k : ℕ => k.primeCountingMod q a < k.primeCountingMod q b), (k : ℝ)⁻¹) / Real.log n

theorem main : H1 → H2 → OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_variants_general_modulus_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 q a b hhi
  by_cases h : q ≤ 75
  · exact h1 q a b h
  · exact h2 q a b (Nat.lt_of_not_ge h) hhi

end OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_variants_general_modulus_R2_H2_R1_H1_R1_H1_R1
