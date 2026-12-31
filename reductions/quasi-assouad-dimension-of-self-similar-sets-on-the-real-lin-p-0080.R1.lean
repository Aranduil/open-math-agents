import OMAStatements.S_quasi_assouad_dimension_of_self_similar_sets_on_the_real_lin_p_0080

-- Reduction quasi-assouad-dimension-of-self-similar-sets-on-the-real-lin-p-0080.R1 of Quasi-Assouad dimension of self-similar sets on the real line
-- Credit: @adavidzh

namespace OMA.R_quasi_assouad_dimension_of_self_similar_sets_on_the_real_lin_p_0080_R1
open OMA.S_quasi_assouad_dimension_of_self_similar_sets_on_the_real_lin_p_0080

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 1 ≤ m → ∀ a b : Fin m → ℝ, (∀ i, 0 < |a i| ∧ |a i| < 1) →
    ∀ K : Set ℝ, IsCompact K → K.Nonempty → K = ⋃ i, (fun x => a i * x + b i) '' K →
      ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x ∈ K, ∀ r R : ℝ, 0 < r → r ≤ R ^ (1 + δ) →
        R ^ (1 + δ) < R → R < 1 →
          (N r (K ∩ Set.Icc (x - R) (x + R)) : ℝ) ≤ C * (R / r) ^ ((dimH K).toReal + ε)

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 1 ≤ m → ∀ a b : Fin m → ℝ, (∀ i, 0 < |a i| ∧ |a i| < 1) →
    ∀ K : Set ℝ, IsCompact K → K.Nonempty → K = ⋃ i, (fun x => a i * x + b i) '' K →
      ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x ∈ K, ∀ r R : ℝ, 0 < r → r ≤ R ^ (1 + δ) →
        R ^ (1 + δ) < R → R < 1 →
          (N r (K ∩ Set.Icc (x - R) (x + R)) : ℝ) ≤ C * (R / r) ^ ((dimH K).toReal + ε)

theorem main : H1 → H2 →
    type_of% @OMA.S_quasi_assouad_dimension_of_self_similar_sets_on_the_real_lin_p_0080.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_quasi_assouad_dimension_of_self_similar_sets_on_the_real_lin_p_0080_R1
