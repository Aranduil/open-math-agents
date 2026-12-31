import OMAStatements.S_g_msa_sum_of_pairs_below_two

-- Reduction g-msa-sum-of-pairs-below-two.R1 of Breaking two for sum-of-pairs multiple sequence alignment
-- Credit: @adavidzh

namespace OMA.R_g_msa_sum_of_pairs_below_two_R1
open OMA.S_g_msa_sum_of_pairs_below_two

/-- First half. -/
def H1 : Prop :=
  ∃ (q : ℕ), q % 2 = 0 ∧ ∃ (g : List Bool → List Bool), 1 ≤ q ∧ PolyTimeFun g ∧
      ∀ (σ : ℕ) (d : Fin (σ + 1) → Fin (σ + 1) → ℕ) (S : List (List ℕ)),
        IsMetric d → (∀ s ∈ S, ∀ a ∈ s, a < σ) →
        ∃ A, g (encodeInput d S) = encodeAlignment A ∧ IsAlignment S A ∧
          ∀ A', IsAlignment S A' → q * spCost d A ≤ (2 * q - 1) * spCost d A'

/-- Second half. -/
def H2 : Prop :=
  ∃ (q : ℕ), q % 2 ≠ 0 ∧ ∃ (g : List Bool → List Bool), 1 ≤ q ∧ PolyTimeFun g ∧
      ∀ (σ : ℕ) (d : Fin (σ + 1) → Fin (σ + 1) → ℕ) (S : List (List ℕ)),
        IsMetric d → (∀ s ∈ S, ∀ a ∈ s, a < σ) →
        ∃ A, g (encodeInput d S) = encodeAlignment A ∧ IsAlignment S A ∧
          ∀ A', IsAlignment S A' → q * spCost d A ≤ (2 * q - 1) * spCost d A'

theorem main : H1 → H2 →
    type_of% @OMA.S_g_msa_sum_of_pairs_below_two.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨q, _hc, hrest⟩
  exact ⟨q, hrest⟩

end OMA.R_g_msa_sum_of_pairs_below_two_R1
