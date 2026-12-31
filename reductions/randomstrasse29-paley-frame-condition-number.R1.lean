import OMAStatements.S_randomstrasse29_paley_frame_condition_number

-- Reduction randomstrasse29-paley-frame-condition-number.R1 of Uniform condition numbers beyond the square-root scale for the Paley frame
-- Credit: @adavidzh

namespace OMA.R_randomstrasse29_paley_frame_condition_number_R1
open OMA.S_randomstrasse29_paley_frame_condition_number

/-- First half. -/
def H1 : Prop :=
  ∃ (ε : ℝ), ε ≤ 1 ∧ 0 < ε ∧ ε < 1 / 2 ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∃ P : ℕ, ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime], p % 4 = 1 →
        ∀ T : Finset (Option (ZMod p)), T.card = ⌊(p : ℝ) ^ (1 / 2 + ε)⌋₊ →
          ∃ hA : ((paleyGram p).submatrix ((↑) : T → Option (ZMod p)) (↑)).PosDef,
            ∀ i j, hA.isHermitian.eigenvalues i ≤ K ^ 2 * hA.isHermitian.eigenvalues j

/-- Second half. -/
def H2 : Prop :=
  ∃ (ε : ℝ), ¬ ε ≤ 1 ∧ 0 < ε ∧ ε < 1 / 2 ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∃ P : ℕ, ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime], p % 4 = 1 →
        ∀ T : Finset (Option (ZMod p)), T.card = ⌊(p : ℝ) ^ (1 / 2 + ε)⌋₊ →
          ∃ hA : ((paleyGram p).submatrix ((↑) : T → Option (ZMod p)) (↑)).PosDef,
            ∀ i j, hA.isHermitian.eigenvalues i ≤ K ^ 2 * hA.isHermitian.eigenvalues j

theorem main : H1 → H2 →
    type_of% @OMA.S_randomstrasse29_paley_frame_condition_number.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨ε, _hc, hrest⟩
  exact ⟨ε, hrest⟩

end OMA.R_randomstrasse29_paley_frame_condition_number_R1
