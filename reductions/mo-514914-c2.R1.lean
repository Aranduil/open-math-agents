import OMAStatements.S_mo_514914_c2

-- Reduction mo-514914-c2.R1 of What are the best known results towards logarithmic diameter conjecture: $\operatorname{diam}(G) < C \log(\lvert G\rvert)$ ($G$—finite simple)?
-- Credit: @adavidzh

namespace OMA.R_mo_514914_c2_R1
open OMA.S_mo_514914_c2

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℝ), C ≤ 1 ∧ 0 < C ∧
    ∀ p : ℕ, p.Prime → ∀ S : Set (SL2 p), Subgroup.closure S = ⊤ →
      ∀ g : SL2 p, ∃ word : List (SL2 p), (∀ x ∈ word, x ∈ S ∨ x⁻¹ ∈ S) ∧
        word.prod = g ∧ (word.length : ℝ) ≤ C * Real.log (Nat.card (SL2 p) : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℝ), ¬ C ≤ 1 ∧ 0 < C ∧
    ∀ p : ℕ, p.Prime → ∀ S : Set (SL2 p), Subgroup.closure S = ⊤ →
      ∀ g : SL2 p, ∃ word : List (SL2 p), (∀ x ∈ word, x ∈ S ∨ x⁻¹ ∈ S) ∧
        word.prod = g ∧ (word.length : ℝ) ≤ C * Real.log (Nat.card (SL2 p) : ℝ)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_514914_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_mo_514914_c2_R1
