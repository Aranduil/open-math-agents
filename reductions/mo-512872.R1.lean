import OMAStatements.S_mo_512872

-- Reduction mo-512872.R1 of Must 2-term dilogarithms have maximum degree 3 minimal polynomials?
-- Credit: @adavidzh

namespace OMA.R_mo_512872_R1
open OMA.S_mo_512872

/-- First half. -/
def H1 : Prop :=
  ∀ (x z : ℝ) (m : ℤ), x < 0 → 2 < m →
    x ∈ Set.Ioo 0 1 → z ∈ Set.Ioo 0 1 →
    IsAlgebraic ℚ x → IsAlgebraic ℚ z →
    algebraicUnit x → algebraicUnit z → rogersArray x z m →
    (∃ c : ℚ, (m : ℝ) * rogers x + rogers z = (c : ℝ) * (Real.pi ^ 2 / 6)) →
    let K := IntermediateField.adjoin ℚ ({x, z} : Set ℝ)
    Module.finrank ℚ K = 3 ∧ Nonempty ((K ≃ₐ[ℚ] K) ≃* Multiplicative (ZMod 3))

/-- Second half. -/
def H2 : Prop :=
  ∀ (x z : ℝ) (m : ℤ), ¬ (x < 0) → 2 < m →
    x ∈ Set.Ioo 0 1 → z ∈ Set.Ioo 0 1 →
    IsAlgebraic ℚ x → IsAlgebraic ℚ z →
    algebraicUnit x → algebraicUnit z → rogersArray x z m →
    (∃ c : ℚ, (m : ℝ) * rogers x + rogers z = (c : ℝ) * (Real.pi ^ 2 / 6)) →
    let K := IntermediateField.adjoin ℚ ({x, z} : Set ℝ)
    Module.finrank ℚ K = 3 ∧ Nonempty ((K ≃ₐ[ℚ] K) ≃* Multiplicative (ZMod 3))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_512872.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro x z m
  by_cases hc : x < 0
  · exact @h1 x z m hc
  · exact @h2 x z m hc

end OMA.R_mo_512872_R1
