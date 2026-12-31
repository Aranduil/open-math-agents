import OMAStatements.S_mo_290274

-- Reduction mo-290274.R1 of Intermediate subgroups between $H(\mathbb{Z})$ and $H(\mathbb{Z}[\sqrt{2}])$, for anisotropic form of $SL_2$
-- Credit: @adavidzh

namespace OMA.R_mo_290274_R1
open OMA.S_mo_290274
open scoped Quaternion

/-- First half. -/
def H1 : Prop :=
  ∀ (a b : ℚ), Nonempty (ℚ) → a ≠ 0 → b ≠ 0 → (0 < a ∨ 0 < b) →
      (∀ q : ℍ[ℚ,a,b], q ≠ 0 → q * star q ≠ 0) →
      ∀ (O : Subalgebra ℤ ℍ[ℚ,a,b]) [Module.Finite ℤ O],
        Submodule.span ℚ (O : Set ℍ[ℚ,a,b]) = ⊤ →
        let G₀ := normOneUnits (O.map (baseChange a b))
        let G₁ := normOneUnits (extendedOrder a b O)
        ¬ ∃ Γ, G₀ ≤ Γ ∧ Γ ≤ G₁ ∧ G₀.relIndex Γ = 0 ∧ Γ.relIndex G₁ = 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (a b : ℚ), ¬ Nonempty (ℚ) → a ≠ 0 → b ≠ 0 → (0 < a ∨ 0 < b) →
      (∀ q : ℍ[ℚ,a,b], q ≠ 0 → q * star q ≠ 0) →
      ∀ (O : Subalgebra ℤ ℍ[ℚ,a,b]) [Module.Finite ℤ O],
        Submodule.span ℚ (O : Set ℍ[ℚ,a,b]) = ⊤ →
        let G₀ := normOneUnits (O.map (baseChange a b))
        let G₁ := normOneUnits (extendedOrder a b O)
        ¬ ∃ Γ, G₀ ≤ Γ ∧ Γ ≤ G₁ ∧ G₀.relIndex Γ = 0 ∧ Γ.relIndex G₁ = 0

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_290274.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a b
  by_cases hc : Nonempty (ℚ)
  · exact @h1 a b hc
  · exact @h2 a b hc

end OMA.R_mo_290274_R1
