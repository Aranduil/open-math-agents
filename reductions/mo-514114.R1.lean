import OMAStatements.S_mo_514114

-- Reduction mo-514114.R1 of Existence of any genuine noncongruence modular cusp form satisfying Deligne bound
-- Credit: @adavidzh

namespace OMA.R_mo_514114_R1
open OMA.S_mo_514114

/-- First half. -/
def H1 : Prop :=
  ∃ (k : ℤ), k ≤ 1 ∧ ∃ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)), Γ.FiniteIndex ∧ ¬ CongruenceSubgroup.IsCongruenceSubgroup Γ ∧
      ∃ f : CuspForm (realImage Γ) k,
        (∀ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ),
          CongruenceSubgroup.IsCongruenceSubgroup Δ →
          ∀ g : ModularForm (realImage Δ) k, ∃ z : UpperHalfPlane, f z ≠ g z) ∧
        (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
          ‖(UpperHalfPlane.qExpansion (realImage Γ).strictWidthInfty
            (fun z => f z)).coeff n‖ ≤ C * (n : ℝ) ^ (((k : ℝ) - 1 + ε) / 2))

/-- Second half. -/
def H2 : Prop :=
  ∃ (k : ℤ), ¬ k ≤ 1 ∧ ∃ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)), Γ.FiniteIndex ∧ ¬ CongruenceSubgroup.IsCongruenceSubgroup Γ ∧
      ∃ f : CuspForm (realImage Γ) k,
        (∀ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ),
          CongruenceSubgroup.IsCongruenceSubgroup Δ →
          ∀ g : ModularForm (realImage Δ) k, ∃ z : UpperHalfPlane, f z ≠ g z) ∧
        (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
          ‖(UpperHalfPlane.qExpansion (realImage Γ).strictWidthInfty
            (fun z => f z)).coeff n‖ ≤ C * (n : ℝ) ^ (((k : ℝ) - 1 + ε) / 2))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_514114.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨k, _hc, hrest⟩
  exact ⟨k, hrest⟩

end OMA.R_mo_514114_R1
