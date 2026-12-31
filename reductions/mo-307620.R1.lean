import OMAStatements.S_mo_307620

-- Reduction mo-307620.R1 of Weak Leopoldt Conjecture for the Split Prime $\mathbb{Z}_p$-extension
-- Credit: @adavidzh

namespace OMA.R_mo_307620_R1
open OMA.S_mo_307620
open NumberField

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (F : Type) [Field F] [NumberField F] [Algebra K F], p % 2 = 0 → Module.finrank ℚ K = 2 → IsTotallyComplex K → SplitsCompletely p F →
      ∀ β : Ideal (𝓞 F), β.IsPrime → (p : 𝓞 F) ∈ β →
      ∀ Kn : ℕ → IntermediateField K (AlgebraicClosure F),
        IsZpTowerUnramifiedOutside p K (β.under (𝓞 K)) Kn →
        ∃ C : ℕ, ∀ n : ℕ,
          leopoldtDefect p
            ↥((IsScalarTower.toAlgHom K F (AlgebraicClosure F)).fieldRange ⊔ Kn n) ≤ C

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (F : Type) [Field F] [NumberField F] [Algebra K F], p % 2 ≠ 0 → Module.finrank ℚ K = 2 → IsTotallyComplex K → SplitsCompletely p F →
      ∀ β : Ideal (𝓞 F), β.IsPrime → (p : 𝓞 F) ∈ β →
      ∀ Kn : ℕ → IntermediateField K (AlgebraicClosure F),
        IsZpTowerUnramifiedOutside p K (β.under (𝓞 K)) Kn →
        ∃ C : ℕ, ∀ n : ℕ,
          leopoldtDefect p
            ↥((IsScalarTower.toAlgHom K F (AlgebraicClosure F)).fieldRange ⊔ Kn n) ≤ C

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_307620.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p _inst1 K _inst3 _inst4 F _inst6 _inst7 _inst8
  by_cases hc : p % 2 = 0
  · exact @h1 p _inst1 K _inst3 _inst4 F _inst6 _inst7 _inst8 hc
  · exact @h2 p _inst1 K _inst3 _inst4 F _inst6 _inst7 _inst8 hc

end OMA.R_mo_307620_R1
