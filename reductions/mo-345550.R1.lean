import OMAStatements.S_mo_345550

-- Reduction mo-345550.R1 of Subgroups of torsion-free hyperbolic groups versus subgroups of hyperbolic groups
-- Credit: @adavidzh

namespace OMA.R_mo_345550_R1
open OMA.S_mo_345550

/-- First half. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], Nonempty G → Group.IsFinitelyPresented G → TorsionFree G →
      (∃ (H : Type) (_ : Group H), WordHyperbolic H ∧
        ∃ f : G →* H, Function.Injective f) →
      ∃ (K : Type) (_ : Group K), WordHyperbolic K ∧ TorsionFree K ∧
        ∃ f : G →* K, Function.Injective f

/-- Second half. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], ¬ Nonempty G → Group.IsFinitelyPresented G → TorsionFree G →
      (∃ (H : Type) (_ : Group H), WordHyperbolic H ∧
        ∃ f : G →* H, Function.Injective f) →
      ∃ (K : Type) (_ : Group K), WordHyperbolic K ∧ TorsionFree K ∧
        ∃ f : G →* K, Function.Injective f

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_345550.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G _inst1
  by_cases hc : Nonempty G
  · exact @h1 G _inst1 hc
  · exact @h2 G _inst1 hc

end OMA.R_mo_345550_R1
