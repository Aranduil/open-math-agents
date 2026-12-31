import OMAStatements.S_mo_258760_c2

-- Reduction mo-258760-c2.R1 of When two homeomorphic hypersurfaces have homeomorphic tangent cones?
-- Credit: @adavidzh

namespace OMA.R_mo_258760_c2_R1
open OMA.S_mo_258760_c2
open Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (f g : (Fin n → ℂ) → ℂ) (Cf Cg : Set (Fin n → ℂ)), n % 2 = 0 → Hyp f g Cf Cg →
        Nonempty (ContinuousMap.HomotopyEquiv (ProjCone Cf) (ProjCone Cg))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (f g : (Fin n → ℂ) → ℂ) (Cf Cg : Set (Fin n → ℂ)), n % 2 ≠ 0 → Hyp f g Cf Cg →
        Nonempty (ContinuousMap.HomotopyEquiv (ProjCone Cf) (ProjCone Cg))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_258760_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n f g Cf Cg
  by_cases hc : n % 2 = 0
  · exact @h1 n f g Cf Cg hc
  · exact @h2 n f g Cf Cg hc

end OMA.R_mo_258760_c2_R1
