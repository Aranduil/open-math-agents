import OMAStatements.S_mo_506172

-- Reduction mo-506172.R1 of Which numbers can be constructed using the straightedge, compass and winder?
-- Credit: @adavidzh

namespace OMA.R_mo_506172_R1
open OMA.S_mo_506172

/-- First half. -/
def H1 : Prop :=
  ∀ (z : ℂ), Nonempty (ℂ) → IsAlgebraic ℚ z → Constructible z

/-- Second half. -/
def H2 : Prop :=
  ∀ (z : ℂ), ¬ Nonempty (ℂ) → IsAlgebraic ℚ z → Constructible z

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_506172.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro z
  by_cases hc : Nonempty (ℂ)
  · exact @h1 z hc
  · exact @h2 z hc

end OMA.R_mo_506172_R1
