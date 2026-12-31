import OMAStatements.S_mo_471302_five

-- Reduction mo-471302-five.R1 of Five-in-a-row on the infinite square grid: forced win from any non-terminal finite position
-- Credit: @adavidzh

namespace OMA.R_mo_471302_five_R1
open OMA.S_mo_471302_five

/-- First half. -/
def H1 : Prop :=
  ∀ (opening : Opening) (first : Bool), Nonempty (Opening) → Disjoint (opening false) (opening true) →
      (∀ player : Bool, ¬ HasLine 5 (opening player : Set Cell)) →
      ∃ player : Bool, CanForceWin 5 opening first player

/-- Second half. -/
def H2 : Prop :=
  ∀ (opening : Opening) (first : Bool), ¬ Nonempty (Opening) → Disjoint (opening false) (opening true) →
      (∀ player : Bool, ¬ HasLine 5 (opening player : Set Cell)) →
      ∃ player : Bool, CanForceWin 5 opening first player

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_471302_five.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro opening first
  by_cases hc : Nonempty (Opening)
  · exact @h1 opening first hc
  · exact @h2 opening first hc

end OMA.R_mo_471302_five_R1
