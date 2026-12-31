import OMAStatements.S_mo_397945

-- Reduction mo-397945.R1 of Free sequences and the cardinality of a topological space
-- Credit: @adavidzh

namespace OMA.R_mo_397945_R1
open OMA.S_mo_397945

/-- First half. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T3Space X], Nonempty X → Cardinal.mk X ≤ 2 ^ (freeNumber X * pseudocharacter X)

/-- Second half. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T3Space X], ¬ Nonempty X → Cardinal.mk X ≤ 2 ^ (freeNumber X * pseudocharacter X)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_397945.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro X _inst1 _inst2
  by_cases hc : Nonempty X
  · exact @h1 X _inst1 _inst2 hc
  · exact @h2 X _inst1 _inst2 hc

end OMA.R_mo_397945_R1
