import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H1_R1
import Mathlib

open private OMA.R_mo_191889_R3_H3_R1.compositeIndex
  from OMAReductions.R_mo_191889_R3_H3_R1

namespace OMA.R_mo_191889_R3_H3_R1_H3_R1_H1_R1_H2_R1

def H1 : Prop := ∀ i : ℕ, 459459 ≤ i → i < 793919 → OMA.R_mo_191889_R3_H3_R1.compositeIndex i = true

def H2 : Prop := ∀ i : ℕ, 793919 ≤ i → i < 1128378 → OMA.R_mo_191889_R3_H3_R1.compositeIndex i = true

def H3 : Prop := ∀ i : ℕ, 1128378 ≤ i → i < 1462838 → OMA.R_mo_191889_R3_H3_R1.compositeIndex i = true

def H4 : Prop := ∀ i : ℕ, 1462838 ≤ i → i < 1797297 → OMA.R_mo_191889_R3_H3_R1.compositeIndex i = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R3_H3_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 i lo hi
  by_cases p0 : i < 793919
  · exact h1 i (by omega) p0
  by_cases p1 : i < 1128378
  · exact h2 i (by omega) p1
  by_cases p2 : i < 1462838
  · exact h3 i (by omega) p2
  exact h4 i (by omega) hi

end OMA.R_mo_191889_R3_H3_R1_H3_R1_H1_R1_H2_R1
