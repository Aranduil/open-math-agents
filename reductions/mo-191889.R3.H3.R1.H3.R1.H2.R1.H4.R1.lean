import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H2_R1
import Mathlib

open private OMA.R_mo_191889_R3_H3_R1.compositeIndex
  from OMAReductions.R_mo_191889_R3_H3_R1

namespace OMA.R_mo_191889_R3_H3_R1_H3_R1_H2_R1_H4_R1

def H1 : Prop := ∀ i : ℕ, 5476351 ≤ i → i < 5810811 → OMA.R_mo_191889_R3_H3_R1.compositeIndex i = true

def H2 : Prop := ∀ i : ℕ, 5810811 ≤ i → i < 6145270 → OMA.R_mo_191889_R3_H3_R1.compositeIndex i = true

def H3 : Prop := ∀ i : ℕ, 6145270 ≤ i → i < 6479730 → OMA.R_mo_191889_R3_H3_R1.compositeIndex i = true

def H4 : Prop := ∀ i : ℕ, 6479730 ≤ i → i < 6814189 → OMA.R_mo_191889_R3_H3_R1.compositeIndex i = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R3_H3_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 i lo hi
  by_cases p0 : i < 5810811
  · exact h1 i (by omega) p0
  by_cases p1 : i < 6145270
  · exact h2 i (by omega) p1
  by_cases p2 : i < 6479730
  · exact h3 i (by omega) p2
  exact h4 i (by omega) hi

end OMA.R_mo_191889_R3_H3_R1_H3_R1_H2_R1_H4_R1
