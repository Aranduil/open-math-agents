import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H3_R1
import Mathlib

open private OMA.R_mo_191889_R3_H3_R1.compositeIndex
  from OMAReductions.R_mo_191889_R3_H3_R1

namespace OMA.R_mo_191889_R3_H3_R1_H3_R1_H3_R1_H4_R1

def H1 : Prop := ∀ i : ℕ, 7817568 ≤ i → i < 8152027 → OMA.R_mo_191889_R3_H3_R1.compositeIndex i = true

def H2 : Prop := ∀ i : ℕ, 8152027 ≤ i → i < 8486486 → OMA.R_mo_191889_R3_H3_R1.compositeIndex i = true

def H3 : Prop := ∀ i : ℕ, 8486486 ≤ i → i < 8820946 → OMA.R_mo_191889_R3_H3_R1.compositeIndex i = true

def H4 : Prop := ∀ i : ℕ, 8820946 ≤ i → i < 9155405 → OMA.R_mo_191889_R3_H3_R1.compositeIndex i = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R3_H3_R1_H3_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 i lo hi
  by_cases p0 : i < 8152027
  · exact h1 i (by omega) p0
  by_cases p1 : i < 8486486
  · exact h2 i (by omega) p1
  by_cases p2 : i < 8820946
  · exact h3 i (by omega) p2
  exact h4 i (by omega) hi

end OMA.R_mo_191889_R3_H3_R1_H3_R1_H3_R1_H4_R1
