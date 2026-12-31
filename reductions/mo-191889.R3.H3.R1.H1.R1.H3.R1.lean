import OMAReductions.R_mo_191889_R3_H3_R1_H1_R1
import Mathlib

open private OMA.R_mo_191889_R3_H3_R1.boxIndex
  from OMAReductions.R_mo_191889_R3_H3_R1

namespace OMA.R_mo_191889_R3_H3_R1_H1_R1_H3_R1

def H1 : Prop := ∀ i : ℕ, 4798 ≤ i → i < 5924 → OMA.R_mo_191889_R3_H3_R1.boxIndex i = true

def H2 : Prop := ∀ i : ℕ, 5924 ≤ i → i < 7322 → OMA.R_mo_191889_R3_H3_R1.boxIndex i = true

def H3 : Prop := ∀ i : ℕ, 7322 ≤ i → i < 9161 → OMA.R_mo_191889_R3_H3_R1.boxIndex i = true

def H4 : Prop := ∀ i : ℕ, 9161 ≤ i → i < 27307 → OMA.R_mo_191889_R3_H3_R1.boxIndex i = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R3_H3_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 i lo hi
  by_cases p0 : i < 5924
  · exact h1 i (by omega) p0
  by_cases p1 : i < 7322
  · exact h2 i (by omega) p1
  by_cases p2 : i < 9161
  · exact h3 i (by omega) p2
  exact h4 i (by omega) hi

end OMA.R_mo_191889_R3_H3_R1_H1_R1_H3_R1
