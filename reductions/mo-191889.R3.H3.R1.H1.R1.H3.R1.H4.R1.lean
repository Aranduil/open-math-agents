import OMAReductions.R_mo_191889_R3_H3_R1_H1_R1_H3_R1
import Mathlib

open private OMA.R_mo_191889_R3_H3_R1.boxIndex
  from OMAReductions.R_mo_191889_R3_H3_R1

namespace OMA.R_mo_191889_R3_H3_R1_H1_R1_H3_R1_H4_R1

def H1 : Prop := ∀ i : ℕ, 9161 ≤ i → i < 11647 → OMA.R_mo_191889_R3_H3_R1.boxIndex i = true

def H2 : Prop := ∀ i : ℕ, 11647 ≤ i → i < 14971 → OMA.R_mo_191889_R3_H3_R1.boxIndex i = true

def H3 : Prop := ∀ i : ℕ, 14971 ≤ i → i < 19886 → OMA.R_mo_191889_R3_H3_R1.boxIndex i = true

def H4 : Prop := ∀ i : ℕ, 19886 ≤ i → i < 27307 → OMA.R_mo_191889_R3_H3_R1.boxIndex i = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R3_H3_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 i lo hi
  by_cases p0 : i < 11647
  · exact h1 i (by omega) p0
  by_cases p1 : i < 14971
  · exact h2 i (by omega) p1
  by_cases p2 : i < 19886
  · exact h3 i (by omega) p2
  exact h4 i (by omega) hi

end OMA.R_mo_191889_R3_H3_R1_H1_R1_H3_R1_H4_R1
