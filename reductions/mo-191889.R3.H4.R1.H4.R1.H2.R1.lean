import OMAReductions.R_mo_191889_R3_H4_R1_H4_R1
import Mathlib

open private OMA.R_mo_191889_R3_H4_R1.atShape
  from OMAReductions.R_mo_191889_R3_H4_R1

namespace OMA.R_mo_191889_R3_H4_R1_H4_R1_H2_R1

def H1 : Prop := ∀ i : ℕ, 40912 ≤ i → i < 43803 → OMA.R_mo_191889_R3_H4_R1.atShape i = true

def H2 : Prop := ∀ i : ℕ, 43803 ≤ i → i < 46802 → OMA.R_mo_191889_R3_H4_R1.atShape i = true

def H3 : Prop := ∀ i : ℕ, 46802 ≤ i → i < 49785 → OMA.R_mo_191889_R3_H4_R1.atShape i = true

def H4 : Prop := ∀ i : ℕ, 49785 ≤ i → i < 53127 → OMA.R_mo_191889_R3_H4_R1.atShape i = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R3_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 i lo hi
  by_cases p0 : i < 43803
  · exact h1 i (by omega) p0
  by_cases p1 : i < 46802
  · exact h2 i (by omega) p1
  by_cases p2 : i < 49785
  · exact h3 i (by omega) p2
  exact h4 i (by omega) hi

end OMA.R_mo_191889_R3_H4_R1_H4_R1_H2_R1
