import OMAReductions.R_mo_191889_R3_H4_R1_H3_R1
import Mathlib

open private OMA.R_mo_191889_R3_H4_R1.atShape
  from OMAReductions.R_mo_191889_R3_H4_R1

namespace OMA.R_mo_191889_R3_H4_R1_H3_R1_H2_R1

def H1 : Prop := ∀ i : ℕ, 16653 ≤ i → i < 18805 → OMA.R_mo_191889_R3_H4_R1.atShape i = true

def H2 : Prop := ∀ i : ℕ, 18805 ≤ i → i < 21069 → OMA.R_mo_191889_R3_H4_R1.atShape i = true

def H3 : Prop := ∀ i : ℕ, 21069 ≤ i → i < 23201 → OMA.R_mo_191889_R3_H4_R1.atShape i = true

def H4 : Prop := ∀ i : ℕ, 23201 ≤ i → i < 25624 → OMA.R_mo_191889_R3_H4_R1.atShape i = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R3_H4_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 i lo hi
  by_cases p0 : i < 18805
  · exact h1 i (by omega) p0
  by_cases p1 : i < 21069
  · exact h2 i (by omega) p1
  by_cases p2 : i < 23201
  · exact h3 i (by omega) p2
  exact h4 i (by omega) hi

end OMA.R_mo_191889_R3_H4_R1_H3_R1_H2_R1
