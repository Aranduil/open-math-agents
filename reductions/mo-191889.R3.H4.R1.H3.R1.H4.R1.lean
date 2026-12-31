import OMAReductions.R_mo_191889_R3_H4_R1_H3_R1
import Mathlib

open private OMA.R_mo_191889_R3_H4_R1.atShape
  from OMAReductions.R_mo_191889_R3_H4_R1

namespace OMA.R_mo_191889_R3_H4_R1_H3_R1_H4_R1

def H1 : Prop := ∀ i : ℕ, 27902 ≤ i → i < 30393 → OMA.R_mo_191889_R3_H4_R1.atShape i = true

def H2 : Prop := ∀ i : ℕ, 30393 ≤ i → i < 32928 → OMA.R_mo_191889_R3_H4_R1.atShape i = true

def H3 : Prop := ∀ i : ℕ, 32928 ≤ i → i < 35496 → OMA.R_mo_191889_R3_H4_R1.atShape i = true

def H4 : Prop := ∀ i : ℕ, 35496 ≤ i → i < 38218 → OMA.R_mo_191889_R3_H4_R1.atShape i = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R3_H4_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 i lo hi
  by_cases p0 : i < 30393
  · exact h1 i (by omega) p0
  by_cases p1 : i < 32928
  · exact h2 i (by omega) p1
  by_cases p2 : i < 35496
  · exact h3 i (by omega) p2
  exact h4 i (by omega) hi

end OMA.R_mo_191889_R3_H4_R1_H3_R1_H4_R1
