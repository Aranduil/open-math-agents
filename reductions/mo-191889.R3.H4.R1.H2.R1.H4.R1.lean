import OMAReductions.R_mo_191889_R3_H4_R1_H2_R1
import Mathlib

open private OMA.R_mo_191889_R3_H4_R1.atShape
  from OMAReductions.R_mo_191889_R3_H4_R1

namespace OMA.R_mo_191889_R3_H4_R1_H2_R1_H4_R1

def H1 : Prop := ∀ i : ℕ, 8847 ≤ i → i < 10679 → OMA.R_mo_191889_R3_H4_R1.atShape i = true

def H2 : Prop := ∀ i : ℕ, 10679 ≤ i → i < 12569 → OMA.R_mo_191889_R3_H4_R1.atShape i = true

def H3 : Prop := ∀ i : ℕ, 12569 ≤ i → i < 14578 → OMA.R_mo_191889_R3_H4_R1.atShape i = true

theorem main : H1 → H2 → H3 → OMA.R_mo_191889_R3_H4_R1_H2_R1.H4 := by
  intro h1 h2 h3 i lo hi
  by_cases p0 : i < 10679
  · exact h1 i (by omega) p0
  by_cases p1 : i < 12569
  · exact h2 i (by omega) p1
  exact h3 i (by omega) hi

end OMA.R_mo_191889_R3_H4_R1_H2_R1_H4_R1
