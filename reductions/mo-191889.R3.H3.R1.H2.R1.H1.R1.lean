import OMAReductions.R_mo_191889_R3_H3_R1_H2_R1
import Mathlib

open private OMA.R_mo_191889_R3_H3_R1.onIndex
  from OMAReductions.R_mo_191889_R3_H3_R1

namespace OMA.R_mo_191889_R3_H3_R1_H2_R1_H1_R1

def H1 : Prop := ∀ i : ℕ, 125000 ≤ i → i < 1076923 → OMA.R_mo_191889_R3_H3_R1.onIndex i = true

def H2 : Prop := ∀ i : ℕ, 1076923 ≤ i → i < 2028846 → OMA.R_mo_191889_R3_H3_R1.onIndex i = true

def H3 : Prop := ∀ i : ℕ, 2028846 ≤ i → i < 2980769 → OMA.R_mo_191889_R3_H3_R1.onIndex i = true

def H4 : Prop := ∀ i : ℕ, 2980769 ≤ i → i < 3932692 → OMA.R_mo_191889_R3_H3_R1.onIndex i = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R3_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 i lo hi
  by_cases p0 : i < 1076923
  · exact h1 i (by omega) p0
  by_cases p1 : i < 2028846
  · exact h2 i (by omega) p1
  by_cases p2 : i < 2980769
  · exact h3 i (by omega) p2
  exact h4 i (by omega) hi

end OMA.R_mo_191889_R3_H3_R1_H2_R1_H1_R1
