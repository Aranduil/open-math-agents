import OMAReductions.R_mo_191889_R3_H3_R1_H1_R1_H4_R1
import Mathlib

open private OMA.R_mo_191889_R3_H3_R1.boxIndex
  from OMAReductions.R_mo_191889_R3_H3_R1

namespace OMA.R_mo_191889_R3_H3_R1_H1_R1_H4_R1_H4_R1

def H1 : Prop := ∀ i : ℕ, 68158 ≤ i → i < 93791 → OMA.R_mo_191889_R3_H3_R1.boxIndex i = true

def H2 : Prop := ∀ i : ℕ, 93791 ≤ i → i < 125000 → OMA.R_mo_191889_R3_H3_R1.boxIndex i = true

theorem main : H1 → H2 → OMA.R_mo_191889_R3_H3_R1_H1_R1_H4_R1.H4 := by
  intro h1 h2 i lo hi
  by_cases p0 : i < 93791
  · exact h1 i (by omega) p0
  exact h2 i (by omega) hi

end OMA.R_mo_191889_R3_H3_R1_H1_R1_H4_R1_H4_R1
