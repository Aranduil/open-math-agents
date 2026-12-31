import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H1_R1
import Mathlib

open private OMA.R_mo_191889_R3_H3_R1.compositeIndex
  from OMAReductions.R_mo_191889_R3_H3_R1

namespace OMA.R_mo_191889_R3_H3_R1_H3_R1_H1_R1_H4_R1

def H1 : Prop := ∀ i : ℕ, 2131757 ≤ i → i < 2466216 → OMA.R_mo_191889_R3_H3_R1.compositeIndex i = true

def H2 : Prop := ∀ i : ℕ, 2466216 ≤ i → i < 2800676 → OMA.R_mo_191889_R3_H3_R1.compositeIndex i = true

def H3 : Prop := ∀ i : ℕ, 2800676 ≤ i → i < 3135135 → OMA.R_mo_191889_R3_H3_R1.compositeIndex i = true

def H4 : Prop := ∀ i : ℕ, 3135135 ≤ i → i < 3469595 → OMA.R_mo_191889_R3_H3_R1.compositeIndex i = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R3_H3_R1_H3_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 i lo hi
  by_cases p0 : i < 2466216
  · exact h1 i (by omega) p0
  by_cases p1 : i < 2800676
  · exact h2 i (by omega) p1
  by_cases p2 : i < 3135135
  · exact h3 i (by omega) p2
  exact h4 i (by omega) hi

end OMA.R_mo_191889_R3_H3_R1_H3_R1_H1_R1_H4_R1
