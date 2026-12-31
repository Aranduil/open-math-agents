import OMAReductions.R_mo_191889_R3_H3_R1
import Mathlib

open private OMA.R_mo_191889_R3_H3_R1.onIndex
  from OMAReductions.R_mo_191889_R3_H3_R1

namespace OMA.R_mo_191889_R3_H3_R1_H2_R1

def H1 : Prop := ∀ i : ℕ, 125000 ≤ i → i < 3932692 → OMA.R_mo_191889_R3_H3_R1.onIndex i = true

def H2 : Prop := ∀ i : ℕ, 3932692 ≤ i → i < 7740385 → OMA.R_mo_191889_R3_H3_R1.onIndex i = true

def H3 : Prop := ∀ i : ℕ, 7740385 ≤ i → i < 8692308 → OMA.R_mo_191889_R3_H3_R1.onIndex i = true

def H4 : Prop := ∀ i : ℕ, 8692308 ≤ i → i < 12500000 → OMA.R_mo_191889_R3_H3_R1.onIndex i = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R3_H3_R1.H2 := by
  intro h1 h2 h3 h4 i lo hi
  by_cases p0 : i < 3932692
  · exact h1 i (by omega) p0
  by_cases p1 : i < 7740385
  · exact h2 i (by omega) p1
  by_cases p2 : i < 8692308
  · exact h3 i (by omega) p2
  exact h4 i (by omega) hi

end OMA.R_mo_191889_R3_H3_R1_H2_R1
