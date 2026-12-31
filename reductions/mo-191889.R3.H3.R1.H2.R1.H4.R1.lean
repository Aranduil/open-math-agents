import OMAReductions.R_mo_191889_R3_H3_R1_H2_R1
import Mathlib

open private OMA.R_mo_191889_R3_H3_R1.onIndex
  from OMAReductions.R_mo_191889_R3_H3_R1

namespace OMA.R_mo_191889_R3_H3_R1_H2_R1_H4_R1

def H1 : Prop := ∀ i : ℕ, 8692308 ≤ i → i < 9644231 → OMA.R_mo_191889_R3_H3_R1.onIndex i = true

def H2 : Prop := ∀ i : ℕ, 9644231 ≤ i → i < 10596154 → OMA.R_mo_191889_R3_H3_R1.onIndex i = true

def H3 : Prop := ∀ i : ℕ, 10596154 ≤ i → i < 11548077 → OMA.R_mo_191889_R3_H3_R1.onIndex i = true

def H4 : Prop := ∀ i : ℕ, 11548077 ≤ i → i < 12500000 → OMA.R_mo_191889_R3_H3_R1.onIndex i = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R3_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 i lo hi
  by_cases p0 : i < 9644231
  · exact h1 i (by omega) p0
  by_cases p1 : i < 10596154
  · exact h2 i (by omega) p1
  by_cases p2 : i < 11548077
  · exact h3 i (by omega) p2
  exact h4 i (by omega) hi

end OMA.R_mo_191889_R3_H3_R1_H2_R1_H4_R1
