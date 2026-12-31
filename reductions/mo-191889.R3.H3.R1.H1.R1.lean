import OMAReductions.R_mo_191889_R3_H3_R1
import Mathlib

open private OMA.R_mo_191889_R3_H3_R1.boxIndex
  from OMAReductions.R_mo_191889_R3_H3_R1

namespace OMA.R_mo_191889_R3_H3_R1_H1_R1

def H1 : Prop := ∀ i : ℕ, 625 ≤ i → i < 2381 → OMA.R_mo_191889_R3_H3_R1.boxIndex i = true

def H2 : Prop := ∀ i : ℕ, 2381 ≤ i → i < 4798 → OMA.R_mo_191889_R3_H3_R1.boxIndex i = true

def H3 : Prop := ∀ i : ℕ, 4798 ≤ i → i < 27307 → OMA.R_mo_191889_R3_H3_R1.boxIndex i = true

def H4 : Prop := ∀ i : ℕ, 27307 ≤ i → i < 125000 → OMA.R_mo_191889_R3_H3_R1.boxIndex i = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R3_H3_R1.H1 := by
  intro h1 h2 h3 h4 i lo hi
  by_cases p0 : i < 2381
  · exact h1 i (by omega) p0
  by_cases p1 : i < 4798
  · exact h2 i (by omega) p1
  by_cases p2 : i < 27307
  · exact h3 i (by omega) p2
  exact h4 i (by omega) hi

end OMA.R_mo_191889_R3_H3_R1_H1_R1
