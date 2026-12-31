import OMAReductions.R_OeisA253187_conjecture_1_R2_H1_R2_H3_R1_H2_R1
import Mathlib

-- Problem: OeisA253187.conjecture_1.R2.H1.R2.H3.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: @walterreade for the split at 600, @MBimrose for the three-step reduction.
-- Source: https://lefttosolve.com/r/161436
-- Source: https://oeis.org/A253187

-- Construct representatives in the two prescribed classes modulo six for the eleven possible nonexceptional residues.
theorem OMA.solution : OMA.R_OeisA253187_conjecture_1_R2_H1_R2_H3_R1_H2_R1.H1 := by
  intro d hlow hupp _ hmod excluded _
  have ne : d ≠ 439 := by
    intro h
    apply excluded
    rw [h]
    decide
  have cases_d : d = 319 ∨ d = 343 ∨ d = 367 ∨ d = 391 ∨ d = 415 ∨ d = 463 ∨ d = 487 ∨ d = 511 ∨ d = 535 ∨ d = 559 ∨ d = 583 := by omega
  rcases cases_d with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨11, 1, 5, by decide, by decide, by decide⟩
  · exact ⟨11, 7, 1, by decide, by decide, by decide⟩
  · exact ⟨11, 7, 3, by decide, by decide, by decide⟩
  · exact ⟨5, 7, 9, by decide, by decide, by decide⟩
  · exact ⟨5, 1, 11, by decide, by decide, by decide⟩
  · exact ⟨5, 13, 5, by decide, by decide, by decide⟩
  · exact ⟨11, 1, 9, by decide, by decide, by decide⟩
  · exact ⟨5, 7, 11, by decide, by decide, by decide⟩
  · exact ⟨5, 13, 7, by decide, by decide, by decide⟩
  · exact ⟨5, 1, 13, by decide, by decide, by decide⟩
  · exact ⟨11, 7, 9, by decide, by decide, by decide⟩
