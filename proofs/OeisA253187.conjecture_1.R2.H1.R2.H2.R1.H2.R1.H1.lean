import OMAReductions.R_OeisA253187_conjecture_1_R2_H1_R2_H2_R1_H2_R1
import Mathlib

-- Problem: OeisA253187.conjecture_1.R2.H1.R2.H2.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: @walterreade for the split at 600, @MBimrose for the three-step reduction.
-- Source: https://lefttosolve.com/r/161435
-- Source: https://oeis.org/A253187

-- Exhibit an integral ternary quadratic representation at every term of the progression from 319 through 583, even without the local hypotheses.
theorem OMA.solution : OMA.R_OeisA253187_conjecture_1_R2_H1_R2_H2_R1_H2_R1.H1 := by
  intro d hlow hupp _ hmod _ _
  have cases_d : d = 319 ∨ d = 343 ∨ d = 367 ∨ d = 391 ∨ d = 415 ∨ d = 439 ∨ d = 463 ∨ d = 487 ∨ d = 511 ∨ d = 535 ∨ d = 559 ∨ d = 583 := by omega
  rcases cases_d with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 11, 5, by decide⟩
  · exact ⟨1, 7, 9, by decide⟩
  · exact ⟨1, 1, 11, by decide⟩
  · exact ⟨1, 11, 7, by decide⟩
  · exact ⟨1, 5, 11, by decide⟩
  · exact ⟨5, 11, 7, by decide⟩
  · exact ⟨1, 7, 11, by decide⟩
  · exact ⟨1, 11, 9, by decide⟩
  · exact ⟨1, 1, 13, by decide⟩
  · exact ⟨5, 11, 9, by decide⟩
  · exact ⟨1, 5, 13, by decide⟩
  · exact ⟨1, 13, 9, by decide⟩
