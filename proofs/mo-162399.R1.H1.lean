import OMAReductions.R_mo_162399_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6

theorem OMA.solution : OMA.R_mo_162399_R1.H1 := by
  open OMA.S_mo_162399 in
  intro t
  simp [transfer, Matrix.det_fin_two]
