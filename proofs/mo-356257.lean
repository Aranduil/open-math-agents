import OMAStatements.S_mo_356257
import Mathlib

open OMA.S_mo_356257

theorem OMA.solution : type_of% @OMA.S_mo_356257.main := by
  intro a b
  simp [Matrix.det_fin_two]
