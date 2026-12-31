import OMAStatements.S_mo_280908
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280908.main := by
  intro a b c d h1 h2 h3 h4
  have h1' := sub_ne_zero.mpr h1
  have h2' := sub_ne_zero.mpr h2
  have h3' := sub_ne_zero.mpr h3
  have h4' := sub_ne_zero.mpr h4
  unfold OMA.S_mo_280908.cr
  field_simp
