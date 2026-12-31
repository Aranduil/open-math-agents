import OMAStatements.S_mo_315969
import Mathlib

open OMA.S_mo_315969

theorem OMA.solution : type_of% @OMA.S_mo_315969.main := by
  constructor <;> (unfold f; norm_num)
