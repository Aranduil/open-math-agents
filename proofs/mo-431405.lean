import OMAStatements.S_mo_431405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431405.main := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro a b ha hb
    rw [one_pow, zero_pow (by omega)]
    norm_num
  · intro a b ha hb hodd
    rw [zero_pow (by omega), hodd.neg_one_pow]
    norm_num
