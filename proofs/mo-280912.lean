import OMAStatements.S_mo_280912
import Mathlib

open OMA.S_mo_280912

theorem OMA.solution : type_of% @OMA.S_mo_280912.main := by
  have hpm : ∀ x, pm x = 1 / 2 := by
    intro x
    simp [pm, p, Fin.sum_univ_two]
    norm_num
  have hqm0 : qm 0 = 1 / 4 := by
    simp [qm, q, Fin.sum_univ_two]
    norm_num
  have hqm1 : qm 1 = 3 / 4 := by
    simp [qm, q, Fin.sum_univ_two]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    refine ⟨by simp [p], ?_⟩
    unfold q
    split_ifs <;> norm_num
  · simp [p, Fin.sum_univ_two]
    norm_num
  · simp [q, Fin.sum_univ_two]
    norm_num
  · simp only [Fin.sum_univ_two, hpm, hqm0, hqm1, p, q]
    norm_num
  · simp [p, q, Fin.sum_univ_two]
    norm_num [abs_of_nonneg, abs_of_nonpos]
