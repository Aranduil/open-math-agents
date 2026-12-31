import OMAStatements.S_mo_91183
open Fin

/-! An exact counterexample to the SVD factor suggested by usero in MO 91183. -/
open OMA.S_mo_91183

theorem OMA.solution : type_of% @OMA.S_mo_91183.main := by
  refine ⟨![(1,0), (4,0), (8,1)], ![1/9,4/9,8/9], ![1,4,8], 9, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at *
  · norm_num
  · norm_num [sum_univ_succ]
  · norm_num
  · intro i
    fin_cases i <;> norm_num [column]
  all_goals
    norm_num [loss, column, sum_univ_succ]
