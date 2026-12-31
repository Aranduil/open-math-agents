import OMAStatements.S_mo_362173

open OMA.S_mo_362173

theorem OMA.solution : type_of% @OMA.S_mo_362173.main := by
  intro p a b c x y z
  constructor
  · intro h
    have h02 := congrFun (congrFun h 0) 2
    simp [U, Matrix.mul_apply, Fin.sum_univ_three] at h02
    linear_combination h02
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_three] <;>
      (try rw [h]) <;> ring
