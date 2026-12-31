import OMAStatements.S_mo_250892

open OMA.S_mo_250892

theorem OMA.solution : type_of% @OMA.S_mo_250892.main := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, Q, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [Q, Matrix.trace, Fin.sum_univ_succ]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, D] <;> norm_num
