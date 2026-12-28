import OMAStatements.S_mo_496974

theorem OMA.solution : type_of% @OMA.S_mo_496974.main := by
  intro A hA h
  have e := congrFun₂ h
  simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.forall_fin_two, Matrix.mem_specialUnitaryGroup_iff, Matrix.det_fin_two] at e hA
  obtain ⟨⟨a, b⟩, c, d⟩ := e
  have := hA.2
  have t : A 0 0 + A 1 1 ≠ 0 := fun t => by simpa [t] using (by linear_combination a + this : A 0 0 * (A 0 0 + A 1 1) = 2)
  have b := (mul_eq_zero.1 (by linear_combination b : A 0 1 * (A 0 0 + A 1 1) = 0)).resolve_right t
  have c := (mul_eq_zero.1 (by linear_combination c : A 1 0 * (A 0 0 + A 1 1) = 0)).resolve_right t
  have d := (mul_eq_zero.1 (by linear_combination d - a : (A 1 1 - A 0 0) * (A 0 0 + A 1 1) = 0)).resolve_right t
  rcases mul_eq_zero.1 (by linear_combination a - A 0 1 * c : (A 0 0 - 1) * (A 0 0 + 1) = 0) with h | h <;> [left; right] <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [b, c, sub_eq_zero.1 d] <;> linear_combination h
