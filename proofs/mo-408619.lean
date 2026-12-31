import OMAStatements.S_mo_408619

/-! Evaluate the two by two singular matrix by finite cases and a determinant expansion.
Based on the earlier proof in the Left to Solve repository. -/
open OMA.S_mo_408619

theorem OMA.solution : type_of% @OMA.S_mo_408619.main := by
  norm_num [Fin.forall_fin_two, A, Matrix.det_fin_two, Finset.filter_ne', Fin.sum_univ_two]
