import OMAStatements.S_arxiv_2610_12489
open LinearMap OMA.S_arxiv_2610_12489
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12489.main := by
  rintro K _ h ⟨f, P, C, A⟩
  let B (i j : Fin 5) : K := if i = j then 1 else 0
  have H i : IsHomogeneous K (parity i) (B i) := λ j h ↦ if_neg (by grind)
  replace P i j := P _ _ _ _ (H i) (H j)
  replace C i j := C _ _ _ _ (H i) (H j)
  replace A i j k := congrFun (A _ _ _ _ _ _ (H i) (H j) (H k))
  simp only [pi_apply_eq_sum_univ _ (f _ _)] at A
  generalize hm : (λ i j ↦ f (B i) (B j)) = m
  replace hm i j : f (B i) (B j) = m i j := by rw [← hm]
  unfold B at *
  simp only [hm, LinearMap.sum_apply, LinearMap.smul_apply] at P C A
  have a x := A x 3 4 x
  have b x := A x 4 3 x
  have c x := A 3 3 x x
  have d x := A 4 4 x x
  have e x := A 3 4 x x
  have := Ring.two_ne_zero h
  clear A H hm f h
  simp [Fin.forall_fin_succ, IsHomogeneous, parity, superSign, embed, matE, matF, matH, matTp, matTm, ← Matrix.ext_iff, Matrix.mul_apply, Fin.sum_univ_succ] at *
  grind
