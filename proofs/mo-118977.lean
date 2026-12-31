import OMAStatements.S_mo_118977
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fc73e42dabf8cba661cbd40a28b141e14c078953/proofs/mo-196362.lean#L606-L620 (via LTS Wiki)
open OMA.S_mo_118977 MeasureTheory Real Complex Function
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118977.main) := λ h => by
  let f (a : M) : ℂ := ite (a=1) 1 0
  have e : logFn f = λ x ↦ ite (x=0) 1 0 := by
    ext x
    simp only [logFn, f, Matrix.one_fin_two]
    split_ifs
    on_goal 2 => have := log_exp (x := x * I) (by simp_all) (by simp_all)
    all_goals simp_all [pi_pos,pi_pos.not_gt]
  have g : logFn 0 = 0 := by ext; simp [logFn]
  simpa [e, g, tsupport, support] using h f 0 (by simp [ClassFn, f, mul_eq_one_comm]) (λ _ _ _ _ ↦ rfl) (by simp [e, tsupport, support]) (by simp [g, convex_empty]) (by
    ext; exact integral_congr_ae ((volume.ae_ne 0).mono λ x hx ↦ by simp [e, g, hx]))
