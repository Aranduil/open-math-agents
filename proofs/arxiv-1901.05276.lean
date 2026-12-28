import OMAStatements.S_arxiv_1901_05276

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_05276.main := by
  intro lam z hlam hz
  set w := Complex.exp (-z) / z
  have := hz.trans (Complex.re_le_norm z)
  have e : ‖w‖ * ‖z‖ = Real.exp (-z.re) := by rw [norm_div, div_mul_cancel₀ _ (by linarith), Complex.norm_exp, Complex.neg_re]
  have := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ z.re)
  have : Real.exp (-z.re) * Real.exp z.re = 1 := by rw [← Real.exp_add]; simp
  have := Real.exp_pos (-z.re)
  have := norm_nonneg w
  have : Real.exp (-z.re) ≤ 1 / 5 := by nlinarith
  have b := Complex.norm_exp_sub_one_le (x := w) (by nlinarith)
  have := abs_le.1 ((Complex.abs_re_le_norm (z * (Complex.exp w - 1))).trans (by rw [norm_mul]; nlinarith [mul_le_mul_of_nonneg_left b (norm_nonneg z)] : _ ≤ (2 / 5 : ℝ)))
  have hf : OMA.S_arxiv_1901_05276.f lam z = lam * (z + z * (Complex.exp w - 1)) := by unfold OMA.S_arxiv_1901_05276.f; ring
  rw [hf, Complex.re_ofReal_mul, Complex.add_re]
  nlinarith
