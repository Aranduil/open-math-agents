import OMAStatements.S_mo_115515

open OMA.S_mo_115515

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_115515.main) := by
  intro h
  obtain ⟨C, hC, hz⟩ := h 2 (by norm_num) (1 / 4) (by norm_num)
  set s : ℝ := C ^ 2
  set w : ℂ := ⟨(1 - s ^ 2) / (1 + s ^ 2), 2 * s / (1 + s ^ 2)⟩
  have h1s : 0 < 1 + s ^ 2 := by positivity
  have hw : ‖w‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]; dsimp [w]; field_simp; ring
  set z : Fin 2 → ℂ := ![1, w]
  have key := hz z fun j => by fin_cases j <;> simp [z, hw]
  set d : ℝ := 4 * s ^ 2 / (1 + s ^ 2)
  have hd0 : 0 < d := by positivity
  have hdet : (A 2 z).det = (d : ℂ) := by
    rw [A, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_fin_two]
    simp only [V, z, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
      Fin.val_one, pow_zero, pow_one, mul_one, one_mul]
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]; congr 1
    rw [Complex.normSq_apply]; simp [w, d]; field_simp; ring
  have htr : (A 2 z).trace = 4 := by
    rw [Matrix.trace_fin_two]
    simp [A, Matrix.mul_apply, Fin.sum_univ_two, V, z, Complex.conj_mul', hw]; norm_num
  have hA : (A 2 z).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self _
  have hsum : hA.eigenvalues 0 + hA.eigenvalues 1 = 4 := by
    have := congrArg Complex.re hA.trace_eq_sum_eigenvalues
    simp [htr, Fin.sum_univ_two] at this; linarith
  have hprod : hA.eigenvalues 0 * hA.eigenvalues 1 = d := by
    have := congrArg Complex.re hA.det_eq_prod_eigenvalues
    simp [hdet, Fin.prod_univ_two] at this; linarith
  have hl : ∀ i, lam1 2 z ≤ hA.eigenvalues i := fun i => by
    rw [lam1, hA.spectrum_real_eq_range_eigenvalues]
    exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
  have hlam : lam1 2 z ≤ d / 2 := by
    by_cases h0 : 2 ≤ hA.eigenvalues 0
    · have : 0 < hA.eigenvalues 1 := by nlinarith
      nlinarith [hl 1]
    · have : 0 < hA.eigenvalues 0 := by nlinarith
      nlinarith [hl 0]
  rw [hdet, Complex.ofReal_re, show (1 : ℝ) / ((2 : ℕ) : ℝ) + 1 / 4 = 3 / 4 by norm_num] at key
  have hpow : (C * d ^ ((3 : ℝ) / 4)) ^ 4 ≤ (d / 2) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (key.trans hlam) 4
  have h3 : (d ^ ((3 : ℝ) / 4)) ^ 4 = d ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; norm_num
  rw [mul_pow, h3] at hpow
  have hd_lt : d < 16 * C ^ 4 := by
    rw [show d = 4 * C ^ 4 / (1 + C ^ 4) by simp [d, s]; ring, div_lt_iff₀ (by positivity)]
    nlinarith [pow_pos hC 4]
  nlinarith [pow_pos hd0 3]
