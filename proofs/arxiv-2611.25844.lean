import OMAStatements.S_arxiv_2611_25844

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25844.main := by
  intro x z hx
  have hpos : 0 < 1 - x ^ 2 := by
    obtain ⟨h1, h2⟩ := hx
    nlinarith
  have hs : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hpos
  set s := Real.sqrt (1 - x ^ 2) with hsdef
  have hr : OMA.S_arxiv_2611_25844.radius x = 1 / s := rfl
  rw [hr]
  set r : ℝ := 1 / s with hrdef
  have hrpos : 0 < r := by positivity
  have hzr : z / s = z * r := by rw [hrdef]; ring
  rw [hzr]
  have hint : ∫ ξ in -r..r, Complex.exp ((z * ξ : ℝ) * Complex.I) = 2 * (r : ℂ) * (Real.sinc (z * r) : ℂ) := by
    by_cases hz : z = 0
    · subst hz
      simp
      ring
    · have := intervalIntegral.integral_comp_mul_left (a := -r) (b := r)
        (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) hz
      beta_reduce at this
      rw [this, mul_neg, integral_exp_mul_I_eq_sinc]
      have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz
      rw [Complex.real_smul]
      push_cast
      field_simp
  rw [hint]
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
  field_simp
