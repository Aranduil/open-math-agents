import OMAStatements.S_mo_111494

open OMA.S_mo_111494 Real

theorem OMA.solution : type_of% @OMA.S_mo_111494.main := by
  have per (y : ℝ) (n : ℤ) : 2 * π * (y + n) = 2 * π * y + n * (2 * π) := by ring
  have hpi : (2 * π) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold X; fun_prop
  · intro p m n
    simp only [X, per, cos_add_int_mul_two_pi]
  · intro p h
    have := congrArg Prod.fst h
    simp only [X, Prod.fst_zero] at this
    linarith [neg_one_le_cos (2 * π * p.2)]
  · intro p
    simp [X]
  · unfold H; fun_prop
  · intro p m n
    simp only [H, per, sin_add_int_mul_two_pi]
  · intro p
    constructor
    · simp [X, H]
    · have hd : HasDerivAt (λ y : ℝ => sin (2 * π * y) / (2 * π))
          (cos (2 * π * p.2)) p.2 := by
        have := (((hasDerivAt_id p.2).const_mul (2 * π)).sin).div_const (2 * π)
        refine this.congr_deriv ?_
        simp only [id, mul_one]
        field_simp
      simp only [X, H]
      rw [hd.deriv]
      ring
  · intro p
    simp [F]
  · intro p t
    simp only [F, X]
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    have := ((hasDerivAt_id t).mul_const (2 + cos (2 * π * p.2))).const_add p.1
    simpa using this
  · rintro ⟨φ, v, hφ⟩
    have h1 := hφ (1/3) (0, 0)
    have h2 := hφ (1/3) (0, 1/2)
    have e1 : project (F (1/3) (0, 0)) =
        project (0, 0) := by
      norm_num [project, F]
    rw [e1, left_eq_add] at h1
    rw [h1, add_zero] at h2
    have e3 := congrArg Prod.fst (φ.injective h2)
    norm_num [project, F] at e3
    rw [show 2 * π * (1/2) = π by ring, cos_pi] at e3
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 e3
    simp only [zsmul_eq_mul, mul_one] at hn
    have : (n:ℝ) * 3 = 1 := by linarith
    norm_cast at this
    omega
