import OMAReductions.R_minimum_symmetric_qubit_code_three_errors_R1_H3_R1_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H3_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨y0, S, Q, hy0, hS, hQ, hineq⟩ ⟨v, ho, hk⟩
  have hb := hineq v ho hk
  set Φ : Fin 37 × Fin 37 → ℂ := fun p => v 0 p.1 * v 1 p.2 - v 1 p.1 * v 0 p.2
  have e a b c d : ∑ p : Fin 37 × Fin 37, v a p.1 * v c p.2 * (star (v b p.1) * star (v d p.2)) =
      (if b = a then 1 else 0) * (if d = c then 1 else 0) := by
    rw [← ho, ← ho, Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp only [mul_comm, mul_assoc, mul_left_comm]
  have h2 : ∑ p, Φ p * star (Φ p) = 2 := by
    simp only [Φ, star_sub, star_mul', sub_mul, mul_sub, Finset.sum_sub_distrib, e]
    norm_num
  have h4 : ∑ i : Fin 37 × Fin 37 × Fin 37 × Fin 37,
      (Φ (i.1, i.2.1) * star (Φ (i.1, i.2.1)) * (Φ (i.2.2.1, i.2.2.2) * star (Φ (i.2.2.1, i.2.2.2)))).re = 4 := by
    rw [← Complex.re_sum, show (4 : ℝ) = (2 * 2 : ℂ).re by norm_num, ← h2]
    simp_rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  have hS' := hS fun i => Φ (i.1, i.2.1) * Φ (i.2.2.1, i.2.2.2)
  have hQ' := hQ fun i => Φ (i.1, i.2.1) * star (Φ (i.2.2.1, i.2.2.2))
  have hy : (y0 : ℝ) < 0 := Rat.cast_lt_zero.mpr hy0
  clear_value Φ
  simp only [star_mul', star_star, Complex.re_sum, Finset.sum_add_distrib, Complex.add_re, mul_comm, mul_left_comm,
    mul_assoc] at hS' hQ' hb h4
  simp only [h4] at hb
  linarith
