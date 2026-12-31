import OMAReductions.R_minimum_symmetric_qubit_code_three_errors_R1_H3_R1_H1_R1_H2_R1

theorem OMA.solution :
    OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H3_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨y0, S, Q, hy0, hS, hQ, hineq⟩ ⟨v, hv_ortho, hv_kl⟩
  have hbound := hineq v hv_ortho hv_kl
  set Φ : Fin 36 × Fin 36 → ℂ := fun p => v 0 p.1 * v 1 p.2 - v 1 p.1 * v 0 p.2
  have key : ∀ a b c d : Fin 2, (∑ x, ∑ y, v a x * v b y * (star (v c x) * star (v d y))) =
      (if c = a then 1 else 0) * (if d = b then 1 else 0) := fun a b c d => by
    rw [← hv_ortho, ← hv_ortho, Finset.sum_mul_sum]
    exact Fintype.sum_congr _ _ fun x => Fintype.sum_congr _ _ fun y => by ring
  have htr2 : ∑ x, ∑ y, Φ (x, y) * star (Φ (x, y)) = 2 := by
    simp only [Φ, star_sub, star_mul', sub_mul, mul_sub, Finset.sum_sub_distrib, key]
    norm_num
  have htr4 : ∑ i : Fin 36 × Fin 36 × Fin 36 × Fin 36, Φ (i.1, i.2.1) * star (Φ (i.1, i.2.1)) *
      (Φ (i.2.2.1, i.2.2.2) * star (Φ (i.2.2.1, i.2.2.2))) = 4 := by
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, htr2]
    norm_num
  simp only [← Complex.re_sum, htr4, Finset.sum_add_distrib, Complex.add_re, Complex.re_ofNat] at hbound
  refine hbound.not_gt (lt_of_lt_of_le (mul_neg_of_neg_of_pos (Rat.cast_lt_zero.2 hy0) four_pos)
    (add_nonneg ((hS fun i => Φ (i.1, i.2.1) * Φ (i.2.2.1, i.2.2.2)).trans_eq ?_)
      ((hQ fun i => Φ (i.1, i.2.1) * star (Φ (i.2.2.1, i.2.2.2))).trans_eq ?_)))
  all_goals
    refine congrArg _ (Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => ?_)
    simp only [star_mul', star_star]
    ring
