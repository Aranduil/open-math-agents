import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1

-- Credit: @William7743
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402857

/- The entry bounds would make I - M a strict contraction for the sum
of the coordinate norms. A kernel vector of M is fixed by I - M. -/
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1.H3 := by
  intro N M D ker err
  obtain ⟨u, nu, mu⟩ := ker
  by_contra fail
  let diag : Fin N → Fin N → ℂ := fun i j => if i = j then 1 else 0
  let r : ℝ := 1 / ((N : ℝ) + 1)^2 + 1 / ((N : ℝ) + 1)
  have small : (N : ℝ) * r < 1 := by
    unfold r
    field_simp
    linarith
  have entry (i j : Fin N) : ‖diag i j - M i j‖ ≤ r := by
    have h : dist (D i j) (diag i j) < 1 / ((N : ℝ) + 1) :=
      lt_of_not_ge (fun e => fail ⟨i, j, e⟩)
    rw [← dist_eq_norm, dist_comm]
    exact (dist_triangle _ (D i j) _).trans (add_le_add (err i j) h.le)
  have fixed (i : Fin N) : u i = ∑ j, (diag i j - M i j) * u j := by
    simp only [sub_mul, Finset.sum_sub_distrib, mu, sub_zero]
    simp [diag, ite_mul]
  have row (i : Fin N) : ‖u i‖ ≤ r * ∑ j, ‖u j‖ := by
    calc
      ‖u i‖ = ‖∑ j, (diag i j - M i j) * u j‖ := congrArg norm (fixed i)
      _ ≤ ∑ j, ‖(diag i j - M i j) * u j‖ := norm_sum_le _ _
      _ ≤ ∑ j, r * ‖u j‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (entry i j) (norm_nonneg _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have total : ∑ i, ‖u i‖ ≤ (N : ℝ) * r * ∑ j, ‖u j‖ := by
    rw [mul_assoc]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using (Finset.sum_le_sum (s := Finset.univ) fun i _ => row i)
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! h
    exact nu (funext h)
  have pos : 0 < ∑ i, ‖u i‖ :=
    Finset.sum_pos' (fun i _ => norm_nonneg _) ⟨j, Finset.mem_univ _, norm_pos_iff.mpr hj⟩
  have strict := mul_lt_mul_of_pos_right small pos
  rw [one_mul] at strict
  exact (not_lt_of_ge total) strict
