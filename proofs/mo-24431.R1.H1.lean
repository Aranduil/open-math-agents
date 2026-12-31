import OMAReductions.R_mo_24431_R1

theorem OMA.solution : OMA.R_mo_24431_R1.H1 := by
  intro r s N a b hr hs _ ⟨c, hc⟩
  refine CharZero.eq_neg_self_iff.1 ?_
  unfold S_mo_24431.F
  rw [← Finset.sum_neg_distrib, hc]
  refine Finset.sum_nbij' (r * s * (c + c) - ·) (r * s * (c + c) - ·) ?_ ?_ ?_ ?_ fun w _ => ?_
  iterate 4 simp +contextual
  have h1 : (-1 : ℂ) ^ (b * (r * s * (c + c) - w)) = (-1) ^ (b * w) := by
    simp [neg_one_zpow_eq_ite, parity_simps]
  have h2 : Real.sin (Real.pi * ((r * s * (c + c) - w : ℤ) : ℝ) / s) =
      -Real.sin (Real.pi * w / s) := by
    rw [← Real.sin_int_mul_two_pi_sub _ (r * c)]
    congr 1
    push_cast
    field_simp
    ring
  have h3 : Complex.exp (Real.pi * Complex.I * ((r * s * (c + c) - w : ℤ) : ℂ) ^ 2 * N / (2 * r * s)) =
      Complex.exp (Real.pi * Complex.I * (w : ℂ) ^ 2 * N / (2 * r * s)) := by
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨(r * s * c ^ 2 - c * w) * N, ?_⟩
    push_cast
    field_simp
    ring
  rw [h1, h2, h3]
  push_cast
  ring
