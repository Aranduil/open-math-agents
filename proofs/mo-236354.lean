import OMAStatements.S_mo_236354
import Mathlib

open Complex OMA.S_mo_236354
set_option maxHeartbeats 1500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236354.main) := by
  intro h
  obtain ⟨C, hC⟩ := h Real.pi 1 Real.pi_pos one_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * |C| + 1)
  have hk0 : (k:ℝ) ≠ 0 := ne_of_gt (by linarith [abs_nonneg C])
  have int_cos_sq :
      ∫ x in (0:ℝ)..Real.pi, Real.cos ((k:ℝ) * x) ^ 2 = Real.pi / 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) hk0, integral_cos_sq]
    simp [Real.sin_nat_mul_pi]
    field_simp

  have int_sin_sq :
      ∫ x in (0:ℝ)..Real.pi, Real.sin ((k:ℝ) * x) ^ 2 = Real.pi / 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hk0, integral_sin_sq]
    simp [Real.sin_nat_mul_pi]
    field_simp

  let U (p : ℝ × ℝ) : ℂ :=
    (p.2 : ℂ) * Complex.exp (((k:ℝ) ^ 2 * p.2 : ℝ) * I) * ((Real.sin ((k:ℝ) * p.1) : ℝ) : ℂ)

  let F (p : ℝ × ℝ) : ℂ :=
    I * Complex.exp (((k:ℝ) ^ 2 * p.2 : ℝ) * I) * ((Real.sin ((k:ℝ) * p.1) : ℝ) : ℂ)

  have hof : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  have ux_eq (x t : ℝ) : ux U x t =
      (t : ℂ) * Complex.exp (((k:ℝ) ^ 2 * t : ℝ) * I) * (((k:ℝ) * Real.cos ((k:ℝ) * x) : ℝ) : ℂ) := by
    unfold ux U
    apply HasDerivAt.deriv
    try dsimp only
    apply HasDerivAt.const_mul
    have := ((Real.hasDerivAt_sin ((k:ℝ) * x)).comp x ((hasDerivAt_id x).const_mul (k:ℝ))).ofReal_comp
    refine this.congr_deriv ?_
    push_cast; ring

  have uxx_eq (x t : ℝ) : uxx U x t =
      (t : ℂ) * Complex.exp (((k:ℝ) ^ 2 * t : ℝ) * I) *
        ((-((k:ℝ) ^ 2 * Real.sin ((k:ℝ) * x)) : ℝ) : ℂ) := by
    unfold uxx
    simp only [ux_eq]
    apply HasDerivAt.deriv
    try dsimp only
    apply HasDerivAt.const_mul
    have := (((Real.hasDerivAt_cos ((k:ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (k:ℝ))).const_mul (k:ℝ)).ofReal_comp
    refine this.congr_deriv ?_
    push_cast; ring

  have ut_eq (x t : ℝ) : ut U x t =
      (Complex.exp (((k:ℝ) ^ 2 * t : ℝ) * I) +
        (t : ℂ) * (((k:ℝ) ^ 2 : ℝ) * I * Complex.exp (((k:ℝ) ^ 2 * t : ℝ) * I))) *
        ((Real.sin ((k:ℝ) * x) : ℝ) : ℂ) := by
    unfold ut U
    apply HasDerivAt.deriv
    dsimp only
    apply HasDerivAt.mul_const
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have h2 := (((hasDerivAt_id t).const_mul ((k:ℝ) ^ 2)).ofReal_comp.mul_const I).cexp
    refine (h1.mul h2).congr_deriv ?_
    simp only [id]; push_cast; ring

  have eqn (x t : ℝ) :
      I * ut U x t - uxx U x t = F (x, t) := by
    rw [ut_eq, uxx_eq]; unfold F; push_cast
    ring_nf; rw [I_sq]; ring
  have nux (x t : ℝ) :
      ‖ux U x t‖ ^ 2 = t ^ 2 * (k:ℝ) ^ 2 * Real.cos ((k:ℝ) * x) ^ 2 := by
    simp only [ux_eq, norm_mul,norm_exp_ofReal_mul_I,norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_one]
    ring
  have nF (x t : ℝ) : ‖F (x, t)‖ ^ 2 = Real.sin ((k:ℝ) * x) ^ 2 := by
    simp only [F,norm_mul,norm_exp_ofReal_mul_I,norm_real,norm_I,Real.norm_eq_abs,sq_abs,one_mul]
  have hA :
      spaceTimeL2 Real.pi 1 (fun p => ux U p.1 p.2) =
        Real.sqrt ((k:ℝ) ^ 2 * Real.pi / 6) := by
    unfold spaceTimeL2
    congr 1
    simp only [nux]
    simp_rw [intervalIntegral.integral_const_mul, int_cos_sq]
    simp_rw [intervalIntegral.integral_mul_const]
    simp
    ring

  have hB :
      spaceTimeL2 Real.pi 1 F = Real.sqrt (Real.pi / 2) := by
    unfold spaceTimeL2
    congr 1
    simp only [nF]
    simp_rw [int_sin_sq]
    simp

  have := hC U F (by unfold U; fun_prop) (by unfold F; fun_prop) (fun x _ t _ => eqn x t)
    (fun t _ => ⟨by simp [U], by simp only [U, Real.sin_nat_mul_pi,ofReal_zero,mul_zero]⟩) (fun x _ => by simp [U])
  rw [hA, hB] at this
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  have hk2 := pow_lt_pow_left₀ hk (by positivity) (by decide : 2 ≠ 0)
  nlinarith [Real.pi_pos,abs_nonneg C,sq_abs C]
