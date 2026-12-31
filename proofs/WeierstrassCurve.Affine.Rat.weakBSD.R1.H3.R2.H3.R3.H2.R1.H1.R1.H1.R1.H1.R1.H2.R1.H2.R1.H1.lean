import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-
Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1`:
for every positive level `N <= 300` and every weight-2 cusp form `f` on `Gamma0(N)`, the real
theta-type q-series `sum_n a_n(f) * exp(-n * t)` is `O(1)` as `t -> 0+`.

Proof overview:
1. For `t > 0`, put `u = 2 * pi / t > 0` and `tau = I * (t / (2 * pi)) = I * u⁻¹` in the upper
   half-plane. Since `1` is a strict period of `Gamma0(N)`, `ModularForm.hasSum_qExpansion`
   identifies `sum_n a_n(f) * exp(-n * t)` with `f(I * u⁻¹)`.
2. Let `g = CuspForm.translate f S` be the weight-2 cusp form on the conjugate arithmetic subgroup
   `S⁻¹ * Gamma0(N) * S`. The slash action identity yields `f(I * u⁻¹) = -u^2 * g(I * u)`.
3. Since `g` is a cusp form on an arithmetic subgroup, `CuspFormClass.exp_decay_atImInfty'` gives
   `C > 0` and `M >= 0` such that `‖g(I * u)‖ <= M * exp(-C * u)` for all sufficiently large `u`.
4. By the elementary bound `(C * u / 2)^2 <= exp(C * u)` for `u > 0`, we obtain
   `u^2 * exp(-C * u) <= 4 / C^2`, so `‖f(I * u⁻¹)‖ <= M * (4 / C^2)` for all sufficiently small
   `t > 0`, establishing `O(1)` as `t -> 0+`.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.RatBsdCuspDecayLe300Sub2

open Asymptotics Complex Filter MatrixGroups UpperHalfPlane
open scoped Pointwise Real Topology

private lemma one_mem_strictPeriods_gamma0 (N : ℕ) :
    (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine ⟨ModularGroup.T, ?_, ?_⟩
  · rw [SetLike.mem_coe, CongruenceSubgroup.Gamma0_mem]
    simp [ModularGroup.T]
  · apply Units.ext
    rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.T]

private lemma isArithmetic_conj_S_gamma0 (N : ℕ) [NeZero N] :
    Subgroup.IsArithmetic
      (ConjAct.toConjAct (ModularGroup.S : GL (Fin 2) ℝ)⁻¹ •
        ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))) := by
  convert Subgroup.IsArithmetic.conj
    ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
    ↑(ModularGroup.S⁻¹)
  simp only [ModularGroup.S_inv, ← map_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]

private lemma qExpansion_tsum_eq_apply (N : ℕ)
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, (qExpansion 1 f).coeff n * (Real.exp (-(n : ℝ) * t) : ℂ)) =
      f (ofComplex (Complex.I * ((t / (2 * Real.pi) : ℝ) : ℂ))) := by
  have h1 : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods :=
    one_mem_strictPeriods_gamma0 N
  have : Fact (IsCusp OnePoint.infty
      ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hsum := ModularForm.hasSum_qExpansion f one_pos h1
    (ofComplex (Complex.I * ((t / (2 * Real.pi) : ℝ) : ℂ)))
  have hpos : 0 < t / (2 * Real.pi) := div_pos ht Real.two_pi_pos
  have him : 0 < (Complex.I * ((t / (2 * Real.pi) : ℝ) : ℂ)).im := by
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    simpa using hpos
  have hq : Function.Periodic.qParam (1 : ℝ)
      ((ofComplex (Complex.I * ((t / (2 * Real.pi) : ℝ) : ℂ)) : ℍ) : ℂ) =
      (Real.exp (-t) : ℂ) := by
    rw [ofComplex_apply_of_im_pos him]
    rw [Function.Periodic.qParam, Complex.ofReal_exp]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    calc
      2 * (Real.pi : ℂ) * Complex.I * (Complex.I * ((t : ℂ) / (2 * (Real.pi : ℂ)))) / 1
          = (2 * (Real.pi : ℂ) / (2 * (Real.pi : ℂ))) * (Complex.I * Complex.I) * (t : ℂ) := by
            ring
      _ = 1 * (-1) * (t : ℂ) := by
            rw [div_self (mul_ne_zero two_ne_zero hpi), Complex.I_mul_I]
      _ = -(t : ℂ) := by ring
  have hterm : (fun n : ℕ ↦ (qExpansion 1 f).coeff n * (Real.exp (-(n : ℝ) * t) : ℂ)) =
      (fun n : ℕ ↦ (qExpansion 1 f).coeff n *
        Function.Periodic.qParam (1 : ℝ)
          ((ofComplex (Complex.I * ((t / (2 * Real.pi) : ℝ) : ℂ)) : ℍ) : ℂ) ^ n) := by
    funext n
    rw [hq, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 1
    congr 1
    congr 1
    ring
  rw [hterm]
  exact hsum.tsum_eq

private lemma slash_S_imaginary (N : ℕ)
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    {u : ℝ} (hu : 0 < u) :
    f (ofComplex (Complex.I * ((u⁻¹ : ℝ) : ℂ))) =
      Complex.I ^ (2 : ℤ) * ((u : ℂ) ^ (2 : ℤ)) *
        (CuspForm.translate f ModularGroup.S) (ofComplex (Complex.I * (u : ℂ))) := by
  have hu_inv : 0 < u⁻¹ := inv_pos.mpr hu
  have him_u : 0 < (Complex.I * (u : ℂ)).im := by
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    simpa using hu
  have him_uinv : 0 < (Complex.I * ((u⁻¹ : ℝ) : ℂ)).im := by
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    simpa using hu_inv
  rw [CuspForm.coe_translate, ModularForm.SL_slash, ModularForm.slash_def]
  suffices f (ofComplex (Complex.I * ((u⁻¹ : ℝ) : ℂ))) =
      Complex.I ^ (2 : ℤ) * ((u : ℂ) ^ (2 : ℤ)) *
        (f ((ModularGroup.S : GL (Fin 2) ℝ) • ofComplex (Complex.I * (u : ℂ))) *
          (ofComplex (Complex.I * (u : ℂ)) : ℂ) ^ (-2 : ℤ)) by
    simpa [UpperHalfPlane.σ, UpperHalfPlane.denom] using this
  rw [ofComplex_apply_of_im_pos him_u, mul_comm (f _), ← mul_assoc, ← mul_zpow, zpow_neg]
  have hIu : Complex.I * (u : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne')
  rw [mul_inv_cancel₀ (zpow_ne_zero 2 hIu), one_mul]
  congr 1
  ext
  rw [UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  rw [UpperHalfPlane.num, UpperHalfPlane.denom, ofComplex_apply_of_im_pos him_uinv]
  simp [div_eq_mul_inv, mul_comm]

private lemma sq_mul_exp_neg_le {C u : ℝ} (hC : 0 < C) (hu : 0 < u) :
    u ^ 2 * Real.exp (-C * u) ≤ 4 / C ^ 2 := by
  have hx : 0 < C * u / 2 := by positivity
  have h1 : C * u / 2 ≤ Real.exp (C * u / 2) :=
    le_trans (by linarith) (Real.add_one_le_exp (C * u / 2))
  have h2 : (C * u / 2) ^ 2 ≤ Real.exp (C * u) := by
    have hsq := mul_self_le_mul_self hx.le h1
    calc
      (C * u / 2) ^ 2 = (C * u / 2) * (C * u / 2) := sq _
      _ ≤ Real.exp (C * u / 2) * Real.exp (C * u / 2) := hsq
      _ = Real.exp (C * u / 2 + C * u / 2) := (Real.exp_add _ _).symm
      _ = Real.exp (C * u) := by ring_nf
  have hexp_pos : 0 < Real.exp (C * u) := Real.exp_pos (C * u)
  rw [show -C * u = -(C * u) by ring, Real.exp_neg]
  rw [show u ^ 2 * (Real.exp (C * u))⁻¹ = u ^ 2 / Real.exp (C * u) by rw [div_eq_mul_inv]]
  rw [div_le_div_iff₀ hexp_pos (sq_pos_of_pos hC)]
  nlinarith

private lemma cuspForm_qExpansion_isBigO_one (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    (fun t : ℝ ↦ ∑' n : ℕ, (qExpansion 1 f).coeff n * (Real.exp (-(n : ℝ) * t) : ℂ))
      =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  let g := CuspForm.translate f ModularGroup.S
  have : Subgroup.IsArithmetic
      (ConjAct.toConjAct (ModularGroup.S : GL (Fin 2) ℝ)⁻¹ •
        ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))) :=
    isArithmetic_conj_S_gamma0 N
  obtain ⟨C, hCpos, hCO⟩ := CuspFormClass.exp_decay_atImInfty' g
  rw [Asymptotics.isBigO_iff] at hCO
  obtain ⟨M, hM⟩ := hCO
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hM
  obtain ⟨Y, hY⟩ := hM
  have hY' : 0 < max Y 1 := lt_of_lt_of_le zero_lt_one (le_max_right Y 1)
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  rw [Asymptotics.isBigO_iff]
  refine ⟨max M 0 * (4 / C ^ 2), ?_⟩
  have hmem : Set.Ioo (0 : ℝ) (2 * Real.pi / max Y 1) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (div_pos Real.two_pi_pos hY')
  filter_upwards [hmem] with t ht
  have htpos : 0 < t := ht.1
  have hu_pos : 0 < 2 * Real.pi / t := div_pos Real.two_pi_pos htpos
  have hu_ge_Y : Y ≤ 2 * Real.pi / t := by
    have h1 : max Y 1 < 2 * Real.pi / t := by
      rw [lt_div_iff₀ htpos]
      have h2 := (lt_div_iff₀ hY').mp ht.2
      linarith
    exact le_trans (le_max_left Y 1) h1.le
  rw [qExpansion_tsum_eq_apply N f htpos]
  have hu_inv : (2 * Real.pi / t)⁻¹ = t / (2 * Real.pi) := by field_simp
  rw [← hu_inv, slash_S_imaginary N f hu_pos]
  set u : ℝ := 2 * Real.pi / t
  have him_u : (ofComplex (Complex.I * (u : ℂ))).im = u := by
    have him0 : 0 < (Complex.I * (u : ℂ)).im := by
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      simpa using hu_pos
    rw [← UpperHalfPlane.coe_im, ofComplex_apply_of_im_pos him0]
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hg_bound : ‖g (ofComplex (Complex.I * (u : ℂ)))‖ ≤ M * Real.exp (-C * u) := by
    have h := hY u hu_ge_Y (ofComplex (Complex.I * (u : ℂ))) him_u
    simpa [him_u, Real.norm_of_nonneg (Real.exp_pos (-C * u)).le] using h
  have hg_bound' : ‖g (ofComplex (Complex.I * (u : ℂ)))‖ ≤ max M 0 * Real.exp (-C * u) :=
    le_trans hg_bound
      (mul_le_mul_of_nonneg_right (le_max_left M 0) (Real.exp_pos (-C * u)).le)
  have hnorm_pref : ‖Complex.I ^ (2 : ℤ) * (u : ℂ) ^ (2 : ℤ)‖ = u ^ 2 := by
    rw [norm_mul, norm_zpow, norm_zpow, Complex.norm_I, one_zpow, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hu_pos.le, zpow_ofNat]
  rw [norm_mul, hnorm_pref, norm_one, mul_one]
  calc
    u ^ 2 * ‖g (ofComplex (Complex.I * (u : ℂ)))‖
        ≤ u ^ 2 * (max M 0 * Real.exp (-C * u)) :=
          mul_le_mul_of_nonneg_left hg_bound' (sq_nonneg u)
    _ = max M 0 * (u ^ 2 * Real.exp (-C * u)) := by ring
    _ ≤ max M 0 * (4 / C ^ 2) :=
          mul_le_mul_of_nonneg_left (sq_mul_exp_neg_le hCpos hu_pos) hM0

end OMA.RatBsdCuspDecayLe300Sub2

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  fun N _ _ f ↦ OMA.RatBsdCuspDecayLe300Sub2.cuspForm_qExpansion_isBigO_one N f
