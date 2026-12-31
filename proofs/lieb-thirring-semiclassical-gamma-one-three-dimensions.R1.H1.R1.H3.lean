import OMAReductions.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1_H1_R1

-- Step lieb-thirring-semiclassical-gamma-one-three-dimensions.R1.H1.R1.H3
-- Credit: @charlesbreeze
-- Credit: GPT-6 (mollification, energy convergence and verification)
-- Credit: @nlhoahiep (statement), @bigdog69-lab (first reduction), @Qwert-ly (formulation and Fatou argument in passLimit)
-- Credit: L. Schimmer (kinetic duality reference in R1)
-- Source: https://arxiv.org/abs/2203.06051
-- Source: https://lefttosolve.com/p/lieb-thirring-semiclassical-gamma-one-three-dimensions
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404005
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/419141
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ad9f34db09d0f27e7e04347751f30bc203c71c7b/reductions/lieb-thirring-semiclassical-gamma-one-three-dimensions.R1.H1.R1.lean

/-!
A normalized smooth approximation in three dimensions.

Mollify at scale 1/(n+1) and multiply by a smooth cutoff at scale n+1.
The weak derivative identity commutes with mollification by testing with
a reflected bump. Each mollified field contracts in L². The product-rule
error from the cutoff vanishes in energy, so Fatou gives the matching lower
bound. Finally shift past any zero terms and normalize by the L² mass.
-/

open OMA.S_lieb_thirring_semiclassical_gamma_one_three_dimensions
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal Topology Convolution
noncomputable section
namespace SmoothApprox3


private def d (n : ℕ) : ℝ := 1 / (n + (1 : ℝ))

private lemma dpos (n : ℕ) : 0 < d n := by unfold d; positivity

private lemma dlim : Tendsto d atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private def bump (n : ℕ) : ContDiffBump (0 : E3) :=
  ⟨d n, 2 * d n, dpos n, by linarith [dpos n]⟩

private def K (n : ℕ) : E3 → ℝ := (bump n).normed volume

private lemma Kdiff (n : ℕ) : ContDiff ℝ 1 (K n) :=
  (bump n).contDiff_normed (n := 1)

private lemma Ksupp (n : ℕ) : HasCompactSupport (K n) :=
  (bump n).hasCompactSupport_normed

private def S (n : ℕ) (f : E3 → ℂ) := K n ⋆[lsmul ℝ ℝ, volume] f

variable {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ}

private lemma loc (hf : MemLp f 2) : LocallyIntegrable f volume :=
  hf.locallyIntegrable (by norm_num)

private lemma Sdiff (hf : MemLp f 2) (n : ℕ) : ContDiff ℝ 1 (S n f) :=
  (Ksupp n).contDiff_convolution_left (n := 1) (lsmul ℝ ℝ) (Kdiff n) (loc hf)

private lemma Slimit (hf : MemLp f 2) :
    ∀ᵐ x, Tendsto (fun n => S n f x) atTop (𝓝 (f x)) := by
  have hd : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) := by
    simpa only [bump, mul_zero] using dlim.const_mul 2
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := bump) (K := 2) hd (.of_forall fun _ => le_rfl) (loc hf)

private def e (i : Fin 3) : E3 := EuclideanSpace.single i 1

set_option maxHeartbeats 800000 in
private lemma Sgrad (hf : MemLp f 2) (hw : IsWeakGrad f g) (n : ℕ) (x : E3) (i : Fin 3) :
    fderiv ℝ (S n f) x (e i) = S n (g i) x := by
  have hc := Kdiff n
  have hs := Ksupp n
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := lsmul ℝ ℝ
  have hi := ((hs.fderiv ℝ).convolutionExists_left (L.precompL E3)
    (hc.continuous_fderiv one_ne_zero) (loc hf) x).integrable_swap
  have htest : ContDiff ℝ 1 (fun y => K n (x-y)) :=
    hc.comp (contDiff_const.sub contDiff_id)
  have hq := hw (fun y => K n (x-y)) htest (hs.comp_homeomorph (Homeomorph.subLeft x)) i
  have hd (y : E3) : fderiv ℝ (fun z => K n (x-z)) y (e i) =
      -(fderiv ℝ (K n) (x-y) (e i)) := by
    have h := (hc.differentiable one_ne_zero (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    change fderiv ℝ (K n ∘ HSub.hSub x) y (e i) = _
    rw [h.fderiv]
    simp
  change (∫ y, f y * (fderiv ℝ (fun z => K n (x-z)) y (e i) : ℂ)) = _ at hq
  simp only [hd, Complex.ofReal_neg, mul_neg, integral_neg, neg_inj] at hq
  unfold S
  rw [(hs.hasFDerivAt_convolution_left L hc (loc hf) x).fderiv,
    convolution_eq_swap, ContinuousLinearMap.integral_apply hi, convolution_eq_swap]
  simpa only [L, precompL_apply, lsmul_apply, Complex.real_smul, mul_comm] using hq

private def energy (f : E3 → ℂ) : ℝ := ∫ x, ‖f x‖ ^ 2

private lemma sqInt (hf : MemLp f 2) : Integrable (fun x => ‖f x‖ ^ 2) := by
  exact MemLp.integrable_norm_pow (p := 2) (by simpa using hf) (by decide)

private def W (n : ℕ) (f : E3 → ℂ) : E3 → ℝ :=
  K n ⋆[lsmul ℝ ℝ, volume] (fun x => ‖f x‖ ^ 2)

-- Apply 2ab ≤ a² + b² with a equal to the norm of the average.
set_option maxHeartbeats 800000 in
private lemma point_bound (hf : MemLp f 2) (n : ℕ) (x : E3) :
    ‖S n f x‖ ^ 2 ≤ W n f x := by
  let u : E3 → ℂ := fun y => K n y • f (x-y)
  let a := ‖S n f x‖
  have hu : Integrable u :=
    ((Ksupp n).convolutionExists_left (lsmul ℝ ℝ) (Kdiff n).continuous (loc hf) x).integrable
  have hv : Integrable (fun y => K n y * ‖f (x-y)‖ ^ 2) :=
    ((Ksupp n).convolutionExists_left (lsmul ℝ ℝ) (Kdiff n).continuous
      (sqInt hf).locallyIntegrable x).integrable
  have hK : Integrable (K n) := (bump n).integrable_normed
  have massK : ∫ y, K n y = 1 := (bump n).integral_normed
  have h1 : a ≤ ∫ y, ‖u y‖ := norm_integral_le_integral_norm u
  have h2 : (∫ y, 2*a*‖u y‖) ≤
      ∫ y, K n y * a^2 + K n y * ‖f (x-y)‖ ^ 2 := by
    refine integral_mono (hu.norm.const_mul _) ((hK.mul_const _).add hv) ?_
    intro y
    have hp : 0 ≤ K n y := (bump n).nonneg_normed y
    change 2*a*‖K n y • f (x-y)‖ ≤ K n y * a^2 + K n y * ‖f (x-y)‖ ^ 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
    nlinarith only [mul_nonneg hp (sq_nonneg (a-‖f (x-y)‖))]
  rw [integral_const_mul, integral_add (hK.mul_const _) hv, integral_mul_const, massK] at h2
  have ha : 0 ≤ a := norm_nonneg _
  change a ^ 2 ≤ ∫ y, K n y * ‖f (x-y)‖ ^ 2
  nlinarith only [h2, mul_le_mul_of_nonneg_left h1 ha]

private lemma Sbound (hf : MemLp f 2) (n : ℕ) :
    Integrable (fun x => ‖S n f x‖ ^ 2) ∧ energy (S n f) ≤ energy f := by
  have hk : Integrable (K n) := (bump n).integrable_normed
  have hw : Integrable (W n f) := hk.integrable_convolution (lsmul ℝ ℝ) (sqInt hf)
  have h : Integrable (fun x => ‖S n f x‖ ^ 2) := by
    apply hw.mono' ((Sdiff hf n).continuous.norm.pow 2).aestronglyMeasurable
    filter_upwards with x
    change ‖‖S n f x‖ ^ 2‖ ≤ W n f x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact point_bound hf n x
  refine ⟨h, (integral_mono h hw (point_bound hf n)).trans_eq ?_⟩
  have hm : ∫ y, K n y = 1 := (bump n).integral_normed
  unfold W energy
  rw [integral_convolution _ hk (sqInt hf), hm, lsmul_apply, one_smul]

-- Fatou gives the reverse inequality in the limit. This step follows
-- @Qwert-ly's passLimit in the parent with a varying upper bound.
private lemma energy_limit {U : ℕ → E3 → ℂ} {B : ℕ → ℝ}
    (hf : MemLp f 2) (hu : ∀ n, Integrable (fun x => ‖U n x‖ ^ 2))
    (hl : ∀ᵐ x, Tendsto (fun n => U n x) atTop (𝓝 (f x)))
    (hb : Tendsto B atTop (𝓝 (energy f))) (hub : ∀ n, energy (U n) ≤ B n) :
    Tendsto (fun n => energy (U n)) atTop (𝓝 (energy f)) := by
  let V := fun n x => ENNReal.ofReal (‖U n x‖ ^ 2)
  have low : ENNReal.ofReal (energy f) ≤
      liminf (fun n => ENNReal.ofReal (energy (U n))) atTop := by
    unfold energy
    rw [ofReal_integral_eq_lintegral_ofReal (sqInt hf) (.of_forall fun _ => sq_nonneg _)]
    calc
      _ = ∫⁻ x, liminf (fun n => V n x) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [hl] with x hx
        exact (ENNReal.tendsto_ofReal (hx.norm.pow 2)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, V n x) atTop :=
        lintegral_liminf_le' (f := V) (fun n => (hu n).1.aemeasurable.ennreal_ofReal)
      _ = _ := by
        congr 1
        funext n
        exact (ofReal_integral_eq_lintegral_ofReal (hu n)
          (.of_forall fun _ => sq_nonneg _)).symm
  have high : limsup (fun n => ENNReal.ofReal (energy (U n))) atTop ≤
      ENNReal.ofReal (energy f) :=
    (limsup_le_limsup (v := fun n => ENNReal.ofReal (B n))
      (.of_forall fun n => ENNReal.ofReal_le_ofReal (hub n))).trans_eq
        (ENNReal.tendsto_ofReal hb).limsup_eq
  have hn (F : E3 → ℂ) : 0 ≤ energy F := integral_nonneg fun _ => sq_nonneg _
  have h := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
    (tendsto_of_le_liminf_of_limsup_le low high)
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (hn _)] using h

private def cutoff : ContDiffBump (0 : E3) := ⟨1, 2, by norm_num, by norm_num⟩

private def C (n : ℕ) (x : E3) : ℝ := cutoff (d n • x)

private def U (n : ℕ) (f : E3 → ℂ) : E3 → ℂ := C n • S n f

private lemma cut_diff : ContDiff ℝ 1 (cutoff : E3 → ℝ) :=
  cutoff.contDiff (n := 1)

private lemma Cdiff (n : ℕ) : ContDiff ℝ 1 (C n) :=
  cut_diff.comp (contDiff_id.const_smul (d n))

private lemma Cnorm (n : ℕ) (x : E3) : ‖C n x‖ ≤ 1 := by
  unfold C
  rw [Real.norm_eq_abs, abs_of_nonneg cutoff.nonneg]
  exact cutoff.le_one

private lemma Udiff (hf : MemLp f 2) (n : ℕ) : ContDiff ℝ 1 (U n f) :=
  (Cdiff n).smul (Sdiff hf n)

private lemma Usupp (n : ℕ) (f : E3 → ℂ) : HasCompactSupport (U n f) := by
  have hc : HasCompactSupport (C n) := cutoff.hasCompactSupport.comp_smul (dpos n).ne'
  exact hc.smul_right

private lemma scale_limit (x : E3) : Tendsto (fun n => d n • x) atTop (𝓝 (0 : E3)) := by
  simpa only [zero_smul] using dlim.smul_const x

private lemma Clim (x : E3) : Tendsto (fun n => C n x) atTop (𝓝 1) := by
  have k : cutoff 0 = 1 :=
    cutoff.one_of_mem_closedBall (Metric.mem_closedBall_self cutoff.rIn_pos.le)
  have h := (cut_diff.continuous.tendsto 0).comp (scale_limit x)
  rw [k] at h
  exact h

private lemma Ulim (hf : MemLp f 2) :
    ∀ᵐ x, Tendsto (fun n => U n f x) atTop (𝓝 (f x)) := by
  filter_upwards [Slimit hf] with x hx
  change Tendsto (fun n => C n x • S n f x) atTop _
  simpa only [one_smul] using (Clim x).smul hx

private lemma Ubound (hf : MemLp f 2) (n : ℕ) :
    Integrable (fun x => ‖U n f x‖ ^ 2) ∧ energy (U n f) ≤ energy f := by
  have hle (x : E3) : ‖U n f x‖ ^ 2 ≤ ‖S n f x‖ ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖C n x • S n f x‖ ≤ _
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Cnorm n x)
  obtain ⟨hi, h⟩ := Sbound hf n
  have hu : Integrable (fun x => ‖U n f x‖ ^ 2) := by
    apply hi.mono' ((Udiff hf n).continuous.norm.pow 2).aestronglyMeasurable
    filter_upwards with x
    change ‖‖U n f x‖ ^ 2‖ ≤ ‖S n f x‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle x
  exact ⟨hu, (integral_mono hu hi hle).trans h⟩

private def D (i : Fin 3) (f : E3 → ℂ) (x : E3) := fderiv ℝ f x (e i)

private def slope (i : Fin 3) (x : E3) := fderiv ℝ (cutoff : E3 → ℝ) x (e i)

private lemma slope_cont (i : Fin 3) : Continuous (slope i) :=
  (cut_diff.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma DU (hf : MemLp f 2) (hw : IsWeakGrad f g)
    (i : Fin 3) (n : ℕ) (x : E3) :
    D i (U n f) x = C n x • S n (g i) x +
      (d n * slope i (d n • x)) • S n f x := by
  have hc : fderiv ℝ (C n) x (e i) = d n * slope i (d n • x) := by
    have h := (cut_diff.differentiable one_ne_zero (d n • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (d n))
    change fderiv ℝ ((cutoff : E3 → ℝ) ∘ HSMul.hSMul (d n)) x (e i) = _
    rw [h.fderiv]
    simp [slope]
  have h := ((Cdiff n).differentiable one_ne_zero x).hasFDerivAt.smul
    (((Sdiff hf n).differentiable one_ne_zero x).hasFDerivAt)
  unfold D U
  rw [h.fderiv, add_apply, smul_apply, smulRight_apply, hc, Sgrad hf hw]

private lemma DUlim (hf : MemLp f 2) (hg : ∀ i, MemLp (g i) 2) (hw : IsWeakGrad f g)
    (i : Fin 3) :
    ∀ᵐ x, Tendsto (fun n => D i (U n f) x) atTop (𝓝 (g i x)) := by
  filter_upwards [Slimit hf, Slimit (hg i)] with x hx hy
  have hs := ((slope_cont i).tendsto 0).comp (scale_limit x)
  simpa only [DU hf hw, Function.comp_def, one_smul, zero_mul, zero_smul, add_zero]
    using ((Clim x).smul hy).add ((dlim.mul hs).smul hx)

private lemma weighted_square (a b B r : ℝ) (hr : 0 ≤ r) :
    (a + r * B * b)^2 ≤ (1+r)*a^2 + (r+r^2)*B^2*b^2 := by
  nlinarith only [mul_nonneg hr (sq_nonneg (a-B*b))]

set_option maxHeartbeats 600000 in
private lemma DUbound (hf : MemLp f 2) (hg : ∀ i, MemLp (g i) 2) (hw : IsWeakGrad f g)
    (i : Fin 3) (B : ℝ) (hB : ∀ x, ‖slope i x‖ ≤ B) (n : ℕ) :
    Integrable (fun x => ‖D i (U n f) x‖ ^ 2) ∧
    energy (D i (U n f)) ≤ (1 + d n) * energy (g i) +
      ((d n + (d n)^2) * B^2) * energy f := by
  have hp := (dpos n).le
  have hle (x : E3) : ‖D i (U n f) x‖ ^ 2 ≤
      (1 + d n) * ‖S n (g i) x‖ ^ 2 + ((d n + (d n)^2) * B^2) * ‖S n f x‖ ^ 2 := by
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      (weighted_square _ _ _ _ hp)
    rw [DU hf hw]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (Cnorm n x)
    · rw [norm_smul, norm_mul, Real.norm_of_nonneg hp]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB _) hp) (norm_nonneg _)
  obtain ⟨h1, h2⟩ := Sbound (hg i) n
  obtain ⟨h3, h4⟩ := Sbound hf n
  have hu := (h1.const_mul (1+d n)).add (h3.const_mul ((d n + (d n)^2) * B^2))
  have hc : Continuous (D i (U n f)) :=
    ((Udiff hf n).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : Integrable (fun x => ‖D i (U n f) x‖ ^ 2) := by
    apply hu.mono' (hc.norm.pow 2).aestronglyMeasurable
    filter_upwards with x
    change ‖‖D i (U n f) x‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle x
  refine ⟨hi, (integral_mono hi hu hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (h1.const_mul _) (h3.const_mul _), integral_const_mul, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
    (mul_le_mul_of_nonneg_left h4 (by positivity))

private lemma DUenergy (hf : MemLp f 2) (hg : ∀ i, MemLp (g i) 2) (hw : IsWeakGrad f g)
    (i : Fin 3) :
    Tendsto (fun n => energy (D i (U n f))) atTop (𝓝 (energy (g i))) := by
  obtain ⟨B, hB⟩ := (cutoff.hasCompactSupport.fderiv_apply ℝ (e i)).exists_bound_of_continuous
    (slope_cont i)
  have h := DUbound hf hg hw i B hB
  refine energy_limit (hg i) (fun n => (h n).1) (DUlim hf hg hw i) ?_ (fun n => (h n).2)
  simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add dlim).mul_const (energy (g i))).add
    (((dlim.add (dlim.pow 2)).mul_const (B^2)).mul_const (energy f))

private lemma scale_energy (a : ℝ) (F : E3 → ℂ) :
    energy (fun x => a • F x) = a^2 * energy F := by
  unfold energy
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul]

private lemma scale_derivative (a : ℝ) {F : E3 → ℂ} (h : ContDiff ℝ 1 F) (i : Fin 3) :
    energy (D i (fun x => a • F x)) = a^2 * energy (D i F) := by
  rw [← scale_energy]
  congr 1
  funext x
  unfold D
  rw [fderiv_fun_const_smul (h.differentiable one_ne_zero x), smul_apply]

end SmoothApprox3
end
open SmoothApprox3

set_option maxHeartbeats 600000 in
theorem OMA.solution :
    OMA.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1_H1_R1.H3 := by
  intro f g hf hg hw hm
  change energy f = 1 at hm
  have h : Tendsto (fun n => energy (U n f)) atTop (𝓝 (energy f)) :=
    energy_limit hf (fun n => (Ubound hf n).1) (Ulim hf) tendsto_const_nhds
      (fun n => (Ubound hf n).2)
  rw [hm] at h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds zero_lt_one))
  let a : ℕ → ℝ := fun n => (Real.sqrt (energy (U (n + N) f)))⁻¹
  have ha : Tendsto a atTop (𝓝 1) := by
    have hi := (h.comp (tendsto_add_atTop_nat N)).sqrt
    rw [Real.sqrt_one] at hi
    simpa only [inv_one, a, Function.comp_def] using hi.inv₀ one_ne_zero
  refine ⟨fun n x => a n • U (n + N) f x, ?_, ?_, ?_⟩
  · intro n
    have he : 0 < energy (U (n + N) f) := hN _ (Nat.le_add_left _ _)
    refine ⟨(Udiff hf _).const_smul _, (Usupp _ f).comp_left (g := fun z => a n • z) (smul_zero _), ?_⟩
    change energy (fun x => a n • U (n + N) f x) = 1
    rw [scale_energy]
    unfold a
    rw [inv_pow, Real.sq_sqrt he.le, inv_mul_cancel₀ he.ne']
  · filter_upwards [Ulim hf] with x hx
    simpa only [Function.comp_def, one_smul] using ha.smul (hx.comp (tendsto_add_atTop_nat N))
  · change Tendsto (fun n => ∑ i, energy (D i (fun x => a n • U (n + N) f x)))
      atTop (𝓝 (∑ i, energy (g i)))
    refine tendsto_finsetSum _ fun i _ => ?_
    simp only [scale_derivative _ (Udiff hf _) i]
    simpa only [Function.comp_def, one_pow, one_mul] using
      (ha.pow 2).mul ((DUenergy hf hg hw i).comp (tendsto_add_atTop_nat N))
