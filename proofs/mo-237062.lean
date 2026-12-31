import OMAStatements.S_mo_237062
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Disproof of MathOverflow 237062

Without an assumption on the divergence or derivatives of the magnetic potential `b`, interior
`H²_loc` regularity fails for `-∇^b · (A(x) ∇^b v) + c v = f` in every dimension `n ≥ 3`, even
for the constant identity matrix `A(x) = I_n` (smooth and uniformly elliptic), `c ≡ 0`, `f ≡ 0`,
and compactly supported bounded `b ∈ L^∞_c(ℝⁿ; ℝⁿ) ⊂ L^{n, ∞}(ℝⁿ; ℝⁿ)`.

Using a smooth cutoff `η(x) = ∏_i ψ(x_i)` supported in `[-2, 2]ⁿ` with `η ≡ 1` on `[-1, 1]ⁿ`,
set `θ(x) = η(x) |x_0|`, `b = -∇θ`, and `v = exp(i θ)`. Then `b ∈ L^∞_c ⊂ L^{n, ∞}`, `v ∈ H¹_loc`
with weak gradient `dv_j = i (∂_j θ) v = -i b_j v`, and the covariant gradient vanishes
identically (`∇^b v ≡ 0`), so `v` is a global weak solution of `-∇^b · (I_n ∇^b v) = 0`. However,
`dv_0(x) = i sgn(x_0) exp(i |x_0|)` on `(-1, 1)ⁿ` has a jump of `2 i` across `{x_0 = 0}`: testing
against concentrated smooth bumps `Φ_m(x) = ψ(m x_0) ∏_{j ≠ 0} ψ(2 x_j)` gives
`|∫ dv_0 · ∂_0 Φ_m| → 2 (∫ ψ(2 s) ds)^{n-1} > 0` while `‖Φ_m‖_{L²} = O(m^{-1/2}) → 0`, ruling out
any weak derivative `∂_0 (dv_0) ∈ L²_loc(ℝⁿ)` and proving `v ∉ H²_loc(ℝⁿ)`.
-/

namespace MO237062

open MeasureTheory Filter Topology Set OMA.S_mo_237062

noncomputable section

private abbrev R3 : Type := Fin 3 → ℝ

private def bump1 (s : ℝ) : ℝ :=
  Real.smoothTransition (2 - s) * Real.smoothTransition (2 + s)

private lemma bump1_contDiff : ContDiff ℝ (⊤ : ℕ∞) bump1 :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

private lemma bump1_nonneg (s : ℝ) : 0 ≤ bump1 s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma bump1_le_one (s : ℝ) : bump1 s ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

private lemma bump1_eq_one {s : ℝ} (hs : |s| ≤ 1) : bump1 s = 1 := by
  rcases abs_le.mp hs with ⟨h1, h2⟩
  rw [bump1, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

private lemma bump1_eq_zero {s : ℝ} (hs : 2 ≤ |s|) : bump1 s = 0 := by
  rcases le_abs.mp hs with h | h
  · rw [bump1, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [bump1, Real.smoothTransition.zero_of_nonpos (x := 2 + s) (by linarith), mul_zero]

private lemma bump1_hasCompactSupport : HasCompactSupport bump1 :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -2) (b := 2)) fun s hs => by
    have hlt : |s| < 2 := not_le.mp fun hge => hs (bump1_eq_zero hge)
    exact ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩

private def eta (x : R3) : ℝ := ∏ i : Fin 3, bump1 (x i)

private lemma eta_contDiff : ContDiff ℝ (⊤ : ℕ∞) eta :=
by
  have h : eta = fun x : R3 => bump1 (x 0) * bump1 (x 1) * bump1 (x 2) := by
    ext x; simp [eta, Fin.prod_univ_three, mul_assoc]
  rw [h]
  exact ((bump1_contDiff.comp (contDiff_apply ℝ ℝ 0)).mul
    (bump1_contDiff.comp (contDiff_apply ℝ ℝ 1))).mul
    (bump1_contDiff.comp (contDiff_apply ℝ ℝ 2))

private lemma eta_eq_zero {x : R3} (hx : ∃ i : Fin 3, 2 ≤ |x i|) : eta x = 0 := by
  rcases hx with ⟨i, hi⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i) (bump1_eq_zero hi)

private lemma eta_eq_one {x : R3} (hx : ∀ i : Fin 3, |x i| ≤ 1) : eta x = 1 :=
  Finset.prod_eq_one fun i _ => bump1_eq_one (hx i)

private lemma eta_abs_le_one (x : R3) : |eta x| ≤ 1 := by
  have hnn : 0 ≤ eta x := Finset.prod_nonneg fun i _ => bump1_nonneg (x i)
  rw [abs_of_nonneg hnn]
  exact Finset.prod_le_one (fun i _ => bump1_nonneg (x i)) fun i _ => bump1_le_one (x i)

private def deta (i : Fin 3) (x : R3) : ℝ :=
  deriv (fun s : ℝ => eta (Function.update x i s)) (x i)

private lemma hasDerivAt_eta_update (i : Fin 3) (x : R3) (s : ℝ) :
    HasDerivAt (fun r : ℝ => eta (Function.update x i r))
      (deta i (Function.update x i s)) s := by
  have hupd : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => Function.update x i r) :=
    contDiff_pi.mpr fun j => by
      by_cases hji : j = i
      · subst hji
        have he : (fun r : ℝ => Function.update x j r j) = id :=
          funext fun r => Function.update_self j r x
        rw [he]; exact contDiff_id
      · simpa [Function.update_of_ne hji] using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ => x j)
  have hd : DifferentiableAt ℝ (fun r : ℝ => eta (Function.update x i r)) s :=
    ((eta_contDiff.comp hupd).differentiable (by simp)) s
  have heq : (fun r : ℝ => eta (Function.update (Function.update x i s) i r)) =
      fun r : ℝ => eta (Function.update x i r) := by
    ext r; rw [Function.update_idem]
  simpa [deta, Function.update_self, heq] using hd.hasDerivAt

private lemma deta_cont (i : Fin 3) : Continuous (deta i) := by
  have heq : deta i = fun x : R3 =>
      deriv bump1 (x i) * ∏ j ∈ Finset.univ.erase i, bump1 (x j) := by
    ext x
    have hfn : (fun s : ℝ => eta (Function.update x i s)) =
        fun s : ℝ => bump1 s * ∏ j ∈ Finset.univ.erase i, bump1 (x j) := by
      ext s; unfold eta
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [deta, hfn]
    exact (((bump1_contDiff.differentiable (by simp) (x i)).hasDerivAt).mul_const _).deriv
  rw [heq]
  exact ((bump1_contDiff.continuous_deriv (by simp)).comp (continuous_apply i)).mul
    (continuous_finsetProd _ fun j _ => bump1_contDiff.continuous.comp (continuous_apply j))

private lemma deta_eq_zero (i : Fin 3) {x : R3} (hx : ∃ j : Fin 3, 2 < |x j|) : deta i x = 0 := by
  rcases hx with ⟨j, hj⟩
  have hev : (fun s : ℝ => eta (Function.update x i s)) =ᶠ[𝓝 (x i)] fun _ => 0 := by
    by_cases hji : j = i
    · subst hji
      have ho : IsOpen {s : ℝ | 2 < |s|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [ho.mem_nhds hj] with s hs
      exact eta_eq_zero ⟨j, by simpa using hs.le⟩
    · exact Eventually.of_forall fun s =>
        eta_eq_zero ⟨j, by simpa [Function.update_of_ne hji] using hj.le⟩
  simp [deta, hev.deriv_eq]

private def theta (x : R3) : ℝ := eta x * |x 0|

private def dtheta (i : Fin 3) (x : R3) : ℝ :=
  deta i x * |x 0| + if i = 0 then eta x * (if 0 ≤ x 0 then 1 else -1) else 0

private def bField (x : R3) (i : Fin 3) : ℝ := -dtheta i x

private def vFun (x : R3) : ℂ := Complex.exp (Complex.I * (theta x : ℂ))

private def dvFun (i : Fin 3) (x : R3) : ℂ := Complex.I * (dtheta i x : ℂ) * vFun x

private lemma vFun_norm (x : R3) : ‖vFun x‖ = 1 := by
  simpa [vFun, mul_comm Complex.I] using Complex.norm_exp_ofReal_mul_I (theta x)

private lemma dtheta_aemeas (i : Fin 3) : AEStronglyMeasurable (dtheta i) volume := by
  unfold dtheta
  refine ((deta_cont i).mul (continuous_abs.comp (continuous_apply 0))).aestronglyMeasurable.add ?_
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    refine eta_contDiff.continuous.aestronglyMeasurable.mul ?_
    exact (Measurable.ite (measurableSet_Ici.preimage (measurable_pi_apply 0))
      measurable_const measurable_const).aestronglyMeasurable
  · simp only [hi, ↓reduceIte]; exact aestronglyMeasurable_const

private lemma dtheta_supp (i : Fin 3) {x : R3} (hx : x ∉ Metric.closedBall (0 : R3) 2) :
    dtheta i x = 0 := by
  have hlt : 2 < ‖x‖ := not_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, 2 < |x j| := by
    by_contra hall; simp only [not_exists, not_lt] at hall
    exact (hlt.trans_le ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      fun j => by simpa [Real.norm_eq_abs] using hall j)).false
  rw [dtheta, deta_eq_zero i ⟨j, hj⟩, eta_eq_zero ⟨j, hj.le⟩]; simp

private lemma dtheta_bdd : ∃ B : ℝ, 0 < B ∧ ∀ (i : Fin 3) (x : R3), |dtheta i x| ≤ B := by
  have h1 : ∀ i : Fin 3, ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : R3) 2, |deta i x| ≤ C := fun i => by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R3) 2).exists_bound_of_continuousOn
      (deta_cont i).continuousOn
    exact ⟨C, fun x hx => by simpa [Real.norm_eq_abs] using hC x hx⟩
  choose C hC using h1
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty C
  refine ⟨2 * max M 0 + 2, by positivity, fun i x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : R3) 2
  · have hx0 : |x 0| ≤ 2 := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm x 0).trans
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    have hdi : |deta i x| ≤ max M 0 :=
      (hC i x hx).trans ((Finset.le_sup' C (Finset.mem_univ i)).trans (le_max_left M 0))
    have hprod : abs (deta i x * abs (x 0)) ≤ 2 * max M 0 := by
      rw [abs_mul, abs_abs]
      calc |deta i x| * |x 0| ≤ max M 0 * 2 :=
            mul_le_mul hdi hx0 (abs_nonneg _) (le_max_right M 0)
        _ = 2 * max M 0 := by ring
    have hsec : |(if i = 0 then eta x * (if 0 ≤ x 0 then (1 : ℝ) else -1) else 0)| ≤ 1 := by
      by_cases hi : i = 0
      · by_cases hx0' : 0 ≤ x 0 <;> simp [hi, hx0', eta_abs_le_one x]
      · simp [hi]
    exact (abs_add_le _ _).trans (by linarith)
  · rw [dtheta_supp i hx, abs_zero]; positivity

private lemma bField_memWeakLp :
    MemWeakLp (3 : ℝ) (fun x : R3 => Real.sqrt (∑ i : Fin 3, (bField x i) ^ 2)) := by
  obtain ⟨B, hB, hbd⟩ := dtheta_bdd
  let g : R3 → ℝ := fun x => Real.sqrt (∑ i : Fin 3, (bField x i) ^ 2)
  have hgm : AEStronglyMeasurable g volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
        ((dtheta_aemeas i).neg).pow 2)
  have hg_le : ∀ x : R3, g x ≤ 2 * B := fun x => by
    dsimp [g, bField]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsum : ∑ i : Fin 3, (-dtheta i x) ^ 2 ≤ ∑ _i : Fin 3, B ^ 2 :=
      Finset.sum_le_sum fun i _ => by
        rw [neg_sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbd i x) 2
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    nlinarith
  have hg_supp : ∀ x : R3, x ∉ Metric.closedBall (0 : R3) 2 → g x = 0 := fun x hx => by
    simp [g, bField, dtheta_supp _ hx]
  let K : Set R3 := Metric.closedBall 0 2
  have hKfin : volume K < ⊤ := (isCompact_closedBall (0 : R3) 2).measure_lt_top
  let M : ℝ := 2 * B * (volume K).toReal ^ (1 / (3 : ℝ))
  refine ⟨M, by positivity, hgm, fun t ht => ?_⟩
  have hsub : {x : R3 | t < |g x|} ⊆ K := fun x hx => by
    by_contra hnot
    have : t < 0 := by simpa [hg_supp x hnot] using hx
    linarith
  refine ⟨lt_of_le_of_lt (measure_mono hsub) hKfin, ?_⟩
  by_cases htB : t ≤ 2 * B
  · have hvr : (volume {x : R3 | t < |g x|}).toReal ≤ (volume K).toReal :=
      ENNReal.toReal_mono hKfin.ne (measure_mono hsub)
    exact mul_le_mul htB (Real.rpow_le_rpow ENNReal.toReal_nonneg hvr (by norm_num))
      (by positivity) (by positivity)
  · have hemp : {x : R3 | t < |g x|} = ∅ :=
      eq_empty_of_forall_notMem fun x (hx : t < |g x|) =>
        (hx.trans_le ((abs_of_nonneg (Real.sqrt_nonneg _)).le.trans
          ((hg_le x).trans (le_of_not_ge htB)))).false
    have hz : volume {x : R3 | t < |g x|} = 0 := by rw [hemp, measure_empty]
    rw [hz, ENNReal.toReal_zero, Real.zero_rpow (by norm_num), mul_zero]
    positivity

private lemma vFun_memL2Loc : MemL2Loc vFun := fun K hK => by
  have : Fact (volume K < ⊤) := ⟨hK.measure_lt_top⟩
  have hc : Continuous vFun :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (eta_contDiff.continuous.mul (continuous_abs.comp (continuous_apply 0)))))
  exact MemLp.of_bound hc.aestronglyMeasurable 1 (.of_forall fun x => (vFun_norm x).le)

private lemma dvFun_memL2Loc (i : Fin 3) : MemL2Loc (dvFun i) := fun K hK => by
  obtain ⟨B, _, hbd⟩ := dtheta_bdd
  have : Fact (volume K < ⊤) := ⟨hK.measure_lt_top⟩
  have hm : AEStronglyMeasurable (dvFun i) (volume.restrict K) :=
    ((aestronglyMeasurable_const.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (dtheta_aemeas i))).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (eta_contDiff.continuous.mul
          (continuous_abs.comp (continuous_apply 0)))))).aestronglyMeasurable).restrict
  refine MemLp.of_bound hm B (.of_forall fun x => ?_)
  rw [dvFun, norm_mul, norm_mul, Complex.norm_I, one_mul, vFun_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  exact hbd i x

private lemma hasDerivAt_partial (i : Fin 3) {φ : R3 → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (x : R3) (s : ℝ) :
    HasDerivAt (fun r : ℝ => φ (Function.update x i r))
      (partialDeriv i φ (Function.update x i s)) s := by
  have hupd : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => Function.update x i r) :=
    contDiff_pi.mpr fun j => by
      by_cases hji : j = i
      · subst hji
        have he : (fun r : ℝ => Function.update x j r j) = id :=
          funext fun r => Function.update_self j r x
        rw [he]; exact contDiff_id
      · simpa [Function.update_of_ne hji] using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ => x j)
  have hd : DifferentiableAt ℝ (fun r : ℝ => φ (Function.update x i r)) s :=
    ((hφ.comp hupd).differentiable (by simp)) s
  have heq : (fun r : ℝ => φ (Function.update (Function.update x i s) i r)) =
      fun r : ℝ => φ (Function.update x i r) := by ext r; rw [Function.update_idem]
  simpa [partialDeriv, Function.update_self, heq] using hd.hasDerivAt

private lemma partialDeriv_contDiff (i : Fin 3) {φ : R3 → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i φ) := by
  have heq : partialDeriv i φ = fun x : R3 => fderiv ℝ φ x (Pi.single i 1) := by
    ext x
    have hu : HasDerivAt (fun s : ℝ => Function.update x i s)
        (Pi.single i (1 : ℝ) : R3) (x i) := by
      have heq' : (fun s : ℝ => Function.update x i s) =
          fun s : ℝ => x + (s - x i) • (Pi.single i (1 : ℝ) : R3) := by
        ext s j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
      rw [heq']
      have h1 := ((hasDerivAt_id' (x i)).sub_const (x i)).smul_const (Pi.single i (1 : ℝ) : R3)
      exact (h1.const_add x).congr_deriv (by simp)
    have hf : HasFDerivAt φ (fderiv ℝ φ x) (Function.update x i (x i)) := by
      simpa using (hφ.differentiable (by simp) x).hasFDerivAt
    have hc := hf.comp_hasDerivAt (x i) hu
    rw [Function.comp_def] at hc
    exact hc.deriv
  rw [heq]
  exact (hφ.fderiv_right (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiff_const

private lemma partialDeriv_hasCompactSupport (i : Fin 3) {φ : R3 → ℂ}
    (hsupp : HasCompactSupport φ) : HasCompactSupport (partialDeriv i φ) :=
  HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => by
    by_contra hnot
    have ho : IsOpen (tsupport φ)ᶜ := isClosed_tsupport φ |>.isOpen_compl
    have hu : Continuous (fun s : ℝ => Function.update x i s) := (continuous_pi fun j => by
      by_cases h : j = i
      · subst h; simpa using continuous_id'
      · simpa [Function.update_of_ne h] using (continuous_const : Continuous fun _ => x j))
    have hev : (fun s : ℝ => φ (Function.update x i s)) =ᶠ[𝓝 (x i)] fun _ => 0 := by
      filter_upwards [(ho.preimage hu).mem_nhds (by simpa using hnot)] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    exact hx (by simpa [partialDeriv] using hev.deriv_eq)

private lemma integral_fubini_fin3 (i : Fin 3) {F : R3 → ℂ} (hF : Integrable F volume) :
    (∫ x : R3, F x) =
      ∫ y : (Fin 2 → ℝ), ∫ s : ℝ, F (i.insertNth s y) := by
  have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  rw [← hmp.integral_comp' F]
  have hi : Integrable (fun p : ℝ × (Fin 2 → ℝ) => F (i.insertNth p.1 p.2))
      (volume.prod volume) := (hmp.integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).mpr hF
  exact (MeasureTheory.integral_prod _ hi).trans (MeasureTheory.integral_integral_swap hi)

private lemma ibp_1d_piecewise {u du g dg : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (huc : Continuous u) (hgc : Continuous g) (hdgc : Continuous dg)
    (hduc_neg : ContinuousOn du (Iio 0)) (hduc_pos : ContinuousOn du (Ioi 0))
    (hud_neg : ∀ s < 0, HasDerivAt u (du s) s) (hud_pos : ∀ s > 0, HasDerivAt u (du s) s)
    (hgd : ∀ s : ℝ, HasDerivAt g (dg s) s)
    (hsupp : ∀ s : ℝ, R ≤ |s| → g s = 0 ∧ dg s = 0)
    (hdu_bdd : ∃ B : ℝ, ∀ s : ℝ, ‖du s‖ ≤ B) :
    (∫ s : ℝ, u s * dg s) = -(∫ s : ℝ, du s * g s) := by
  obtain ⟨B, hB⟩ := hdu_bdd
  have hdu_meas : AEStronglyMeasurable du volume := by
    have h1 : AEStronglyMeasurable (Iio (0 : ℝ) |>.indicator du) volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Iio).mpr
        (hduc_neg.aestronglyMeasurable measurableSet_Iio)
    have h2 : AEStronglyMeasurable (Ioi (0 : ℝ) |>.indicator du) volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
        (hduc_pos.aestronglyMeasurable measurableSet_Ioi)
    refine (h1.add h2).congr ?_
    have hne0 : ∀ᵐ s : ℝ, s ≠ (0 : ℝ) := by simp [ae_iff]
    filter_upwards [hne0] with s hs
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · have h_in : (Iio (0 : ℝ)).indicator du s = du s :=
        Set.indicator_of_mem (show s ∈ Iio (0 : ℝ) from hlt) du
      have h_out : (Ioi (0 : ℝ)).indicator du s = 0 :=
        Set.indicator_of_notMem (fun h : s ∈ Ioi (0 : ℝ) => (hlt.trans h).false) du
      simp [h_in, h_out]
    · have h_out : (Iio (0 : ℝ)).indicator du s = 0 :=
        Set.indicator_of_notMem (fun h : s ∈ Iio (0 : ℝ) => (hgt.trans h).false) du
      have h_in : (Ioi (0 : ℝ)).indicator du s = du s :=
        Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hgt) du
      simp [h_out, h_in]
  have hto_int : ∀ H : ℝ → ℂ, (∀ s : ℝ, R ≤ |s| → H s = 0) →
      IntervalIntegrable H volume (-R) R →
      ∫ s : ℝ, H s = (∫ s in (-R)..(0 : ℝ), H s) + (∫ s in (0 : ℝ)..R, H s) :=
    fun H hHs hHi => by
      have heq : ∫ s : ℝ, H s = ∫ s in (-R)..R, H s := by
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        by_cases hs : s ∈ Ioc (-R) R
        · simp [hs]
        · rw [indicator_of_notMem hs]
          refine hHs s (not_lt.mp fun hlt => hs ?_)
          rcases abs_lt.mp hlt with ⟨h1, h2⟩; exact ⟨h1, h2.le⟩
      rw [heq]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hHi.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hR.le⟩)))
        (hHi.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hR.le⟩) right_mem_uIcc))).symm
  have hi1 : IntervalIntegrable (fun s => u s * dg s) volume (-R) R :=
    (huc.mul hdgc).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s => du s * g s) volume (-R) R := by
    obtain ⟨Cg, hCg⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hgc.continuousOn
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    refine (integrableOn_const (C := max B 0 * max Cg 0) measure_Icc_lt_top.ne).mono'
      (hdu_meas.restrict.mul hgc.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul]
    exact mul_le_mul ((hB s).trans (le_max_left B 0))
      ((hCg s hs).trans (le_max_left Cg 0)) (norm_nonneg _) (le_max_right B 0)
  have hneg : (∫ s in (-R)..(0 : ℝ), (u s * dg s + du s * g s)) = u 0 * g 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := -R) (b := 0)
      (f := fun s => u s * g s) (f' := fun s => du s * g s + u s * dg s)
      (by linarith) (huc.mul hgc).continuousOn
      (fun s hs => HasDerivAt.mul (hud_neg s hs.2) (hgd s))
      ((hi2.add hi1).mono_set (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hR.le⟩)))
    have hR0 : g (-R) = 0 := (hsupp (-R) (by simp [abs_of_pos hR])).1
    simpa [hR0, add_comm] using hftc
  have hpos : (∫ s in (0 : ℝ)..R, (u s * dg s + du s * g s)) = -(u 0 * g 0) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := R)
      (f := fun s => u s * g s) (f' := fun s => du s * g s + u s * dg s)
      hR.le (huc.mul hgc).continuousOn
      (fun s hs => HasDerivAt.mul (hud_pos s hs.1) (hgd s))
      ((hi2.add hi1).mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hR.le⟩) right_mem_uIcc))
    have hR0 : g R = 0 := (hsupp R (by simp [abs_of_pos hR])).1
    simpa [hR0, add_comm] using hftc
  rw [hto_int _ (fun s hs => by simp [(hsupp s hs).2]) hi1,
    hto_int _ (fun s hs => by simp [(hsupp s hs).1]) hi2]
  have hni1 : IntervalIntegrable _ volume (-R) 0 := hi1.mono_set
    (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hR.le⟩))
  have hni2 : IntervalIntegrable _ volume (-R) 0 := hi2.mono_set
    (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hR.le⟩))
  have hpi1 : IntervalIntegrable _ volume 0 R := hi1.mono_set
    (uIcc_subset_uIcc
          (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hR.le⟩) right_mem_uIcc)
  have hpi2 : IntervalIntegrable _ volume 0 R := hi2.mono_set
    (uIcc_subset_uIcc
          (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hR.le⟩) right_mem_uIcc)
  rw [intervalIntegral.integral_add hni1 hni2] at hneg
  rw [intervalIntegral.integral_add hpi1 hpi2] at hpos
  have hsum : ((∫ s in (-R)..(0 : ℝ), u s * dg s) + (∫ s in (0 : ℝ)..R, u s * dg s)) +
      ((∫ s in (-R)..(0 : ℝ), du s * g s) + (∫ s in (0 : ℝ)..R, du s * g s)) = 0 := by
    calc _ = ((∫ s in (-R)..(0 : ℝ), u s * dg s) + (∫ s in (-R)..(0 : ℝ), du s * g s)) +
            ((∫ s in (0 : ℝ)..R, u s * dg s) + (∫ s in (0 : ℝ)..R, du s * g s)) := by ring
      _ = u 0 * g 0 + -(u 0 * g 0) := by rw [hneg, hpos]
      _ = 0 := add_neg_cancel _
  exact eq_neg_of_add_eq_zero_left hsum

private lemma vFun_hasWeakPartialDeriv (i : Fin 3) :
    HasWeakPartialDeriv i vFun (dvFun i) := by
  intro φ hφ hsupp
  obtain ⟨B, _, hbd⟩ := dtheta_bdd
  have hdφ_c := partialDeriv_contDiff i hφ
  have hdφ_s := partialDeriv_hasCompactSupport i hsupp
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : R3)
  let R : ℝ := max R₀ 0 + 1
  have hR : 0 < R := by positivity
  have hvan : ∀ x : R3, R ≤ |x i| → φ x = 0 ∧ partialDeriv i φ x = 0 := fun x hx => by
    have hnot : x ∉ tsupport φ := fun hm => by
      have hle : |x i| ≤ R₀ := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hm)
      have : R₀ < R := by dsimp [R]; linarith [le_max_left R₀ 0]
      linarith
    refine ⟨image_eq_zero_of_notMem_tsupport hnot, ?_⟩
    have ho : (tsupport φ)ᶜ ∈ 𝓝 x := (isClosed_tsupport φ).isOpen_compl.mem_nhds hnot
    have huc : Continuous (fun s : ℝ => Function.update x i s) := continuous_pi fun j => by
      by_cases h : j = i
      · subst h; simpa using continuous_id'
      · simpa [Function.update_of_ne h] using (continuous_const : Continuous fun _ => x j)
    have hev : (fun s : ℝ => φ (Function.update x i s)) =ᶠ[𝓝 (x i)] fun _ => 0 := by
      filter_upwards [huc.continuousAt.preimage_mem_nhds (by simpa using ho)] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    simpa [partialDeriv] using hev.deriv_eq
  have hvc : Continuous vFun :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (eta_contDiff.continuous.mul (continuous_abs.comp (continuous_apply 0)))))
  have hiL : Integrable (fun x : R3 => vFun x * partialDeriv i φ x) volume :=
    (hdφ_c.continuous.integrable_of_hasCompactSupport hdφ_s).norm.mono'
      (hvc.aestronglyMeasurable.mul hdφ_c.continuous.aestronglyMeasurable)
      (.of_forall fun x => by rw [norm_mul, vFun_norm, one_mul])
  have hiR : Integrable (fun x : R3 => dvFun i x * φ x) volume :=
    ((hφ.continuous.integrable_of_hasCompactSupport hsupp).norm.const_mul B).mono'
      (((aestronglyMeasurable_const.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (dtheta_aemeas i))).mul
        hvc.aestronglyMeasurable).mul hφ.continuous.aestronglyMeasurable)
      (.of_forall fun x => by
        rw [norm_mul, dvFun, norm_mul, norm_mul, Complex.norm_I, one_mul, vFun_norm, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hbd i x) (norm_nonneg _))
  rw [integral_fubini_fin3 i hiL, integral_fubini_fin3 i hiR, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  let ins (s : ℝ) : R3 := i.insertNth s y
  have hins_c : Continuous ins := continuous_pi fun j => by
    by_cases hji : j = i
    · subst hji; simpa [ins] using continuous_id'
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      simpa [ins, Fin.insertNth_apply_succAbove] using (continuous_const : Continuous fun _ => y k)
  have hins_upd : ∀ s : ℝ, Function.update (ins 0) i s = ins s := fun s => by
    ext j
    by_cases hji : j = i
    · subst hji; simp [ins]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      simp [ins]
  have hθd_pos : ∀ s : ℝ, 0 < s → HasDerivAt (fun r => theta (ins r)) (dtheta i (ins s)) s :=
    fun s hs => by
      have he : HasDerivAt (fun r => eta (ins r)) (deta i (ins s)) s := by
        simpa only [hins_upd] using hasDerivAt_eta_update i (ins 0) s
      by_cases hi0 : i = 0
      · subst hi0
        have habs : HasDerivAt (fun r : ℝ => |r|) 1 s :=
          (hasDerivAt_id' s).congr_of_eventuallyEq
            (by filter_upwards [Ioi_mem_nhds hs] with r (hr : 0 < r); exact abs_of_pos hr)
        have hfn : (fun r => theta (ins r)) = fun r => eta (ins r) * |r| := by
          ext r; simp [theta, ins]
        rw [hfn]
        exact (HasDerivAt.mul he habs).congr_deriv
          (by simp [dtheta, ins, hs.le, abs_of_pos hs])
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hi0)
        have hfn : (fun r => theta (ins r)) = fun r => eta (ins r) * |y k| := by
          ext r; simp [theta, ins, ← hk]
        rw [hfn]
        exact (he.mul_const |y k|).congr_deriv (by simp [dtheta, ins, ← hk])
  have hθd_neg : ∀ s : ℝ, s < 0 → HasDerivAt (fun r => theta (ins r)) (dtheta i (ins s)) s :=
    fun s hs => by
      have he : HasDerivAt (fun r => eta (ins r)) (deta i (ins s)) s := by
        simpa only [hins_upd] using hasDerivAt_eta_update i (ins 0) s
      by_cases hi0 : i = 0
      · subst hi0
        have habs : HasDerivAt (fun r : ℝ => |r|) (-1) s :=
          ((hasDerivAt_id' s).neg).congr_of_eventuallyEq
            (by filter_upwards [Iio_mem_nhds hs] with r (hr : r < 0); exact abs_of_neg hr)
        have hfn : (fun r => theta (ins r)) = fun r => eta (ins r) * |r| := by
          ext r; simp [theta, ins]
        rw [hfn]
        exact (HasDerivAt.mul he habs).congr_deriv
          (by simp [dtheta, ins, not_le.mpr hs, abs_of_neg hs])
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hi0)
        have hfn : (fun r => theta (ins r)) = fun r => eta (ins r) * |y k| := by
          ext r; simp [theta, ins, ← hk]
        rw [hfn]
        exact (he.mul_const |y k|).congr_deriv (by simp [dtheta, ins, ← hk])
  have hvd : ∀ s : ℝ, HasDerivAt (fun r => theta (ins r)) (dtheta i (ins s)) s →
      HasDerivAt (fun r => vFun (ins r)) (dvFun i (ins s)) s := fun s hd => by
    have hc : HasDerivAt (fun r : ℝ => Complex.I * (theta (ins r) : ℂ))
        (Complex.I * (dtheta i (ins s) : ℂ)) s :=
      (hd.ofReal_comp).const_mul Complex.I
    exact (Complex.hasDerivAt_exp _ |>.comp s hc).congr_deriv (by simp [dvFun, vFun]; ring)
  have hduc_pos : ContinuousOn (fun s => dvFun i (ins s)) (Ioi 0) := by
    have hdt : ContinuousOn (fun s => dtheta i (ins s)) (Ioi 0) := by
      refine (((deta_cont i).comp hins_c).mul
        (continuous_abs.comp ((continuous_apply 0).comp hins_c))).continuousOn.add ?_
      by_cases hi0 : i = 0
      · subst hi0; simp only [↓reduceIte]
        have hc1 : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Ioi 0) := continuousOn_const
        refine (eta_contDiff.continuous.comp hins_c).continuousOn.mul
          (hc1.congr fun s (hs : 0 < s) => ?_)
        simp [ins, hs.le]
      · simp only [hi0, ↓reduceIte]; exact continuousOn_const
    exact ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hdt)).mul
      (hvc.comp hins_c).continuousOn)
  have hduc_neg : ContinuousOn (fun s => dvFun i (ins s)) (Iio 0) := by
    have hdt : ContinuousOn (fun s => dtheta i (ins s)) (Iio 0) := by
      refine (((deta_cont i).comp hins_c).mul
        (continuous_abs.comp ((continuous_apply 0).comp hins_c))).continuousOn.add ?_
      by_cases hi0 : i = 0
      · subst hi0; simp only [↓reduceIte]
        have hcm1 : ContinuousOn (fun _ : ℝ => (-1 : ℝ)) (Iio 0) := continuousOn_const
        refine (eta_contDiff.continuous.comp hins_c).continuousOn.mul
          (hcm1.congr fun s (hs : s < 0) => ?_)
        simp [ins, not_le.mpr hs]
      · simp only [hi0, ↓reduceIte]; exact continuousOn_const
    exact ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hdt)).mul
      (hvc.comp hins_c).continuousOn)
  exact ibp_1d_piecewise hR (hvc.comp hins_c) (hφ.continuous.comp hins_c)
    (hdφ_c.continuous.comp hins_c) hduc_neg hduc_pos
    (fun s hs => hvd s (hθd_neg s hs)) (fun s hs => hvd s (hθd_pos s hs))
    (fun s => by simpa only [hins_upd] using hasDerivAt_partial i hφ (ins 0) s)
    (fun s hs => hvan (ins s) (by simpa [ins] using hs))
    ⟨B, fun s => by
      rw [dvFun, norm_mul, norm_mul, Complex.norm_I, one_mul, vFun_norm, mul_one,
        Complex.norm_real, Real.norm_eq_abs]; exact hbd i (ins s)⟩

private lemma vFun_isWeakSolution :
    IsWeakMagneticSolution (fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ))
      bField (fun _ : R3 => 0) (fun _ : R3 => 0) vFun dvFun := by
  refine ⟨⟨vFun_memL2Loc, dvFun_memL2Loc, vFun_hasWeakPartialDeriv⟩, fun φ _ _ => ?_⟩
  have hcov : ∀ (x : R3) (j : Fin 3), dvFun j x + Complex.I * (bField x j : ℂ) * vFun x = 0 :=
    fun x j => by simp [dvFun, bField]
  simp [hcov]

private def testBump (m : ℕ) (x : R3) : ℂ :=
  ((bump1 ((m : ℝ) * x 0) * bump1 (3 * x 1) * bump1 (3 * x 2) : ℝ) : ℂ)

private lemma testBump_contDiff (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (testBump m) :=
  Complex.ofRealCLM.contDiff.comp
    (((bump1_contDiff.comp (contDiff_const.mul (contDiff_apply ℝ ℝ 0))).mul
      (bump1_contDiff.comp (contDiff_const.mul (contDiff_apply ℝ ℝ 1)))).mul
      (bump1_contDiff.comp (contDiff_const.mul (contDiff_apply ℝ ℝ 2))))

private lemma testBump_eq_zero_outside {m : ℕ} (hm : 3 ≤ m) {x : R3}
    (hx : ¬ (|x 0| ≤ 2 / (m : ℝ) ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1)) : testBump m x = 0 := by
  have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  by_cases h0 : 2 / (m : ℝ) < |x 0|
  · have : 2 ≤ |(m : ℝ) * x 0| := by
      rw [abs_mul, abs_of_pos hmp, mul_comm]; exact ((div_lt_iff₀ hmp).mp h0).le
    simp [testBump, bump1_eq_zero this]
  · by_cases h1 : 1 < |x 1|
    · have : 2 ≤ |3 * x 1| := by rw [abs_mul]; norm_num; linarith
      simp [testBump, bump1_eq_zero this]
    · have h2 : 1 < |x 2| := not_le.mp fun h2 => hx ⟨not_lt.mp h0, not_lt.mp h1, h2⟩
      have : 2 ≤ |3 * x 2| := by rw [abs_mul]; norm_num; linarith
      simp [testBump, bump1_eq_zero this]

private lemma testBump_hasCompactSupport {m : ℕ} (hm : 3 ≤ m) :
    HasCompactSupport (testBump m) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) 1) fun x hx => by
    have h : |x 0| ≤ 2 / (m : ℝ) ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1 := by
      by_contra hnot; exact hx (testBump_eq_zero_outside hm hnot)
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h01 : 2 / (m : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    fin_cases i <;> simp only [Real.norm_eq_abs]
    · exact h.1.trans h01
    · exact h.2.1
    · exact h.2.2

private lemma bump1_three_integral_pos : 0 < ∫ s : ℝ, bump1 (3 * s) := by
  have hi : Integrable (fun s : ℝ => bump1 (3 * s)) volume :=
    (bump1_contDiff.continuous.comp (continuous_const.mul continuous_id'))
      |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1))
              fun s hs => by
        have hlt : |3 * s| < 2 := not_le.mp fun h => hs (bump1_eq_zero h)
        rw [abs_mul, abs_of_pos (by norm_num)] at hlt
        rcases abs_lt.mp (show |s| < 2 / 3 by linarith) with ⟨a, b⟩
        exact ⟨by linarith, by linarith⟩)
  have hsub : ∫ s in Icc (-(1 / 3 : ℝ)) (1 / 3 : ℝ), (1 : ℝ) ≤ ∫ s : ℝ, bump1 (3 * s) := by
    calc ∫ s in Icc (-(1 / 3 : ℝ)) (1 / 3 : ℝ), (1 : ℝ)
        ≤ ∫ s in Icc (-(1 / 3 : ℝ)) (1 / 3 : ℝ), bump1 (3 * s) :=
          setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
            hi.integrableOn measurableSet_Icc fun s hs => by
              have h3s : |3 * s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
              rw [bump1_eq_one h3s]
      _ ≤ ∫ s : ℝ, bump1 (3 * s) :=
          setIntegral_le_integral hi (.of_forall fun s => bump1_nonneg _)
  have hpos : (0 : ℝ) < ∫ s in Icc (-(1 / 3 : ℝ)) (1 / 3 : ℝ), (1 : ℝ) := by
    simp
  exact hpos.trans_le hsub

set_option maxHeartbeats 800000 in
private lemma not_memH2Loc_vFun : ¬ MemH2Loc vFun := by
  rintro ⟨dv', d2v, ⟨_, _, hdv'⟩, hd2v_loc, hd2v_weak⟩
  let K : Set R3 := Metric.closedBall 0 1
  have hK : IsCompact K := isCompact_closedBall 0 1
  have hw_lp : MemLp (d2v 0 0) 2 (volume.restrict K) := hd2v_loc 0 0 K hK
  let W : ℝ := eLpNorm (d2v 0 0) 2 (volume.restrict K) |>.toReal
  let I3 : ℝ := ∫ s : ℝ, bump1 (3 * s)
  have hI3 : 0 < I3 := bump1_three_integral_pos
  have hpair_eq : ∀ m : ℕ, 3 ≤ m →
      -(∫ x : R3, d2v 0 0 x * testBump m x) =
        ∫ x : R3, dvFun 0 x * partialDeriv 0 (testBump m) x := fun m hm => by
    have hc := testBump_contDiff m
    have hs := testBump_hasCompactSupport hm
    have hdc := partialDeriv_contDiff 0 hc
    have hds := partialDeriv_hasCompactSupport 0 hs
    rw [← hd2v_weak 0 0 (testBump m) hc hs]
    have h1 := hdv' 0 (partialDeriv 0 (testBump m)) hdc hds
    have h2 := vFun_hasWeakPartialDeriv 0 (partialDeriv 0 (testBump m)) hdc hds
    exact neg_injective (h1.symm.trans h2)
  have hrhs_ge : ∀ m : ℕ, 4 ≤ m →
      I3 ^ 2 ≤ ‖∫ x : R3, dvFun 0 x * partialDeriv 0 (testBump m) x‖ := fun m hm => by
    have hm3 : 3 ≤ m := by omega
    have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    obtain ⟨B, _, hbd⟩ := dtheta_bdd
    have hvc : Continuous vFun :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (eta_contDiff.continuous.mul (continuous_abs.comp (continuous_apply 0)))))
    have hi : Integrable (fun x : R3 => dvFun 0 x * partialDeriv 0 (testBump m) x) volume :=
      (((partialDeriv_contDiff 0 (testBump_contDiff m)).continuous.integrable_of_hasCompactSupport
        (partialDeriv_hasCompactSupport 0 (testBump_hasCompactSupport hm3))).norm.const_mul B).mono'
        (((aestronglyMeasurable_const.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable (dtheta_aemeas 0))).mul
          hvc.aestronglyMeasurable).mul
          (partialDeriv_contDiff 0 (testBump_contDiff m)).continuous.aestronglyMeasurable)
        (.of_forall fun x => by
          rw [norm_mul, dvFun, norm_mul, norm_mul, Complex.norm_I, one_mul, vFun_norm, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hbd 0 x) (norm_nonneg _))
    have h1d : ∀ s : ℝ,
        partialDeriv 0 (testBump m) = fun x : R3 =>
          (((m : ℝ) * deriv bump1 ((m : ℝ) * x 0) * bump1 (3 * x 1) * bump1 (3 * x 2) : ℝ) : ℂ) :=
      fun _ => by
        ext x; unfold partialDeriv testBump
        have hd : HasDerivAt (fun r : ℝ =>
            (((bump1 ((m : ℝ) * r) * bump1 (3 * x 1) * bump1 (3 * x 2) : ℝ) : ℂ)))
            (((m : ℝ) * deriv bump1 ((m : ℝ) * x 0) * bump1 (3 * x 1) * bump1 (3 * x 2) : ℝ) : ℂ)
            (x 0) := by
          have h1 := HasDerivAt.comp (x 0)
            ((bump1_contDiff.differentiable (by simp) ((m : ℝ) * x 0)).hasDerivAt)
            ((hasDerivAt_id' (x 0)).const_mul (m : ℝ))
          have h2 := ((h1.mul_const (bump1 (3 * x 1))).mul_const (bump1 (3 * x 2))).ofReal_comp
          exact h2.congr_deriv (by push_cast; ring)
        have hfn : (fun r : ℝ =>
            (((bump1 ((m : ℝ) * Function.update x 0 r 0) *
              bump1 (3 * Function.update x 0 r 1) *
              bump1 (3 * Function.update x 0 r 2) : ℝ) : ℂ))) =
            fun r : ℝ =>
              (((bump1 ((m : ℝ) * r) * bump1 (3 * x 1) * bump1 (3 * x 2) : ℝ) : ℂ)) := by
          ext r; simp
        rw [hfn, hd.deriv]
    let g : ℝ → ℂ := fun s => ((bump1 ((m : ℝ) * s) : ℝ) : ℂ)
    let dg : ℝ → ℂ := fun s => (((m : ℝ) * deriv bump1 ((m : ℝ) * s) : ℝ) : ℂ)
    let J : ℂ := ∫ s in (-1 : ℝ)..1,
      (if (0 : ℝ) ≤ s then Complex.I else -Complex.I) *
        Complex.exp (Complex.I * ((|s| : ℝ) : ℂ)) * dg s
    have hJ : J = -2 * Complex.I +
        ∫ s in (-1 : ℝ)..1, Complex.exp (Complex.I * ((|s| : ℝ) : ℂ)) * g s := by
      have hgm1 : g (-1) = 0 := by
        have h : bump1 (-(m : ℝ)) = 0 := bump1_eq_zero (by
          rw [abs_neg, abs_of_pos hmp]; exact_mod_cast (by omega : 2 ≤ m))
        simp [g, h]
      have hgp1 : g 1 = 0 := by
        have h : bump1 (m : ℝ) = 0 := bump1_eq_zero (by
          rw [abs_of_pos hmp]; exact_mod_cast (by omega : 2 ≤ m))
        simp [g, h]
      have hg0 : g 0 = 1 := by
        dsimp [g]; rw [mul_zero, bump1_eq_one (by norm_num), Complex.ofReal_one]
      have hgd : ∀ s : ℝ, HasDerivAt g (dg s) s := fun s => by
        have h1 := HasDerivAt.comp s
          ((bump1_contDiff.differentiable (by simp) ((m : ℝ) * s)).hasDerivAt)
          ((hasDerivAt_id' s).const_mul (m : ℝ))
        exact h1.ofReal_comp.congr_deriv (by dsimp [dg]; push_cast; ring)
      have hgc : Continuous g := Complex.continuous_ofReal.comp
        (bump1_contDiff.continuous.comp (continuous_const.mul continuous_id'))
      have hdgc : Continuous dg := Complex.continuous_ofReal.comp
        (continuous_const.mul ((bump1_contDiff.continuous_deriv (by simp)).comp
          (continuous_const.mul continuous_id')))
      have hpos : (∫ s in (0 : ℝ)..1,
          Complex.I * Complex.exp (Complex.I * (s : ℂ)) * dg s) =
          -Complex.I + ∫ s in (0 : ℝ)..1, Complex.exp (Complex.I * (s : ℂ)) * g s := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
          (a := 0) (b := 1)
          (f := fun s : ℝ => Complex.I * Complex.exp (Complex.I * (s : ℂ)) * g s)
          (f' := fun s : ℝ => -Complex.exp (Complex.I * (s : ℂ)) * g s +
            Complex.I * Complex.exp (Complex.I * (s : ℂ)) * dg s)
          zero_le_one
          ((continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).mul hgc).continuousOn
          (fun s _ => by
            have he : HasDerivAt (fun r : ℝ => Complex.I * Complex.exp (Complex.I * (r : ℂ)))
                (-Complex.exp (Complex.I * (s : ℂ))) s := by
              have h1 := (Complex.hasDerivAt_exp (Complex.I * (s : ℂ))).comp s
                ((hasDerivAt_id' s).ofReal_comp.const_mul Complex.I)
              exact (h1.const_mul Complex.I).congr_deriv (by
                push_cast
                have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
                linear_combination Complex.exp (Complex.I * (s : ℂ)) * hI)
            exact HasDerivAt.mul he (hgd s))
          ((((Complex.continuous_exp.comp (continuous_const.mul
            Complex.continuous_ofReal)).neg.mul hgc).add
            ((continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul Complex.continuous_ofReal))).mul hdgc)).intervalIntegrable _ _)
        have hia1 : IntervalIntegrable
            (fun s : ℝ => -Complex.exp (Complex.I * (s : ℂ)) * g s) volume 0 1 :=
          (Continuous.mul (Continuous.neg (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))) hgc).intervalIntegrable 0 1
        have hia2 : IntervalIntegrable
            (fun s : ℝ => Complex.I * Complex.exp (Complex.I * (s : ℂ)) * dg s) volume 0 1 :=
          (Continuous.mul (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))) hdgc).intervalIntegrable 0 1
        rw [intervalIntegral.integral_add hia1 hia2] at hftc
        simp only [hgp1, hg0, mul_zero, mul_one, Complex.ofReal_zero, Complex.exp_zero,
          zero_sub, neg_mul, intervalIntegral.integral_neg] at hftc
        exact eq_add_of_sub_eq' (by linear_combination hftc)
      have hneg : (∫ s in (-1 : ℝ)..0,
          (-Complex.I) * Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) * dg s) =
          -Complex.I + ∫ s in (-1 : ℝ)..0, Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) * g s := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
          (a := -1) (b := 0)
          (f := fun s : ℝ => (-Complex.I) * Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) * g s)
          (f' := fun s : ℝ => -Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) * g s +
            (-Complex.I) * Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) * dg s)
          (by norm_num)
          ((continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_neg)))).mul
            hgc).continuousOn
          (fun s _ => by
            have he : HasDerivAt
                (fun r : ℝ => (-Complex.I) * Complex.exp (Complex.I * ((-r : ℝ) : ℂ)))
                (-Complex.exp (Complex.I * ((-s : ℝ) : ℂ))) s := by
              have h1 := (Complex.hasDerivAt_exp (Complex.I * ((-s : ℝ) : ℂ))).comp s
                (((hasDerivAt_id' s).neg).ofReal_comp.const_mul Complex.I)
              exact (h1.const_mul (-Complex.I)).congr_deriv (by
                push_cast
                have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
                linear_combination Complex.exp (Complex.I * -(s : ℂ)) * hI)
            exact HasDerivAt.mul he (hgd s))
          ((((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp continuous_neg))).neg.mul hgc).add
            ((continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp continuous_neg)))).mul
              hdgc)).intervalIntegrable _ _)
        have hib1 : IntervalIntegrable
            (fun s : ℝ => -Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) * g s) volume (-1) 0 :=
          (Continuous.mul (Continuous.neg (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_neg))))
            hgc).intervalIntegrable (-1) 0
        have hib2 : IntervalIntegrable
            (fun s : ℝ => (-Complex.I) * Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) * dg s)
            volume (-1) 0 :=
          (Continuous.mul (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_neg))))
            hdgc).intervalIntegrable (-1) 0
        rw [intervalIntegral.integral_add hib1 hib2] at hftc
        simp only [hgm1, hg0, mul_zero, mul_one, neg_zero, Complex.ofReal_zero, Complex.exp_zero,
          sub_zero] at hftc
        have hni : (∫ s in (-1 : ℝ)..0, -Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) * g s) =
            -(∫ s in (-1 : ℝ)..0, Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) * g s) := by
          simp_rw [neg_mul]; exact intervalIntegral.integral_neg
        rw [hni] at hftc
        exact eq_add_of_sub_eq' (by linear_combination hftc)
      have hfi : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ =>
          (if (0 : ℝ) ≤ s then Complex.I else -Complex.I) *
            Complex.exp (Complex.I * ((|s| : ℝ) : ℂ)) * dg s) volume a b := fun a b => by
        obtain ⟨Cd, hCd⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
          hdgc.continuousOn
        rw [intervalIntegrable_iff]
        have hfin_u : volume (uIoc a b) ≠ ⊤ := measure_Ioc_lt_top.ne
        refine (integrableOn_const (C := max Cd 0) hfin_u).mono'
          ((((Measurable.ite measurableSet_Ici measurable_const measurable_const)
            |>.aestronglyMeasurable).mul (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                continuous_abs))).aestronglyMeasurable).mul hdgc.aestronglyMeasurable).restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
        rw [norm_mul, norm_mul, show ‖if (0 : ℝ) ≤ s then Complex.I else -Complex.I‖ = 1 by
          split_ifs <;> simp, one_mul,
          show ‖Complex.exp (Complex.I * ((|s| : ℝ) : ℂ))‖ = 1 by
            simp [mul_comm Complex.I], one_mul]
        exact (hCd s (uIoc_subset_uIcc hs)).trans (le_max_left Cd 0)
      have hsplit : J = (∫ s in (-1 : ℝ)..0, (if (0 : ℝ) ≤ s then Complex.I else -Complex.I) *
            Complex.exp (Complex.I * ((|s| : ℝ) : ℂ)) * dg s) +
          (∫ s in (0 : ℝ)..1, (if (0 : ℝ) ≤ s then Complex.I else -Complex.I) *
            Complex.exp (Complex.I * ((|s| : ℝ) : ℂ)) * dg s) :=
        (intervalIntegral.integral_add_adjacent_intervals (hfi (-1) 0) (hfi 0 1)).symm
      have he1 : (∫ s in (-1 : ℝ)..0, (if (0 : ℝ) ≤ s then Complex.I else -Complex.I) *
            Complex.exp (Complex.I * ((|s| : ℝ) : ℂ)) * dg s) =
          ∫ s in (-1 : ℝ)..0,
            (-Complex.I) * Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) * dg s := by
        rw [intervalIntegral.integral_of_le (by norm_num),
          intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
          integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs => by
          simp [not_le.mpr hs.2, abs_of_neg hs.2]
      have he2 : (∫ s in (0 : ℝ)..1, (if (0 : ℝ) ≤ s then Complex.I else -Complex.I) *
            Complex.exp (Complex.I * ((|s| : ℝ) : ℂ)) * dg s) =
          ∫ s in (0 : ℝ)..1, Complex.I * Complex.exp (Complex.I * (s : ℂ)) * dg s :=
        intervalIntegral.integral_congr fun s hs => by
          rw [uIcc_of_le zero_le_one] at hs; simp [hs.1, abs_of_nonneg hs.1]
      have hrem : (∫ s in (-1 : ℝ)..1, Complex.exp (Complex.I * ((|s| : ℝ) : ℂ)) * g s) =
          (∫ s in (-1 : ℝ)..0, Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) * g s) +
          (∫ s in (0 : ℝ)..1, Complex.exp (Complex.I * (s : ℂ)) * g s) := by
        have hrc : Continuous (fun s : ℝ => Complex.exp (Complex.I * ((|s| : ℝ) : ℂ)) * g s) :=
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp continuous_abs))).mul hgc
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hrc.intervalIntegrable (-1) 0) (hrc.intervalIntegrable 0 1)]
        congr 1
        · exact intervalIntegral.integral_congr fun s hs => by
            rw [uIcc_of_le (by norm_num)] at hs; simp [abs_of_nonpos hs.2]
        · exact intervalIntegral.integral_congr fun s hs => by
            rw [uIcc_of_le zero_le_one] at hs; simp [abs_of_nonneg hs.1]
      rw [hsplit, he1, he2, hneg, hpos, hrem]; ring
    have hJ_norm : (1 : ℝ) ≤ ‖J‖ := by
      let rem : ℂ := ∫ s in (-1 : ℝ)..1, Complex.exp (Complex.I * ((|s| : ℝ) : ℂ)) * g s
      have hrem_le : ‖rem‖ ≤ 4 / (m : ℝ) := by
        have hr : 2 / (m : ℝ) ≤ 1 := by
          rw [div_le_one hmp]; exact_mod_cast (by omega : 2 ≤ m)
        have hrc : Continuous (fun s : ℝ => Complex.exp (Complex.I * ((|s| : ℝ) : ℂ)) * g s) :=
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp continuous_abs))).mul
            (Complex.continuous_ofReal.comp
              (bump1_contDiff.continuous.comp (continuous_const.mul continuous_id')))
        have heq : rem = ∫ s in (-(2 / (m : ℝ)))..(2 / (m : ℝ)),
            Complex.exp (Complex.I * ((|s| : ℝ) : ℂ)) * g s := by
          have h1 := (intervalIntegral.integral_add_adjacent_intervals
            (hrc.intervalIntegrable (μ := volume) (-1) (-(2 / (m : ℝ))))
            (hrc.intervalIntegrable (μ := volume) (-(2 / (m : ℝ))) 1)).symm
          have h2 := (intervalIntegral.integral_add_adjacent_intervals
            (hrc.intervalIntegrable (μ := volume) (-(2 / (m : ℝ))) (2 / (m : ℝ)))
            (hrc.intervalIntegrable (μ := volume) (2 / (m : ℝ)) 1)).symm
          have hz1 : (∫ s in (-1 : ℝ)..(-(2 / (m : ℝ))),
              Complex.exp (Complex.I * ((|s| : ℝ) : ℂ)) * g s) = 0 := by
            rw [intervalIntegral.integral_of_le (by linarith)]
            refine setIntegral_eq_zero_of_forall_eq_zero fun s (hs : s ∈ Ioc _ _) => ?_
            have : 2 ≤ |(m : ℝ) * s| := by
              rw [abs_mul, abs_of_pos hmp, abs_of_neg (by linarith [hs.2, div_pos two_pos hmp])]
              have hle : 2 / (m : ℝ) ≤ -s := by linarith [hs.2]
              rw [mul_comm]; exact (div_le_iff₀ hmp).mp hle
            simp [g, bump1_eq_zero this]
          have hz2 : (∫ s in (2 / (m : ℝ))..1,
              Complex.exp (Complex.I * ((|s| : ℝ) : ℂ)) * g s) = 0 := by
            rw [intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo]
            refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
            have : 2 ≤ |(m : ℝ) * s| := by
              rw [abs_mul, abs_of_pos hmp, abs_of_pos (lt_trans (div_pos two_pos hmp) hs.1)]
              rw [mul_comm]; exact ((div_lt_iff₀ hmp).mp hs.1).le
            simp [g, bump1_eq_zero this]
          change ∫ s in (-1 : ℝ)..1, _ = _; rw [h1, h2, hz1, hz2, zero_add, add_zero]
        rw [heq]
        have h1le : ∀ s ∈ uIoc (-(2 / (m : ℝ))) (2 / (m : ℝ)),
            ‖Complex.exp (Complex.I * ((|s| : ℝ) : ℂ)) * g s‖ ≤ (1 : ℝ) := fun s _ => by
          rw [norm_mul, show ‖Complex.exp (Complex.I * ((|s| : ℝ) : ℂ))‖ = 1 by
            simp [mul_comm Complex.I], one_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bump1_nonneg _)]
          exact bump1_le_one _
        refine (intervalIntegral.norm_integral_le_of_norm_le_const h1le).trans_eq ?_
        have hpos_len : 0 < 2 / (m : ℝ) - -(2 / (m : ℝ)) := by
          have hd : 0 < 2 / (m : ℝ) := div_pos two_pos hmp; linarith
        rw [abs_of_pos hpos_len]; ring
      have h4m : 4 / (m : ℝ) ≤ 1 := by
        rw [div_le_one hmp]; exact_mod_cast hm
      have htri : ‖(-2 : ℂ) * Complex.I‖ ≤ ‖J‖ + ‖rem‖ := by
        simpa [hJ, rem] using norm_sub_le J rem
      have hn2 : ‖(-2 : ℂ) * Complex.I‖ = 2 := by simp
      linarith
    have hfact : (∫ x : R3, dvFun 0 x * partialDeriv 0 (testBump m) x) =
        J * ((I3 : ℂ) * (I3 : ℂ)) := by
      rw [integral_fubini_fin3 0 hi]
      have hinner : ∀ y : Fin 2 → ℝ,
          (∫ s : ℝ, dvFun 0 (Fin.insertNth 0 s y) *
            partialDeriv 0 (testBump m) (Fin.insertNth 0 s y)) =
          ((bump1 (3 * y 0) * bump1 (3 * y 1) : ℝ) : ℂ) * J := fun y => by
        by_cases hy : |y 0| ≤ 1 ∧ |y 1| ≤ 1
        · have heq : (∫ s : ℝ, dvFun 0 (Fin.insertNth 0 s y) *
              partialDeriv 0 (testBump m) (Fin.insertNth 0 s y)) =
              ∫ s in (-1 : ℝ)..1, dvFun 0 (Fin.insertNth 0 s y) *
                partialDeriv 0 (testBump m) (Fin.insertNth 0 s y) := by
            rw [intervalIntegral.integral_of_le (by norm_num),
              ← integral_indicator measurableSet_Ioc]
            refine integral_congr_ae (Eventually.of_forall fun s => ?_)
            by_cases hs : s ∈ Ioc (-1 : ℝ) 1
            · simp [hs]
            · rw [indicator_of_notMem hs, h1d 0]
              have h1 : 1 ≤ |s| := not_lt.mp fun hlt =>
                hs ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
              have h2 : 2 < |(m : ℝ) * s| := by
                rw [abs_mul, abs_of_pos hmp]
                have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
                nlinarith
              have hd0 : deriv bump1 ((m : ℝ) * s) = 0 := by
                have ho : IsOpen {r : ℝ | 2 < |r|} := isOpen_lt continuous_const continuous_abs
                have hev : bump1 =ᶠ[𝓝 ((m : ℝ) * s)] (fun _ : ℝ => (0 : ℝ)) := by
                  filter_upwards [ho.mem_nhds h2] with r hr; exact bump1_eq_zero hr.le
                exact hev.deriv_eq.trans (deriv_const _ 0)
              simp [hd0]
          rw [heq]
          have hcongr : (∫ s in (-1 : ℝ)..1, dvFun 0 (Fin.insertNth 0 s y) *
              partialDeriv 0 (testBump m) (Fin.insertNth 0 s y)) =
              ∫ s in (-1 : ℝ)..1, ((bump1 (3 * y 0) * bump1 (3 * y 1) : ℝ) : ℂ) *
                ((if (0 : ℝ) ≤ s then Complex.I else -Complex.I) *
                  Complex.exp (Complex.I * ((|s| : ℝ) : ℂ)) * dg s) := by
            rw [intervalIntegral.integral_of_le (by norm_num),
              intervalIntegral.integral_of_le (by norm_num),
              integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
            refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
            have hs1 : |s| < 1 := abs_lt.mpr hs
            let x : R3 := Fin.insertNth 0 s y
            have hx_all : ∀ j : Fin 3, |x j| ≤ 1 := fun j => by
              fin_cases j
              · exact hs1.le
              · exact hy.1
              · exact hy.2
            have he1 : eta x = 1 := eta_eq_one hx_all
            have hde0 : deta 0 x = 0 := by
              have ho : IsOpen {r : ℝ | |r| < 1} := isOpen_lt continuous_abs continuous_const
              have hev : (fun r : ℝ => eta (Function.update x 0 r)) =ᶠ[𝓝 (x 0)] fun _ => 1 := by
                filter_upwards [ho.mem_nhds hs1] with r hr
                exact eta_eq_one fun j => by
                  fin_cases j
                  · simpa using hr.le
                  · exact hy.1
                  · exact hy.2
              simp [deta, hev.deriv_eq]
            have hdθ : dtheta 0 x = if 0 ≤ s then 1 else -1 := by
              rw [dtheta, hde0, he1]; simp [x]
            have hθ : theta x = |s| := by rw [theta, he1]; simp [x]
            have hdvx : dvFun 0 x =
                (if (0 : ℝ) ≤ s then Complex.I else -Complex.I) *
                  Complex.exp (Complex.I * ((|s| : ℝ) : ℂ)) := by
              rw [dvFun, vFun, hdθ, hθ]; split_ifs <;> simp
            change dvFun 0 x * partialDeriv 0 (testBump m) x = _
            rw [hdvx, h1d 0]
            have hx1 : x 1 = y 0 := rfl
            have hx2 : x 2 = y 1 := rfl
            have hx0 : x 0 = s := rfl
            dsimp only [dg]; rw [hx0, hx1, hx2]; push_cast; ring
          rw [hcongr, intervalIntegral.integral_const_mul]
        · have hb0 : bump1 (3 * y 0) * bump1 (3 * y 1) = 0 := by
            by_cases h0 : 1 < |y 0|
            · rw [bump1_eq_zero (by rw [abs_mul]; norm_num; linarith), zero_mul]
            · have h1 : 1 < |y 1| := not_le.mp fun h1 => hy ⟨not_lt.mp h0, h1⟩
              have hz : bump1 (3 * y 1) = 0 := bump1_eq_zero (by rw [abs_mul]; norm_num; linarith)
              rw [hz, mul_zero]
          have hfn : ∀ s : ℝ, partialDeriv 0 (testBump m) (Fin.insertNth 0 s y) = 0 := fun s => by
            rw [h1d 0]
            simp only [Fin.insertNth_zero]
            have : (m : ℝ) * deriv bump1 ((m : ℝ) * s) * bump1 (3 * y 0) * bump1 (3 * y 1) =
                (m : ℝ) * deriv bump1 ((m : ℝ) * s) * (bump1 (3 * y 0) * bump1 (3 * y 1)) := by
              ring
            change (((m : ℝ) * deriv bump1 ((m : ℝ) * s) *
              bump1 (3 * y 0) * bump1 (3 * y 1) : ℝ) : ℂ) = 0
            rw [this, hb0, mul_zero, Complex.ofReal_zero]
          simp_rw [hfn]; simp [hb0]
      simp_rw [hinner, integral_mul_const]
      have h2d : (∫ y : Fin 2 → ℝ, ((bump1 (3 * y 0) * bump1 (3 * y 1) : ℝ) : ℂ)) =
          (I3 : ℂ) * (I3 : ℂ) := by
        have hbi : Integrable (fun s : ℝ => bump1 (3 * s)) volume :=
          (bump1_contDiff.continuous.comp (continuous_const.mul continuous_id'))
            |>.integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1))
              fun s hs => by
              have hlt : |3 * s| < 2 := not_le.mp fun h => hs (bump1_eq_zero h)
              rw [abs_mul, abs_of_pos (by norm_num)] at hlt
              rcases abs_lt.mp (show |s| < 2 / 3 by linarith) with ⟨a, b⟩
              exact ⟨by linarith, by linarith⟩)
        have hmp := (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
        rw [← hmp.integral_comp']
        have hfn2 : (fun x : ℝ × ℝ => ((bump1 (3 * MeasurableEquiv.finTwoArrow.symm x 0) *
            bump1 (3 * MeasurableEquiv.finTwoArrow.symm x 1) : ℝ) : ℂ)) =
            fun x : ℝ × ℝ => ((bump1 (3 * x.1) : ℝ) : ℂ) * ((bump1 (3 * x.2) : ℝ) : ℂ) := by
          ext ⟨a, b⟩; simp [Complex.ofReal_mul]
        simp_rw [hfn2]
        rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
          MeasureTheory.integral_prod_mul (fun s : ℝ => ((bump1 (3 * s) : ℝ) : ℂ))
            (fun s : ℝ => ((bump1 (3 * s) : ℝ) : ℂ)),
          show (∫ s : ℝ, ((bump1 (3 * s) : ℝ) : ℂ)) = (I3 : ℂ) from
            Complex.ofRealCLM.integral_comp_comm hbi]
      rw [h2d, mul_comm]
    rw [hfact, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hI3.le]
    calc I3 ^ 2 = 1 * (I3 * I3) := by ring
      _ ≤ ‖J‖ * (I3 * I3) := mul_le_mul_of_nonneg_right hJ_norm (by positivity)
  have hlhs_le : ∀ m : ℕ, 4 ≤ m →
      ‖-(∫ x : R3, d2v 0 0 x * testBump m x)‖ ≤ W * (4 / Real.sqrt (m : ℝ)) := fun m hm => by
    have hm3 : 3 ≤ m := by omega
    have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [norm_neg]
    let S : Set R3 := {x : R3 | |x 0| ≤ 2 / (m : ℝ) ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1}
    have hSK : S ⊆ K := fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
      have h01 : 2 / (m : ℝ) ≤ 1 := by
        rw [div_le_one hmp]; exact_mod_cast (by omega : 2 ≤ m)
      fin_cases i <;> simp only [Real.norm_eq_abs]
      · exact hx.1.trans h01
      · exact hx.2.1
      · exact hx.2.2
    have hSm : MeasurableSet S :=
      ((isClosed_le (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
        ((isClosed_le (continuous_abs.comp (continuous_apply 1)) continuous_const).inter
          (isClosed_le (continuous_abs.comp (continuous_apply 2)) continuous_const))).measurableSet
    have hred : (∫ x : R3, d2v 0 0 x * testBump m x) =
        ∫ x in K, d2v 0 0 x * testBump m x := by
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ K
      · exact (Set.indicator_of_mem (s := K) hx (fun y => d2v 0 0 y * testBump m y)).symm
      · rw [indicator_of_notMem hx]; dsimp only
        rw [testBump_eq_zero_outside hm3 fun hs => hx (hSK hs), mul_zero]
    rw [hred]
    have hφ_lp : MemLp (testBump m) 2 (volume.restrict K) := by
      have : Fact (volume K < ⊤) := ⟨hK.measure_lt_top⟩
      exact MemLp.of_bound (testBump_contDiff m).continuous.aestronglyMeasurable.restrict 1
        (.of_forall fun x => by
          simp only [testBump, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (bump1_nonneg _)]
          exact mul_le_one₀ (mul_le_one₀ (bump1_le_one _) (bump1_nonneg _) (bump1_le_one _))
            (bump1_nonneg _) (bump1_le_one _))
    have hcs : (∫ x in K, ‖d2v 0 0 x‖ * ‖testBump m x‖) ≤
        W * (eLpNorm (testBump m) 2 (volume.restrict K)).toReal := by
      let u1 := hw_lp.norm.toLp (fun x => ‖d2v 0 0 x‖)
      let u2 := hφ_lp.norm.toLp (fun x => ‖testBump m x‖)
      have heq : (∫ x in K, ‖d2v 0 0 x‖ * ‖testBump m x‖) = inner ℝ u1 u2 := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hw_lp.norm, MemLp.coeFn_toLp hφ_lp.norm] with x h1 h2
        simp [u1, u2, h1, h2, mul_comm]
      rw [heq]
      refine (real_inner_le_norm u1 u2).trans_eq ?_
      simp [u1, u2, W, Lp.norm_toLp]
    have hnorm_le : ‖∫ x in K, d2v 0 0 x * testBump m x‖ ≤
        ∫ x in K, ‖d2v 0 0 x‖ * ‖testBump m x‖ := by
      simpa [norm_mul] using norm_integral_le_integral_norm
        (fun x => d2v 0 0 x * testBump m x)
    have hφ_norm : (eLpNorm (testBump m) 2 (volume.restrict K)).toReal ≤
        4 / Real.sqrt (m : ℝ) := by
      have h1 : eLpNorm (testBump m) 2 (volume.restrict K) ≤
          eLpNorm (S.indicator fun _ : R3 => (1 : ℝ)) 2 volume := by
        refine (eLpNorm_mono_measure (testBump m) Measure.restrict_le_self).trans
          (eLpNorm_mono fun x => ?_)
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx, Real.norm_of_nonneg zero_le_one]
          simp only [testBump, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (bump1_nonneg _)]
          exact mul_le_one₀ (mul_le_one₀ (bump1_le_one _) (bump1_nonneg _) (bump1_le_one _))
            (bump1_nonneg _) (bump1_le_one _)
        · rw [testBump_eq_zero_outside hm3 hx, norm_zero]; positivity
      have hS_eq : S = Set.pi univ
          (fun i : Fin 3 => if i = 0 then Icc (-(2 / (m : ℝ))) (2 / (m : ℝ)) else Icc (-1) 1) := by
        ext x
        constructor
        · rintro ⟨h0, h1, h2⟩ i _
          fin_cases i
          · simpa [abs_le] using h0
          · simpa [abs_le] using h1
          · simpa [abs_le] using h2
        · intro h
          refine ⟨?_, ?_, ?_⟩
          · simpa [abs_le] using h 0 (mem_univ 0)
          · simpa [abs_le] using h 1 (mem_univ 1)
          · simpa [abs_le] using h 2 (mem_univ 2)
      have hvol : volume S = ENNReal.ofReal (16 / (m : ℝ)) := by
        rw [hS_eq, show (volume : Measure R3) = Measure.pi (fun _ => volume) from rfl,
          Measure.pi_pi, Fin.prod_univ_three]
        simp only [Fin.isValue, ↓reduceIte, one_ne_zero,
          (Fin.ne_of_val_ne (by norm_num) : (2 : Fin 3) ≠ 0), Real.volume_Icc, sub_neg_eq_add]
        have hnn : 0 ≤ 2 / (m : ℝ) + 2 / (m : ℝ) := by positivity
        rw [← ENNReal.ofReal_mul hnn, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      have hind : eLpNorm (S.indicator fun _ : R3 => (1 : ℝ)) 2 volume =
          (volume S) ^ (1 / (2 : ℝ)) := by
        simpa using eLpNorm_indicator_const (c := (1 : ℝ)) hSm two_ne_zero ENNReal.ofNat_ne_top
      have hfin : (volume S) ^ (1 / (2 : ℝ)) ≠ ⊤ := by
        rw [hvol]; exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
      have hle := ENNReal.toReal_mono hfin (h1.trans_eq hind)
      rw [← ENNReal.toReal_rpow, hvol,
        ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_div (by norm_num), show Real.sqrt 16 = 4 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hle
      exact hle
    exact (hnorm_le.trans hcs).trans
      (mul_le_mul_of_nonneg_left hφ_norm ENNReal.toReal_nonneg)
  obtain ⟨M, hM⟩ := exists_nat_ge (((4 * (W + 1)) / I3 ^ 2) ^ 2)
  let m : ℕ := max M 4
  have hm4 : 4 ≤ m := le_max_right M 4
  have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hsqrt_gt : 4 * W / I3 ^ 2 < Real.sqrt (m : ℝ) := by
    have hlt : 4 * W / I3 ^ 2 < 4 * (W + 1) / I3 ^ 2 :=
      div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hI3)
    refine hlt.trans_le (Real.le_sqrt_of_sq_le ?_)
    exact hM.trans (by exact_mod_cast (le_max_left M 4 : M ≤ m))
  have hlt : W * (4 / Real.sqrt (m : ℝ)) < I3 ^ 2 := by
    have h1 : 4 * W < Real.sqrt (m : ℝ) * I3 ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos hI3)).mp hsqrt_gt
    rw [mul_div_assoc', div_lt_iff₀ (Real.sqrt_pos.mpr hmp)]
    linarith
  have hge := hrhs_ge m hm4
  rw [← hpair_eq m (by omega)] at hge
  exact ((hge.trans (hlhs_le m hm4)).trans_lt hlt).false

theorem disproof : ¬ (type_of% @OMA.S_mo_237062.main) := by
  intro hmain
  obtain ⟨ε, hε, hreg⟩ := hmain 3 le_rfl
  let A : R3 → Matrix (Fin 3) (Fin 3) ℝ := fun _ => 1
  have hA_ell : IsUniformlyElliptic A := by
    refine ⟨fun _ => Matrix.isSymm_one, 1, 1, one_pos, le_rfl, fun _ ξ => ?_, fun _ i j => ?_⟩
    · rw [one_mul]; refine le_of_eq ?_
      simp [A, Matrix.one_apply, sq]
    · by_cases hij : i = j <;> simp [A, hij]
  have hA_lip : ∀ i j : Fin 3, LocallyLipschitz (fun x : R3 => A x i j) :=
    fun i j => (LipschitzWith.const ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).locallyLipschitz
  have hc0 : HasWeakLpBound ((3 : ℝ) / 2) 0 (fun _ : R3 => (0 : ℝ)) := by
    refine ⟨aestronglyMeasurable_const, fun t ht => ?_⟩
    have hemp : {x : R3 | t < |(0 : ℝ)|} = ∅ := by
      ext x; simp [not_lt.mpr ht.le]
    simp only [hemp, measure_empty, ENNReal.zero_lt_top, true_and, ENNReal.toReal_zero]
    rw [Real.zero_rpow (by norm_num), mul_zero]
  have hc_neg : HasWeakLpBound ((3 : ℝ) / 2) ε (fun _ : R3 => max (-(0 : ℝ)) 0) := by
    have heq : (fun _ : R3 => max (-(0 : ℝ)) 0) = fun _ : R3 => (0 : ℝ) := by ext; simp
    rw [heq]
    exact ⟨hc0.1, fun t ht => ⟨(hc0.2 t ht).1, (hc0.2 t ht).2.trans hε.le⟩⟩
  have hf_loc : MemL2Loc (fun _ : R3 => (0 : ℂ)) := fun _ _ => MemLp.zero
  have hh2 := hreg A bField (fun _ => 0) (fun _ => 0) vFun dvFun
    hA_ell hA_lip (fun i => (dtheta_aemeas i).neg) bField_memWeakLp
    ⟨0, le_rfl, hc0⟩ hc_neg hf_loc vFun_isWeakSolution
  exact not_memH2Loc_vFun hh2

end

end MO237062

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237062.main) :=
  MO237062.disproof
