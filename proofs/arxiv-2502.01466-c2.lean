import OMAStatements.S_arxiv_2502_01466_c2
import Mathlib

open MeasureTheory Set Function
open scoped ENNReal

namespace OMA.S_arxiv_2502_01466_c2.Proof

private lemma sq_hasCompactSupport {f : Plane → ℝ} (hc : HasCompactSupport f) :
    HasCompactSupport (fun p : Plane => f p ^ 2) :=
  HasCompactSupport.of_support_subset_isCompact hc (fun p hp => by
    apply subset_tsupport
    intro h0
    exact hp (by simp [h0]))

private lemma sq_continuous_compact {f : Plane → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (fun p : Plane => f p ^ 2) volume :=
  (hf.continuous.pow 2).integrable_of_hasCompactSupport (sq_hasCompactSupport hc)

private lemma partial1_continuous {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : Plane => fderiv ℝ f p (1, 0)) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma partial2_continuous {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : Plane => fderiv ℝ f p (0, 1)) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma hasCompactSupport_partial1 {f : Plane → ℝ} (hc : HasCompactSupport f) :
    HasCompactSupport (fun p : Plane => fderiv ℝ f p (1, 0)) :=
  HasCompactSupport.of_support_subset_isCompact (hc.fderiv ℝ) (fun p hp => by
    apply subset_tsupport
    intro h0
    exact hp (by simp [h0]))

private lemma hasCompactSupport_partial2 {f : Plane → ℝ} (hc : HasCompactSupport f) :
    HasCompactSupport (fun p : Plane => fderiv ℝ f p (0, 1)) :=
  HasCompactSupport.of_support_subset_isCompact (hc.fderiv ℝ) (fun p hp => by
    apply subset_tsupport
    intro h0
    exact hp (by simp [h0]))

private lemma energyDensity_integrable {f : Plane → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (energyDensity f) volume := by
  have h1 : Integrable (fun p : Plane => (fderiv ℝ f p (1, 0)) ^ 2) volume :=
    ((partial1_continuous hf).pow 2).integrable_of_hasCompactSupport
      (sq_hasCompactSupport (hasCompactSupport_partial1 hc))
  have h2 : Integrable (fun p : Plane => (fderiv ℝ f p (0, 1)) ^ 2) volume :=
    ((partial2_continuous hf).pow 2).integrable_of_hasCompactSupport
      (sq_hasCompactSupport (hasCompactSupport_partial2 hc))
  exact h1.add h2

private lemma isSubcritical_mono {D₁ D₂ : Set Plane} (hsub : D₁ ⊆ D₂) {k : ℝ}
    (hk : IsSubcritical D₂ k) : IsSubcritical D₁ k := by
  intro f hf hc
  have h2 := hk f hf hc
  have hint : Integrable (fun p : Plane => f p ^ 2) volume := sq_continuous_compact hf hc
  have hmono : ∫ p in D₁, f p ^ 2 ≤ ∫ p in D₂, f p ^ 2 :=
    setIntegral_mono_set hint.integrableOn
      (Filter.Eventually.of_forall (fun p => sq_nonneg (f p))) hsub.eventuallyLE
  have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
  dsimp [quadraticForm] at h2 ⊢
  have hsub_le : (∫ p, f p ^ 2) - 2 * (∫ p in D₂, f p ^ 2) ≤
      (∫ p, f p ^ 2) - 2 * (∫ p in D₁, f p ^ 2) := by linarith
  have hmul : k ^ 2 * ((∫ p, f p ^ 2) - 2 * (∫ p in D₂, f p ^ 2)) ≤
      k ^ 2 * ((∫ p, f p ^ 2) - 2 * (∫ p in D₁, f p ^ 2)) :=
    mul_le_mul_of_nonneg_left hsub_le hk2
  linarith

private lemma line_bound {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {R : ℝ} (hR : 0 < R) (x y : ℝ) :
    f (x, y) ^ 2 ≤
      (1 / (4 * R)) * (∫ t : ℝ, f (t, y) ^ 2) +
        (4 * R) * (∫ t : ℝ, (fderiv ℝ f (t, y) (1, 0)) ^ 2) := by
  have hcomp : IsCompact (tsupport f) := hc
  obtain ⟨M0, hM0⟩ := hcomp.isBounded.subset_closedBall (0 : Plane)
  let M : ℝ := max (max M0 |x|) 0 + 1
  have hMpos : 0 < M := by positivity
  have hM0_lt : M0 < M := by
    have h1 : M0 ≤ max M0 |x| := le_max_left _ _
    have h2 : max M0 |x| ≤ max (max M0 |x|) 0 := le_max_left _ _
    dsimp only [M]; linarith
  have hx_lt : |x| < M := by
    have h1 : |x| ≤ max M0 |x| := le_max_right _ _
    have h2 : max M0 |x| ≤ max (max M0 |x|) 0 := le_max_left _ _
    dsimp only [M]; linarith
  have hMx : -M ≤ x := by linarith [neg_abs_le x]
  have hMle : x ≤ M := by linarith [le_abs_self x]
  have hzero : f (-M, y) = 0 := by
    by_contra hne
    have hmem : (-M, y) ∈ tsupport f := subset_tsupport f hne
    have hball := hM0 hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hfst : |-M| ≤ ‖((-M, y) : Plane)‖ := by
      rw [Prod.norm_def]
      exact le_max_left _ _
    have hle : M ≤ M0 := by
      rw [abs_neg, abs_of_pos hMpos] at hfst
      exact le_trans hfst hball
    linarith
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => f (s, y) ^ 2) (2 * f (t, y) * fderiv ℝ f (t, y) (1, 0)) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ => (s, y)) ((1, 0) : Plane) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    have hft : HasFDerivAt f (fderiv ℝ f (t, y)) (t, y) :=
      (hf.differentiable one_ne_zero (t, y)).hasFDerivAt
    have hcompd : HasDerivAt (fun s : ℝ => f (s, y)) (fderiv ℝ f (t, y) (1, 0)) t :=
      hft.comp_hasDerivAt t hline
    have hmuld : HasDerivAt (fun s : ℝ => f (s, y) * f (s, y))
        (fderiv ℝ f (t, y) (1, 0) * f (t, y) + f (t, y) * fderiv ℝ f (t, y) (1, 0)) t :=
      hcompd.mul hcompd
    have heq_f : (fun s : ℝ => f (s, y) * f (s, y)) = (fun s : ℝ => f (s, y) ^ 2) := by
      funext s; ring
    have heq_d : fderiv ℝ f (t, y) (1, 0) * f (t, y) + f (t, y) * fderiv ℝ f (t, y) (1, 0) =
        2 * f (t, y) * fderiv ℝ f (t, y) (1, 0) := by ring
    rwa [heq_f, heq_d] at hmuld
  have hslice_c1 : Continuous (fun t : ℝ => f (t, y)) :=
    hf.continuous.comp (continuous_id.prodMk continuous_const)
  have hslice_c2 : Continuous (fun t : ℝ => fderiv ℝ f (t, y) (1, 0)) :=
    (partial1_continuous hf).comp (continuous_id.prodMk continuous_const)
  have hslice_int_f : Integrable (fun t : ℝ => f (t, y) ^ 2) volume := by
    refine (hslice_c1.pow 2).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) ?_
    intro t ht
    rw [mem_support] at ht
    have hftne : f (t, y) ≠ 0 := fun h0 => ht (by simp [h0])
    have hball := hM0 (subset_tsupport f hftne)
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hfst : |t| ≤ ‖((t, y) : Plane)‖ := by
      rw [Prod.norm_def]
      exact le_max_left _ _
    have htM : |t| ≤ M := by linarith
    exact abs_le.mp htM
  have hslice_int_df : Integrable (fun t : ℝ => (fderiv ℝ f (t, y) (1, 0)) ^ 2) volume := by
    refine (hslice_c2.pow 2).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) ?_
    intro t ht
    rw [mem_support] at ht
    have hdne : fderiv ℝ f (t, y) (1, 0) ≠ 0 := fun h0 => ht (by simp [h0])
    have hfne : fderiv ℝ f (t, y) ≠ 0 := fun h0 => hdne (by simp [h0])
    have hmem : (t, y) ∈ tsupport f :=
      (tsupport_fderiv_subset ℝ (subset_tsupport (fderiv ℝ f) hfne))
    have hball := hM0 hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hfst : |t| ≤ ‖((t, y) : Plane)‖ := by
      rw [Prod.norm_def]
      exact le_max_left _ _
    have htM : |t| ≤ M := by linarith
    exact abs_le.mp htM
  have hcont_deriv : Continuous (fun t : ℝ => 2 * f (t, y) * fderiv ℝ f (t, y) (1, 0)) :=
    (continuous_const.mul hslice_c1).mul hslice_c2
  have hftc : ∫ t in (-M)..x, 2 * f (t, y) * fderiv ℝ f (t, y) (1, 0) =
      f (x, y) ^ 2 - f (-M, y) ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hg_deriv t) (hcont_deriv.intervalIntegrable (-M) x)
  rw [hzero] at hftc
  have hpow : f (x, y) ^ 2 = ∫ t in (-M)..x, 2 * f (t, y) * fderiv ℝ f (t, y) (1, 0) := by
    linarith
  rw [hpow, intervalIntegral.integral_of_le hMx]
  have hamgm : ∀ t : ℝ,
      2 * f (t, y) * fderiv ℝ f (t, y) (1, 0) ≤
        (1 / (4 * R)) * f (t, y) ^ 2 + (4 * R) * (fderiv ℝ f (t, y) (1, 0)) ^ 2 := by
    intro t
    have hsq : 0 ≤ (f (t, y) - 4 * R * fderiv ℝ f (t, y) (1, 0)) ^ 2 := sq_nonneg _
    have h4R : 0 < 4 * R := by linarith
    have h4Rne : (4 * R) ≠ 0 := ne_of_gt h4R
    have hmul : (4 * R) * (2 * f (t, y) * fderiv ℝ f (t, y) (1, 0)) ≤
        f (t, y) ^ 2 + (4 * R) ^ 2 * (fderiv ℝ f (t, y) (1, 0)) ^ 2 := by
      have hexp : (f (t, y) - 4 * R * fderiv ℝ f (t, y) (1, 0)) ^ 2 =
          f (t, y) ^ 2 - (4 * R) * (2 * f (t, y) * fderiv ℝ f (t, y) (1, 0)) +
            (4 * R) ^ 2 * (fderiv ℝ f (t, y) (1, 0)) ^ 2 := by ring
      linarith
    have hdiv : (1 / (4 * R)) * ((4 * R) * (2 * f (t, y) * fderiv ℝ f (t, y) (1, 0))) ≤
        (1 / (4 * R)) * (f (t, y) ^ 2 + (4 * R) ^ 2 * (fderiv ℝ f (t, y) (1, 0)) ^ 2) :=
      mul_le_mul_of_nonneg_left hmul (le_of_lt (one_div_pos.mpr h4R))
    have hL : (1 / (4 * R)) * ((4 * R) * (2 * f (t, y) * fderiv ℝ f (t, y) (1, 0))) =
        2 * f (t, y) * fderiv ℝ f (t, y) (1, 0) := by field_simp [h4Rne]
    have hRr : (1 / (4 * R)) * (f (t, y) ^ 2 + (4 * R) ^ 2 * (fderiv ℝ f (t, y) (1, 0)) ^ 2) =
        (1 / (4 * R)) * f (t, y) ^ 2 + (4 * R) * (fderiv ℝ f (t, y) (1, 0)) ^ 2 := by
      field_simp [h4Rne]
    linarith
  have hrhs_int : Integrable (fun t : ℝ =>
      (1 / (4 * R)) * f (t, y) ^ 2 + (4 * R) * (fderiv ℝ f (t, y) (1, 0)) ^ 2) volume :=
    (hslice_int_f.const_mul _).add (hslice_int_df.const_mul _)
  have hstep1 :
      ∫ t in Ioc (-M) x, 2 * f (t, y) * fderiv ℝ f (t, y) (1, 0) ≤
        ∫ t in Ioc (-M) x,
          ((1 / (4 * R)) * f (t, y) ^ 2 + (4 * R) * (fderiv ℝ f (t, y) (1, 0)) ^ 2) :=
    setIntegral_mono_on (hcont_deriv.integrableOn_Ioc) hrhs_int.integrableOn
      measurableSet_Ioc (fun t _ => hamgm t)
  have hstep2 :
      ∫ t in Ioc (-M) x,
          ((1 / (4 * R)) * f (t, y) ^ 2 + (4 * R) * (fderiv ℝ f (t, y) (1, 0)) ^ 2) ≤
        ∫ t : ℝ,
          ((1 / (4 * R)) * f (t, y) ^ 2 + (4 * R) * (fderiv ℝ f (t, y) (1, 0)) ^ 2) :=
    setIntegral_le_integral hrhs_int
      (Filter.Eventually.of_forall (fun t => by positivity))
  have hadd :
      ∫ t : ℝ,
          ((1 / (4 * R)) * f (t, y) ^ 2 + (4 * R) * (fderiv ℝ f (t, y) (1, 0)) ^ 2) =
        (1 / (4 * R)) * (∫ t : ℝ, f (t, y) ^ 2) +
          (4 * R) * (∫ t : ℝ, (fderiv ℝ f (t, y) (1, 0)) ^ 2) := by
    rw [integral_add (hslice_int_f.const_mul _) (hslice_int_df.const_mul _),
      integral_const_mul, integral_const_mul]
  linarith

private lemma strip_subcritical {D : Set Plane} (hb : Bornology.IsBounded D) :
    ∃ k : ℝ, 0 < k ∧ IsSubcritical D k := by
  obtain ⟨R0, hR0⟩ := hb.subset_closedBall (0 : Plane)
  let R : ℝ := max R0 0 + 1
  have hRpos : 0 < R := by positivity
  have hDsub : D ⊆ Icc (-R) R ×ˢ (univ : Set ℝ) := by
    intro p hp
    have hball := hR0 hp
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hfst : |p.1| ≤ ‖p‖ := by
      rw [Prod.norm_def]
      exact le_max_left _ _
    have hpR : |p.1| ≤ R := by
      have : R0 ≤ R := by linarith [le_max_left R0 0, le_max_right R0 0]
      exact le_trans (le_trans hfst hball) this
    exact ⟨abs_le.mp hpR, mem_univ _⟩
  refine ⟨1 / (4 * R), by positivity, ?_⟩
  intro f hf hc
  have hint_f : Integrable (fun p : Plane => f p ^ 2) (volume.prod volume) := by
    simpa [Measure.volume_eq_prod ℝ ℝ] using sq_continuous_compact hf hc
  have hint_df1 : Integrable (fun p : Plane => (fderiv ℝ f p (1, 0)) ^ 2) (volume.prod volume) := by
    have h1 : Integrable (fun p : Plane => (fderiv ℝ f p (1, 0)) ^ 2) volume :=
      ((partial1_continuous hf).pow 2).integrable_of_hasCompactSupport
        (sq_hasCompactSupport (hasCompactSupport_partial1 hc))
    simpa [Measure.volume_eq_prod ℝ ℝ] using h1
  have hvol_eq : (volume : Measure Plane) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  have hstrip_mono :
      ∫ p in D, f p ^ 2 ≤ ∫ p in (Icc (-R) R ×ˢ (univ : Set ℝ)), f p ^ 2 :=
    setIntegral_mono_set (sq_continuous_compact hf hc).integrableOn
      (Filter.Eventually.of_forall (fun p => sq_nonneg (f p))) hDsub.eventuallyLE
  have hstrip_fubini :
      ∫ p in (Icc (-R) R ×ˢ (univ : Set ℝ)), f p ^ 2 =
        ∫ y : ℝ, ∫ x in Icc (-R) R, f (x, y) ^ 2 := by
    rw [hvol_eq, ← Measure.prod_restrict]
    simp only [Measure.restrict_univ]
    exact integral_prod_symm (fun p : Plane => f p ^ 2)
      (hint_f.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))
  have hslice_le : ∀ y : ℝ,
      ∫ x in Icc (-R) R, f (x, y) ^ 2 ≤
        (1 / 2) * (∫ t : ℝ, f (t, y) ^ 2) +
          (8 * R ^ 2) * (∫ t : ℝ, (fderiv ℝ f (t, y) (1, 0)) ^ 2) := by
    intro y
    have hconst : ∫ x in Icc (-R) R,
        ((1 / (4 * R)) * (∫ t : ℝ, f (t, y) ^ 2) +
          (4 * R) * (∫ t : ℝ, (fderiv ℝ f (t, y) (1, 0)) ^ 2)) =
        (2 * R) * ((1 / (4 * R)) * (∫ t : ℝ, f (t, y) ^ 2) +
          (4 * R) * (∫ t : ℝ, (fderiv ℝ f (t, y) (1, 0)) ^ 2)) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      ring
    have hlhs_int : IntegrableOn (fun x : ℝ => f (x, y) ^ 2) (Icc (-R) R) volume :=
      ((hf.continuous.comp (continuous_id.prodMk continuous_const)).pow 2).continuousOn.integrableOn_compact
        isCompact_Icc
    have hmono := setIntegral_mono_on hlhs_int (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
      (fun x _ => line_bound hf hc hRpos x y)
    rw [hconst] at hmono
    have hRne : R ≠ 0 := ne_of_gt hRpos
    have hsimp :
        (2 * R) * ((1 / (4 * R)) * (∫ t : ℝ, f (t, y) ^ 2) +
          (4 * R) * (∫ t : ℝ, (fderiv ℝ f (t, y) (1, 0)) ^ 2)) =
        (1 / 2) * (∫ t : ℝ, f (t, y) ^ 2) +
          (8 * R ^ 2) * (∫ t : ℝ, (fderiv ℝ f (t, y) (1, 0)) ^ 2) := by
      field_simp [hRne]
      ring
    linarith
  have hL_int : Integrable (fun y : ℝ => ∫ x in Icc (-R) R, f (x, y) ^ 2) volume :=
    (hint_f.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).integral_prod_right
  have hRf_int : Integrable (fun y : ℝ => ∫ t : ℝ, f (t, y) ^ 2) volume :=
    hint_f.integral_prod_right
  have hRdf_int : Integrable (fun y : ℝ => ∫ t : ℝ, (fderiv ℝ f (t, y) (1, 0)) ^ 2) volume :=
    hint_df1.integral_prod_right
  have hR_int : Integrable (fun y : ℝ =>
      (1 / 2) * (∫ t : ℝ, f (t, y) ^ 2) +
        (8 * R ^ 2) * (∫ t : ℝ, (fderiv ℝ f (t, y) (1, 0)) ^ 2)) volume :=
    (hRf_int.const_mul _).add (hRdf_int.const_mul _)
  have hint_y := integral_mono hL_int hR_int hslice_le
  rw [integral_add (hRf_int.const_mul _) (hRdf_int.const_mul _),
    integral_const_mul, integral_const_mul] at hint_y
  have hf_eq : ∫ y : ℝ, ∫ t : ℝ, f (t, y) ^ 2 = ∫ p : Plane, f p ^ 2 := by
    rw [hvol_eq]
    exact (integral_prod_symm (fun p : Plane => f p ^ 2) hint_f).symm
  have hdf1_eq : ∫ y : ℝ, ∫ t : ℝ, (fderiv ℝ f (t, y) (1, 0)) ^ 2 =
      ∫ p : Plane, (fderiv ℝ f p (1, 0)) ^ 2 := by
    rw [hvol_eq]
    exact (integral_prod_symm (fun p : Plane => (fderiv ℝ f p (1, 0)) ^ 2) hint_df1).symm
  have hdf_le : ∫ p : Plane, (fderiv ℝ f p (1, 0)) ^ 2 ≤ ∫ p : Plane, energyDensity f p := by
    have h1 : Integrable (fun p : Plane => (fderiv ℝ f p (1, 0)) ^ 2) volume := by
      simpa [hvol_eq] using hint_df1
    refine integral_mono h1 (energyDensity_integrable hf hc) (fun p => ?_)
    dsimp [energyDensity]
    nlinarith [sq_nonneg (fderiv ℝ f p (0, 1))]
  have hmain_bound :
      2 * (∫ p in D, f p ^ 2) ≤
        (∫ p : Plane, f p ^ 2) + (16 * R ^ 2) * (∫ p : Plane, energyDensity f p) := by
    rw [← hstrip_fubini] at hint_y
    rw [hf_eq, hdf1_eq] at hint_y
    have hmulR : (8 * R ^ 2) * (∫ p : Plane, (fderiv ℝ f p (1, 0)) ^ 2) ≤
        (8 * R ^ 2) * (∫ p : Plane, energyDensity f p) :=
      mul_le_mul_of_nonneg_left hdf_le (by positivity)
    linarith
  dsimp [quadraticForm]
  have hRne : R ≠ 0 := ne_of_gt hRpos
  have hR2pos : 0 < 16 * R ^ 2 := by positivity
  have hk2 : (1 / (4 * R)) ^ 2 = 1 / (16 * R ^ 2) := by
    field_simp [hRne]
    ring
  rw [hk2]
  have hmul : (1 / (16 * R ^ 2)) * (2 * (∫ p in D, f p ^ 2) - (∫ p : Plane, f p ^ 2)) ≤
      ∫ p : Plane, energyDensity f p := by
    have : 2 * (∫ p in D, f p ^ 2) - (∫ p : Plane, f p ^ 2) ≤
        (16 * R ^ 2) * (∫ p : Plane, energyDensity f p) := by linarith
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 1 / (16 * R ^ 2) by positivity)
    calc
      (1 / (16 * R ^ 2)) * (2 * (∫ p in D, f p ^ 2) - (∫ p : Plane, f p ^ 2))
          ≤ (1 / (16 * R ^ 2)) * ((16 * R ^ 2) * (∫ p : Plane, energyDensity f p)) := this
      _ = ∫ p : Plane, energyDensity f p := by field_simp [hRne]
  linarith

private lemma subcritical_bddAbove {D : Set Plane} (hopen : IsOpen D) (hne : D.Nonempty) :
    BddAbove {k : ℝ | 0 < k ∧ IsSubcritical D k} := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hopen p hp
  let b : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let f : Plane → ℝ := b
  have hf_smooth : ContDiff ℝ 1 f := b.contDiff (n := (1 : ℕ∞))
  have hf_supp : HasCompactSupport f := b.hasCompactSupport
  have htsupp_sub : tsupport f ⊆ D := by
    rw [b.tsupport_eq]
    intro q hq
    apply hrsub
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hq
    change dist q p ≤ r / 2 at hq
    linarith
  have hD_int_eq : ∫ q in D, f q ^ 2 = ∫ q : Plane, f q ^ 2 := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
    intro q hq
    have hf0 : f q = 0 := by
      by_contra hne0
      exact hq (htsupp_sub (subset_tsupport f hne0))
    simp [hf0]
  have hf_int_pos : 0 < ∫ q : Plane, f q ^ 2 := by
    have hcont : Continuous (fun q : Plane => f q ^ 2) := hf_smooth.continuous.pow 2
    have hnonneg : 0 ≤ fun q : Plane => f q ^ 2 := fun q => sq_nonneg (f q)
    have hp_val : f p ^ 2 = 1 := by
      change (b p) ^ 2 = 1
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
      norm_num
    have hpos_p : 0 < f p ^ 2 := by linarith
    exact integral_pos_of_integrable_nonneg_nonzero hcont (sq_continuous_compact hf_smooth hf_supp)
      hnonneg (ne_of_gt hpos_p)
  let M : ℝ := (∫ q : Plane, energyDensity f q) / (∫ q : Plane, f q ^ 2)
  refine ⟨1 + M, ?_⟩
  intro k hk
  have hq := hk.2 f hf_smooth hf_supp
  dsimp [quadraticForm] at hq
  rw [hD_int_eq] at hq
  have hk2_le : k ^ 2 ≤ M := by
    dsimp [M]
    rw [le_div_iff₀ hf_int_pos]
    linarith
  have hM_nonneg : 0 ≤ M := by
    apply div_nonneg
    · exact integral_nonneg (fun q => add_nonneg (sq_nonneg _) (sq_nonneg _))
    · exact le_of_lt hf_int_pos
  nlinarith [sq_nonneg (k - 1)]

end OMA.S_arxiv_2502_01466_c2.Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_01466_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro D₁ D₂ _ _ hsub k _ hk
    exact OMA.S_arxiv_2502_01466_c2.Proof.isSubcritical_mono hsub hk
  · intro D hD
    set S : Set ℝ := {k : ℝ | 0 < k ∧ OMA.S_arxiv_2502_01466_c2.IsSubcritical D k}
    obtain ⟨k0, hk0pos, hk0s⟩ := OMA.S_arxiv_2502_01466_c2.Proof.strip_subcritical hD.2.1
    have hbdd : BddAbove S :=
      OMA.S_arxiv_2502_01466_c2.Proof.subcritical_bddAbove hD.1 hD.2.2.1.nonempty
    have hpos : 0 < sSup S := lt_of_lt_of_le hk0pos (le_csSup hbdd ⟨hk0pos, hk0s⟩)
    refine ⟨hpos, hbdd, ?_⟩
    intro f hf hc
    have hcont : Continuous (fun k : ℝ => OMA.S_arxiv_2502_01466_c2.quadraticForm D k f) :=
      continuous_const.add ((continuous_pow 2).mul continuous_const)
    have hclosed : IsClosed {k : ℝ | 0 ≤ OMA.S_arxiv_2502_01466_c2.quadraticForm D k f} :=
      isClosed_le continuous_const hcont
    have hcl : sSup S ∈ closure S := csSup_mem_closure ⟨k0, hk0pos, hk0s⟩ hbdd
    exact closure_minimal (fun k hk => hk.2 f hf hc) hclosed hcl
  · intro D₁ D₂ hD₁ hD₂ hsub
    set S₁ : Set ℝ := {k : ℝ | 0 < k ∧ OMA.S_arxiv_2502_01466_c2.IsSubcritical D₁ k}
    set S₂ : Set ℝ := {k : ℝ | 0 < k ∧ OMA.S_arxiv_2502_01466_c2.IsSubcritical D₂ k}
    obtain ⟨k0, hk0pos, hk0s⟩ := OMA.S_arxiv_2502_01466_c2.Proof.strip_subcritical hD₂.2.1
    have hbdd₁ : BddAbove S₁ :=
      OMA.S_arxiv_2502_01466_c2.Proof.subcritical_bddAbove hD₁.1 hD₁.2.2.1.nonempty
    exact csSup_le_csSup hbdd₁ ⟨k0, hk0pos, hk0s⟩
      (fun k hk => ⟨hk.1, OMA.S_arxiv_2502_01466_c2.Proof.isSubcritical_mono hsub hk.2⟩)
