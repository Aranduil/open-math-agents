import OMAReductions.R_threefold_riesz_projection_interpolation_inequality_p_0102_R1_H2_R1
import Mathlib

-- Step threefold-riesz-projection-interpolation-inequality-p-0102.R1.H2.R1.H1
-- Credit: @PythonProgrammer77

open Finset Set
open MeasureTheory hiding Lp
open scoped Classical BigOperators
open OMA.S_threefold_riesz_projection_interpolation_inequality_p_0102

namespace ThreefoldRieszH1Proof

/-! ### Part 1: 1D Trigonometric polynomials, orthogonality, self-adjointness, and density -/

noncomputable def poly1 (a : ℤ →₀ ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ a.support, a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))

noncomputable def R1 (a : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  a.filter (fun n => 0 ≤ n)

noncomputable def conjRev (a : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  (a.equivMapDomain (Equiv.neg ℤ)).mapRange (starRingEnd ℂ) (map_zero _)

noncomputable def Lp1 (p : ℝ) (f : ℝ → ℂ) : ℝ :=
  (∫ t in (0 : ℝ)..1, ‖f t‖ ^ p) ^ (1 / p)

lemma poly1_eq_sum_superset (a : ℤ →₀ ℂ) (s : Finset ℤ) (hs : a.support ⊆ s) (t : ℝ) :
    poly1 a t = ∑ n ∈ s, a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
  unfold poly1
  refine Finset.sum_subset hs fun n _ hn => ?_
  rw [Finsupp.notMem_support_iff.mp hn, zero_mul]

lemma poly1_continuous (a : ℤ →₀ ℂ) : Continuous (poly1 a) := by
  unfold poly1
  fun_prop

lemma poly1_periodic (a : ℤ →₀ ℂ) : Function.Periodic (poly1 a) 1 := by
  intro t
  unfold poly1
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  have heq : (2 : ℂ) * Real.pi * Complex.I * (n : ℂ) * ((t + 1 : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma poly1_add (a b : ℤ →₀ ℂ) (t : ℝ) : poly1 (a + b) t = poly1 a t + poly1 b t := by
  let s := a.support ∪ b.support
  rw [poly1_eq_sum_superset (a + b) s Finsupp.support_add,
    poly1_eq_sum_superset a s Finset.subset_union_left,
    poly1_eq_sum_superset b s Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [add_mul]

lemma poly1_sub (a b : ℤ →₀ ℂ) (t : ℝ) : poly1 (a - b) t = poly1 a t - poly1 b t := by
  let s := a.support ∪ b.support
  rw [poly1_eq_sum_superset (a - b) s Finsupp.support_sub,
    poly1_eq_sum_superset a s Finset.subset_union_left,
    poly1_eq_sum_superset b s Finset.subset_union_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [sub_mul]

lemma poly1_smul (c : ℂ) (a : ℤ →₀ ℂ) (t : ℝ) : poly1 (c • a) t = c * poly1 a t := by
  rw [poly1_eq_sum_superset (c • a) a.support Finsupp.support_smul, poly1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [mul_assoc]

lemma R1_add (a b : ℤ →₀ ℂ) : R1 (a + b) = R1 a + R1 b := by
  ext n; simp only [R1, Finsupp.filter_apply, Finsupp.add_apply]; split_ifs <;> simp

lemma R1_sub (a b : ℤ →₀ ℂ) : R1 (a - b) = R1 a - R1 b := by
  ext n; simp only [R1, Finsupp.filter_apply, Finsupp.sub_apply]; split_ifs <;> simp

lemma R1_smul (c : ℂ) (a : ℤ →₀ ℂ) : R1 (c • a) = c • R1 a := by
  ext n; simp only [R1, Finsupp.filter_apply, Finsupp.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma conjRev_apply (a : ℤ →₀ ℂ) (n : ℤ) : conjRev a n = starRingEnd ℂ (a (-n)) := by
  simp [conjRev, Finsupp.equivMapDomain_apply]

lemma poly1_conjRev (a : ℤ →₀ ℂ) (t : ℝ) :
    poly1 (conjRev a) t = starRingEnd ℂ (poly1 a t) := by
  have hsupp : (conjRev a).support ⊆ a.support.image (fun n => -n) := by
    intro n hn
    rw [Finsupp.mem_support_iff, conjRev_apply] at hn
    refine Finset.mem_image.mpr ⟨-n, Finsupp.mem_support_iff.mpr ?_, neg_neg n⟩
    intro h0; exact hn (by rw [h0, map_zero])
  rw [poly1_eq_sum_superset (conjRev a) _ hsupp, Finset.sum_image (fun _ _ _ _ h => neg_inj.mp h)]
  unfold poly1
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [conjRev_apply, neg_neg, map_mul, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
  push_cast; ring

lemma integral_exp_two_pi_I_int (n : ℤ) :
    (∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) =
      if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn]
    let c : ℂ := 2 * Real.pi * Complex.I * (n : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) (Int.cast_ne_zero.mpr hn)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (t : ℂ))) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 := (Complex.hasDerivAt_exp (c * (t : ℂ))).comp t h1
      have h3 := h2.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h3
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ))) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ => Complex.exp (c * (x : ℂ))).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    change (∫ t in (0 : ℝ)..1, Complex.exp (c * (t : ℂ))) = 0
    rw [hftc]
    have h1 : Complex.exp (c * (1 : ℝ)) = 1 := by
      dsimp only [c]
      have heq : 2 * ↑Real.pi * Complex.I * ↑n * ↑(1 : ℝ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [h1]
    simp

lemma fourier_coeff_eq (a : ℤ →₀ ℂ) (k : ℤ) :
    a k = ∫ t in (0 : ℝ)..1, poly1 a t * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) := by
  let s := insert k a.support
  have hsub : a.support ⊆ s := Finset.subset_insert k a.support
  have hrew : ∀ t : ℝ, poly1 a t * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) =
      ∑ n ∈ s, a n * Complex.exp (2 * Real.pi * Complex.I * ((n - k : ℤ) : ℂ) * (t : ℂ)) := fun t => by
    rw [poly1_eq_sum_superset a s hsub, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int]
    rw [Finset.sum_eq_single k]
    · simp
    · intro n _ hnk
      have hne : n - k ≠ 0 := sub_ne_zero.mpr hnk
      simp [hne]
    · intro h; exact absurd (Finset.mem_insert_self k a.support) h
  · intro n _
    exact (by fun_prop : Continuous fun t : ℝ =>
      a n * Complex.exp (2 * Real.pi * Complex.I * ((n - k : ℤ) : ℂ) * (t : ℂ))).intervalIntegrable 0 1

lemma poly1_real_coeff_conj {a : ℤ →₀ ℂ} (hreal : ∀ t : ℝ, (poly1 a t).im = 0) (n : ℤ) :
    a (-n) = starRingEnd ℂ (a n) := by
  have heq : poly1 (conjRev a) = poly1 a := by
    funext t
    rw [poly1_conjRev]
    exact Complex.ext (by simp) (by simp [hreal t])
  have hc : conjRev a n = a n := by
    rw [fourier_coeff_eq (conjRev a) n, fourier_coeff_eq a n, heq]
  rw [conjRev_apply] at hc
  have hstar := congrArg (starRingEnd ℂ) hc
  simpa using hstar

lemma R1_self_adjoint (a b : ℤ →₀ ℂ) :
    (∫ t in (0 : ℝ)..1, poly1 (R1 a) t * starRingEnd ℂ (poly1 b t)) =
      ∫ t in (0 : ℝ)..1, poly1 a t * starRingEnd ℂ (poly1 (R1 b) t) := by
  have hprod : ∀ (u v : ℤ →₀ ℂ),
      (∫ t in (0 : ℝ)..1, poly1 u t * starRingEnd ℂ (poly1 v t)) =
        ∑ n ∈ u.support ∪ v.support, u n * starRingEnd ℂ (v n) := by
    intro u v
    let s := u.support ∪ v.support
    have hrew : ∀ t : ℝ, poly1 u t * starRingEnd ℂ (poly1 v t) =
        ∑ n ∈ s, ∑ m ∈ s, u n * starRingEnd ℂ (v m) *
          Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * (t : ℂ)) := fun t => by
      rw [poly1_eq_sum_superset u s Finset.subset_union_left,
        poly1_eq_sum_superset v s Finset.subset_union_right, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, ← Complex.exp_conj]
      have hconj : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * ↑m * ↑t) =
          -(2 * ↑Real.pi * Complex.I * ↑m * ↑t) := by
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]; ring
      rw [hconj]
      calc u n * Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑t) *
            ((starRingEnd ℂ) (v m) * Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑m * ↑t)))
          = u n * (starRingEnd ℂ) (v m) *
              (Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑t) *
                Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑m * ↑t))) := by ring
        _ = u n * (starRingEnd ℂ) (v m) *
              Complex.exp (2 * ↑Real.pi * Complex.I * ↑(n - m) * ↑t) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int]
        rw [Finset.sum_eq_single n]
        · simp
        · intro m _ hmn
          have hne : n - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmn)
          simp [hne]
        · intro h; exact absurd hn h
      · intro m _
        exact (by fun_prop : Continuous fun t : ℝ =>
          u n * (starRingEnd ℂ) (v m) *
            Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * (t : ℂ))).intervalIntegrable 0 1
    · intro n _
      exact (by fun_prop : Continuous fun t : ℝ => ∑ m ∈ s,
        u n * (starRingEnd ℂ) (v m) *
          Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * (t : ℂ))).intervalIntegrable 0 1
  rw [hprod (R1 a) b, hprod a (R1 b)]
  let S := a.support ∪ b.support
  have h1 : (∑ n ∈ (R1 a).support ∪ b.support, R1 a n * starRingEnd ℂ (b n)) =
      ∑ n ∈ S, if 0 ≤ n then a n * starRingEnd ℂ (b n) else 0 := by
    have hsub : (R1 a).support ∪ b.support ⊆ S :=
      Finset.union_subset_union_left (by rw [R1, Finsupp.support_filter]; exact Finset.filter_subset _ _)
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n _ => ?_
      simp only [R1, Finsupp.filter_apply]
      split_ifs <;> simp
    · intro n _ hn
      have hn1 : n ∉ (R1 a).support := fun h => hn (Finset.mem_union_left _ h)
      rw [Finsupp.notMem_support_iff.mp hn1, zero_mul]
  have h2 : (∑ n ∈ a.support ∪ (R1 b).support, a n * starRingEnd ℂ (R1 b n)) =
      ∑ n ∈ S, if 0 ≤ n then a n * starRingEnd ℂ (b n) else 0 := by
    have hsub : a.support ∪ (R1 b).support ⊆ S :=
      Finset.union_subset_union_right (by rw [R1, Finsupp.support_filter]; exact Finset.filter_subset _ _)
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n _ => ?_
      simp only [R1, Finsupp.filter_apply]
      split_ifs <;> simp
    · intro n _ hn
      have hn2 : n ∉ (R1 b).support := fun h => hn (Finset.mem_union_right _ h)
      rw [Finsupp.notMem_support_iff.mp hn2, map_zero, mul_zero]
  rw [h1, h2]

-- Density of 1D trigonometric polynomials in continuous 1-periodic functions
lemma trigPoly_dense {g : ℝ → ℂ} (hcont : Continuous g) (hper : Function.Periodic g 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℤ →₀ ℂ, ∀ t : ℝ, ‖g t - poly1 a t‖ < ε := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let G : C(AddCircle (1 : ℝ), ℂ) :=
    { toFun := hper.lift
      continuous_toFun := hcont.quotient_liftOn' _ }
  have hmem : G ∈ (Submodule.span ℂ (Set.range (@fourier 1))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; exact Submodule.mem_top
  obtain ⟨p, hp_span, hp_dist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  have hp_span' : p ∈ Submodule.span ℂ (Set.range (@fourier 1)) := hp_span
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hp_span'
  obtain ⟨a, rfl⟩ := hp_span'
  refine ⟨a, fun t => ?_⟩
  have hle : ‖G (t : AddCircle (1 : ℝ)) - (a.sum fun n c => c • fourier (T := (1 : ℝ)) n) (t : AddCircle (1 : ℝ))‖ ≤
      dist G (a.sum fun n c => c • fourier (T := (1 : ℝ)) n) := by
    rw [dist_eq_norm]
    exact ContinuousMap.norm_coe_le_norm (G - a.sum fun n c => c • fourier (T := (1 : ℝ)) n) (t : AddCircle (1 : ℝ))
  have hGt : G (t : AddCircle (1 : ℝ)) = g t := Function.Periodic.lift_coe hper t
  have hpt : (a.sum fun n c => c • fourier (T := (1 : ℝ)) n) (t : AddCircle (1 : ℝ)) = poly1 a t := by
    rw [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply]
    unfold poly1
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, fourier_coe_apply,
      Complex.ofReal_one, div_one]
  rw [hGt, hpt] at hle
  exact lt_of_le_of_lt hle hp_dist

lemma trigPoly_dense_real {g : ℝ → ℝ} (hcont : Continuous g) (hper : Function.Periodic g 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℤ →₀ ℂ, (∀ t : ℝ, (poly1 a t).im = 0) ∧ ∀ t : ℝ, |g t - (poly1 a t).re| < ε := by
  obtain ⟨b, hb⟩ := trigPoly_dense (g := fun t => (g t : ℂ)) (Complex.continuous_ofReal.comp hcont)
    (fun t => by simp [hper t]) hε
  let a : ℤ →₀ ℂ := (1 / 2 : ℂ) • (b + conjRev b)
  have ha_val : ∀ t : ℝ, poly1 a t = ((poly1 b t).re : ℂ) := fun t => by
    dsimp only [a]
    rw [poly1_smul, poly1_add, poly1_conjRev]
    apply Complex.ext
    · simp; ring
    · simp
  refine ⟨a, fun t => by rw [ha_val t]; simp, fun t => ?_⟩
  rw [ha_val t, Complex.ofReal_re]
  have hle : |g t - (poly1 b t).re| ≤ ‖(g t : ℂ) - poly1 b t‖ := by
    have hre : ((g t : ℂ) - poly1 b t).re = g t - (poly1 b t).re := by simp
    rw [← hre]
    exact Complex.abs_re_le_norm _
  exact lt_of_le_of_lt hle (hb t)

/-! ### Part 2: 1D `Lp1` properties, Holder, Minkowski, Poisson positivity, and M. Riesz on `L^q` (`1 < q < 2`) -/

lemma Lp1_nonneg (p : ℝ) (f : ℝ → ℂ) : 0 ≤ Lp1 p f := by
  unfold Lp1
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact Real.rpow_nonneg (MeasureTheory.integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _

lemma continuous_memLp_Icc {f : ℝ → ℝ} (hf : Continuous f) (p : ℝ) :
    MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall hC

lemma holder_I01 {p q : ℝ} (hpq : p.HolderConjugate q) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) :
    (∫ t in (0 : ℝ)..1, f t * g t) ≤
      (∫ t in (0 : ℝ)..1, f t ^ p) ^ (1 / p) * (∫ t in (0 : ℝ)..1, g t ^ q) ^ (1 / q) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0)
    (continuous_memLp_Icc hf p) (continuous_memLp_Icc hg q)

lemma Lp1_add_le {p : ℝ} (hp : 1 < p) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Lp1 p (f + g) ≤ Lp1 p f + Lp1 p g := by
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, by
    dsimp only [q]; field_simp [show p - 1 ≠ 0 by linarith]; ring⟩
  let h : ℝ → ℝ := fun t => ‖f t + g t‖
  have hh_cont : Continuous h := (hf.add hg).norm
  have hh_nn : ∀ t, 0 ≤ h t := fun t => norm_nonneg _
  let I := ∫ t in (0 : ℝ)..1, h t ^ p
  have hI_nn : 0 ≤ I := by
    dsimp only [I]; rw [intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.integral_nonneg fun t => Real.rpow_nonneg (hh_nn t) p
  rcases hI_nn.eq_or_lt with hI0 | hIpos
  · have hlhs : Lp1 p (f + g) = 0 := by
      unfold Lp1
      change I ^ (1 / p) = 0
      rw [← hI0, Real.zero_rpow (by positivity)]
    rw [hlhs]
    exact add_nonneg (Lp1_nonneg p f) (Lp1_nonneg p g)
  · have hstep : I ≤ (Lp1 p f + Lp1 p g) * I ^ (1 / q) := by
      have hpw : ∀ t : ℝ, h t ^ p ≤ ‖f t‖ * h t ^ (p - 1) + ‖g t‖ * h t ^ (p - 1) := fun t => by
        have h1 : h t ≤ ‖f t‖ + ‖g t‖ := norm_add_le (f t) (g t)
        have hpow : h t ^ p = h t * h t ^ (p - 1) := by
          rcases (hh_nn t).eq_or_lt with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
          · conv_lhs => rw [show p = 1 + (p - 1) by ring]
            rw [Real.rpow_add hpos, Real.rpow_one]
        rw [hpow, ← add_mul]
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (hh_nn t) _)
      have hcont_hp : Continuous (fun t => h t ^ p) := hh_cont.rpow_const fun _ => Or.inr (by linarith)
      have hcont_hp1 : Continuous (fun t => h t ^ (p - 1)) := hh_cont.rpow_const fun _ => Or.inr (by linarith)
      have hcont_f1 : Continuous (fun t => ‖f t‖ * h t ^ (p - 1)) := hf.norm.mul hcont_hp1
      have hcont_g1 : Continuous (fun t => ‖g t‖ * h t ^ (p - 1)) := hg.norm.mul hcont_hp1
      have hle_int : I ≤ (∫ t in (0 : ℝ)..1, ‖f t‖ * h t ^ (p - 1)) +
          ∫ t in (0 : ℝ)..1, ‖g t‖ * h t ^ (p - 1) := by
        rw [← intervalIntegral.integral_add (hcont_f1.intervalIntegrable 0 1) (hcont_g1.intervalIntegrable 0 1)]
        exact intervalIntegral.integral_mono_on zero_le_one (hcont_hp.intervalIntegrable 0 1)
          ((hcont_f1.add hcont_g1).intervalIntegrable 0 1)
          fun t _ => hpw t
      have hf_hol := holder_I01 hpq hf.norm hcont_hp1 (fun _ => norm_nonneg _)
        (fun t => Real.rpow_nonneg (hh_nn t) _)
      have hg_hol := holder_I01 hpq hg.norm hcont_hp1 (fun _ => norm_nonneg _)
        (fun t => Real.rpow_nonneg (hh_nn t) _)
      have hq_exp : ∀ t : ℝ, (h t ^ (p - 1)) ^ q = h t ^ p := fun t => by
        rw [← Real.rpow_mul (hh_nn t)]
        congr 1; dsimp only [q]; field_simp [show p - 1 ≠ 0 by linarith]
      simp_rw [hq_exp] at hf_hol hg_hol
      change I ≤ (Lp1 p f + Lp1 p g) * I ^ (1 / q)
      rw [add_mul]
      unfold Lp1
      linarith
    have hIq_pos : 0 < I ^ (1 / q) := Real.rpow_pos_of_pos hIpos (1 / q)
    have hdiv : I ^ (1 / p) * I ^ (1 / q) = I := by
      rw [← Real.rpow_add hIpos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
    conv_lhs at hstep => rw [← hdiv]
    exact le_of_mul_le_mul_right hstep hIq_pos

lemma Lp1_mono {p : ℝ} (hp : 0 < p) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ ‖g t‖) : Lp1 p f ≤ Lp1 p g := by
  unfold Lp1
  refine Real.rpow_le_rpow ?_ ?_ (by positivity)
  · rw [intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  · exact intervalIntegral.integral_mono_on zero_le_one
      ((hf.norm.rpow_const fun _ => Or.inr hp.le).intervalIntegrable 0 1)
      ((hg.norm.rpow_const fun _ => Or.inr hp.le).intervalIntegrable 0 1)
      fun t ht => Real.rpow_le_rpow (norm_nonneg _) (hle t ht) hp.le

lemma Lp1_const {p : ℝ} (hp : 0 < p) (c : ℂ) : Lp1 p (fun _ => c) = ‖c‖ := by
  unfold Lp1
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  rw [← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

-- Analytic polynomial extension of a real trig polynomial
noncomputable def analyticExt (a : ℤ →₀ ℂ) (z : ℂ) : ℂ :=
  a 0 + 2 * ∑ n ∈ a.support.filter (fun n => 0 < n), a n * z ^ n.toNat

lemma analyticExt_differentiable (a : ℤ →₀ ℂ) : Differentiable ℂ (analyticExt a) := by
  unfold analyticExt
  refine (differentiable_const _).add (Differentiable.const_mul ?_ 2)
  exact Differentiable.fun_sum fun n _ => (differentiable_id.pow n.toNat).const_mul (a n)

lemma analyticExt_zero (a : ℤ →₀ ℂ) : analyticExt a 0 = a 0 := by
  unfold analyticExt
  have hsum : ∑ n ∈ a.support.filter (fun n => 0 < n), a n * (0 : ℂ) ^ n.toNat = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have hpos : 0 < n := (Finset.mem_filter.mp hn).2
    have hne : n.toNat ≠ 0 := by omega
    rw [zero_pow hne, mul_zero]
  rw [hsum, mul_zero, add_zero]

lemma analyticExt_on_circle_re {a : ℤ →₀ ℂ} (hreal : ∀ t : ℝ, (poly1 a t).im = 0) (t : ℝ) :
    (analyticExt a (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))).re = (poly1 a t).re := by
  have hconj := poly1_real_coeff_conj hreal
  have h0im : (a 0).im = 0 := by
    have h := hconj 0
    rw [neg_zero] at h
    have him := congrArg Complex.im h
    simp at him
    linarith
  have hsum_eq : analyticExt a (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) +
      starRingEnd ℂ (analyticExt a (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))) =
      2 * poly1 a t := by
    unfold analyticExt
    have hpow : ∀ n : ℤ, 0 < n →
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) ^ n.toNat =
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := fun n hn => by
      rw [← Complex.exp_nat_mul]
      congr 1
      have hcast : ((n.toNat : ℕ) : ℂ) = (n : ℂ) := by
        exact_mod_cast Int.toNat_of_nonneg hn.le
      rw [hcast]; ring
    let Spos := a.support.filter (fun n => 0 < n)
    let Sneg := a.support.filter (fun n => n < 0)
    have h1 : (∑ n ∈ Spos, a n * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) ^ n.toNat) =
        ∑ n ∈ Spos, a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) :=
      Finset.sum_congr rfl fun n hn => by rw [hpow n (Finset.mem_filter.mp hn).2]
    have h2 : starRingEnd ℂ (∑ n ∈ Spos, a n * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) ^ n.toNat) =
        ∑ n ∈ Sneg, a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
      rw [h1, map_sum]
      refine Finset.sum_nbij (fun n => -n) ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨hns, hnpos⟩ := Finset.mem_filter.mp hn
        refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_, by omega⟩
        rw [hconj n]; intro h0
        exact Finsupp.mem_support_iff.mp hns ((map_eq_zero (starRingEnd ℂ)).mp h0)
      · intro n₁ _ n₂ _ heq; dsimp only at heq; omega
      · intro m hm
        obtain ⟨hms, hmneg⟩ := Finset.mem_filter.mp hm
        refine ⟨-m, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_, by omega⟩, neg_neg m⟩
        have hc := hconj (-m); rw [neg_neg] at hc
        intro h0; exact Finsupp.mem_support_iff.mp hms (by rw [hc, h0, map_zero])
      · intro n _
        rw [map_mul, ← hconj n, ← Complex.exp_conj]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
        push_cast; ring
    have hpart : poly1 a t = a 0 +
        (∑ n ∈ Spos, a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) +
        ∑ n ∈ Sneg, a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
      let S := insert (0 : ℤ) a.support
      rw [poly1_eq_sum_superset a S (Finset.subset_insert 0 a.support)]
      rw [← Finset.sum_filter_add_sum_filter_not S (fun n => n = 0)]
      have hzero : (∑ n ∈ S.filter (fun n => n = 0),
          a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) = a 0 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro n hn hn0; exact absurd (Finset.mem_filter.mp hn).2 hn0
        · intro h
          have h0S : (0 : ℤ) ∈ S.filter (fun n => n = 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 _, rfl⟩
          exact absurd h0S h
      rw [hzero]
      rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun n => n ≠ 0)) (fun n => 0 < n)]
      have hpeq : (∑ n ∈ (S.filter (fun n => n ≠ 0)).filter (fun n => 0 < n),
          a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) =
          ∑ n ∈ Spos, a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext n
        simp only [S, Spos, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨⟨rfl | hn, hne⟩, hpos⟩
          · exact absurd rfl hne
          · exact ⟨hn, hpos⟩
        · rintro ⟨hn, hpos⟩
          exact ⟨⟨Or.inr hn, by omega⟩, hpos⟩
      have hneq : (∑ n ∈ (S.filter (fun n => n ≠ 0)).filter (fun n => ¬ 0 < n),
          a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) =
          ∑ n ∈ Sneg, a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext n
        simp only [S, Sneg, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨⟨rfl | hn, hne⟩, hnotpos⟩
          · exact absurd rfl hne
          · exact ⟨hn, by omega⟩
        · rintro ⟨hn, hneg⟩
          exact ⟨⟨Or.inr hn, by omega⟩, by omega⟩
      rw [hpeq, hneq, add_assoc]
    have ha0_conj : starRingEnd ℂ (a 0) = a 0 := Complex.ext (by simp) (by simp [h0im])
    rw [map_add, map_mul, map_ofNat (starRingEnd ℂ) 2, ha0_conj, h2, h1, hpart]
    ring
  have hre := congrArg Complex.re hsum_eq
  simp only [Complex.add_re, Complex.conj_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero] at hre
  linarith

lemma analyticExt_R1 (a : ℤ →₀ ℂ) (t : ℝ) :
    poly1 (R1 a) t = (1 / 2 : ℂ) * (analyticExt a (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) + a 0) := by
  have hpow : ∀ n : ℤ, 0 < n →
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) ^ n.toNat =
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := fun n hn => by
    rw [← Complex.exp_nat_mul]
    congr 1
    have hcast : ((n.toNat : ℕ) : ℂ) = (n : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hn.le
    rw [hcast]; ring
  let S := insert (0 : ℤ) (a.support.filter (fun n => 0 < n))
  have hsub : (R1 a).support ⊆ S := by
    intro n hn
    rw [R1, Finsupp.support_filter, Finset.mem_filter] at hn
    rcases eq_or_lt_of_le hn.2 with rfl | hpos
    · exact Finset.mem_insert_self 0 _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hn.1, hpos⟩)
  rw [poly1_eq_sum_superset (R1 a) S hsub]
  have h0not : (0 : ℤ) ∉ a.support.filter (fun n => 0 < n) := by simp
  rw [Finset.sum_insert h0not]
  have h0val : R1 a 0 * Complex.exp (2 * Real.pi * Complex.I * ((0 : ℤ) : ℂ) * (t : ℂ)) = a 0 := by
    simp [R1]
  have hrest : (∑ n ∈ a.support.filter (fun n => 0 < n),
      R1 a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) =
      ∑ n ∈ a.support.filter (fun n => 0 < n),
        a n * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) ^ n.toNat := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hpos : 0 < n := (Finset.mem_filter.mp hn).2
    rw [R1, Finsupp.filter_apply_pos _ _ hpos.le, hpow n hpos]
  rw [h0val, hrest]
  unfold analyticExt
  ring

-- Positivity of Re(analyticExt a z) on the closed unit disk via Poisson circleAverage formula!
lemma analyticExt_re_pos_on_closedBall {a : ℤ →₀ ℂ}
    (hreal : ∀ t : ℝ, (poly1 a t).im = 0) (hpos : ∀ t : ℝ, 0 < (poly1 a t).re)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    0 < (analyticExt a z).re := by
  have hon_sphere : ∀ ζ : ℂ, ‖ζ‖ = 1 → 0 < (analyticExt a ζ).re := by
    intro ζ hζ
    have hζ_eq : ζ = Complex.exp (2 * Real.pi * Complex.I * ((Complex.arg ζ / (2 * Real.pi) : ℝ) : ℂ)) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I ζ
      rw [hζ, Complex.ofReal_one, one_mul] at h1
      conv_lhs => rw [← h1]
      congr 1
      have hpi : (2 : ℂ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      push_cast; field_simp [hpi]
    rw [hζ_eq, analyticExt_on_circle_re hreal]
    exact hpos _
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rcases eq_or_lt_of_le hz with hnorm1 | hlt1
  · exact hon_sphere z hnorm1
  · -- Apply Poisson formula on the unit circle!
    let F := analyticExt a
    have hF_diff : DiffContOnCl ℂ F (Metric.ball (0 : ℂ) |1|) :=
      (analyticExt_differentiable a).differentiableOn.diffContOnCl
    have hz_ball : z ∈ Metric.ball (0 : ℂ) |1| := by
      simpa [Metric.mem_ball, dist_zero_right] using hlt1
    have h1 := hF_diff.circleAverage_smul_div hz_ball
    let H : ℂ → ℂ := fun ζ => (starRingEnd ℂ z * ζ / (1 - starRingEnd ℂ z * ζ)) * F ζ
    have hH_denom : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, 1 - starRingEnd ℂ z * ζ ≠ 0 := by
      intro ζ hζ h0
      have h1eq : starRingEnd ℂ z * ζ = 1 := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm h1eq
      rw [norm_mul, Complex.norm_conj, norm_one] at hn
      have hζle : ‖ζ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
      nlinarith [norm_nonneg z, norm_nonneg ζ]
    have hH_diff_on : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℂ H ζ := by
      intro ζ hζ
      have hd1 : DifferentiableAt ℂ (fun w => starRingEnd ℂ z * w) ζ :=
        differentiableAt_id.const_mul _
      have hd2 : DifferentiableAt ℂ (fun w => 1 - starRingEnd ℂ z * w) ζ :=
        (differentiableAt_const 1).sub hd1
      exact (hd1.div hd2 (hH_denom ζ hζ)).mul (analyticExt_differentiable a ζ)
    have hH_diff : DiffContOnCl ℂ H (Metric.ball (0 : ℂ) |1|) := by
      refine ⟨fun ζ hζ => (hH_diff_on ζ (Metric.ball_subset_closedBall (by simpa using hζ))).differentiableWithinAt,
        fun ζ hζ => (hH_diff_on ζ (by
          have hcl : closure (Metric.ball (0 : ℂ) |(1 : ℝ)|) ⊆ Metric.closedBall (0 : ℂ) 1 := by
            simpa using Metric.closure_ball_subset_closedBall (x := (0 : ℂ)) (ε := (1 : ℝ))
          exact hcl hζ)).continuousAt.continuousWithinAt⟩
    have h2 := hH_diff.circleAverage
    have hH0 : H 0 = 0 := by simp [H]
    rw [hH0] at h2
    -- Combine h1 and h2 into the Poisson integral!
    have hadd : F z = (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (((1 - ‖z‖ ^ 2) / ‖circleMap 0 1 θ - z‖ ^ 2 : ℝ) : ℂ) * F (circleMap 0 1 θ) := by
      have hcomb : F z = Real.circleAverage (fun ζ => ((ζ - 0) / (ζ - z)) • F ζ) 0 1 +
          Real.circleAverage H 0 1 := by rw [h1, h2, add_zero]
      rw [hcomb, Real.circleAverage_def, Real.circleAverage_def, ← smul_add]
      congr 1
      have hcont1 : Continuous (fun θ : ℝ => ((circleMap 0 1 θ - 0) / (circleMap 0 1 θ - z)) • F (circleMap 0 1 θ)) := by
        have hne : ∀ θ : ℝ, circleMap 0 1 θ - z ≠ 0 := fun θ h0 => by
          have heq : circleMap 0 1 θ = z := sub_eq_zero.mp h0
          have hn := congrArg norm heq
          simp only [norm_circleMap_zero, abs_one] at hn
          linarith
        have hfrac : Continuous (fun θ : ℝ => (circleMap 0 1 θ - 0) / (circleMap 0 1 θ - z)) :=
          ((continuous_circleMap 0 1).sub continuous_const).div
            ((continuous_circleMap 0 1).sub continuous_const) hne
        exact hfrac.smul ((analyticExt_differentiable a).continuous.comp (continuous_circleMap 0 1))
      have hcont2 : Continuous (fun θ : ℝ => H (circleMap 0 1 θ)) := by
        have hne : ∀ θ : ℝ, 1 - starRingEnd ℂ z * circleMap 0 1 θ ≠ 0 := fun θ =>
          hH_denom _ (by simp [Metric.mem_closedBall, dist_zero_right])
        exact ((continuous_const.mul (continuous_circleMap 0 1)).div
          (continuous_const.sub (continuous_const.mul (continuous_circleMap 0 1))) hne).mul
          ((analyticExt_differentiable a).continuous.comp (continuous_circleMap 0 1))
      rw [← intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      let ζ := circleMap 0 1 θ
      have hζn : ‖ζ‖ = 1 := by simp [ζ]
      have hζmul : ζ * starRingEnd ℂ ζ = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζn]; simp
      have hsub_ne : ζ - z ≠ 0 := fun h0 => by
        have heq : ζ = z := sub_eq_zero.mp h0
        have hn := congrArg norm heq
        linarith
      have hden_ne : 1 - starRingEnd ℂ z * ζ ≠ 0 :=
        hH_denom ζ (by simp [Metric.mem_closedBall, dist_zero_right, hζn])
      have hpois : (ζ - 0) / (ζ - z) + starRingEnd ℂ z * ζ / (1 - starRingEnd ℂ z * ζ) =
          (((1 - ‖z‖ ^ 2) / ‖ζ - z‖ ^ 2 : ℝ) : ℂ) := by
        have hden_eq : (ζ - z) * (1 - starRingEnd ℂ z * ζ) = ζ * ((‖ζ - z‖ ^ 2 : ℝ) : ℂ) := by
          have hns : ((‖ζ - z‖ ^ 2 : ℝ) : ℂ) = (ζ - z) * (starRingEnd ℂ ζ - starRingEnd ℂ z) := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub]
          rw [hns]
          calc (ζ - z) * (1 - starRingEnd ℂ z * ζ)
              = (ζ - z) * (ζ * starRingEnd ℂ ζ - starRingEnd ℂ z * ζ) := by rw [hζmul]
            _ = ζ * ((ζ - z) * (starRingEnd ℂ ζ - starRingEnd ℂ z)) := by ring
        have hnum_eq : (ζ - 0) * (1 - starRingEnd ℂ z * ζ) + (ζ - z) * (starRingEnd ℂ z * ζ) =
            ζ * (((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) := by
          have hzn : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
          rw [Complex.ofReal_sub, Complex.ofReal_one, hzn]; ring
        have hζ0 : ζ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hζn; norm_num at hζn
        rw [div_add_div _ _ hsub_ne hden_ne, hden_eq, hnum_eq, Complex.ofReal_div,
          mul_div_mul_left _ _ hζ0]
      change ((ζ - 0) / (ζ - z)) * F ζ + (starRingEnd ℂ z * ζ / (1 - starRingEnd ℂ z * ζ)) * F ζ = _
      rw [← add_mul, hpois]
    -- Take real part of Poisson integral and note integrand is continuous and strictly positive
    have hcont_re : Continuous (fun θ : ℝ =>
        ((1 - ‖z‖ ^ 2) / ‖circleMap 0 1 θ - z‖ ^ 2) * (F (circleMap 0 1 θ)).re) := by
      have hne : ∀ θ : ℝ, ‖circleMap 0 1 θ - z‖ ^ 2 ≠ 0 := fun θ =>
        pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h0 => by
          have hn := congrArg norm (sub_eq_zero.mp h0)
          simp only [norm_circleMap_zero, abs_one] at hn; linarith)
      exact (continuous_const.div (((continuous_circleMap 0 1).sub continuous_const).norm.pow 2) hne).mul
        (Complex.continuous_re.comp ((analyticExt_differentiable a).continuous.comp (continuous_circleMap 0 1)))
    have hre_eq : (F z).re = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((1 - ‖z‖ ^ 2) / ‖circleMap 0 1 θ - z‖ ^ 2) * (F (circleMap 0 1 θ)).re := by
      have h1 := congrArg Complex.re hadd
      rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1
      rw [h1]
      congr 1
      have hcont_c : Continuous (fun θ : ℝ =>
          (((1 - ‖z‖ ^ 2) / ‖circleMap 0 1 θ - z‖ ^ 2 : ℝ) : ℂ) * F (circleMap 0 1 θ)) := by
        have hne : ∀ θ : ℝ, ‖circleMap 0 1 θ - z‖ ^ 2 ≠ 0 := fun θ =>
          pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h0 => by
            have hn := congrArg norm (sub_eq_zero.mp h0)
            simp only [norm_circleMap_zero, abs_one] at hn; linarith)
        exact (Complex.continuous_ofReal.comp
          (continuous_const.div (((continuous_circleMap 0 1).sub continuous_const).norm.pow 2) hne)).mul
          ((analyticExt_differentiable a).continuous.comp (continuous_circleMap 0 1))
      have hcomm := Complex.reCLM.intervalIntegral_comp_comm
        (hcont_c.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      rw [← Complex.reCLM_apply, ← hcomm]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hre_eq]
    have hpos_int : ∀ θ : ℝ, 0 < ((1 - ‖z‖ ^ 2) / ‖circleMap 0 1 θ - z‖ ^ 2) * (F (circleMap 0 1 θ)).re := by
      intro θ
      have hnum : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have hden : 0 < ‖circleMap 0 1 θ - z‖ ^ 2 := pow_pos (norm_pos_iff.mpr fun h0 => by
        have hn := congrArg norm (sub_eq_zero.mp h0)
        simp only [norm_circleMap_zero, abs_one] at hn; linarith) 2
      have hFpos : 0 < (F (circleMap 0 1 θ)).re := hon_sphere _ (by simp)
      positivity
    obtain ⟨θ₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hcont_re.continuousOn
    let m := ((1 - ‖z‖ ^ 2) / ‖circleMap 0 1 θ₀ - z‖ ^ 2) * (F (circleMap 0 1 θ₀)).re
    have hm_pos : 0 < m := hpos_int θ₀
    have hge : (2 * Real.pi) * m ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((1 - ‖z‖ ^ 2) / ‖circleMap 0 1 θ - z‖ ^ 2) * (F (circleMap 0 1 θ)).re := by
      have hconst_int : (2 * Real.pi) * m = ∫ _θ in (0 : ℝ)..(2 * Real.pi), m := by simp
      rw [hconst_int]
      exact intervalIntegral.integral_mono_on (by positivity)
        ((continuous_const (y := m)).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
        (hcont_re.intervalIntegrable _ _) fun θ hθ => hmin hθ
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    have hprod_pos : 0 < (2 * Real.pi)⁻¹ * ((2 * Real.pi) * m) := by positivity
    exact lt_of_lt_of_le hprod_pos (mul_le_mul_of_nonneg_left hge (by positivity))

-- Key elementary pointwise trig inequality for 1 < q < 2 and Re(w) > 0!
lemma trig_ineq_rpow {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    ∃ α B : ℝ, 0 < α ∧ 0 < B ∧ ∀ w : ℂ, 0 < w.re →
      α * ‖w‖ ^ q ≤ B * w.re ^ q - (Complex.exp ((q : ℂ) * Complex.log w)).re := by
  let φ₁ : ℝ := Real.pi / 4 * (1 + 1 / q)
  have hφ₁_pos : 0 < φ₁ := by dsimp only [φ₁]; positivity
  have hφ₁_lt : φ₁ < Real.pi / 2 := by
    dsimp only [φ₁]
    have h1q : 1 / q < 1 := (div_lt_one (by linarith)).mpr hq1
    nlinarith [Real.pi_pos]
  have hqφ₁_gt : Real.pi / 2 < q * φ₁ := by
    dsimp only [φ₁]
    have heq : q * (Real.pi / 4 * (1 + 1 / q)) = Real.pi / 4 * (q + 1) := by field_simp [show q ≠ 0 by linarith]
    rw [heq]; nlinarith [Real.pi_pos]
  have hqφ₁_lt : q * φ₁ < Real.pi := by
    dsimp only [φ₁]
    have heq : q * (Real.pi / 4 * (1 + 1 / q)) = Real.pi / 4 * (q + 1) := by field_simp [show q ≠ 0 by linarith]
    rw [heq]; nlinarith [Real.pi_pos]
  have hcos_φ₁_pos : 0 < Real.cos φ₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁_lt⟩
  have hcos_qφ₁_neg : Real.cos (q * φ₁) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hqφ₁_gt (by linarith [Real.pi_pos])
  let α : ℝ := -Real.cos (q * φ₁)
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  let B : ℝ := (1 + α) / Real.cos φ₁ ^ q
  have hB_pos : 0 < B := div_pos (by linarith) (Real.rpow_pos_of_pos hcos_φ₁_pos q)
  refine ⟨α, B, hα_pos, hB_pos, fun w hw => ?_⟩
  have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have harg_lt : |Complex.arg w| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have hcos_w : w.re = ‖w‖ * Real.cos (Complex.arg w) := by
    rw [Complex.cos_arg hw0, mul_div_cancel₀ _ hwn.ne']
  have hexp_re : (Complex.exp ((q : ℂ) * Complex.log w)).re = ‖w‖ ^ q * Real.cos (q * Complex.arg w) := by
    have hre_mul : ((q : ℂ) * Complex.log w).re = q * Real.log ‖w‖ := by
      simp [Complex.log_re]
    have him_mul : ((q : ℂ) * Complex.log w).im = q * Complex.arg w := by
      simp [Complex.log_im]
    rw [Complex.exp_re, hre_mul, him_mul, Real.rpow_def_of_pos hwn, mul_comm (Real.log ‖w‖) q]
  rw [hexp_re, hcos_w, Real.mul_rpow hwn.le (Real.cos_pos_of_mem_Ioo (abs_lt.mp harg_lt)).le]
  suffices htrig : α + Real.cos (q * Complex.arg w) ≤ B * Real.cos (Complex.arg w) ^ q by
    have hmul := mul_le_mul_of_nonneg_left htrig (Real.rpow_nonneg hwn.le q)
    linarith
  by_cases hφ : |Complex.arg w| ≤ φ₁
  · have hcos_ge : Real.cos φ₁ ≤ Real.cos (Complex.arg w) := by
      rw [← Real.cos_abs (Complex.arg w)]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, by linarith [(abs_lt.mp harg_lt).2, Real.pi_pos]⟩
        ⟨hφ₁_pos.le, by linarith [Real.pi_pos]⟩ hφ
    have hrpow_ge : Real.cos φ₁ ^ q ≤ Real.cos (Complex.arg w) ^ q :=
      Real.rpow_le_rpow hcos_φ₁_pos.le hcos_ge (by linarith)
    have hB_ge : 1 + α ≤ B * Real.cos (Complex.arg w) ^ q := by
      calc 1 + α = B * Real.cos φ₁ ^ q := by
            dsimp only [B]; rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hcos_φ₁_pos q).ne']
        _ ≤ B * Real.cos (Complex.arg w) ^ q := mul_le_mul_of_nonneg_left hrpow_ge hB_pos.le
    linarith [Real.cos_le_one (q * Complex.arg w)]
  · push Not at hφ
    have hq_abs : q * φ₁ ≤ q * |Complex.arg w| := by nlinarith
    have hq_lt_pi : q * |Complex.arg w| < Real.pi := by nlinarith [Real.pi_pos]
    have hcos_le : Real.cos (q * Complex.arg w) ≤ Real.cos (q * φ₁) := by
      have h1 : Real.cos (q * Complex.arg w) = Real.cos (q * |Complex.arg w|) := by
        rw [← Real.cos_abs (q * Complex.arg w), abs_mul, abs_of_pos (by linarith)]
      rw [h1]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], hqφ₁_lt.le⟩
        ⟨by linarith [Real.pi_pos], hq_lt_pi.le⟩ hq_abs
    have hrhs_nn : 0 ≤ B * Real.cos (Complex.arg w) ^ q :=
      mul_nonneg hB_pos.le (Real.rpow_nonneg (Real.cos_pos_of_mem_Ioo (abs_lt.mp harg_lt)).le q)
    dsimp only [α]
    linarith

-- 1D M. Riesz for strictly positive real trig polynomials on L^q (1 < q < 2)!
lemma riesz1D_pos_real {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℤ →₀ ℂ,
      (∀ t : ℝ, (poly1 a t).im = 0) → (∀ t : ℝ, 0 < (poly1 a t).re) →
      Lp1 q (poly1 (R1 a)) ≤ C * Lp1 q (poly1 a) := by
  obtain ⟨α, B, hα, hB, htrig⟩ := trig_ineq_rpow hq1 hq2
  let C0 : ℝ := (B / α) ^ (1 / q)
  have hC0_pos : 0 < C0 := Real.rpow_pos_of_pos (div_pos hB hα) (1 / q)
  refine ⟨(C0 + 1) / 2, by positivity, fun a hreal hpos => ?_⟩
  let F := analyticExt a
  let G : ℂ → ℂ := fun z => Complex.exp ((q : ℂ) * Complex.log (F z))
  have hF_re_pos : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 0 < (F z).re := fun z hz =>
    analyticExt_re_pos_on_closedBall hreal hpos hz
  have hG_diff_on : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℂ G z := fun z hz => by
    have hslit : F z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (hF_re_pos z hz))
    have hlog := (Complex.hasDerivAt_log hslit).differentiableAt.comp z (analyticExt_differentiable a z)
    exact (hlog.const_mul (q : ℂ)).cexp
  have hG_dc : DiffContOnCl ℂ G (Metric.ball (0 : ℂ) |1|) :=
    ⟨fun z hz => (hG_diff_on z (Metric.ball_subset_closedBall (by simpa using hz))).differentiableWithinAt,
      fun z hz => (hG_diff_on z (by
        have hcl : closure (Metric.ball (0 : ℂ) |(1 : ℝ)|) ⊆ Metric.closedBall (0 : ℂ) 1 := by
          simpa using Metric.closure_ball_subset_closedBall (x := (0 : ℂ)) (ε := (1 : ℝ))
        exact hcl hz)).continuousAt.continuousWithinAt⟩
  have hmean := hG_dc.circleAverage
  -- Convert circleAverage G 0 1 to ∫ t in 0..1, G (exp (2π i t))
  have hmean_t : (∫ t in (0 : ℝ)..1, G (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))) = G 0 := by
    rw [← hmean, Real.circleAverage_def]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hsub := intervalIntegral.integral_comp_mul_left
      (f := fun θ : ℝ => G (circleMap 0 1 θ)) (a := (0 : ℝ)) (b := 1) h2pi
    simp only [mul_zero, mul_one] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun t _ => ?_
    congr 1
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1; ring
  have hG0_re : 0 ≤ (G 0).re := by
    have hF0_pos : 0 < (F 0).re := hF_re_pos 0 (Metric.mem_closedBall_self zero_le_one)
    have hF0_im : (F 0).im = 0 := by
      have hconj := poly1_real_coeff_conj hreal 0
      rw [neg_zero] at hconj
      have him := congrArg Complex.im hconj
      simp at him
      have h0eq : F 0 = a 0 := analyticExt_zero a
      rw [h0eq]; linarith
    have hF0_eq : F 0 = ((F 0).re : ℂ) := Complex.ext rfl (by simp [hF0_im])
    have hlog0 : Complex.log (F 0) = ((Real.log (F 0).re : ℝ) : ℂ) := by
      conv_lhs => rw [hF0_eq]
      rw [Complex.ofReal_log hF0_pos.le]
    dsimp only [G]
    rw [hlog0, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_re]
    exact (Real.exp_pos _).le
  -- Integrate the pointwise trig inequality over t ∈ [0, 1]
  have hcont_F : Continuous (fun t : ℝ => F (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))) :=
    (analyticExt_differentiable a).continuous.comp (by fun_prop)
  have hcont_G : Continuous (fun t : ℝ => G (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hmem : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hre : (2 * Real.pi * Complex.I * (t : ℂ)).re = 0 := by simp
      rw [Complex.norm_exp, hre, Real.exp_zero]
    have hcexp : Continuous (fun s : ℝ => Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))) := by fun_prop
    exact (hG_diff_on _ hmem).continuousAt.comp
      (f := fun s : ℝ => Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))) hcexp.continuousAt
  have hint_ineq : α * (∫ t in (0 : ℝ)..1, ‖F (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))‖ ^ q) ≤
      B * (∫ t in (0 : ℝ)..1, ‖poly1 a t‖ ^ q) - (G 0).re := by
    have hpw : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        α * ‖F (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))‖ ^ q ≤
          B * ‖poly1 a t‖ ^ q - (G (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))).re := fun t _ => by
      have hre_eq := analyticExt_on_circle_re hreal t
      have hnorm_eq : ‖poly1 a t‖ = (poly1 a t).re := by
        have ha_eq : poly1 a t = ((poly1 a t).re : ℂ) := Complex.ext rfl (by simp [hreal t])
        have hn : ‖poly1 a t‖ = ‖((poly1 a t).re : ℂ)‖ := congrArg norm ha_eq
        rw [hn, Complex.norm_real, Real.norm_of_nonneg (hpos t).le]
      have h1 := htrig (F (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))) (by rw [hre_eq]; exact hpos t)
      rwa [hre_eq, ← hnorm_eq] at h1
    have hc1 : Continuous (fun t : ℝ => α * ‖F (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))‖ ^ q) :=
      continuous_const.mul (hcont_F.norm.rpow_const fun _ => Or.inr (by linarith))
    have hc2 : Continuous (fun t : ℝ => B * ‖poly1 a t‖ ^ q) :=
      continuous_const.mul ((poly1_continuous a).norm.rpow_const fun _ => Or.inr (by linarith))
    have hc3 : Continuous (fun t : ℝ => (G (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))).re) :=
      Complex.continuous_re.comp hcont_G
    have hc23 : Continuous (fun t : ℝ =>
        B * ‖poly1 a t‖ ^ q - (G (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))).re) := hc2.sub hc3
    have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hc1.intervalIntegrable (μ := volume) 0 1)
      (hc23.intervalIntegrable (μ := volume) 0 1) hpw
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (hc2.intervalIntegrable (μ := volume) 0 1) (hc3.intervalIntegrable (μ := volume) 0 1),
      intervalIntegral.integral_const_mul] at hmono
    have hGre : (∫ t in (0 : ℝ)..1, (G (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))).re) = (G 0).re := by
      have hcomm := Complex.reCLM.intervalIntegral_comp_comm (hcont_G.intervalIntegrable (μ := volume) 0 1)
      simpa [hmean_t] using hcomm
    rwa [hGre] at hmono
  have hF_Lp : Lp1 q (fun t => F (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))) ≤ C0 * Lp1 q (poly1 a) := by
    have h1 : (∫ t in (0 : ℝ)..1, ‖F (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))‖ ^ q) ≤
        (B / α) * ∫ t in (0 : ℝ)..1, ‖poly1 a t‖ ^ q := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hα]
      linarith
    unfold Lp1
    have hnn_lhs : 0 ≤ ∫ t in (0 : ℝ)..1, ‖F (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))‖ ^ q := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact MeasureTheory.integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    have hnn_rhs : 0 ≤ ∫ t in (0 : ℝ)..1, ‖poly1 a t‖ ^ q := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact MeasureTheory.integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    have hrp := Real.rpow_le_rpow hnn_lhs h1 (by positivity : (0 : ℝ) ≤ 1 / q)
    rwa [Real.mul_rpow (div_nonneg hB.le hα.le) hnn_rhs] at hrp
  -- Bound |a 0| ≤ Lp1 q (poly1 a) by Holder with 1
  have ha0_le : ‖a 0‖ ≤ Lp1 q (poly1 a) := by
    have h0eq : a 0 = ∫ t in (0 : ℝ)..1, poly1 a t := by
      simpa using fourier_coeff_eq a 0
    have h1 : ‖a 0‖ ≤ ∫ t in (0 : ℝ)..1, ‖poly1 a t‖ := by
      rw [h0eq]
      exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    let q' := q / (q - 1)
    have hqq' : q.HolderConjugate q' := Real.holderConjugate_iff.mpr ⟨hq1, by
      dsimp only [q']; field_simp [show q - 1 ≠ 0 by linarith]; ring⟩
    have h2 := holder_I01 hqq' (poly1_continuous a).norm continuous_const (fun _ => norm_nonneg _) (fun _ => zero_le_one)
    simp only [mul_one, Real.one_rpow, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
    exact h1.trans h2
  -- Combine R1 a = (1/2) * (F + a 0)
  have hR1_eq : poly1 (R1 a) = fun t : ℝ => ((1 / 2 : ℝ) : ℂ) * (F (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) + a 0) := by
    funext t; simpa using analyticExt_R1 a t
  have hR1_Lp : Lp1 q (poly1 (R1 a)) = (1 / 2 : ℝ) *
      Lp1 q (fun t => F (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) + a 0) := by
    rw [hR1_eq]
    unfold Lp1
    have hnorm : ∀ t : ℝ, ‖((1 / 2 : ℝ) : ℂ) * (F (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) + a 0)‖ ^ q =
        (1 / 2 : ℝ) ^ q * ‖F (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) + a 0‖ ^ q := fun t => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
        Real.mul_rpow (by norm_num) (norm_nonneg _)]
    simp_rw [hnorm, intervalIntegral.integral_const_mul]
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖F (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) + a 0‖ ^ q := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact MeasureTheory.integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) q) hnn, ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel (by linarith), Real.rpow_one]
  rw [hR1_Lp]
  have htri : Lp1 q (fun t => F (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) + a 0) ≤
      Lp1 q (fun t => F (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))) + Lp1 q (fun _ => a 0) :=
    Lp1_add_le hq1 hcont_F continuous_const
  rw [Lp1_const (by linarith) (a 0)] at htri
  linarith

/-! ### Part 3: Extend 1D M. Riesz on `L^q` (`1 < q < 2`) to all complex trigonometric polynomials -/

lemma riesz1D_all_real {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℤ →₀ ℂ, (∀ t : ℝ, (poly1 a t).im = 0) →
      Lp1 q (poly1 (R1 a)) ≤ C * Lp1 q (poly1 a) := by
  obtain ⟨C, hC, hpos⟩ := riesz1D_pos_real hq1 hq2
  refine ⟨2 * C, by linarith, fun a hreal => ?_⟩
  suffices hall : ∀ ε : ℝ, 0 < ε → Lp1 q (poly1 (R1 a)) ≤ 2 * C * (Lp1 q (poly1 a) + 2 * ε) by
    by_contra hlt
    push Not at hlt
    let ε := (Lp1 q (poly1 (R1 a)) - 2 * C * Lp1 q (poly1 a)) / (8 * C)
    have hε : 0 < ε := div_pos (by linarith) (by linarith)
    have h1 := hall ε hε
    have hcalc : 2 * C * (Lp1 q (poly1 a) + 2 * ε) =
        2 * C * Lp1 q (poly1 a) + (Lp1 q (poly1 (R1 a)) - 2 * C * Lp1 q (poly1 a)) / 2 := by
      dsimp only [ε]; field_simp [hC.ne']; ring
    linarith
  intro ε hε
  let g : ℝ → ℝ := fun t => max ((poly1 a t).re) 0 + ε
  have hg_cont : Continuous g := ((Complex.continuous_re.comp (poly1_continuous a)).max continuous_const).add continuous_const
  have hg_per : Function.Periodic g 1 := fun t => by dsimp only [g]; rw [poly1_periodic a t]
  obtain ⟨p₁, hp₁_real, hp₁_approx⟩ := trigPoly_dense_real hg_cont hg_per (half_pos hε)
  let p₂ : ℤ →₀ ℂ := p₁ - a
  have hp₂_real : ∀ t : ℝ, (poly1 p₂ t).im = 0 := fun t => by
    dsimp only [p₂]; rw [poly1_sub, Complex.sub_im, hp₁_real t, hreal t, sub_zero]
  have hp₁_pos : ∀ t : ℝ, 0 < (poly1 p₁ t).re := fun t => by
    have h1 := (abs_lt.mp (hp₁_approx t)).2
    have h2 : 0 ≤ max ((poly1 a t).re) 0 := le_max_right _ _
    dsimp only [g] at h1; linarith
  have hp₂_pos : ∀ t : ℝ, 0 < (poly1 p₂ t).re := fun t => by
    dsimp only [p₂]; rw [poly1_sub, Complex.sub_re]
    have h1 := (abs_lt.mp (hp₁_approx t)).2
    have h2 : (poly1 a t).re ≤ max ((poly1 a t).re) 0 := le_max_left _ _
    dsimp only [g] at h1; linarith
  have hp₁_norm : ∀ t : ℝ, ‖poly1 p₁ t‖ ≤ ‖poly1 a t‖ + 2 * ε := fun t => by
    have h1 := (abs_lt.mp (hp₁_approx t)).1
    have hre : ‖poly1 p₁ t‖ = (poly1 p₁ t).re := by
      have heq : poly1 p₁ t = ((poly1 p₁ t).re : ℂ) := Complex.ext rfl (by simp [hp₁_real t])
      have hn : ‖poly1 p₁ t‖ = ‖((poly1 p₁ t).re : ℂ)‖ := congrArg norm heq
      rw [hn, Complex.norm_real, Real.norm_of_nonneg (hp₁_pos t).le]
    have hmax : max ((poly1 a t).re) 0 ≤ ‖poly1 a t‖ :=
      max_le ((le_abs_self _).trans (Complex.abs_re_le_norm _)) (norm_nonneg _)
    rw [hre]; dsimp only [g] at h1; linarith
  have hp₂_norm : ∀ t : ℝ, ‖poly1 p₂ t‖ ≤ ‖poly1 a t‖ + 2 * ε := fun t => by
    have h1 := (abs_lt.mp (hp₁_approx t)).1
    have hre : ‖poly1 p₂ t‖ = (poly1 p₂ t).re := by
      have heq : poly1 p₂ t = ((poly1 p₂ t).re : ℂ) := Complex.ext rfl (by simp [hp₂_real t])
      have hn : ‖poly1 p₂ t‖ = ‖((poly1 p₂ t).re : ℂ)‖ := congrArg norm heq
      rw [hn, Complex.norm_real, Real.norm_of_nonneg (hp₂_pos t).le]
    have hmax : max ((poly1 a t).re) 0 - (poly1 a t).re ≤ ‖poly1 a t‖ := by
      rcases le_total ((poly1 a t).re) 0 with h | h
      · rw [max_eq_right h, zero_sub]
        exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      · rw [max_eq_left h, sub_self]; exact norm_nonneg _
    rw [hre]; dsimp only [p₂] at *; rw [poly1_sub, Complex.sub_re]
    dsimp only [g] at h1; linarith
  have hLp_p₁ : Lp1 q (poly1 p₁) ≤ Lp1 q (poly1 a) + 2 * ε := by
    have hmono : Lp1 q (poly1 p₁) ≤ Lp1 q (fun t => ((‖poly1 a t‖ : ℂ) + ((2 * ε : ℝ) : ℂ))) :=
      Lp1_mono (by linarith) (poly1_continuous p₁)
        ((Complex.continuous_ofReal.comp (poly1_continuous a).norm).add continuous_const) fun t _ => by
        rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by linarith [norm_nonneg (poly1 a t)])]
        exact hp₁_norm t
    have htri : Lp1 q (fun t => ((‖poly1 a t‖ : ℂ) + ((2 * ε : ℝ) : ℂ))) ≤
        Lp1 q (fun t => (‖poly1 a t‖ : ℂ)) + Lp1 q (fun _ => ((2 * ε : ℝ) : ℂ)) :=
      Lp1_add_le hq1 (Complex.continuous_ofReal.comp (poly1_continuous a).norm)
        (continuous_const : Continuous fun _ : ℝ => ((2 * ε : ℝ) : ℂ))
    have hnorm_eq : Lp1 q (fun t => (‖poly1 a t‖ : ℂ)) = Lp1 q (poly1 a) := by
      unfold Lp1; congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    have hc_eq : Lp1 q (fun _ => ((2 * ε : ℝ) : ℂ)) = 2 * ε := by
      rw [Lp1_const (by linarith), Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hLp_p₂ : Lp1 q (poly1 p₂) ≤ Lp1 q (poly1 a) + 2 * ε := by
    have hmono : Lp1 q (poly1 p₂) ≤ Lp1 q (fun t => ((‖poly1 a t‖ : ℂ) + ((2 * ε : ℝ) : ℂ))) :=
      Lp1_mono (by linarith) (poly1_continuous p₂)
        ((Complex.continuous_ofReal.comp (poly1_continuous a).norm).add continuous_const) fun t _ => by
        rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by linarith [norm_nonneg (poly1 a t)])]
        exact hp₂_norm t
    have htri : Lp1 q (fun t => ((‖poly1 a t‖ : ℂ) + ((2 * ε : ℝ) : ℂ))) ≤
        Lp1 q (fun t => (‖poly1 a t‖ : ℂ)) + Lp1 q (fun _ => ((2 * ε : ℝ) : ℂ)) :=
      Lp1_add_le hq1 (Complex.continuous_ofReal.comp (poly1_continuous a).norm)
        (continuous_const : Continuous fun _ : ℝ => ((2 * ε : ℝ) : ℂ))
    have hnorm_eq : Lp1 q (fun t => (‖poly1 a t‖ : ℂ)) = Lp1 q (poly1 a) := by
      unfold Lp1; congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    have hc_eq : Lp1 q (fun _ => ((2 * ε : ℝ) : ℂ)) = 2 * ε := by
      rw [Lp1_const (by linarith), Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have ha_split : a = p₁ - p₂ := by dsimp only [p₂]; abel
  have hR1_split : poly1 (R1 a) = fun t => poly1 (R1 p₁) t + -poly1 (R1 p₂) t := by
    funext t; rw [ha_split, R1_sub, poly1_sub]; ring
  have hneg_Lp : Lp1 q (fun t => -poly1 (R1 p₂) t) = Lp1 q (poly1 (R1 p₂)) := by
    unfold Lp1; simp
  have htriR : Lp1 q (fun t => poly1 (R1 p₁) t + -poly1 (R1 p₂) t) ≤
      Lp1 q (poly1 (R1 p₁)) + Lp1 q (fun t => -poly1 (R1 p₂) t) :=
    Lp1_add_le hq1 (poly1_continuous (R1 p₁)) (poly1_continuous (R1 p₂)).neg
  rw [← hR1_split, hneg_Lp] at htriR
  have hb1 := hpos p₁ hp₁_real hp₁_pos
  have hb2 := hpos p₂ hp₂_real hp₂_pos
  nlinarith

lemma riesz1D_all_Lq {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℤ →₀ ℂ, Lp1 q (poly1 (R1 a)) ≤ C * Lp1 q (poly1 a) := by
  obtain ⟨C, hC, hreal⟩ := riesz1D_all_real hq1 hq2
  refine ⟨2 * C, by linarith, fun a => ?_⟩
  let a_re : ℤ →₀ ℂ := (1 / 2 : ℂ) • (a + conjRev a)
  let a_im : ℤ →₀ ℂ := (1 / (2 * Complex.I) : ℂ) • (a - conjRev a)
  have hre_val : ∀ t : ℝ, poly1 a_re t = ((poly1 a t).re : ℂ) := fun t => by
    dsimp only [a_re]; rw [poly1_smul, poly1_add, poly1_conjRev]
    apply Complex.ext
    · simp; ring
    · simp
  have him_val : ∀ t : ℝ, poly1 a_im t = ((poly1 a t).im : ℂ) := fun t => by
    dsimp only [a_im]; rw [poly1_smul, poly1_sub, poly1_conjRev]
    have hdiv : (1 / (2 * Complex.I) : ℂ) = (-1 / 2 : ℂ) * Complex.I := by
      field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    rw [hdiv]
    apply Complex.ext
    · simp; ring
    · simp
  have ha_eq : a = a_re + Complex.I • a_im := by
    have hpoly : poly1 a = poly1 (a_re + Complex.I • a_im) := by
      funext t; rw [poly1_add, poly1_smul (c := Complex.I), hre_val t, him_val t, mul_comm Complex.I]
      exact (Complex.re_add_im (poly1 a t)).symm
    ext n; rw [fourier_coeff_eq a n, fourier_coeff_eq (a_re + Complex.I • a_im) n, hpoly]
  have hR1_eq : poly1 (R1 a) = fun t => poly1 (R1 a_re) t + Complex.I * poly1 (R1 a_im) t := by
    funext t; rw [ha_eq, R1_add, poly1_add, R1_smul (c := Complex.I), poly1_smul (c := Complex.I)]
  have hI_Lp : Lp1 q (fun t => Complex.I * poly1 (R1 a_im) t) = Lp1 q (poly1 (R1 a_im)) := by
    unfold Lp1; simp
  have htri : Lp1 q (fun t => poly1 (R1 a_re) t + Complex.I * poly1 (R1 a_im) t) ≤
      Lp1 q (poly1 (R1 a_re)) + Lp1 q (fun t => Complex.I * poly1 (R1 a_im) t) :=
    Lp1_add_le hq1 (poly1_continuous (R1 a_re)) (continuous_const.mul (poly1_continuous (R1 a_im)))
  rw [← hR1_eq, hI_Lp] at htri
  have hb1 := hreal a_re fun t => by rw [hre_val t]; simp
  have hb2 := hreal a_im fun t => by rw [him_val t]; simp
  have hle1 : Lp1 q (poly1 a_re) ≤ Lp1 q (poly1 a) :=
    Lp1_mono (by linarith) (poly1_continuous a_re) (poly1_continuous a) fun t _ => by
      rw [hre_val t, Complex.norm_real]; exact Complex.abs_re_le_norm _
  have hle2 : Lp1 q (poly1 a_im) ≤ Lp1 q (poly1 a) :=
    Lp1_mono (by linarith) (poly1_continuous a_im) (poly1_continuous a) fun t _ => by
      rw [him_val t, Complex.norm_real]; exact Complex.abs_im_le_norm _
  nlinarith

/-! ### Part 4: 1D Duality from `q = m / (m - 1)` to every integer `m >= 3` -/

lemma riesz1D_int_ge_three (m : ℕ) (hm : 3 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℤ →₀ ℂ, Lp1 (m : ℝ) (poly1 (R1 a)) ≤ C * Lp1 (m : ℝ) (poly1 a) := by
  let p : ℝ := (m : ℝ)
  let q : ℝ := p / (p - 1)
  have hp3 : (3 : ℝ) ≤ p := by dsimp only [p]; exact_mod_cast hm
  have hq1 : 1 < q := by dsimp only [q]; rw [one_lt_div (by linarith)]; linarith
  have hq2 : q < 2 := by dsimp only [q]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨by linarith, by
    dsimp only [q]; field_simp [show p - 1 ≠ 0 by linarith]; ring⟩
  obtain ⟨C, hC, hLq⟩ := riesz1D_all_Lq hq1 hq2
  refine ⟨C, hC, fun a => ?_⟩
  let h := poly1 (R1 a)
  have hh_cont : Continuous h := poly1_continuous (R1 a)
  have hh_per : Function.Periodic h 1 := poly1_periodic (R1 a)
  have hLp_nn : 0 ≤ Lp1 p h := Lp1_nonneg p h
  rcases hLp_nn.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hC.le (Lp1_nonneg p (poly1 a))
  · -- Dual witness g(t) = |h(t)|^(m - 2) * h(t) (continuous since m >= 3!)
    let g : ℝ → ℂ := fun t => ((‖h t‖ ^ (m - 2) : ℝ) : ℂ) * h t
    have hg_cont : Continuous g := (Complex.continuous_ofReal.comp (hh_cont.norm.pow (m - 2))).mul hh_cont
    have hg_per : Function.Periodic g 1 := fun t => by dsimp only [g]; rw [hh_per t]
    have hg_norm : ∀ t : ℝ, ‖g t‖ = ‖h t‖ ^ (m - 1) := fun t => by
      dsimp only [g]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
        ← pow_succ, show m - 2 + 1 = m - 1 by omega]
    have hg_pair : ∀ t : ℝ, h t * starRingEnd ℂ (g t) = ((‖h t‖ ^ m : ℝ) : ℂ) := fun t => by
      dsimp only [g]
      rw [map_mul, Complex.conj_ofReal]
      have hmul : h t * (↑(‖h t‖ ^ (m - 2)) * starRingEnd ℂ (h t)) =
          ↑(‖h t‖ ^ (m - 2)) * (h t * starRingEnd ℂ (h t)) := by ring
      rw [hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, ← pow_add,
        show m - 2 + 2 = m by omega]
    have hg_Lq : Lp1 q g = Lp1 p h ^ (p - 1) := by
      unfold Lp1
      have hpow : ∀ t : ℝ, ‖g t‖ ^ q = ‖h t‖ ^ p := fun t => by
        rw [hg_norm t, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1
        have hm1 : ((m - 1 : ℕ) : ℝ) = p - 1 := by
          dsimp only [p]; rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [hm1]; dsimp only [q]; field_simp [show p - 1 ≠ 0 by linarith]
      simp_rw [hpow]
      have hI_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖h t‖ ^ p := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        exact MeasureTheory.integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
      rw [← Real.rpow_mul hI_nn]
      congr 1; dsimp only [q]; field_simp [show p - 1 ≠ 0 by linarith, show p ≠ 0 by linarith]
    -- Show ∫ |h|^p ≤ C * Lp1 p (poly1 a) * Lp1 q g by approximating g uniformly by trig polynomials!
    have hmain_bound : (∫ t in (0 : ℝ)..1, ‖h t‖ ^ p) ≤ C * Lp1 p (poly1 a) * Lp1 q g := by
      suffices heps : ∀ ε : ℝ, 0 < ε →
          (∫ t in (0 : ℝ)..1, ‖h t‖ ^ p) ≤
            C * Lp1 p (poly1 a) * (Lp1 q g + ε) + ε * ∫ t in (0 : ℝ)..1, ‖h t‖ by
        by_contra hlt
        push Not at hlt
        let M := C * Lp1 p (poly1 a) + (∫ t in (0 : ℝ)..1, ‖h t‖) + 1
        have hM_pos : 0 < M := by
          have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖h t‖ := by
            rw [intervalIntegral.integral_of_le zero_le_one]
            exact MeasureTheory.integral_nonneg fun _ => norm_nonneg _
          have h1 : 0 ≤ C * Lp1 p (poly1 a) := mul_nonneg hC.le (Lp1_nonneg p (poly1 a))
          dsimp only [M]; linarith
        let ε := ((∫ t in (0 : ℝ)..1, ‖h t‖ ^ p) - C * Lp1 p (poly1 a) * Lp1 q g) / (2 * M)
        have hε : 0 < ε := div_pos (by linarith) (by linarith)
        have h1 := heps ε hε
        have h2 : ε * (C * Lp1 p (poly1 a) + ∫ t in (0 : ℝ)..1, ‖h t‖) <
            ((∫ t in (0 : ℝ)..1, ‖h t‖ ^ p) - C * Lp1 p (poly1 a) * Lp1 q g) / 2 := by
          have hltM : C * Lp1 p (poly1 a) + ∫ t in (0 : ℝ)..1, ‖h t‖ < M := by dsimp only [M]; linarith
          calc ε * (C * Lp1 p (poly1 a) + ∫ t in (0 : ℝ)..1, ‖h t‖)
              < ε * M := mul_lt_mul_of_pos_left hltM hε
            _ = ((∫ t in (0 : ℝ)..1, ‖h t‖ ^ p) - C * Lp1 p (poly1 a) * Lp1 q g) / 2 := by
                dsimp only [ε]; field_simp [hM_pos.ne']
        linarith
      intro ε hε
      obtain ⟨b, hb⟩ := trigPoly_dense hg_cont hg_per hε
      have hpair_g : (∫ t in (0 : ℝ)..1, h t * starRingEnd ℂ (g t)) =
          ((∫ t in (0 : ℝ)..1, ‖h t‖ ^ p : ℝ) : ℂ) := by
        simp_rw [hg_pair, ← Real.rpow_natCast]
        exact intervalIntegral.integral_ofReal
      have hdiff_norm : ‖(∫ t in (0 : ℝ)..1, h t * starRingEnd ℂ (g t)) -
          ∫ t in (0 : ℝ)..1, h t * starRingEnd ℂ (poly1 b t)‖ ≤
          ε * ∫ t in (0 : ℝ)..1, ‖h t‖ := by
        have hcont_hg : Continuous (fun t => h t * starRingEnd ℂ (g t)) :=
          hh_cont.mul (Complex.continuous_conj.comp hg_cont)
        have hcont_hb : Continuous (fun t => h t * starRingEnd ℂ (poly1 b t)) :=
          hh_cont.mul (Complex.continuous_conj.comp (poly1_continuous b))
        rw [← intervalIntegral.integral_sub (hcont_hg.intervalIntegrable 0 1) (hcont_hb.intervalIntegrable 0 1)]
        have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
          (f := fun t => h t * starRingEnd ℂ (g t) - h t * starRingEnd ℂ (poly1 b t))
        refine h1.trans ?_
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on zero_le_one
          ((hcont_hg.sub hcont_hb).norm.intervalIntegrable 0 1)
          ((continuous_const.mul hh_cont.norm).intervalIntegrable 0 1) fun t _ => ?_
        rw [← mul_sub, ← map_sub, norm_mul, Complex.norm_conj]
        have hle := (hb t).le
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hle (norm_nonneg (h t))
      have hself : ‖∫ t in (0 : ℝ)..1, h t * starRingEnd ℂ (poly1 b t)‖ ≤
          C * Lp1 p (poly1 a) * Lp1 q (poly1 b) := by
        dsimp only [h]
        rw [R1_self_adjoint a b]
        have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
          (f := fun t => poly1 a t * starRingEnd ℂ (poly1 (R1 b) t))
        simp_rw [norm_mul, Complex.norm_conj] at h1
        have h2 := holder_I01 hpq (poly1_continuous a).norm (poly1_continuous (R1 b)).norm
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        have h3 := hLq b
        calc ‖∫ t in (0 : ℝ)..1, poly1 a t * starRingEnd ℂ (poly1 (R1 b) t)‖
            ≤ ∫ t in (0 : ℝ)..1, ‖poly1 a t‖ * ‖poly1 (R1 b) t‖ := h1
          _ ≤ Lp1 p (poly1 a) * Lp1 q (poly1 (R1 b)) := h2
          _ ≤ Lp1 p (poly1 a) * (C * Lp1 q (poly1 b)) :=
              mul_le_mul_of_nonneg_left h3 (Lp1_nonneg p (poly1 a))
          _ = C * Lp1 p (poly1 a) * Lp1 q (poly1 b) := by ring
      have hb_Lq : Lp1 q (poly1 b) ≤ Lp1 q g + ε := by
        have hsplit : poly1 b = fun t => g t + (poly1 b t - g t) := by funext t; ring
        have hsub_cont : Continuous (fun t => poly1 b t - g t) := (poly1_continuous b).sub hg_cont
        have htri : Lp1 q (fun t => g t + (poly1 b t - g t)) ≤
            Lp1 q g + Lp1 q (fun t => poly1 b t - g t) :=
          Lp1_add_le hq1 hg_cont hsub_cont
        rw [← hsplit] at htri
        have hdiff_Lp : Lp1 q (fun t => poly1 b t - g t) ≤ ε := by
          have hmono := Lp1_mono (p := q) (by linarith) hsub_cont
            (continuous_const : Continuous fun _ : ℝ => (ε : ℂ)) fun t _ => by
            rw [Complex.norm_real, Real.norm_of_nonneg hε.le, norm_sub_rev]
            exact (hb t).le
          rwa [Lp1_const (by linarith), Complex.norm_real, Real.norm_of_nonneg hε.le] at hmono
        linarith
      have htri_c : ‖∫ t in (0 : ℝ)..1, h t * starRingEnd ℂ (g t)‖ ≤
          ‖∫ t in (0 : ℝ)..1, h t * starRingEnd ℂ (poly1 b t)‖ +
          ‖(∫ t in (0 : ℝ)..1, h t * starRingEnd ℂ (g t)) -
            ∫ t in (0 : ℝ)..1, h t * starRingEnd ℂ (poly1 b t)‖ := by
        simpa [add_comm] using norm_add_le
          ((∫ t in (0 : ℝ)..1, h t * starRingEnd ℂ (g t)) -
            ∫ t in (0 : ℝ)..1, h t * starRingEnd ℂ (poly1 b t))
          (∫ t in (0 : ℝ)..1, h t * starRingEnd ℂ (poly1 b t))
      have hI_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖h t‖ ^ p := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        exact MeasureTheory.integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
      rw [hpair_g, Complex.norm_real, Real.norm_of_nonneg hI_nn] at htri_c
      rw [hpair_g] at hdiff_norm
      have hmul_b : C * Lp1 p (poly1 a) * Lp1 q (poly1 b) ≤ C * Lp1 p (poly1 a) * (Lp1 q g + ε) :=
        mul_le_mul_of_nonneg_left hb_Lq (mul_nonneg hC.le (Lp1_nonneg p (poly1 a)))
      linarith
    -- Cancel Lp1 p h ^ (p - 1) > 0!
    rw [hg_Lq] at hmain_bound
    have hI_eq : (∫ t in (0 : ℝ)..1, ‖h t‖ ^ p) = Lp1 p h * Lp1 p h ^ (p - 1) := by
      have hpow : Lp1 p h ^ p = ∫ t in (0 : ℝ)..1, ‖h t‖ ^ p := by
        unfold Lp1
        have hI_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖h t‖ ^ p := by
          rw [intervalIntegral.integral_of_le zero_le_one]
          exact MeasureTheory.integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
        rw [← Real.rpow_mul hI_nn, one_div_mul_cancel (by linarith), Real.rpow_one]
      have hsplitp : Lp1 p h ^ p = Lp1 p h ^ (1 + (p - 1)) := by congr 1; ring
      rw [← hpow, hsplitp, Real.rpow_add hpos, Real.rpow_one]
    rw [hI_eq] at hmain_bound
    exact le_of_mul_le_mul_right hmain_bound (Real.rpow_pos_of_pos hpos (p - 1))

/-! ### Part 5: 3D Tensorization on `𝕋³` via Fubini -/

noncomputable def Pcoord (i : Fin 3) (c : (Fin 3 → ℤ) →₀ ℂ) : (Fin 3 → ℤ) →₀ ℂ :=
  c.filter (fun k => 0 ≤ k i)

lemma K_eq_Pcoord (c : (Fin 3 → ℤ) →₀ ℂ) :
    K c = Pcoord 0 (Pcoord 1 (Pcoord 2 c)) := by
  ext k
  simp only [K, Pcoord, Finsupp.filter_apply]
  have hall : (∀ i : Fin 3, 0 ≤ k i) ↔ 0 ≤ k 0 ∧ 0 ≤ k 1 ∧ 0 ≤ k 2 := by
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
  by_cases h0 : 0 ≤ k 0 <;> by_cases h1 : 0 ≤ k 1 <;> by_cases h2 : 0 ≤ k 2 <;>
    simp [hall, h0, h1, h2]

-- 1D slice of a 3D trigonometric polynomial along coordinate i with other coordinates y frozen
noncomputable def sliceCoeff (i : Fin 3) (c : (Fin 3 → ℤ) →₀ ℂ) (y : Fin 2 → ℝ) : ℤ →₀ ℂ :=
  c.sum fun k ck => Finsupp.single (k i) (ck * Complex.exp
    (2 * Real.pi * Complex.I * ∑ j : Fin 2, ((k (i.succAbove j) : ℝ) : ℂ) * (y j : ℂ)))

lemma poly_insertNth_eq_poly1 (i : Fin 3) (c : (Fin 3 → ℤ) →₀ ℂ) (y : Fin 2 → ℝ) (t : ℝ) :
    poly c (i.insertNth t y) = poly1 (sliceCoeff i c y) t := by
  have hlin : ∀ (s : Finset (Fin 3 → ℤ)) (f : (Fin 3 → ℤ) → (ℤ →₀ ℂ)),
      poly1 (∑ k ∈ s, f k) t = ∑ k ∈ s, poly1 (f k) t := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [poly1]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, poly1_add, ih]
  unfold sliceCoeff
  rw [Finsupp.sum, hlin]
  unfold poly
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsing : ∀ (n : ℤ) (v : ℂ),
      poly1 (Finsupp.single n v) t = v * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
    intro n v
    rw [poly1_eq_sum_superset (Finsupp.single n v) {n} Finsupp.support_single_subset,
      Finset.sum_singleton, Finsupp.single_eq_same]
  rw [hsing]
  conv_rhs => rw [mul_assoc, ← Complex.exp_add]
  congr 2
  rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
  simp only [Fin.insertNth_apply_succAbove]
  push_cast; ring

lemma sliceCoeff_Pcoord (i : Fin 3) (c : (Fin 3 → ℤ) →₀ ℂ) (y : Fin 2 → ℝ) :
    sliceCoeff i (Pcoord i c) y = R1 (sliceCoeff i c y) := by
  ext n
  have hR1_sum : ∀ (s : Finset (Fin 3 → ℤ)) (f : (Fin 3 → ℤ) → (ℤ →₀ ℂ)),
      R1 (∑ k ∈ s, f k) = ∑ k ∈ s, R1 (f k) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => ext m; simp [R1, Finsupp.filter_apply]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, R1_add, ih]
  unfold sliceCoeff
  rw [Finsupp.sum, Finsupp.sum, hR1_sum]
  simp only [Finsupp.finsetSum_apply]
  have hsub : (Pcoord i c).support ⊆ c.support := by
    rw [Pcoord, Finsupp.support_filter]; exact Finset.filter_subset _ _
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pcoord, R1, Finsupp.filter_apply, Finsupp.single_apply]
    by_cases hkn : k i = n
    · subst hkn
      split_ifs <;> simp
    · simp [hkn]
  · intro k _ hk
    have h0 : Pcoord i c k = 0 := Finsupp.notMem_support_iff.mp hk
    simp [h0]

lemma Lp_Pcoord_le {m : ℕ} (hm : 3 ≤ m) {C : ℝ} (hC : 0 < C)
    (h1D : ∀ a : ℤ →₀ ℂ, Lp1 (m : ℝ) (poly1 (R1 a)) ≤ C * Lp1 (m : ℝ) (poly1 a))
    (i : Fin 3) (c : (Fin 3 → ℤ) →₀ ℂ) :
    Lp (m : ℝ) (poly (Pcoord i c)) ≤ C * Lp (m : ℝ) (poly c) := by
  let p : ℝ := (m : ℝ)
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  -- Use volume_preserving_piFinSuccAbove to split Fin 3 → ℝ into ℝ × (Fin 2 → ℝ)
  have hsplit : ∀ d : (Fin 3 → ℤ) →₀ ℂ,
      (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly d x‖ ^ p) =
        ∫ y in Set.Icc (0 : Fin 2 → ℝ) 1, ∫ t in (0 : ℝ)..1, ‖poly d (i.insertNth t y)‖ ^ p := by
    intro d
    let e : (ℝ × (Fin 2 → ℝ)) ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
    have hpre : e ⁻¹' Set.Icc (0 : Fin 3 → ℝ) 1 = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : Fin 2 → ℝ) 1 := by
      ext ⟨t, y⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, e,
        MeasurableEquiv.piFinSuccAbove_symm_apply]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨⟨by simpa using h0 i, by simpa using h1 i⟩,
          ⟨fun j => by simpa using h0 (i.succAbove j), fun j => by simpa using h1 (i.succAbove j)⟩⟩
      · rintro ⟨⟨ht0, ht1⟩, ⟨hy0, hy1⟩⟩
        constructor
        · intro k; exact Fin.succAboveCases i (by simpa using ht0) (fun j => by simpa using hy0 j) k
        · intro k; exact Fin.succAboveCases i (by simpa using ht1) (fun j => by simpa using hy1 j) k
    have hset : (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly d x‖ ^ p) =
        ∫ q in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : Fin 2 → ℝ) 1, ‖poly d (e q)‖ ^ p := by
      rw [← hpre]
      exact (hmp.setIntegral_preimage_emb e.measurableEmbedding _ _).symm
    rw [hset]
    have hcont : Continuous (fun q : ℝ × (Fin 2 → ℝ) => ‖poly d (e q)‖ ^ p) := by
      have hpoly_cont : Continuous (poly d) := by unfold poly; fun_prop
      have he_cont : Continuous e := by
        rw [continuous_pi_iff]
        intro k
        refine Fin.succAboveCases i ?_ ?_ k
        · simpa [e] using continuous_fst
        · intro j
          simpa [e] using show Continuous (fun a : ℝ × (Fin 2 → ℝ) => a.2 j) from
            (continuous_apply j).comp continuous_snd
      exact (hpoly_cont.comp he_cont).norm.rpow_const fun _ => Or.inr hp_pos.le
    have hint : IntegrableOn (fun q : ℝ × (Fin 2 → ℝ) => ‖poly d (e q)‖ ^ p)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : Fin 2 → ℝ) 1) (volume.prod volume) :=
      hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      MeasureTheory.integral_prod_symm _ (by rwa [Measure.prod_restrict])]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    rfl
  have hint_le : (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly (Pcoord i c) x‖ ^ p) ≤
      C ^ p * ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly c x‖ ^ p := by
    rw [hsplit (Pcoord i c), hsplit c, ← MeasureTheory.integral_const_mul]
    have hcont_inner : ∀ d : (Fin 3 → ℤ) →₀ ℂ,
        Continuous (fun y : Fin 2 → ℝ => ∫ t in (0 : ℝ)..1, ‖poly d (i.insertNth t y)‖ ^ p) := by
      intro d
      have hpoly_cont : Continuous (poly d) := by unfold poly; fun_prop
      have h2 : Continuous (fun q : (Fin 2 → ℝ) × ℝ => ‖poly d (i.insertNth q.2 q.1)‖ ^ p) := by
        have hins : Continuous (fun q : (Fin 2 → ℝ) × ℝ => Fin.insertNth (α := fun _ => ℝ) i q.2 q.1) := by
          rw [continuous_pi_iff]
          intro k
          refine Fin.succAboveCases i ?_ ?_ k
          · simpa using continuous_snd
          · intro j
            simpa using show Continuous (fun a : (Fin 2 → ℝ) × ℝ => a.1 j) from
              (continuous_apply j).comp continuous_fst
        exact (hpoly_cont.comp hins).norm.rpow_const fun _ => Or.inr hp_pos.le
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 0 1
    refine MeasureTheory.setIntegral_mono_on
      ((hcont_inner (Pcoord i c)).continuousOn.integrableOn_compact isCompact_Icc)
      ((continuous_const.mul (hcont_inner c)).continuousOn.integrableOn_compact isCompact_Icc)
      measurableSet_Icc fun y _ => ?_
    simp_rw [poly_insertNth_eq_poly1, sliceCoeff_Pcoord]
    have h1 := h1D (sliceCoeff i c y)
    have hpow := Real.rpow_le_rpow (Lp1_nonneg p _) h1 hp_pos.le
    rw [Real.mul_rpow hC.le (Lp1_nonneg p _)] at hpow
    unfold Lp1 at hpow
    have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..1, ‖poly1 (R1 (sliceCoeff i c y)) t‖ ^ p := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact MeasureTheory.integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    have hnn2 : 0 ≤ ∫ t in (0 : ℝ)..1, ‖poly1 (sliceCoeff i c y) t‖ ^ p := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact MeasureTheory.integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    rwa [← Real.rpow_mul hnn1, ← Real.rpow_mul hnn2, one_div_mul_cancel hp_pos.ne',
      Real.rpow_one, Real.rpow_one] at hpow
  unfold Lp
  have hnn_lhs : 0 ≤ ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly (Pcoord i c) x‖ ^ p :=
    MeasureTheory.integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hnn_rhs : 0 ≤ ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly c x‖ ^ p :=
    MeasureTheory.integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hrp := Real.rpow_le_rpow hnn_lhs hint_le (by positivity : (0 : ℝ) ≤ 1 / p)
  rwa [Real.mul_rpow (Real.rpow_nonneg hC.le p) hnn_rhs, ← Real.rpow_mul hC.le,
    mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hrp

end ThreefoldRieszH1Proof

theorem OMA.solution :
    OMA.R_threefold_riesz_projection_interpolation_inequality_p_0102_R1_H2_R1.H1 := by
  intro m hm
  open ThreefoldRieszH1Proof in
  obtain ⟨C, hC, h1D⟩ := riesz1D_int_ge_three m hm
  refine ⟨C ^ 3, pow_pos hC 3, fun c => ?_⟩
  rw [K_eq_Pcoord]
  calc Lp (m : ℝ) (poly (Pcoord 0 (Pcoord 1 (Pcoord 2 c))))
      ≤ C * Lp (m : ℝ) (poly (Pcoord 1 (Pcoord 2 c))) := Lp_Pcoord_le hm hC h1D 0 _
    _ ≤ C * (C * Lp (m : ℝ) (poly (Pcoord 2 c))) :=
        mul_le_mul_of_nonneg_left (Lp_Pcoord_le hm hC h1D 1 _) hC.le
    _ ≤ C * (C * (C * Lp (m : ℝ) (poly c))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Lp_Pcoord_le hm hC h1D 2 _) hC.le) hC.le
    _ = C ^ 3 * Lp (m : ℝ) (poly c) := by ring
