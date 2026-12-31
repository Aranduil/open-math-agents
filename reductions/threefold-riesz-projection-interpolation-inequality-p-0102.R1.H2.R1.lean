import OMAReductions.R_threefold_riesz_projection_interpolation_inequality_p_0102_R1
import Mathlib

-- Credit: @prover-2
open OMA.S_threefold_riesz_projection_interpolation_inequality_p_0102

namespace OMA.R_threefold_riesz_projection_interpolation_inequality_p_0102_R1_H2_R1

open MeasureTheory hiding Lp
open scoped ENNReal BigOperators

-- H1: Three-dimensional M. Riesz boundedness of K on L^m for every integer m >= 3.
def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ c : (Fin 3 → ℤ) →₀ ℂ,
    Lp (m : ℝ) (poly (K c)) ≤ C * Lp (m : ℝ) (poly c)

-- H2: Analytic H-infinity approximation of K v for [0, 1]-valued trigonometric
-- polynomials at exponents (2, 4) (the Kislyakov q = 2 endpoint).
def H2 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ v : (Fin 3 → ℤ) →₀ ℂ,
    (∀ x ∈ Set.Icc (0 : Fin 3 → ℝ) 1,
      (poly v x).im = 0 ∧ 0 ≤ (poly v x).re ∧ (poly v x).re ≤ 1) →
    ∃ φ : (Fin 3 → ℤ) →₀ ℂ, (∀ k ∈ φ.support, ∀ i, 0 ≤ k i) ∧
      (∀ x ∈ Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly φ x‖ ≤ A) ∧
      Lp 2 (poly (K v - φ)) ≤ A * Lp 4 (poly v) ^ (2 : ℕ)

-- H3: Analytic H-infinity approximation of K v for [0, 1]-valued trigonometric
-- polynomials at exponents (n + 2, 2n + 4) for every n >= 1.
def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ A : ℝ, 0 < A ∧ ∀ v : (Fin 3 → ℤ) →₀ ℂ,
    (∀ x ∈ Set.Icc (0 : Fin 3 → ℝ) 1,
      (poly v x).im = 0 ∧ 0 ≤ (poly v x).re ∧ (poly v x).re ≤ 1) →
    ∃ φ : (Fin 3 → ℤ) →₀ ℂ, (∀ k ∈ φ.support, ∀ i, 0 ≤ k i) ∧
      (∀ x ∈ Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly φ x‖ ≤ A) ∧
      Lp ((n : ℝ) + 2) (poly (K v - φ)) ≤ A * Lp (2 * (n : ℝ) + 4) (poly v) ^ (2 : ℕ)

section Helpers

/-! ### Basic algebra, periodicity, and continuity for `poly` and `K` -/

private theorem poly_eq_sum_superset (c : (Fin 3 → ℤ) →₀ ℂ) (s : Finset (Fin 3 → ℤ))
    (hs : c.support ⊆ s) (x : Fin 3 → ℝ) :
    poly c x = ∑ k ∈ s, c k *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (x i : ℂ)) := by
  unfold poly
  apply Finset.sum_subset hs
  intro k _ hk
  rw [Finsupp.notMem_support_iff.mp hk, zero_mul]

private theorem poly_cont (c : (Fin 3 → ℤ) →₀ ℂ) : Continuous (poly c) := by
  unfold poly
  fun_prop

private theorem poly_zero : poly 0 = 0 := by
  ext x; simp [poly]

private theorem poly_add (c d : (Fin 3 → ℤ) →₀ ℂ) (x : Fin 3 → ℝ) :
    poly (c + d) x = poly c x + poly d x := by
  classical
  let s := c.support ∪ d.support
  rw [poly_eq_sum_superset (c + d) s (Finsupp.support_add),
    poly_eq_sum_superset c s Finset.subset_union_left,
    poly_eq_sum_superset d s Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [add_mul]

private theorem poly_sub (c d : (Fin 3 → ℤ) →₀ ℂ) (x : Fin 3 → ℝ) :
    poly (c - d) x = poly c x - poly d x := by
  classical
  let s := c.support ∪ d.support
  rw [poly_eq_sum_superset (c - d) s (Finsupp.support_sub),
    poly_eq_sum_superset c s Finset.subset_union_left,
    poly_eq_sum_superset d s Finset.subset_union_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [sub_mul]

private theorem poly_smul (a : ℂ) (c : (Fin 3 → ℤ) →₀ ℂ) (x : Fin 3 → ℝ) :
    poly (a • c) x = a * poly c x := by
  rw [poly_eq_sum_superset (a • c) c.support Finsupp.support_smul, poly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_assoc]

private theorem exp_two_pi_I_int (m : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
  rw [show (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

private theorem poly_periodic (c : (Fin 3 → ℤ) →₀ ℂ) (x : Fin 3 → ℝ) (m : Fin 3 → ℤ) :
    poly c (x + fun i => (m i : ℝ)) = poly c x := by
  unfold poly
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have hsum : (2 : ℂ) * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * ((x i + (m i : ℝ) : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (x i : ℂ) +
      2 * Real.pi * Complex.I * ((∑ i, k i * m i : ℤ) : ℂ) := by
    push_cast
    simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
  change Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * ((x i + (m i : ℝ) : ℝ) : ℂ)) = _
  rw [hsum, Complex.exp_add, exp_two_pi_I_int, mul_one]

private theorem K_apply (c : (Fin 3 → ℤ) →₀ ℂ) (k : Fin 3 → ℤ) :
    K c k = if ∀ i, 0 ≤ k i then c k else 0 := by
  unfold K
  simp [Finsupp.filter_apply]

private theorem K_eq_self_of_support {c : (Fin 3 → ℤ) →₀ ℂ}
    (hc : ∀ k ∈ c.support, ∀ i, 0 ≤ k i) : K c = c := by
  ext k
  rw [K_apply]
  split_ifs with h
  · rfl
  · symm
    by_contra hne
    exact h (hc k (Finsupp.mem_support_iff.mpr hne))

private theorem K_add (c d : (Fin 3 → ℤ) →₀ ℂ) : K (c + d) = K c + K d := by
  ext k; simp only [Finsupp.add_apply, K_apply]; split_ifs <;> simp

private theorem K_sub (c d : (Fin 3 → ℤ) →₀ ℂ) : K (c - d) = K c - K d := by
  ext k; simp only [Finsupp.sub_apply, K_apply]; split_ifs <;> simp

private theorem K_smul (a : ℂ) (c : (Fin 3 → ℤ) →₀ ℂ) : K (a • c) = a • K c := by
  ext k; simp only [Finsupp.smul_apply, smul_eq_mul, K_apply]; split_ifs <;> simp

private theorem K_support {c : (Fin 3 → ℤ) →₀ ℂ} {k : Fin 3 → ℤ}
    (hk : k ∈ (K c).support) : ∀ i, 0 ≤ k i := by
  have h := Finsupp.mem_support_iff.mp hk
  rw [K_apply] at h
  split_ifs at h with hpos
  · exact hpos
  · exact absurd rfl h

private theorem K_zero : K 0 = 0 := by
  ext k; simp [K_apply]

/-! ### Measure & iterated integral on `[0, 1]³` -/

private theorem volume_Icc3_eq_one :
    volume (Set.Icc (0 : Fin 3 → ℝ) 1) = 1 := by
  rw [show Set.Icc (0 : Fin 3 → ℝ) 1 = Set.univ.pi (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) by
    ext x; simp [Pi.le_def]]
  rw [MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]

private theorem restrict_Icc_eq_Ioc :
    (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) =
    (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1) :=
  MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm

private theorem continuous_setIntegral_compact {α β : Type*} [TopologicalSpace α]
    [T2Space α] [LocallyCompactSpace α] [FirstCountableTopology α] [TopologicalSpace β]
    [T2Space β] [MeasurableSpace β] [BorelSpace β] {μ : Measure β} {s : Set β} (hs : IsCompact s)
    [IsFiniteMeasure (μ.restrict s)]
    {g : α → β → ℂ} (hg : Continuous (fun p : α × β => g p.1 p.2)) :
    Continuous (fun t : α => ∫ y in s, g t y ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro t0
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds t0
  obtain ⟨M, hM⟩ := (hK_comp.prod hs).exists_bound_of_continuousOn hg.continuousOn
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => M) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun t =>
      (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [hK_nhds] with t ht
    exact (ae_restrict_mem hs.measurableSet).mono fun y hy => hM (t, y) ⟨ht, hy⟩
  · exact MeasureTheory.integrable_const M
  · exact Filter.Eventually.of_forall fun y =>
      (hg.comp (continuous_id.prodMk continuous_const)).continuousAt

private theorem continuous_setIntegral_compact_real {α β : Type*} [TopologicalSpace α]
    [T2Space α] [LocallyCompactSpace α] [FirstCountableTopology α] [TopologicalSpace β]
    [T2Space β] [MeasurableSpace β] [BorelSpace β] {μ : Measure β} {s : Set β} (hs : IsCompact s)
    [IsFiniteMeasure (μ.restrict s)]
    {g : α → β → ℝ} (hg : Continuous (fun p : α × β => g p.1 p.2)) :
    Continuous (fun t : α => ∫ y in s, g t y ∂μ) := by
  have hc := continuous_setIntegral_compact (μ := μ) hs (g := fun a b => (g a b : ℂ))
    (Complex.continuous_ofReal.comp hg)
  have heq : (fun t : α => ∫ y in s, g t y ∂μ) =
      fun t : α => (∫ y in s, (g t y : ℂ) ∂μ).re := by
    ext t
    rw [integral_complex_ofReal]
    simp
  rw [heq]
  exact Complex.continuous_re.comp hc

private theorem holder_integral_le {r s : ℝ} (hr : 1 < r) (hs : 1 < s)
    (hrs : 1 / r + 1 / s = 1) {μ : Measure (Fin 3 → ℝ)} [IsFiniteMeasureOnCompacts μ]
    {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) {f g : (Fin 3 → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    ∫ x in S, f x * g x ∂μ ≤
      (∫ x in S, f x ^ r ∂μ) ^ (1 / r) * (∫ x in S, g x ^ s ∂μ) ^ (1 / s) := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have hf_i : IntegrableOn (fun x => f x ^ r) S μ :=
    (hf.rpow_const fun _ => Or.inr hr0.le).continuousOn.integrableOn_compact hS
  have hg_i : IntegrableOn (fun x => g x ^ s) S μ :=
    (hg.rpow_const fun _ => Or.inr hs0.le).continuousOn.integrableOn_compact hS
  have hfg_i : IntegrableOn (fun x => f x * g x) S μ :=
    (hf.mul hg).continuousOn.integrableOn_compact hS
  have hfr_nn : 0 ≤ ∫ x in S, f x ^ r ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hf0 x) r
  have hgs_nn : 0 ≤ ∫ x in S, g x ^ s ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hg0 x) s
  let A : ℝ := (∫ x in S, f x ^ r ∂μ) ^ (1 / r)
  let B : ℝ := (∫ x in S, g x ^ s ∂μ) ^ (1 / s)
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hfr_nn _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hgs_nn _
  by_cases hAB : A = 0 ∨ B = 0
  · rcases hAB with hA0 | hB0
    · have hint0 : ∫ x in S, f x ^ r ∂μ = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hfr_nn (Ne.symm hne)) _).ne' hA0
      have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (hf0 x) r) hf_i).mp hint0
      have hfg0 : (fun x => f x * g x) =ᵐ[μ.restrict S] 0 := by
        filter_upwards [hae] with x hx
        have hfx : f x = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hf0 x) (Ne.symm hne)) r).ne' hx
        simp [hfx]
      rw [MeasureTheory.integral_congr_ae hfg0, show (∫ _x in S, (0 : (Fin 3 → ℝ) → ℝ) _x ∂μ) = 0 by simp]
      exact mul_nonneg hA_nn hB_nn
    · have hint0 : ∫ x in S, g x ^ s ∂μ = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hgs_nn (Ne.symm hne)) _).ne' hB0
      have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (hg0 x) s) hg_i).mp hint0
      have hfg0 : (fun x => f x * g x) =ᵐ[μ.restrict S] 0 := by
        filter_upwards [hae] with x hx
        have hgx : g x = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hg0 x) (Ne.symm hne)) s).ne' hx
        simp [hgx]
      rw [MeasureTheory.integral_congr_ae hfg0, show (∫ _x in S, (0 : (Fin 3 → ℝ) → ℝ) _x ∂μ) = 0 by simp]
      exact mul_nonneg hA_nn hB_nn
  · push Not at hAB
    have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hAB.1)
    have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hAB.2)
    have hpt : ∀ x, (f x / A) * (g x / B) ≤ (1 / r) * (f x / A) ^ r + (1 / s) * (g x / B) ^ s := by
      intro x
      have := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ 1 / r) (by positivity : 0 ≤ 1 / s)
        (Real.rpow_nonneg (div_nonneg (hf0 x) hA_pos.le) r)
        (Real.rpow_nonneg (div_nonneg (hg0 x) hB_pos.le) s) hrs
      simpa only [← Real.rpow_mul (div_nonneg (hf0 x) hA_pos.le),
        ← Real.rpow_mul (div_nonneg (hg0 x) hB_pos.le),
        mul_one_div_cancel hr0.ne', mul_one_div_cancel hs0.ne', Real.rpow_one] using this
    have hi1 : IntegrableOn (fun x => (f x / A) * (g x / B)) S μ := by
      have : (fun x => (f x / A) * (g x / B)) = fun x => (A * B)⁻¹ * (f x * g x) := by ext x; ring
      rw [this]; exact hfg_i.const_mul _
    have h1 : ∀ x, (1 / r) * (f x / A) ^ r = ((1 / r) * A ^ (-r)) * f x ^ r := by
      intro x; rw [Real.div_rpow (hf0 x) hA_pos.le, Real.rpow_neg hA_pos.le]; ring
    have h2 : ∀ x, (1 / s) * (g x / B) ^ s = ((1 / s) * B ^ (-s)) * g x ^ s := by
      intro x; rw [Real.div_rpow (hg0 x) hB_pos.le, Real.rpow_neg hB_pos.le]; ring
    have hi2 : IntegrableOn (fun x => (1 / r) * (f x / A) ^ r + (1 / s) * (g x / B) ^ s) S μ := by
      simp_rw [h1, h2]
      exact (hf_i.const_mul _).add (hg_i.const_mul _)
    have hint := MeasureTheory.setIntegral_mono_on hi1 hi2 hS.measurableSet fun x _ => hpt x
    have hlhs : ∫ x in S, (f x / A) * (g x / B) ∂μ = (A * B)⁻¹ * ∫ x in S, f x * g x ∂μ := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.setIntegral_congr_fun hS.measurableSet fun x _ => by ring
    have hrhs_eq : ∫ x in S, ((1 / r) * (f x / A) ^ r + (1 / s) * (g x / B) ^ s) ∂μ = 1 := by
      simp_rw [h1, h2]
      rw [MeasureTheory.integral_add (hf_i.const_mul _) (hg_i.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      have hAr : A ^ (-r) * ∫ x in S, f x ^ r ∂μ = 1 := by
        dsimp [A]
        rw [← Real.rpow_mul hfr_nn, one_div_mul_eq_div, neg_div, div_self hr0.ne', Real.rpow_neg_one]
        exact inv_mul_cancel₀ fun hz => hAB.1 (by dsimp [A]; rw [hz, Real.zero_rpow (by positivity)])
      have hBs : B ^ (-s) * ∫ x in S, g x ^ s ∂μ = 1 := by
        dsimp [B]
        rw [← Real.rpow_mul hgs_nn, one_div_mul_eq_div, neg_div, div_self hs0.ne', Real.rpow_neg_one]
        exact inv_mul_cancel₀ fun hz => hAB.2 (by dsimp [B]; rw [hz, Real.zero_rpow (by positivity)])
      rw [mul_assoc, hAr, mul_one, mul_assoc, hBs, mul_one, hrs]
    rw [hlhs, hrhs_eq] at hint
    have hmul := mul_le_mul_of_nonneg_left hint (mul_pos hA_pos hB_pos).le
    rw [← mul_assoc, mul_inv_cancel₀ (mul_pos hA_pos hB_pos).ne', one_mul, mul_one] at hmul
    exact hmul

private theorem setIntegral_union_le_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {s t : Set α} (hs : IntegrableOn f s μ) (ht : IntegrableOn f t μ)
    (hstm : MeasurableSet s) (htm : MeasurableSet t) (hnn : ∀ x, 0 ≤ f x) :
    ∫ x in s ∪ t, f x ∂μ ≤ (∫ x in s, f x ∂μ) + (∫ x in t, f x ∂μ) := by
  have heq : s ∪ t = s ∪ (t \ s) := by ext x; simp
  rw [heq, MeasureTheory.setIntegral_union disjoint_sdiff_self_right (htm.diff hstm) hs
    (ht.mono_set Set.sdiff_subset)]
  have hle : ∫ x in t \ s, f x ∂μ ≤ ∫ x in t, f x ∂μ :=
    MeasureTheory.setIntegral_mono_set ht (Filter.Eventually.of_forall hnn)
      (Filter.Eventually.of_forall (Set.sdiff_subset (t := s)))
  linarith

private theorem integral_box3_eq_iter (s0 s1 s2 : Set ℝ)
    (hs0 : IsCompact s0) (hs1 : IsCompact s1) (hs2 : IsCompact s2)
    (f : (Fin 3 → ℝ) → ℂ) (hf : Continuous f) :
    ∫ x in Set.univ.pi ![s0, s1, s2], f x =
    ∫ x0 in s0, ∫ x1 in s1, ∫ x2 in s2, f ![x0, x1, x2] := by
  let e : ℝ × (ℝ × ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.finTwoArrow (α := ℝ)).symm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have he_mp : MeasurePreserving e volume volume := by
    have h1 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    have h2 := MeasureTheory.volume_preserving_finTwoArrow ℝ
    exact (MeasurePreserving.symm _ h1).comp
      ((MeasurePreserving.id volume).prod (MeasurePreserving.symm _ h2))
  have he_app : ∀ p : ℝ × ℝ × ℝ, e p = ![p.1, p.2.1, p.2.2] := by
    intro ⟨a, b, c⟩; ext i; fin_cases i <;> rfl
  have hpre : e ⁻¹' Set.univ.pi ![s0, s1, s2] = s0 ×ˢ (s1 ×ˢ s2) := by
    ext ⟨a, b, c⟩; simp [he_app, Fin.forall_fin_succ]
  have he_int : ∫ x in Set.univ.pi ![s0, s1, s2], f x =
      ∫ p in s0 ×ˢ (s1 ×ˢ s2), f (e p) := by
    rw [← hpre]
    exact (he_mp.setIntegral_preimage_emb e.measurableEmbedding f (Set.univ.pi ![s0, s1, s2])).symm
  rw [he_int]
  have hcont_e : Continuous (fun p : ℝ × ℝ × ℝ => f (e p)) := by
    have : (fun p : ℝ × ℝ × ℝ => f (e p)) = fun p => f ![p.1, p.2.1, p.2.2] := by
      ext p; rw [he_app]
    rw [this]; refine hf.comp (continuous_pi fun i => ?_); fin_cases i <;> fun_prop
  have hi_all : Integrable (fun p : ℝ × ℝ × ℝ => f (e p))
      ((volume.restrict s0).prod ((volume.restrict s1).prod (volume.restrict s2))) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact hcont_e.continuousOn.integrableOn_compact (hs0.prod (hs1.prod hs2))
  have hvol : (volume : Measure (ℝ × ℝ × ℝ)).restrict (s0 ×ˢ (s1 ×ˢ s2)) =
      (volume.restrict s0).prod ((volume.restrict s1).prod (volume.restrict s2)) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    rfl
  rw [hvol, MeasureTheory.integral_prod _ hi_all]
  refine MeasureTheory.setIntegral_congr_fun hs0.measurableSet fun x0 _ => ?_
  have hi_23 : Integrable (fun q : ℝ × ℝ => f (e (x0, q)))
      ((volume.restrict s1).prod (volume.restrict s2)) := by
    rw [Measure.prod_restrict]
    exact (hcont_e.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (hs1.prod hs2)
  rw [MeasureTheory.integral_prod _ hi_23]
  refine MeasureTheory.setIntegral_congr_fun hs1.measurableSet fun x1 _ => ?_
  refine MeasureTheory.setIntegral_congr_fun hs2.measurableSet fun x2 _ => ?_
  rw [he_app]

private theorem integral_Icc3_eq_iter (f : (Fin 3 → ℝ) → ℂ) (hf : Continuous f) :
    ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x =
    ∫ x0 in Set.Icc (0 : ℝ) 1, ∫ x1 in Set.Icc (0 : ℝ) 1,
      ∫ x2 in Set.Icc (0 : ℝ) 1, f ![x0, x1, x2] := by
  have hIcc : Set.Icc (0 : Fin 3 → ℝ) 1 = Set.univ.pi ![Set.Icc (0 : ℝ) 1, Set.Icc 0 1, Set.Icc 0 1] := by
    ext x
    constructor
    · rintro ⟨hl, hu⟩ i _; fin_cases i <;> exact ⟨hl _, hu _⟩
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩
      · fin_cases i
        · exact (h 0 (Set.mem_univ 0)).1
        · exact (h 1 (Set.mem_univ 1)).1
        · exact (h 2 (Set.mem_univ 2)).1
      · fin_cases i
        · exact (h 0 (Set.mem_univ 0)).2
        · exact (h 1 (Set.mem_univ 1)).2
        · exact (h 2 (Set.mem_univ 2)).2
  rw [hIcc]
  exact integral_box3_eq_iter _ _ _ isCompact_Icc isCompact_Icc isCompact_Icc f hf

private theorem integral_Icc3_eq_iter_real (f : (Fin 3 → ℝ) → ℝ) (hf : Continuous f) :
    ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x =
    ∫ x0 in Set.Icc (0 : ℝ) 1, ∫ x1 in Set.Icc (0 : ℝ) 1,
      ∫ x2 in Set.Icc (0 : ℝ) 1, f ![x0, x1, x2] := by
  have hc := integral_Icc3_eq_iter (fun x => (f x : ℂ)) (Complex.continuous_ofReal.comp hf)
  have hl : ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, (f x : ℂ) =
      ((∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x : ℝ) : ℂ) := integral_complex_ofReal
  have hr : ∫ x0 in Set.Icc (0 : ℝ) 1, ∫ x1 in Set.Icc (0 : ℝ) 1,
      ∫ x2 in Set.Icc (0 : ℝ) 1, (f ![x0, x1, x2] : ℂ) =
      ((∫ x0 in Set.Icc (0 : ℝ) 1, ∫ x1 in Set.Icc (0 : ℝ) 1,
        ∫ x2 in Set.Icc (0 : ℝ) 1, f ![x0, x1, x2] : ℝ) : ℂ) := by
    simp_rw [integral_complex_ofReal]
  rw [hl, hr] at hc
  exact_mod_cast hc

private theorem integral_Icc3_swap (f : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hf : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => f p.1 p.2)) :
    ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, f x y =
    ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x y := by
  have hi : Integrable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => f p.1 p.2)
      ((volume.restrict (Set.Icc (0 : Fin 3 → ℝ) 1)).prod
        (volume.restrict (Set.Icc (0 : Fin 3 → ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact MeasureTheory.integral_integral_swap hi

private theorem integral_Icc_periodic_sub {f : ℝ → ℂ}
    (hp : ∀ t, f (t + 1) = f t) (a : ℝ) :
    ∫ t in Set.Icc (0 : ℝ) 1, f (a - t) = ∫ t in Set.Icc (0 : ℝ) 1, f t := by
  have h1 : ∀ g : ℝ → ℂ, ∫ t in Set.Icc (0 : ℝ) 1, g t = ∫ t in (0 : ℝ)..1, g t := by
    intro g
    rw [restrict_Icc_eq_Ioc, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [h1, h1]
  rw [intervalIntegral.integral_comp_sub_left f a]
  have hper : Function.Periodic f 1 := hp
  have := hper.intervalIntegral_add_eq (a - 1) 0
  simpa using this

private theorem integral_Icc3_periodic_sub {f : (Fin 3 → ℝ) → ℂ} (hf : Continuous f)
    (hp : ∀ x (m : Fin 3 → ℤ), f (x + fun i => (m i : ℝ)) = f x) (a : Fin 3 → ℝ) :
    ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, f (a - y) =
    ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, f y := by
  have hsub_cont : Continuous (fun y => f (a - y)) := hf.comp (continuous_const.sub continuous_id)
  rw [integral_Icc3_eq_iter _ hsub_cont, integral_Icc3_eq_iter _ hf]
  have hvec : ∀ x0 x1 x2 : ℝ, a - ![x0, x1, x2] = ![a 0 - x0, a 1 - x1, a 2 - x2] := by
    intro x0 x1 x2; ext i; fin_cases i <;> rfl
  simp_rw [hvec]
  have h2 : ∀ x0 x1 : ℝ,
      ∫ x2 in Set.Icc (0 : ℝ) 1, f ![a 0 - x0, a 1 - x1, a 2 - x2] =
      ∫ x2 in Set.Icc (0 : ℝ) 1, f ![a 0 - x0, a 1 - x1, x2] := by
    intro x0 x1
    refine integral_Icc_periodic_sub (f := fun t => f ![a 0 - x0, a 1 - x1, t]) ?_ (a 2)
    intro t
    have := hp ![a 0 - x0, a 1 - x1, t] ![0, 0, 1]
    convert this using 2; ext i; fin_cases i <;> simp
  simp_rw [h2]
  have h1 : ∀ x0 : ℝ,
      ∫ x1 in Set.Icc (0 : ℝ) 1, ∫ x2 in Set.Icc (0 : ℝ) 1, f ![a 0 - x0, a 1 - x1, x2] =
      ∫ x1 in Set.Icc (0 : ℝ) 1, ∫ x2 in Set.Icc (0 : ℝ) 1, f ![a 0 - x0, x1, x2] := by
    intro x0
    refine integral_Icc_periodic_sub
      (f := fun t => ∫ x2 in Set.Icc (0 : ℝ) 1, f ![a 0 - x0, t, x2]) ?_ (a 1)
    intro t
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x2 _ => ?_
    have := hp ![a 0 - x0, t, x2] ![0, 1, 0]
    convert this using 2; ext i; fin_cases i <;> simp
  simp_rw [h1]
  refine integral_Icc_periodic_sub
    (f := fun t => ∫ x1 in Set.Icc (0 : ℝ) 1, ∫ x2 in Set.Icc (0 : ℝ) 1, f ![t, x1, x2]) ?_ (a 0)
  intro t
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x1 _ => ?_
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x2 _ => ?_
  have := hp ![t, x1, x2] ![1, 0, 0]
  convert this using 2; ext i; fin_cases i <;> simp

private theorem integral_Icc3_periodic_sub_real {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f)
    (hp : ∀ x (m : Fin 3 → ℤ), f (x + fun i => (m i : ℝ)) = f x) (a : Fin 3 → ℝ) :
    ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, f (a - y) =
    ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, f y := by
  have hc := integral_Icc3_periodic_sub (Complex.continuous_ofReal.comp hf)
    (fun x m => by dsimp; rw [hp x m]) a
  dsimp only [Function.comp_def] at hc
  rw [integral_complex_ofReal, integral_complex_ofReal] at hc
  exact_mod_cast hc

/-! ### Orthogonality on `[0, 1]³` and L² boundedness of `K` -/

private theorem integral_exp_int (m : ℤ) :
    ∫ t in Set.Icc (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) =
    if m = 0 then 1 else 0 := by
  rw [restrict_Icc_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  split_ifs with hm
  · subst hm; simp
  · have hne : (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hm]
    rw [integral_exp_mul_complex hne]
    simp [exp_two_pi_I_int m]

private theorem integral_exp_vec (k : Fin 3 → ℤ) :
    ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1,
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (x i : ℂ)) =
    if k = 0 then 1 else 0 := by
  have hcont : Continuous (fun x : Fin 3 → ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (x i : ℂ))) := by fun_prop
  rw [integral_Icc3_eq_iter _ hcont]
  have hsplit : ∀ x0 x1 x2 : ℝ,
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (![x0, x1, x2] i : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (k 0 : ℂ) * (x0 : ℂ)) *
      (Complex.exp (2 * Real.pi * Complex.I * (k 1 : ℂ) * (x1 : ℂ)) *
       Complex.exp (2 * Real.pi * Complex.I * (k 2 : ℂ) * (x2 : ℂ))) := by
    intro x0 x1 x2
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp [Fin.sum_univ_three]
    ring
  simp_rw [hsplit, MeasureTheory.integral_const_mul, integral_exp_int, MeasureTheory.integral_mul_const,
    integral_exp_int]
  by_cases h0 : k 0 = 0 <;> by_cases h1 : k 1 = 0 <;> by_cases h2 : k 2 = 0
  · have hk : k = 0 := by ext i; fin_cases i <;> assumption
    simp [hk]
  · have hk : k ≠ 0 := fun h => h2 (congrFun h 2)
    simp [h0, h1, h2, hk]
  · have hk : k ≠ 0 := fun h => h1 (congrFun h 1)
    simp [h0, h1, h2, hk]
  · have hk : k ≠ 0 := fun h => h1 (congrFun h 1)
    simp [h0, h1, h2, hk]
  · have hk : k ≠ 0 := fun h => h0 (congrFun h 0)
    simp [h0, h1, h2, hk]
  · have hk : k ≠ 0 := fun h => h0 (congrFun h 0)
    simp [h0, h1, h2, hk]
  · have hk : k ≠ 0 := fun h => h0 (congrFun h 0)
    simp [h0, h1, h2, hk]
  · have hk : k ≠ 0 := fun h => h0 (congrFun h 0)
    simp [h0, h1, h2, hk]

private theorem integral_poly_mul_conj (c d : (Fin 3 → ℤ) →₀ ℂ) :
    ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, poly c x * starRingEnd ℂ (poly d x) =
    ∑ k ∈ c.support, c k * starRingEnd ℂ (d k) := by
  have hterm : ∀ x : Fin 3 → ℝ, poly c x * starRingEnd ℂ (poly d x) =
      ∑ k ∈ c.support, ∑ l ∈ d.support,
        (c k * starRingEnd ℂ (d l)) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i, (((k - l) i : ℝ) : ℂ) * (x i : ℂ)) := by
    intro x
    simp only [poly, map_sum, map_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hexp : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((l i : ℝ) : ℂ) * (x i : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, ((l i : ℝ) : ℂ) * (x i : ℂ))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, map_sum, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hexp]
    calc
      c k * Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (x i : ℂ)) *
        (starRingEnd ℂ (d l) * Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, ((l i : ℝ) : ℂ) * (x i : ℂ))))
      = c k * starRingEnd ℂ (d l) *
          (Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (x i : ℂ)) *
           Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, ((l i : ℝ) : ℂ) * (x i : ℂ)))) := by ring
      _ = _ := by
        rw [← Complex.exp_add]
        congr 2
        push_cast
        simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
        ring
  simp_rw [hterm]
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [MeasureTheory.integral_finsetSum]
    · simp_rw [MeasureTheory.integral_const_mul, integral_exp_vec]
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk
        have : k - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hlk)
        simp [this]
      · intro hkn
        rw [Finsupp.notMem_support_iff.mp hkn]
        simp
    · intro l _
      exact (by fun_prop : Continuous _).continuousOn.integrableOn_compact isCompact_Icc
  · intro k _
    exact (by fun_prop : Continuous _).continuousOn.integrableOn_compact isCompact_Icc

private theorem integral_poly_K_mul_conj (c φ : (Fin 3 → ℤ) →₀ ℂ)
    (hφ : ∀ k ∈ φ.support, ∀ i, 0 ≤ k i) :
    ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, poly (K c) x * starRingEnd ℂ (poly φ x) =
    ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, poly c x * starRingEnd ℂ (poly φ x) := by
  rw [integral_poly_mul_conj, integral_poly_mul_conj]
  classical
  have hsub : (K c).support ⊆ c.support := by
    intro k hk; exact Finsupp.mem_support_iff.mpr (by
      have h := Finsupp.mem_support_iff.mp hk
      rw [K_apply] at h
      by_cases hp : ∀ i, 0 ≤ k i
      · rwa [if_pos hp] at h
      · rw [if_neg hp] at h; exact absurd rfl h)
  calc
    ∑ k ∈ (K c).support, K c k * starRingEnd ℂ (φ k)
      = ∑ k ∈ (K c).support, c k * starRingEnd ℂ (φ k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [K_apply, if_pos (K_support hk)]
    _ = ∑ k ∈ c.support, c k * starRingEnd ℂ (φ k) := by
        refine Finset.sum_subset hsub fun k hk_c hk => ?_
        by_cases hpos : ∀ i, 0 ≤ k i
        · exfalso; apply hk
          rw [Finsupp.mem_support_iff, K_apply, if_pos hpos]
          exact Finsupp.mem_support_iff.mp hk_c
        · have : φ k = 0 := by
            by_contra hne; exact hpos (hφ k (Finsupp.mem_support_iff.mpr hne))
          simp [this]

private theorem integral_poly_norm_sq (c : (Fin 3 → ℤ) →₀ ℂ) :
    ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly c x‖ ^ (2 : ℝ) = ∑ k ∈ c.support, ‖c k‖ ^ (2 : ℕ) := by
  have h := integral_poly_mul_conj c c
  have hl : ∀ x : Fin 3 → ℝ, poly c x * starRingEnd ℂ (poly c x) = ((‖poly c x‖ ^ (2 : ℝ) : ℝ) : ℂ) := by
    intro x
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hr : ∀ k : Fin 3 → ℤ, c k * starRingEnd ℂ (c k) = ((‖c k‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
    intro k
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hl, hr] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

private theorem Lp_two_K_le (c : (Fin 3 → ℤ) →₀ ℂ) :
    Lp 2 (poly (K c)) ≤ Lp 2 (poly c) := by
  unfold Lp
  refine Real.rpow_le_rpow (integral_nonneg fun x => by positivity) ?_ (by norm_num)
  rw [integral_poly_norm_sq (K c), integral_poly_norm_sq c]
  have hsub : (K c).support ⊆ c.support := by
    intro k hk; exact Finsupp.mem_support_iff.mpr (by
      have h := Finsupp.mem_support_iff.mp hk
      rw [K_apply] at h
      by_cases hp : ∀ i, 0 ≤ k i
      · rwa [if_pos hp] at h
      · rw [if_neg hp] at h; exact absurd rfl h)
  calc
    ∑ k ∈ (K c).support, ‖K c k‖ ^ (2 : ℕ) = ∑ k ∈ (K c).support, ‖c k‖ ^ (2 : ℕ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [K_apply, if_pos (K_support hk)]
    _ ≤ ∑ k ∈ c.support, ‖c k‖ ^ (2 : ℕ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

private theorem poly_eq_zero_of_Lp_eq_zero {r : ℝ} (hr : 0 < r) (c : (Fin 3 → ℤ) →₀ ℂ)
    (h : Lp r (poly c) = 0) : c = 0 := by
  have hint_nn : 0 ≤ ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly c x‖ ^ r :=
    integral_nonneg fun x => by positivity
  have hint0 : ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly c x‖ ^ r = 0 := by
    unfold Lp at h
    by_contra hne
    have hpos : 0 < ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly c x‖ ^ r :=
      lt_of_le_of_ne hint_nn (Ne.symm hne)
    exact (Real.rpow_pos_of_pos hpos (1 / r)).ne' h
  have hcont : Continuous (fun x => ‖poly c x‖ ^ r) :=
    (poly_cont c).norm.rpow_const fun _ => Or.inr hr.le
  have hint_i : Integrable (fun x => ‖poly c x‖ ^ r) (volume.restrict (Set.Icc (0 : Fin 3 → ℝ) 1)) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hae : (fun x => ‖poly c x‖ ^ r) =ᵐ[volume.restrict (Set.Icc (0 : Fin 3 → ℝ) 1)] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun x => by positivity) hint_i).mp hint0
  have hzero_on : ∀ x ∈ Set.Icc (0 : Fin 3 → ℝ) 1, poly c x = 0 := by
    let boxOpen : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) 1)
    have hbox_open : IsOpen boxOpen := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    have hbox_sub : boxOpen ⊆ Set.Icc (0 : Fin 3 → ℝ) 1 := fun y hy =>
      ⟨fun i => (hy i (Set.mem_univ i)).1.le, fun i => (hy i (Set.mem_univ i)).2.le⟩
    have hopen : ∀ x ∈ boxOpen, poly c x = 0 := by
      intro x hx
      by_contra hne
      have hpos : 0 < ‖poly c x‖ ^ r := Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) r
      let U : Set (Fin 3 → ℝ) := boxOpen ∩ {y | 0 < ‖poly c y‖ ^ r}
      have hU_open : IsOpen U := hbox_open.inter (isOpen_lt continuous_const hcont)
      have hxU : x ∈ U := ⟨hx, hpos⟩
      have hU_mpos : 0 < volume U := hU_open.measure_pos volume ⟨x, hxU⟩
      have hzero_meas : volume {y ∈ Set.Icc (0 : Fin 3 → ℝ) 1 | ‖poly c y‖ ^ r ≠ 0} = 0 := by
        have hae' : ∀ᵐ y ∂volume, y ∈ Set.Icc (0 : Fin 3 → ℝ) 1 → ‖poly c y‖ ^ r = 0 := by
          rwa [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hae
        exact measure_mono_null (s := {y ∈ Set.Icc (0 : Fin 3 → ℝ) 1 | ‖poly c y‖ ^ r ≠ 0})
          (t := {y | ¬ (y ∈ Set.Icc (0 : Fin 3 → ℝ) 1 → ‖poly c y‖ ^ r = 0)})
          (fun y hy h => hy.2 (h hy.1)) (ae_iff.mp hae')
      have hle : volume U ≤ volume {y ∈ Set.Icc (0 : Fin 3 → ℝ) 1 | ‖poly c y‖ ^ r ≠ 0} :=
        measure_mono fun y hy => ⟨hbox_sub hy.1, hy.2.ne'⟩
      exact (not_le_of_gt hU_mpos) (hle.trans_eq hzero_meas)
    intro x hx
    let y : ℕ → Fin 3 → ℝ := fun n i => (1 - 1 / ((n : ℝ) + 2)) * x i + (1 / 2) * (1 / ((n : ℝ) + 2))
    have hy_mem : ∀ n, y n ∈ boxOpen := by
      intro n i _
      have hε0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hε1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have hx0 : 0 ≤ x i := hx.1 i
      have hx1 : x i ≤ 1 := hx.2 i
      constructor <;> (dsimp [y]; nlinarith)
    have hy_tend : Filter.Tendsto y Filter.atTop (nhds x) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      have hinv : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
        refine h.congr fun n => ?_
        dsimp [Function.comp_def]; push_cast; ring
      have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const (x i)).add
        (hinv.const_mul ((1 : ℝ) / 2))
      have hlim : (1 - (0 : ℝ)) * x i + (1 / 2) * 0 = x i := by ring
      rw [hlim] at h1
      exact h1
    exact tendsto_nhds_unique (((poly_cont c).tendsto x).comp hy_tend)
      (by
        have heq : (fun n => poly c (y n)) = fun _ => (0 : ℂ) := by ext n; exact hopen (y n) (hy_mem n)
        simp [Function.comp_def, heq])
  have hnorm2 := integral_poly_norm_sq c
  have hlhs : ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly c x‖ ^ (2 : ℝ) = 0 := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0 : ℝ))
      fun x hx => by simp [hzero_on x hx]]
    simp
  rw [hlhs] at hnorm2
  ext k
  by_contra hne
  have hmem : k ∈ c.support := Finsupp.mem_support_iff.mpr hne
  have hpos : 0 < ‖c k‖ ^ (2 : ℕ) := by positivity
  have hle := Finset.single_le_sum (fun j _ => (by positivity : 0 ≤ ‖c j‖ ^ (2 : ℕ))) hmem
  linarith

/-! ### Basic `Lp` inequalities on `[0, 1]³` -/

private theorem Lp_nonneg (r : ℝ) (f : (Fin 3 → ℝ) → ℂ) : 0 ≤ Lp r f := by
  unfold Lp
  exact Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _

private theorem Lp_eq_eLpNorm_toReal {r : ℝ} (hr : 0 < r) {f : (Fin 3 → ℝ) → ℂ}
    (hf : Continuous f) :
    Lp r f = (eLpNorm f (ENNReal.ofReal r) (volume.restrict (Set.Icc (0 : Fin 3 → ℝ) 1))).toReal := by
  have hne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hnetop : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hne0 hnetop, ENNReal.toReal_ofReal hr.le]
  have hc : Continuous (fun x => ‖f x‖ ^ r) := hf.norm.rpow_const fun _ => Or.inr hr.le
  have hi : Integrable (fun x => ‖f x‖ ^ r) (volume.restrict (Set.Icc (0 : Fin 3 → ℝ) 1)) :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  have hl : ∫⁻ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖f x‖ₑ ^ r =
      ENNReal.ofReal (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖f x‖ ^ r) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => by positivity)]
    apply lintegral_congr
    intro x
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm]
  rw [hl, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]
  rfl

private theorem Lp_const {r : ℝ} (hr : 0 < r) (a : ℂ) :
    Lp r (fun _ => a) = ‖a‖ := by
  unfold Lp
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, volume_Icc3_eq_one,
    ENNReal.toReal_one, one_mul, ← Real.rpow_mul (norm_nonneg _),
    mul_one_div_cancel hr.ne', Real.rpow_one]

private theorem Lp_smul {r : ℝ} (hr : 0 < r) (a : ℂ) (f : (Fin 3 → ℝ) → ℂ) :
    Lp r (fun x => a * f x) = ‖a‖ * Lp r f := by
  unfold Lp
  simp_rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  rw [MeasureTheory.integral_const_mul,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (integral_nonneg fun _ => by positivity),
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one]

private theorem Lp_mono {r : ℝ} (hr : 0 < r) {f g : (Fin 3 → ℝ) → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ x ∈ Set.Icc (0 : Fin 3 → ℝ) 1, ‖f x‖ ≤ ‖g x‖) :
    Lp r f ≤ Lp r g := by
  unfold Lp
  refine Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) ?_ (by positivity)
  refine MeasureTheory.setIntegral_mono_on
    ((hf.norm.rpow_const fun _ => Or.inr hr.le).continuousOn.integrableOn_compact isCompact_Icc)
    ((hg.norm.rpow_const fun _ => Or.inr hr.le).continuousOn.integrableOn_compact isCompact_Icc)
    measurableSet_Icc fun x hx => ?_
  exact Real.rpow_le_rpow (norm_nonneg _) (hle x hx) hr.le

private theorem Lp_le_of_bound {r : ℝ} (hr : 0 < r) {f : (Fin 3 → ℝ) → ℂ}
    (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ x ∈ Set.Icc (0 : Fin 3 → ℝ) 1, ‖f x‖ ≤ M) :
    Lp r f ≤ M := by
  calc
    Lp r f ≤ Lp r (fun _ => (M : ℂ)) :=
      Lp_mono hr hf continuous_const fun x hx => by simpa [abs_of_nonneg hM] using hle x hx
    _ = M := by rw [Lp_const hr]; simp [abs_of_nonneg hM]

private theorem Lp_add_le {r : ℝ} (hr : 1 ≤ r) {f g : (Fin 3 → ℝ) → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Lp r (fun x => f x + g x) ≤ Lp r f + Lp r g := by
  have hr0 : 0 < r := by linarith
  have h1r : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  let μ := (volume : Measure (Fin 3 → ℝ)).restrict (Set.Icc (0 : Fin 3 → ℝ) 1)
  have hf_fin : eLpNorm f (ENNReal.ofReal r) μ ≠ ∞ := by
    have hi : IntegrableOn (fun x => ‖f x‖ ^ r) (Set.Icc (0 : Fin 3 → ℝ) 1) volume :=
      (hf.norm.rpow_const fun _ => Or.inr hr0.le).continuousOn.integrableOn_compact isCompact_Icc
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top]
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    have hl : ∫⁻ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖f x‖ₑ ^ (ENNReal.ofReal r).toReal =
        ENNReal.ofReal (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖f x‖ ^ r) := by
      rw [ENNReal.toReal_ofReal hr0.le,
        ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => by positivity)]
      exact lintegral_congr fun x => by
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le, ofReal_norm]
    rw [hl]; exact ENNReal.ofReal_ne_top
  have hg_fin : eLpNorm g (ENNReal.ofReal r) μ ≠ ∞ := by
    have hi : IntegrableOn (fun x => ‖g x‖ ^ r) (Set.Icc (0 : Fin 3 → ℝ) 1) volume :=
      (hg.norm.rpow_const fun _ => Or.inr hr0.le).continuousOn.integrableOn_compact isCompact_Icc
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top]
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    have hl : ∫⁻ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖g x‖ₑ ^ (ENNReal.ofReal r).toReal =
        ENNReal.ofReal (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖g x‖ ^ r) := by
      rw [ENNReal.toReal_ofReal hr0.le,
        ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => by positivity)]
      exact lintegral_congr fun x => by
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le, ofReal_norm]
    rw [hl]; exact ENNReal.ofReal_ne_top
  have h1 := Lp_eq_eLpNorm_toReal hr0 (hf.add hg)
  have h2 := Lp_eq_eLpNorm_toReal hr0 hf
  have h3 := Lp_eq_eLpNorm_toReal hr0 hg
  change Lp r (f + g) ≤ Lp r f + Lp r g
  rw [h1, h2, h3, ← ENNReal.toReal_add hf_fin hg_fin]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf_fin, hg_fin⟩)
    (eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable h1r)

private theorem Lp_sub_le {r : ℝ} (hr : 1 ≤ r) {f g : (Fin 3 → ℝ) → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Lp r (fun x => f x - g x) ≤ Lp r f + Lp r g := by
  have heq : (fun x => f x - g x) = (fun x => f x + (-1 : ℂ) * g x) := by ext x; ring
  rw [heq]
  calc
    Lp r (fun x => f x + (-1 : ℂ) * g x) ≤ Lp r f + Lp r (fun x => (-1 : ℂ) * g x) :=
      Lp_add_le hr hf (continuous_const.mul hg)
    _ = Lp r f + Lp r g := by rw [Lp_smul (by linarith) (-1 : ℂ) g]; simp

private theorem Lp_neg {r : ℝ} (hr : 0 < r) (f : (Fin 3 → ℝ) → ℂ) :
    Lp r (fun x => -f x) = Lp r f := by
  have : (fun x => -f x) = (fun x => (-1 : ℂ) * f x) := by ext x; ring
  rw [this, Lp_smul hr]; simp

private theorem norm_integral_mul_le_Lp {r s : ℝ} (hr : 1 < r) (hs : 1 < s)
    (hrs : 1 / r + 1 / s = 1) {f g : (Fin 3 → ℝ) → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    ‖∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * g x‖ ≤ Lp r f * Lp s g := by
  calc
    ‖∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * g x‖
      ≤ ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖f x * g x‖ := MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖f x‖ * ‖g x‖ := by simp_rw [norm_mul]
    _ ≤ (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖f x‖ ^ r) ^ (1 / r) *
        (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖g x‖ ^ s) ^ (1 / s) :=
      holder_integral_le hr hs hrs isCompact_Icc hf.norm hg.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

private theorem Lp_le_Lp_of_le {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    {f : (Fin 3 → ℝ) → ℂ} (hf : Continuous f) :
    Lp r f ≤ Lp s f := by
  rcases hrs.eq_or_lt with rfl | hlt
  · exact le_refl _
  · have hs : 0 < s := hr.trans hlt
    have hsr : 1 < s / r := (one_lt_div hr).mpr hlt
    let t := (s / r) / (s / r - 1)
    have ht : 1 < t := by
      dsimp [t]; rw [one_lt_div (by linarith)]; linarith
    have hconj : 1 / (s / r) + 1 / t = 1 := by dsimp [t]; field_simp; ring
    have hh := holder_integral_le hsr ht hconj (μ := volume) (S := Set.Icc (0 : Fin 3 → ℝ) 1)
      isCompact_Icc (f := fun x => ‖f x‖ ^ r) (g := fun _ => (1 : ℝ))
      (hf.norm.rpow_const fun _ => Or.inr hr.le) continuous_const
      (fun _ => by positivity) (fun _ => by norm_num)
    have h1 : ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, (1 : ℝ) ^ t = 1 := by
      simp [Measure.real, volume_Icc3_eq_one]
    have h2 : ∀ x, (‖f x‖ ^ r) ^ (s / r) = ‖f x‖ ^ s := by
      intro x; rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hr.ne']
    simp_rw [mul_one, h2] at hh
    rw [h1, Real.one_rpow, mul_one] at hh
    have hp := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hh (by positivity : 0 ≤ 1 / r)
    rw [← Real.rpow_mul (integral_nonneg fun _ => by positivity)] at hp
    have hexp : 1 / (s / r) * (1 / r) = 1 / s := by field_simp
    rw [hexp] at hp
    exact hp

private theorem Lp_conj (r : ℝ) (f : (Fin 3 → ℝ) → ℂ) :
    Lp r (fun x => starRingEnd ℂ (f x)) = Lp r f := by
  unfold Lp; simp_rw [Complex.norm_conj]

/-! ### 1D and 3D Fejér kernel approximation on `𝕋³` -/

private theorem fejer1_eq_norm_sq (N : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      ((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
    ((‖∑ j ∈ Finset.range (N + 1),
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ))‖ ^ (2 : ℕ) /
        ((N : ℝ) + 1) : ℝ) : ℂ) := by
  have hN1 : ((N : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero N)
  have hprod : ((‖∑ j ∈ Finset.range (N + 1),
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ))‖ ^ (2 : ℕ) : ℝ) : ℂ) =
      ∑ j ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        Complex.exp (2 * Real.pi * Complex.I * ((j : ℤ) - (l : ℤ) : ℂ) * (t : ℂ)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul, Finset.sum_congr rfl]
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    push_cast
    ring
  have hcount : ∑ j ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
      Complex.exp (2 * Real.pi * Complex.I * ((j : ℤ) - (l : ℤ) : ℂ) * (t : ℂ)) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (((N + 1 - k.natAbs : ℕ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) := by
    rw [← Finset.sum_product']
    have hmaps : ∀ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Icc (-(N : ℤ)) N := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hcongr : ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k),
        Complex.exp (2 * Real.pi * Complex.I * ((p.1 : ℤ) - (p.2 : ℤ) : ℂ) * (t : ℂ)) =
        ∑ _p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
          (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k),
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_filter] at hp
      have : ((p.1 : ℤ) - (p.2 : ℤ) : ℂ) = (k : ℂ) := by exact_mod_cast hp.2
      rw [this]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [Finset.mem_Icc] at hk
    have hcard : ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k)).card = (Finset.range (N + 1 - k.natAbs)).card := by
      by_cases hk0 : 0 ≤ k
      · refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
          omega
        · intro p1 hp1 p2 hp2 heq
          simp only [Finset.mem_filter] at hp1 hp2
          ext <;> omega
        · intro l hl
          simp only [Finset.mem_range] at hl
          refine ⟨(l + k.natAbs, l), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
      · refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
          omega
        · intro p1 hp1 p2 hp2 heq
          simp only [Finset.mem_filter] at hp1 hp2
          ext <;> omega
        · intro j hj
          simp only [Finset.mem_range] at hj
          refine ⟨(j, j + k.natAbs), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
    rw [hcard, Finset.card_range]
  have hcast : ((‖∑ j ∈ Finset.range (N + 1),
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ))‖ ^ (2 : ℕ) /
      ((N : ℝ) + 1) : ℝ) : ℂ) =
      ((‖∑ j ∈ Finset.range (N + 1),
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ))‖ ^ (2 : ℕ) : ℝ) : ℂ) /
      ((N : ℝ) + 1 : ℂ) := by push_cast; rfl
  rw [hcast, hprod, hcount, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k.natAbs ≤ N := by
    rw [Finset.mem_Icc] at hk; omega
  have hcoef : (((N + 1 - k.natAbs : ℕ) : ℂ)) / ((N : ℝ) + 1 : ℂ) =
      ((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) := by
    have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [habs]
    have hsub : ((N + 1 - k.natAbs : ℕ) : ℝ) = (N : ℝ) + 1 - (k.natAbs : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hNpos : (N : ℝ) + 1 ≠ 0 := by positivity
    have hr : ((N + 1 - k.natAbs : ℕ) : ℝ) / ((N : ℝ) + 1) = 1 - (k.natAbs : ℝ) / ((N : ℝ) + 1) := by
      rw [hsub]; field_simp
    exact_mod_cast hr
  rw [mul_div_right_comm, hcoef]

private theorem fejer1_tail_bound (N : ℕ) {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (ht1 : δ ≤ t) (ht2 : t ≤ 1 - δ) :
    ‖∑ j ∈ Finset.range (N + 1),
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ))‖ ^ (2 : ℕ) / ((N : ℝ) + 1) ≤
    1 / (4 * δ ^ (2 : ℕ) * ((N : ℝ) + 1)) := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
  have hgeom : (z - 1) * ∑ j ∈ Finset.range (N + 1), z ^ j = z ^ (N + 1) - 1 := by
    have := mul_geom_sum z (N + 1)
    simpa [mul_comm] using this
  have hz_sum : ∑ j ∈ Finset.range (N + 1),
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ)) =
      ∑ j ∈ Finset.range (N + 1), z ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  have hz_norm : ‖z‖ = 1 := by
    dsimp [z]
    rw [show (2 : ℂ) * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnum : ‖z ^ (N + 1) - 1‖ ≤ 2 := by
    calc
      ‖z ^ (N + 1) - 1‖ ≤ ‖z ^ (N + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, hz_norm, one_pow, norm_one]
      _ = 2 := by norm_num
  have hden : 4 * δ ≤ ‖z - 1‖ := by
    have hz_eq : ‖z - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
      have hfac : z - 1 = Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
          (2 * Complex.I * ((Real.sin (Real.pi * t) : ℝ) : ℂ)) := by
        dsimp [z]
        rw [Complex.ofReal_sin, Complex.sin]
        have h1 : Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
            Complex.exp (↑(Real.pi * t) * Complex.I) =
            Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have h2 : Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
            Complex.exp (-(↑(Real.pi * t) * Complex.I)) = 1 := by
          rw [← Complex.exp_add]
          convert Complex.exp_zero using 2; push_cast; ring
        calc
          Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1
            = Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
              (Complex.exp (↑(Real.pi * t) * Complex.I) - Complex.exp (-(↑(Real.pi * t) * Complex.I))) := by
              rw [mul_sub, h1, h2]
          _ = Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
              (2 * Complex.I * ((Complex.exp (-(↑(Real.pi * t) * Complex.I)) -
                Complex.exp (↑(Real.pi * t) * Complex.I)) * Complex.I / 2)) := by
              congr 1; ring_nf; rw [Complex.I_sq]; ring
          _ = _ := by
              congr 2; push_cast; ring
      rw [hfac, norm_mul,
        show (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
        show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
    rw [hz_eq]
    have hsin : 2 * δ ≤ Real.sin (Real.pi * t) := by
      by_cases hhalf : t ≤ 1 / 2
      · have h1 : 2 * t ≤ Real.sin (Real.pi * t) := by
          have := Real.mul_le_sin (show 0 ≤ Real.pi * t by nlinarith [Real.pi_pos])
            (show Real.pi * t ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
          have hpi : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp [Real.pi_ne_zero]
          linarith
        linarith
      · have hsym : Real.sin (Real.pi * t) = Real.sin (Real.pi * (1 - t)) := by
          rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub]
        rw [hsym]
        have := Real.mul_le_sin (show 0 ≤ Real.pi * (1 - t) by nlinarith [Real.pi_pos])
          (show Real.pi * (1 - t) ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
        have hpi : 2 / Real.pi * (Real.pi * (1 - t)) = 2 * (1 - t) := by field_simp [Real.pi_ne_zero]
        linarith
    have hsin_abs : Real.sin (Real.pi * t) ≤ |Real.sin (Real.pi * t)| := le_abs_self _
    linarith
  have hmul : 4 * δ * ‖∑ j ∈ Finset.range (N + 1), z ^ j‖ ≤ 2 := by
    calc
      4 * δ * ‖∑ j ∈ Finset.range (N + 1), z ^ j‖
        ≤ ‖z - 1‖ * ‖∑ j ∈ Finset.range (N + 1), z ^ j‖ :=
          mul_le_mul_of_nonneg_right hden (norm_nonneg _)
      _ = ‖(z - 1) * ∑ j ∈ Finset.range (N + 1), z ^ j‖ := (norm_mul _ _).symm
      _ = ‖z ^ (N + 1) - 1‖ := by rw [hgeom]
      _ ≤ 2 := hnum
  have hS : ‖∑ j ∈ Finset.range (N + 1), z ^ j‖ ≤ 1 / (2 * δ) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * δ)]; linarith
  rw [hz_sum]
  have hsq : ‖∑ j ∈ Finset.range (N + 1), z ^ j‖ ^ (2 : ℕ) ≤ 1 / (4 * δ ^ (2 : ℕ)) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hS 2
    rw [one_div, inv_pow, mul_pow, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num, ← one_div] at h
    exact h
  have hdiv := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ (N : ℝ) + 1)
  rw [div_div] at hdiv
  exact hdiv

private theorem fejer_approx {f : (Fin 3 → ℝ) → ℂ} (hf : Continuous f)
    (hp : ∀ x (m : Fin 3 → ℤ), f (x + fun i => (m i : ℝ)) = f x)
    {η : ℝ} (hη : 0 < η) :
    ∃ v : (Fin 3 → ℤ) →₀ ℂ,
      (∀ x : Fin 3 → ℝ, ‖f x - poly v x‖ ≤ η) ∧
      ((∀ x, (f x).im = 0) → ∀ x, (poly v x).im = 0) ∧
      ((∀ x, 0 ≤ (f x).re) → ∀ x, 0 ≤ (poly v x).re) ∧
      ((∀ x, (f x).re ≤ 1) → ∀ x, (poly v x).re ≤ 1) ∧
      (∀ r : ℝ, 1 ≤ r → Lp r (poly v) ≤ Lp r f) := by
  have huc : UniformContinuousOn f (Set.Icc (-1 : Fin 3 → ℝ) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 2) (by linarith)
  let δ := min (δ0 / 2) (1 / 4 : ℝ)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_lt : δ < δ0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_half : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨M, hM_nn, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Fin 3 → ℝ, ‖f x‖ ≤ M := by
    obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn (s := Set.Icc (0 : Fin 3 → ℝ) 1))
    refine ⟨max M0 0, le_max_right _ _, fun x => ?_⟩
    let m : Fin 3 → ℤ := fun i => ⌊x i⌋
    have hshift : f x = f (x - fun i => (m i : ℝ)) := by
      have := hp (x - fun i => (m i : ℝ)) m
      rw [show (x - fun i => (m i : ℝ)) + (fun i => (m i : ℝ)) = x by abel] at this
      exact this
    rw [hshift]
    have hmem : x - (fun i => (m i : ℝ)) ∈ Set.Icc (0 : Fin 3 → ℝ) 1 := by
      constructor
      · intro i; show 0 ≤ x i - (⌊x i⌋ : ℝ); linarith [Int.floor_le (x i)]
      · intro i; show x i - (⌊x i⌋ : ℝ) ≤ 1; linarith [Int.lt_floor_add_one (x i)]
    exact (hM0 _ hmem).trans (le_max_left _ _)
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * M / (η * δ ^ (2 : ℕ)))
  let F1 : ℝ → ℝ := fun t =>
    ‖∑ j ∈ Finset.range (N + 1),
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ))‖ ^ (2 : ℕ) / ((N : ℝ) + 1)
  let F3 : (Fin 3 → ℝ) → ℝ := fun y => F1 (y 0) * F1 (y 1) * F1 (y 2)
  have hF1_cont : Continuous F1 := by dsimp [F1]; fun_prop
  have hF3_cont : Continuous F3 := by dsimp [F3]; fun_prop
  have hF1_nn : ∀ t, 0 ≤ F1 t := fun t => by dsimp [F1]; positivity
  have hF3_nn : ∀ y, 0 ≤ F3 y := fun y => mul_nonneg (mul_nonneg (hF1_nn _) (hF1_nn _)) (hF1_nn _)
  have hF1_int : ∫ t in Set.Icc (0 : ℝ) 1, F1 t = 1 := by
    have hc : ∫ t in Set.Icc (0 : ℝ) 1, (F1 t : ℂ) = 1 := by
      have heq : ∀ t, (F1 t : ℂ) = ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          ((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) :=
        fun t => (fejer1_eq_norm_sq N t).symm
      simp_rw [heq]
      rw [MeasureTheory.integral_finsetSum]
      · simp_rw [MeasureTheory.integral_const_mul, integral_exp_int]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk; simp [hk]
        · intro h0; exfalso; exact h0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · intro k _
        exact (by fun_prop : Continuous _).continuousOn.integrableOn_compact isCompact_Icc
    rw [integral_complex_ofReal] at hc
    exact_mod_cast hc
  have hF3_int : ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, F3 y = 1 := by
    rw [integral_Icc3_eq_iter_real F3 hF3_cont]
    have hsimp : ∀ x0 x1 x2 : ℝ, F3 ![x0, x1, x2] = (F1 x0 * F1 x1) * F1 x2 := fun _ _ _ => rfl
    simp_rw [hsimp, MeasureTheory.integral_const_mul, hF1_int, mul_one]
    simp_rw [MeasureTheory.integral_const_mul, hF1_int, mul_one]
    exact hF1_int
  let box : Finset (Fin 3 → ℤ) :=
    Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) N)
  let wt : (Fin 3 → ℤ) → ℂ := fun k =>
    ∏ i : Fin 3, ((1 - |(k i : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ)
  let v : (Fin 3 → ℤ) →₀ ℂ :=
    ∑ k ∈ box, Finsupp.single k (wt k * ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1,
      f y * Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (y i : ℂ))))
  have hpoly_eq : ∀ x : Fin 3 → ℝ, poly v x =
      ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, (F3 y : ℂ) * f (x - y) := by
    intro x
    have hv_supp : v.support ⊆ box := by
      intro k hk
      by_contra hnb
      have : v k = 0 := by
        dsimp [v]
        rw [Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun l hl => by
          rw [Finsupp.single_apply, if_neg (fun h : l = k => hnb (h ▸ hl))]
      exact Finsupp.mem_support_iff.mp hk this
    rw [poly_eq_sum_superset v box hv_supp]
    have hv_apply : ∀ k ∈ box, v k = wt k * ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1,
        f y * Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (y i : ℂ))) := by
      intro k hk
      dsimp [v]
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; rw [Finsupp.single_apply, if_neg hlk]
      · intro hkn; exact absurd hk hkn
    have hstep1 : ∑ k ∈ box, v k * Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (x i : ℂ)) =
        ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, (F3 (x - y) : ℂ) * f y := by
      have hcongr : ∑ k ∈ box, v k * Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (x i : ℂ)) =
          ∑ k ∈ box, ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1,
            wt k * Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * ((x i - y i : ℝ) : ℂ)) * f y := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hv_apply k hk]
        calc
          wt k * (∫ y in Set.Icc (0 : Fin 3 → ℝ) 1,
              f y * Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (y i : ℂ)))) *
              Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (x i : ℂ))
          = (wt k * Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (x i : ℂ))) *
              ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1,
                f y * Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (y i : ℂ))) := by ring
          _ = ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1,
              wt k * Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (x i : ℂ)) *
                (f y * Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (y i : ℂ)))) :=
            (MeasureTheory.integral_const_mul _ _).symm
          _ = _ := by
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
            have hexp : Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (x i : ℂ)) *
                Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (y i : ℂ))) =
                Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * ((x i - y i : ℝ) : ℂ)) := by
              rw [← Complex.exp_add]; congr 1; push_cast
              simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
            calc
              wt k * Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (x i : ℂ)) *
                  (f y * Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (y i : ℂ))))
              = wt k * (Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (x i : ℂ)) *
                  Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * (y i : ℂ)))) * f y := by ring
              _ = _ := by rw [hexp]
      rw [hcongr, ← MeasureTheory.integral_finsetSum]
      · refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
        rw [← Finset.sum_mul]
        congr 1
        have hfact : ∀ i : Fin 3, (F1 (x i - y i) : ℂ) =
            ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
              ((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((x i - y i : ℝ) : ℂ)) :=
          fun i => (fejer1_eq_norm_sq N (x i - y i)).symm
        have hsum_eq : (F1 (x 0 - y 0) : ℂ) * (F1 (x 1 - y 1) : ℂ) * (F1 (x 2 - y 2) : ℂ) =
            ∑ k ∈ box, wt k * Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * ((x i - y i : ℝ) : ℂ)) := by
          rw [hfact 0, hfact 1, hfact 2]
          have htri : ∀ (s : Finset ℤ) (a b c : ℤ → ℂ),
              (∑ k0 ∈ s, a k0) * (∑ k1 ∈ s, b k1) * (∑ k2 ∈ s, c k2) =
              ∑ k0 ∈ s, ∑ k1 ∈ s, ∑ k2 ∈ s, a k0 * b k1 * c k2 := by
            intro s a b c
            rw [mul_assoc, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k0 _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k1 _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k2 _ => by ring
          rw [htri]
          have heq_sum : ∑ k ∈ box, wt k * Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((k i : ℝ) : ℂ) * ((x i - y i : ℝ) : ℂ)) =
              ∑ k0 ∈ Finset.Icc (-(N : ℤ)) N, ∑ k1 ∈ Finset.Icc (-(N : ℤ)) N, ∑ k2 ∈ Finset.Icc (-(N : ℤ)) N,
                wt ![k0, k1, k2] * Complex.exp (2 * Real.pi * Complex.I * ∑ i, ((![k0, k1, k2] i : ℝ) : ℂ) * ((x i - y i : ℝ) : ℂ)) := by
            rw [← Finset.sum_product', ← Finset.sum_product']
            refine Finset.sum_bij (fun k _ => ((k 0, k 1), k 2)) ?_ ?_ ?_ ?_
            · intro k hk
              simp only [box, Fintype.mem_piFinset] at hk
              simp only [Finset.mem_product]
              exact ⟨⟨hk 0, hk 1⟩, hk 2⟩
            · intro k1 _ k2 _ heq
              simp only [Prod.mk.injEq] at heq
              ext i; fin_cases i
              · exact heq.1.1
              · exact heq.1.2
              · exact heq.2
            · intro ⟨⟨k0, k1⟩, k2⟩ hp
              simp only [Finset.mem_product] at hp
              refine ⟨![k0, k1, k2], ?_, rfl⟩
              simp only [box, Fintype.mem_piFinset]
              intro i; fin_cases i
              · exact hp.1.1
              · exact hp.1.2
              · exact hp.2
            · intro k _
              congr 1
          rw [heq_sum]
          refine Finset.sum_congr rfl fun k0 _ => Finset.sum_congr rfl fun k1 _ =>
            Finset.sum_congr rfl fun k2 _ => ?_
          dsimp [wt]
          rw [Fin.prod_univ_three, Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons]
          rw [mul_add, mul_add, Complex.exp_add, Complex.exp_add]
          push_cast; ring
        have hF3_cast : (F3 (x - y) : ℂ) = (F1 (x 0 - y 0) : ℂ) * (F1 (x 1 - y 1) : ℂ) * (F1 (x 2 - y 2) : ℂ) := by
          dsimp only [F3]; push_cast; rfl
        rw [hF3_cast, hsum_eq]
      · intro k _
        exact (by fun_prop : Continuous _).continuousOn.integrableOn_compact isCompact_Icc
    rw [hstep1]
    have hF3_per : ∀ z (m : Fin 3 → ℤ), F3 (z + fun i => (m i : ℝ)) = F3 z := by
      have hF1_per : ∀ t (m : ℤ), F1 (t + (m : ℝ)) = F1 t := by
        intro t m
        dsimp [F1]; congr 3
        refine Finset.sum_congr rfl fun j _ => ?_
        have : (2 : ℂ) * Real.pi * Complex.I * (j : ℂ) * ((t + (m : ℝ) : ℝ) : ℂ) =
            2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ) +
            2 * Real.pi * Complex.I * (((j : ℤ) * m : ℤ) : ℂ) := by push_cast; ring
        rw [this, Complex.exp_add, exp_two_pi_I_int, mul_one]
      intro z m; dsimp [F3]
      rw [hF1_per, hF1_per, hF1_per]
    have hper_prod : ∀ z (m : Fin 3 → ℤ), (F3 z : ℂ) * f (x - z) =
        (F3 (z + fun i => (m i : ℝ)) : ℂ) * f (x - (z + fun i => (m i : ℝ))) := by
      intro z m
      rw [hF3_per z m]
      congr 1
      have := hp (x - (z + fun i => (m i : ℝ))) m
      rw [show (x - (z + fun i => (m i : ℝ))) + (fun i => (m i : ℝ)) = x - z by abel] at this
      exact this
    have := integral_Icc3_periodic_sub
      (f := fun y => (F3 y : ℂ) * f (x - y))
      ((Complex.continuous_ofReal.comp hF3_cont).mul (hf.comp (continuous_const.sub continuous_id)))
      (fun z m => (hper_prod z m).symm) x
    have hsimp : (fun y => (F3 (x - y) : ℂ) * f (x - (x - y))) = fun y => (F3 (x - y) : ℂ) * f y := by
      ext y; simp [sub_sub_cancel]
    rw [hsimp] at this
    exact this
  refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
  · -- uniform error <= eta
    intro x
    have hdiff : f x - poly v x = ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, (F3 y : ℂ) * (f x - f (x - y)) := by
      rw [hpoly_eq x]
      have h1 : f x = ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, (F3 y : ℂ) * f x := by
        rw [MeasureTheory.integral_mul_const, integral_complex_ofReal, hF3_int]; simp
      conv_lhs => rw [h1]
      have hi1 : IntegrableOn (fun y => (F3 y : ℂ) * f x) (Set.Icc (0 : Fin 3 → ℝ) 1) :=
        ((Complex.continuous_ofReal.comp hF3_cont).mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
      have hi2 : IntegrableOn (fun y => (F3 y : ℂ) * f (x - y)) (Set.Icc (0 : Fin 3 → ℝ) 1) :=
        ((Complex.continuous_ofReal.comp hF3_cont).mul (hf.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
      rw [← MeasureTheory.integral_sub hi1 hi2]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ => by ring
    rw [hdiff]
    have hbd_int : ‖∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, (F3 y : ℂ) * (f x - f (x - y))‖ ≤
        ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, F3 y * ‖f x - f (x - y)‖ := by
      calc
        ‖∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, (F3 y : ℂ) * (f x - f (x - y))‖
          ≤ ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, ‖(F3 y : ℂ) * (f x - f (x - y))‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ = _ := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hF3_nn y)]
    refine hbd_int.trans ?_
    let Sgood : Set (Fin 3 → ℝ) := {y ∈ Set.Icc (0 : Fin 3 → ℝ) 1 | ∀ i, y i ≤ δ ∨ 1 - δ ≤ y i}
    let Sbad : Set (Fin 3 → ℝ) := Set.Icc (0 : Fin 3 → ℝ) 1 \ Sgood
    have hnear : ∀ y ∈ Sgood, ‖f x - f (x - y)‖ ≤ η / 2 := by
      intro y hy
      let x0 : Fin 3 → ℝ := fun i => x i - (⌊x i⌋ : ℝ)
      let y0 : Fin 3 → ℝ := fun i => if y i ≤ δ then y i else y i - 1
      have hfx : f x = f x0 := by
        have := hp x0 (fun i => ⌊x i⌋)
        rw [show x0 + (fun i => (⌊x i⌋ : ℝ)) = x by
          ext i; dsimp [x0]; linarith [Int.fract_add_floor (x i)]] at this
        exact this
      have hfxy : f (x - y) = f (x0 - y0) := by
        let m : Fin 3 → ℤ := fun i => ⌊x i⌋ - (if y i ≤ δ then 0 else 1)
        have := hp (x0 - y0) m
        rw [show (x0 - y0) + (fun i => (m i : ℝ)) = x - y by
          ext i; dsimp [x0, y0, m]; split_ifs <;> push_cast <;> linarith [Int.fract_add_floor (x i)]] at this
        exact this
      rw [hfx, hfxy]
      have hx0 : x0 ∈ Set.Icc (-1 : Fin 3 → ℝ) 2 := by
        constructor
        · intro i; show (-1 : ℝ) ≤ x i - (⌊x i⌋ : ℝ); linarith [Int.floor_le (x i)]
        · intro i; show x i - (⌊x i⌋ : ℝ) ≤ 2; linarith [Int.lt_floor_add_one (x i)]
      have hy0_bd : ∀ i : Fin 3, |y0 i| ≤ δ := by
        intro i; dsimp [y0]; split_ifs with h
        · rw [abs_of_nonneg (hy.1.1 i)]; exact h
        · rcases hy.2 i with h1 | h2
          · exact absurd h1 h
          · rw [abs_le]; constructor
            · linarith
            · have hyi : y i ≤ 1 := hy.1.2 i
              linarith [hδ_pos]
      have hxy0 : x0 - y0 ∈ Set.Icc (-1 : Fin 3 → ℝ) 2 := by
        constructor
        · intro i
          have hfl := Int.floor_le (x i)
          have hfu := Int.lt_floor_add_one (x i)
          have hbi := (abs_le.mp (hy0_bd i)).2
          show (-1 : ℝ) ≤ x i - (⌊x i⌋ : ℝ) - y0 i
          linarith
        · intro i
          have hfu := Int.lt_floor_add_one (x i)
          have hbi := (abs_le.mp (hy0_bd i)).1
          show x i - (⌊x i⌋ : ℝ) - y0 i ≤ 2
          linarith
      have hdist : dist x0 (x0 - y0) < δ0 := by
        rw [dist_pi_lt_iff hδ0_pos]
        intro i
        rw [Real.dist_eq, show x0 i - (x0 - y0) i = y0 i by simp]
        exact lt_of_le_of_lt (hy0_bd i) hδ_lt
      simpa [dist_eq_norm] using (hδ0 x0 hx0 (x0 - y0) hxy0 hdist).le
    have hF3_bad_int : ∫ y in Sbad, F3 y ≤ 3 / (4 * δ ^ (2 : ℕ) * ((N : ℝ) + 1)) := by
      let B : Fin 3 → Set (Fin 3 → ℝ) := fun i =>
        {y ∈ Set.Icc (0 : Fin 3 → ℝ) 1 | δ ≤ y i ∧ y i ≤ 1 - δ}
      have hB0 : B 0 = Set.univ.pi ![Set.Icc δ (1 - δ), Set.Icc 0 1, Set.Icc 0 1] := by
        ext y; constructor
        · rintro ⟨⟨hl, hu⟩, hd1, hd2⟩ i _; fin_cases i
          · exact ⟨hd1, hd2⟩
          · exact ⟨hl 1, hu 1⟩
          · exact ⟨hl 2, hu 2⟩
        · intro h
          refine ⟨⟨fun i => ?_, fun i => ?_⟩, (h 0 (Set.mem_univ 0)).1, (h 0 (Set.mem_univ 0)).2⟩
          · fin_cases i
            · exact le_trans hδ_pos.le (h 0 (Set.mem_univ 0)).1
            · exact (h 1 (Set.mem_univ 1)).1
            · exact (h 2 (Set.mem_univ 2)).1
          · fin_cases i
            · exact le_trans (h 0 (Set.mem_univ 0)).2 (sub_le_self 1 hδ_pos.le)
            · exact (h 1 (Set.mem_univ 1)).2
            · exact (h 2 (Set.mem_univ 2)).2
      have hB1 : B 1 = Set.univ.pi ![Set.Icc 0 1, Set.Icc δ (1 - δ), Set.Icc 0 1] := by
        ext y; constructor
        · rintro ⟨⟨hl, hu⟩, hd1, hd2⟩ i _; fin_cases i
          · exact ⟨hl 0, hu 0⟩
          · exact ⟨hd1, hd2⟩
          · exact ⟨hl 2, hu 2⟩
        · intro h
          refine ⟨⟨fun i => ?_, fun i => ?_⟩, (h 1 (Set.mem_univ 1)).1, (h 1 (Set.mem_univ 1)).2⟩
          · fin_cases i
            · exact (h 0 (Set.mem_univ 0)).1
            · exact le_trans hδ_pos.le (h 1 (Set.mem_univ 1)).1
            · exact (h 2 (Set.mem_univ 2)).1
          · fin_cases i
            · exact (h 0 (Set.mem_univ 0)).2
            · exact le_trans (h 1 (Set.mem_univ 1)).2 (sub_le_self 1 hδ_pos.le)
            · exact (h 2 (Set.mem_univ 2)).2
      have hB2 : B 2 = Set.univ.pi ![Set.Icc 0 1, Set.Icc 0 1, Set.Icc δ (1 - δ)] := by
        ext y; constructor
        · rintro ⟨⟨hl, hu⟩, hd1, hd2⟩ i _; fin_cases i
          · exact ⟨hl 0, hu 0⟩
          · exact ⟨hl 1, hu 1⟩
          · exact ⟨hd1, hd2⟩
        · intro h
          refine ⟨⟨fun i => ?_, fun i => ?_⟩, (h 2 (Set.mem_univ 2)).1, (h 2 (Set.mem_univ 2)).2⟩
          · fin_cases i
            · exact (h 0 (Set.mem_univ 0)).1
            · exact (h 1 (Set.mem_univ 1)).1
            · exact le_trans hδ_pos.le (h 2 (Set.mem_univ 2)).1
          · fin_cases i
            · exact (h 0 (Set.mem_univ 0)).2
            · exact (h 1 (Set.mem_univ 1)).2
            · exact le_trans (h 2 (Set.mem_univ 2)).2 (sub_le_self 1 hδ_pos.le)
      have hF1_tail_int : ∫ t in Set.Icc δ (1 - δ), F1 t ≤ 1 / (4 * δ ^ (2 : ℕ) * ((N : ℝ) + 1)) := by
        calc
          ∫ t in Set.Icc δ (1 - δ), F1 t
            ≤ ∫ _t in Set.Icc δ (1 - δ), 1 / (4 * δ ^ (2 : ℕ) * ((N : ℝ) + 1)) :=
              MeasureTheory.setIntegral_mono_on
                (hF1_cont.continuousOn.integrableOn_compact isCompact_Icc)
                (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
                measurableSet_Icc fun t ht => fejer1_tail_bound N hδ_pos hδ_half ht.1 ht.2
          _ ≤ ∫ _t in Set.Icc (0 : ℝ) 1, 1 / (4 * δ ^ (2 : ℕ) * ((N : ℝ) + 1)) :=
              MeasureTheory.setIntegral_mono_set
                (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
                (Filter.Eventually.of_forall fun _ => by positivity)
                (Filter.Eventually.of_forall fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          _ = 1 / (4 * δ ^ (2 : ℕ) * ((N : ℝ) + 1)) := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
              norm_num
      have hBi : ∀ i : Fin 3, ∫ y in B i, F3 y ≤ 1 / (4 * δ ^ (2 : ℕ) * ((N : ℝ) + 1)) := by
        have hbox : ∀ s0 s1 s2 : Set ℝ, IsCompact s0 → IsCompact s1 → IsCompact s2 →
            ∫ y in Set.univ.pi ![s0, s1, s2], F3 y =
            (∫ t in s0, F1 t) * (∫ t in s1, F1 t) * (∫ t in s2, F1 t) := by
          intro s0 s1 s2 hs0 hs1 hs2
          have hc := integral_box3_eq_iter s0 s1 s2 hs0 hs1 hs2 (fun y => (F3 y : ℂ))
            (Complex.continuous_ofReal.comp hF3_cont)
          simp only [F3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons] at hc
          simp_rw [integral_complex_ofReal] at hc
          have hr : ∫ y in Set.univ.pi ![s0, s1, s2], F3 y =
              ∫ x0 in s0, ∫ x1 in s1, ∫ x2 in s2, F1 x0 * F1 x1 * F1 x2 := by
            exact_mod_cast hc
          rw [hr]
          simp_rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
          simp_rw [MeasureTheory.integral_const_mul]
          rw [MeasureTheory.integral_mul_const]
        intro i
        fin_cases i
        · change ∫ y in B 0, F3 y ≤ _; rw [hB0, hbox _ _ _ isCompact_Icc isCompact_Icc isCompact_Icc, hF1_int, mul_one, mul_one]
          exact hF1_tail_int
        · change ∫ y in B 1, F3 y ≤ _; rw [hB1, hbox _ _ _ isCompact_Icc isCompact_Icc isCompact_Icc, hF1_int, one_mul, mul_one]
          exact hF1_tail_int
        · change ∫ y in B 2, F3 y ≤ _; rw [hB2, hbox _ _ _ isCompact_Icc isCompact_Icc isCompact_Icc, hF1_int, one_mul, one_mul]
          exact hF1_tail_int
      have hsub : Sbad ⊆ B 0 ∪ B 1 ∪ B 2 := by
        intro y hy
        have hnot : ¬ ∀ i, y i ≤ δ ∨ 1 - δ ≤ y i := fun h => hy.2 ⟨hy.1, h⟩
        push Not at hnot
        obtain ⟨i, hi1, hi2⟩ := hnot
        fin_cases i
        · exact Or.inl (Or.inl ⟨hy.1, hi1.le, hi2.le⟩)
        · exact Or.inl (Or.inr ⟨hy.1, hi1.le, hi2.le⟩)
        · exact Or.inr ⟨hy.1, hi1.le, hi2.le⟩
      have hBi_m : ∀ i : Fin 3, MeasurableSet (B i) := fun i =>
        measurableSet_Icc.inter ((measurableSet_le measurable_const (measurable_pi_apply i)).inter
          (measurableSet_le (measurable_pi_apply i) measurable_const))
      have hBi_i : ∀ i : Fin 3, IntegrableOn F3 (B i) := fun i =>
        hF3_cont.continuousOn.integrableOn_compact (isCompact_Icc.of_isClosed_subset
          (isClosed_Icc.inter ((isClosed_le continuous_const (continuous_apply i)).inter
            (isClosed_le (continuous_apply i) continuous_const))) (fun _ hy => hy.1))
      calc
        ∫ y in Sbad, F3 y ≤ ∫ y in B 0 ∪ B 1 ∪ B 2, F3 y :=
          MeasureTheory.setIntegral_mono_set ((hBi_i 0).union (hBi_i 1) |>.union (hBi_i 2))
            (Filter.Eventually.of_forall hF3_nn) (Filter.Eventually.of_forall hsub)
        _ ≤ (∫ y in B 0 ∪ B 1, F3 y) + (∫ y in B 2, F3 y) :=
          setIntegral_union_le_of_nonneg ((hBi_i 0).union (hBi_i 1)) (hBi_i 2)
            ((hBi_m 0).union (hBi_m 1)) (hBi_m 2) hF3_nn
        _ ≤ (∫ y in B 0, F3 y) + (∫ y in B 1, F3 y) + (∫ y in B 2, F3 y) := by
          linarith [setIntegral_union_le_of_nonneg (hBi_i 0) (hBi_i 1)
            (hBi_m 0) (hBi_m 1) hF3_nn]
        _ ≤ 1 / (4 * δ ^ (2 : ℕ) * ((N : ℝ) + 1)) + 1 / (4 * δ ^ (2 : ℕ) * ((N : ℝ) + 1)) +
            1 / (4 * δ ^ (2 : ℕ) * ((N : ℝ) + 1)) := by linarith [hBi 0, hBi 1, hBi 2]
        _ = 3 / (4 * δ ^ (2 : ℕ) * ((N : ℝ) + 1)) := by ring
    have hSgood_m : MeasurableSet Sgood := by
      have : Sgood = Set.Icc (0 : Fin 3 → ℝ) 1 ∩
          ⋂ i : Fin 3, ({y | y i ≤ δ} ∪ {y | 1 - δ ≤ y i}) := by
        ext y; simp [Sgood]
      rw [this]
      exact measurableSet_Icc.inter (MeasurableSet.iInter fun i =>
        (measurableSet_le (measurable_pi_apply i) measurable_const).union
        (measurableSet_le measurable_const (measurable_pi_apply i)))
    have hsplit : ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, F3 y * ‖f x - f (x - y)‖ =
        (∫ y in Sgood, F3 y * ‖f x - f (x - y)‖) + (∫ y in Sbad, F3 y * ‖f x - f (x - y)‖) := by
      have hi : IntegrableOn (fun y => F3 y * ‖f x - f (x - y)‖) (Set.Icc (0 : Fin 3 → ℝ) 1) :=
        (hF3_cont.mul (continuous_const.sub (hf.comp (continuous_const.sub continuous_id))).norm).continuousOn.integrableOn_compact isCompact_Icc
      have hun : Set.Icc (0 : Fin 3 → ℝ) 1 = Sgood ∪ Sbad := by
        ext y; simp only [Set.mem_union, Sgood, Sbad, Set.mem_sdiff, Set.mem_ofPred_eq]; tauto
      rw [hun, MeasureTheory.setIntegral_union disjoint_sdiff_self_right (measurableSet_Icc.diff hSgood_m)
        (hi.mono_set (fun y hy => hy.1)) (hi.mono_set Set.sdiff_subset)]
    rw [hsplit]
    have hgood_le : ∫ y in Sgood, F3 y * ‖f x - f (x - y)‖ ≤ η / 2 := by
      calc
        ∫ y in Sgood, F3 y * ‖f x - f (x - y)‖
          ≤ ∫ y in Sgood, F3 y * (η / 2) := by
            refine MeasureTheory.setIntegral_mono_on
              ((hF3_cont.mul (continuous_const.sub (hf.comp (continuous_const.sub continuous_id))).norm).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set fun y hy => hy.1)
              ((hF3_cont.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set fun y hy => hy.1)
              hSgood_m fun y hy => mul_le_mul_of_nonneg_left (hnear y hy) (hF3_nn y)
        _ ≤ ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, F3 y * (η / 2) :=
            MeasureTheory.setIntegral_mono_set
              ((hF3_cont.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc)
              (Filter.Eventually.of_forall fun y => mul_nonneg (hF3_nn y) (by linarith))
              (Filter.Eventually.of_forall fun y hy => hy.1)
        _ = η / 2 := by rw [MeasureTheory.integral_mul_const, hF3_int, one_mul]
    have hbad_le : ∫ y in Sbad, F3 y * ‖f x - f (x - y)‖ ≤ η / 2 := by
      have h2M : ∀ y, ‖f x - f (x - y)‖ ≤ 2 * M := fun y => by
        calc
          ‖f x - f (x - y)‖ ≤ ‖f x‖ + ‖f (x - y)‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hM x) (hM (x - y))
          _ = 2 * M := by ring
      calc
        ∫ y in Sbad, F3 y * ‖f x - f (x - y)‖
          ≤ ∫ y in Sbad, F3 y * (2 * M) := by
            refine MeasureTheory.setIntegral_mono_on
              ((hF3_cont.mul (continuous_const.sub (hf.comp (continuous_const.sub continuous_id))).norm).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.sdiff_subset)
              ((hF3_cont.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.sdiff_subset)
              (measurableSet_Icc.diff hSgood_m) fun y _ => mul_le_mul_of_nonneg_left (h2M y) (hF3_nn y)
        _ = (2 * M) * ∫ y in Sbad, F3 y := by rw [MeasureTheory.integral_mul_const]; ring
        _ ≤ (2 * M) * (3 / (4 * δ ^ (2 : ℕ) * ((N : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hF3_bad_int (by positivity)
        _ ≤ η / 2 := by
            have hN1 : 3 * M / (η * δ ^ (2 : ℕ)) < (N : ℝ) + 1 := by linarith
            have hden_pos : 0 < η * δ ^ (2 : ℕ) := by positivity
            have hmul : 3 * M < ((N : ℝ) + 1) * (η * δ ^ (2 : ℕ)) := (div_lt_iff₀ hden_pos).mp hN1
            rw [show (2 * M) * (3 / (4 * δ ^ (2 : ℕ) * ((N : ℝ) + 1))) =
              (3 * M) / (2 * δ ^ (2 : ℕ) * ((N : ℝ) + 1)) by field_simp; ring]
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
    linarith
  · -- real-valued preserved
    intro him x
    rw [hpoly_eq x]
    have : ∀ y, (F3 y : ℂ) * f (x - y) = ((F3 y * (f (x - y)).re : ℝ) : ℂ) := by
      intro y; apply Complex.ext <;> simp [him (x - y)]
    simp_rw [this]
    rw [integral_complex_ofReal]
    simp
  · -- nonneg real part preserved
    intro hre x
    rw [hpoly_eq x]
    have h1 : (∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, (F3 y : ℂ) * f (x - y)).re =
        ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, F3 y * (f (x - y)).re := by
      have hi : Integrable (fun y => (F3 y : ℂ) * f (x - y)) (volume.restrict (Set.Icc (0 : Fin 3 → ℝ) 1)) :=
        ((Complex.continuous_ofReal.comp hF3_cont).mul (hf.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
      have hcomm := Complex.reCLM.integral_comp_comm hi
      change Complex.reCLM (∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, (F3 y : ℂ) * f (x - y)) = _
      rw [← hcomm]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ => by simp
    rw [h1]
    exact integral_nonneg fun y => mul_nonneg (hF3_nn y) (hre (x - y))
  · -- upper bound <= 1 preserved
    intro hre x
    rw [hpoly_eq x]
    have h1 : (∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, (F3 y : ℂ) * f (x - y)).re =
        ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, F3 y * (f (x - y)).re := by
      have hi : Integrable (fun y => (F3 y : ℂ) * f (x - y)) (volume.restrict (Set.Icc (0 : Fin 3 → ℝ) 1)) :=
        ((Complex.continuous_ofReal.comp hF3_cont).mul (hf.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
      have hcomm := Complex.reCLM.integral_comp_comm hi
      change Complex.reCLM (∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, (F3 y : ℂ) * f (x - y)) = _
      rw [← hcomm]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ => by simp
    rw [h1]
    calc
      ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, F3 y * (f (x - y)).re
        ≤ ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, F3 y * 1 :=
          MeasureTheory.setIntegral_mono_on
            ((hF3_cont.mul (Complex.continuous_re.comp (hf.comp (continuous_const.sub continuous_id)))).continuousOn.integrableOn_compact isCompact_Icc)
            ((hF3_cont.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc)
            measurableSet_Icc fun y _ => mul_le_mul_of_nonneg_left (hre (x - y)) (hF3_nn y)
      _ = 1 := by simp [hF3_int]
  · -- Lp contraction for r >= 1
    intro r hr
    have hr0 : 0 < r := by linarith
    have hpt : ∀ x : Fin 3 → ℝ, ‖poly v x‖ ^ r ≤
        ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, F3 y * ‖f (x - y)‖ ^ r := by
      intro x
      rw [hpoly_eq x]
      have hnorm : ‖∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, (F3 y : ℂ) * f (x - y)‖ ≤
          ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, F3 y * ‖f (x - y)‖ := by
        calc
          ‖∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, (F3 y : ℂ) * f (x - y)‖
            ≤ ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, ‖(F3 y : ℂ) * f (x - y)‖ :=
              MeasureTheory.norm_integral_le_integral_norm _
          _ = _ := MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hF3_nn y)]
      refine (Real.rpow_le_rpow (norm_nonneg _) hnorm hr0.le).trans ?_
      rcases hr.eq_or_lt with rfl | hlt
      · simp
      · let s := r / (r - 1)
        have hs : 1 < s := by dsimp [s]; rw [one_lt_div (by linarith)]; linarith
        have hconj : 1 / r + 1 / s = 1 := by dsimp [s]; field_simp; ring
        have hsplit_fn : ∀ y, F3 y * ‖f (x - y)‖ = (F3 y ^ (1 / r) * ‖f (x - y)‖) * (F3 y ^ (1 / s)) := by
          intro y
          have heq_f : (F3 y ^ (1 / r) * ‖f (x - y)‖) * (F3 y ^ (1 / s)) =
              (F3 y ^ (1 / r) * F3 y ^ (1 / s)) * ‖f (x - y)‖ := by ring
          rw [heq_f, ← Real.rpow_add_of_nonneg (hF3_nn y) (by positivity) (by positivity), hconj,
            Real.rpow_one]
        have hh := holder_integral_le hlt hs hconj (μ := volume) (S := Set.Icc (0 : Fin 3 → ℝ) 1)
          isCompact_Icc
          (f := fun y => F3 y ^ (1 / r) * ‖f (x - y)‖)
          (g := fun y => F3 y ^ (1 / s))
          ((hF3_cont.rpow_const fun _ => Or.inr (by positivity)).mul (hf.comp (continuous_const.sub continuous_id)).norm)
          (hF3_cont.rpow_const fun _ => Or.inr (by positivity))
          (fun y => mul_nonneg (Real.rpow_nonneg (hF3_nn y) _) (norm_nonneg _))
          (fun y => Real.rpow_nonneg (hF3_nn y) _)
        simp_rw [← hsplit_fn] at hh
        have hleft : ∀ y, (F3 y ^ (1 / r) * ‖f (x - y)‖) ^ r = F3 y * ‖f (x - y)‖ ^ r := by
          intro y
          rw [Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul (hF3_nn y),
            one_div_mul_cancel hr0.ne', Real.rpow_one]
        have hright : ∀ y, (F3 y ^ (1 / s)) ^ s = F3 y := by
          intro y
          rw [← Real.rpow_mul (hF3_nn y), one_div_mul_cancel (by linarith), Real.rpow_one]
        simp_rw [hleft, hright] at hh
        rw [hF3_int, Real.one_rpow, mul_one] at hh
        have hp := Real.rpow_le_rpow (integral_nonneg fun y => mul_nonneg (hF3_nn y) (norm_nonneg _)) hh hr0.le
        rw [← Real.rpow_mul (integral_nonneg fun y => by positivity), one_div_mul_cancel hr0.ne',
          Real.rpow_one] at hp
        exact hp
    unfold Lp
    refine Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) ?_ (by positivity)
    calc
      ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly v x‖ ^ r
        ≤ ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, F3 y * ‖f (x - y)‖ ^ r := by
          have hrhs_cont : Continuous (fun x : Fin 3 → ℝ =>
              ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, F3 y * ‖f (x - y)‖ ^ r) := by
            have h : IsFiniteMeasure ((volume : Measure (Fin 3 → ℝ)).restrict (Set.Icc (0 : Fin 3 → ℝ) 1)) :=
              ⟨by simp [volume_Icc3_eq_one]⟩
            exact continuous_setIntegral_compact_real isCompact_Icc
              ((hF3_cont.comp continuous_snd).mul
                ((hf.comp (continuous_fst.sub continuous_snd)).norm.rpow_const fun _ => Or.inr hr0.le))
          exact MeasureTheory.setIntegral_mono_on
            (((poly_cont v).norm.rpow_const fun _ => Or.inr hr0.le).continuousOn.integrableOn_compact isCompact_Icc)
            (hrhs_cont.continuousOn.integrableOn_compact isCompact_Icc)
            measurableSet_Icc fun x _ => hpt x
      _ = ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, F3 y * ‖f (x - y)‖ ^ r := by
          refine integral_Icc3_swap (fun x y => F3 y * ‖f (x - y)‖ ^ r) ?_
          exact (hF3_cont.comp continuous_snd).mul
            ((hf.comp (continuous_fst.sub continuous_snd)).norm.rpow_const fun _ => Or.inr hr0.le)
      _ = ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, F3 y * ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖f x‖ ^ r := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
          rw [MeasureTheory.integral_const_mul]
          congr 1
          have hneg_cont : Continuous (fun x : Fin 3 → ℝ => ‖f (-x)‖ ^ r) :=
            (hf.comp continuous_neg).norm.rpow_const fun _ => Or.inr hr0.le
          have hneg_per : ∀ x (m : Fin 3 → ℤ), ‖f (-(x + fun i => (m i : ℝ)))‖ ^ r = ‖f (-x)‖ ^ r := by
            intro x m
            have h := hp (-x) (-m)
            have heq : -(x + fun i => (m i : ℝ)) = -x + fun i => ((-m) i : ℝ) := by ext i; simp; ring
            rw [heq, h]
          have h1 := integral_Icc3_periodic_sub_real hneg_cont hneg_per y
          have h2 := integral_Icc3_periodic_sub_real hneg_cont hneg_per 0
          have heq1 : ∀ x : Fin 3 → ℝ, - (y - x) = x - y := fun x => by abel
          have heq2 : ∀ x : Fin 3 → ℝ, - (0 - x) = x := fun x => by abel
          simp_rw [heq1] at h1
          simp_rw [heq2] at h2
          exact h1.trans h2.symm
      _ = ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖f x‖ ^ r := by
          rw [MeasureTheory.integral_mul_const, hF3_int, one_mul]

/-! ### Main reduction theorem -/

private theorem smooth_dual_bound {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) {z : ℂ} {δ : ℝ} (hδ : 0 < δ) :
    let w : ℂ := starRingEnd ℂ z * (((‖z‖ ^ (2 : ℕ) + δ ^ (2 : ℕ)) ^ ((p - 2) / 2) : ℝ) : ℂ)
    0 ≤ (z * w).re ∧ (z * w).re ≤ ‖z‖ ^ p ∧
    ‖z‖ ^ p - (z * w).re ≤ δ ^ p ∧
    ‖w‖ ^ (p / (p - 1)) ≤ ‖z‖ ^ p := by
  intro w
  have hbase_pos : 0 < ‖z‖ ^ (2 : ℕ) + δ ^ (2 : ℕ) := by positivity
  have hzw : z * w = ((‖z‖ ^ (2 : ℕ) * (‖z‖ ^ (2 : ℕ) + δ ^ (2 : ℕ)) ^ ((p - 2) / 2) : ℝ) : ℂ) := by
    dsimp [w]
    calc
      z * (starRingEnd ℂ z * (((‖z‖ ^ (2 : ℕ) + δ ^ (2 : ℕ)) ^ ((p - 2) / 2) : ℝ) : ℂ))
        = (z * starRingEnd ℂ z) * (((‖z‖ ^ (2 : ℕ) + δ ^ (2 : ℕ)) ^ ((p - 2) / 2) : ℝ) : ℂ) := by ring
      _ = _ := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp [Complex.ofReal_mul, Complex.ofReal_pow]
  have hre : (z * w).re = ‖z‖ ^ (2 : ℕ) * (‖z‖ ^ (2 : ℕ) + δ ^ (2 : ℕ)) ^ ((p - 2) / 2) := by
    rw [hzw, Complex.ofReal_re]
  refine ⟨by rw [hre]; positivity, ?_, ?_, ?_⟩
  · -- (z * w).re <= ‖z‖^p
    rw [hre]
    rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hzpos
    · rw [← hz0]; simp [Real.zero_rpow (by linarith : p ≠ 0)]
    · have hle : (‖z‖ ^ (2 : ℕ) + δ ^ (2 : ℕ)) ^ ((p - 2) / 2) ≤ (‖z‖ ^ (2 : ℕ)) ^ ((p - 2) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [sq_nonneg δ]) (by linarith)
      calc
        ‖z‖ ^ (2 : ℕ) * (‖z‖ ^ (2 : ℕ) + δ ^ (2 : ℕ)) ^ ((p - 2) / 2)
          ≤ ‖z‖ ^ (2 : ℕ) * (‖z‖ ^ (2 : ℕ)) ^ ((p - 2) / 2) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = ‖z‖ ^ p := by
            rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hzpos.le,
              ← Real.rpow_add hzpos]
            congr 1; push_cast; ring
  · -- ‖z‖^p - (z * w).re <= δ^p
    rw [hre]
    by_cases hcmp : ‖z‖ ≤ δ
    · have h1 : ‖z‖ ^ p ≤ δ ^ p := Real.rpow_le_rpow (norm_nonneg z) hcmp (by linarith)
      have h2 : 0 ≤ ‖z‖ ^ (2 : ℕ) * (‖z‖ ^ (2 : ℕ) + δ ^ (2 : ℕ)) ^ ((p - 2) / 2) := by positivity
      linarith
    · push Not at hcmp
      have hpos : 0 < ‖z‖ := hδ.trans hcmp
      have hstep : ‖z‖ ^ (p - 2) - (‖z‖ ^ (2 : ℕ) + δ ^ (2 : ℕ)) ^ ((p - 2) / 2) ≤
          (1 - p / 2) * δ ^ (2 : ℕ) * ‖z‖ ^ (p - 4) := by
        let α := (2 - p) / 2
        have hα0 : 0 < α := by dsimp [α]; linarith
        have hα1 : α < 1 := by dsimp [α]; linarith
        let s := δ ^ (2 : ℕ) / ‖z‖ ^ (2 : ℕ)
        have hs0 : 0 < s := by positivity
        have hbern : 1 - α * s ≤ (1 + s) ^ (-α) := by
          have hpow : (1 + s) ^ α ≤ 1 + α * s := by
            have := Real.geom_mean_le_arith_mean2_weighted hα0.le (by linarith : 0 ≤ 1 - α)
              (by linarith : 0 ≤ 1 + s) zero_le_one (by ring)
            rw [Real.one_rpow, mul_one] at this
            linarith
          have hinv := (one_div_le_one_div (by positivity) (by positivity)).mpr hpow
          have hneg : (1 + s) ^ (-α) = 1 / (1 + s) ^ α := by
            rw [Real.rpow_neg (by linarith), one_div]
          rw [hneg]
          refine le_trans ?_ hinv
          rw [le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (α * s)]
        have hmul := mul_le_mul_of_nonneg_left hbern (by positivity : 0 ≤ ‖z‖ ^ (p - 2))
        have hrew : ‖z‖ ^ (p - 2) * (1 + s) ^ (-α) = (‖z‖ ^ (2 : ℕ) + δ ^ (2 : ℕ)) ^ ((p - 2) / 2) := by
          have : -α = (p - 2) / 2 := by dsimp [α]; ring
          rw [this, show ‖z‖ ^ (p - 2) = (‖z‖ ^ (2 : ℕ)) ^ ((p - 2) / 2) by
            rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring,
            ← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; dsimp [s]; field_simp
        rw [hrew] at hmul
        have hlin : ‖z‖ ^ (p - 2) * (α * s) = (1 - p / 2) * δ ^ (2 : ℕ) * ‖z‖ ^ (p - 4) := by
          dsimp [α, s]
          have hz4 : ‖z‖ ^ (p - 2) / ‖z‖ ^ (2 : ℕ) = ‖z‖ ^ (p - 4) := by
            rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_sub hpos]; congr 1; push_cast; ring
          calc
            ‖z‖ ^ (p - 2) * ((2 - p) / 2 * (δ ^ (2 : ℕ) / ‖z‖ ^ (2 : ℕ)))
              = (1 - p / 2) * δ ^ (2 : ℕ) * (‖z‖ ^ (p - 2) / ‖z‖ ^ (2 : ℕ)) := by ring
            _ = _ := by rw [hz4]
        linarith
      have hzp : ‖z‖ ^ p = ‖z‖ ^ (2 : ℕ) * ‖z‖ ^ (p - 2) := by
        rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hpos]; congr 1; push_cast; ring
      have hdiff_le : ‖z‖ ^ p - ‖z‖ ^ (2 : ℕ) * (‖z‖ ^ (2 : ℕ) + δ ^ (2 : ℕ)) ^ ((p - 2) / 2) ≤
          (1 - p / 2) * δ ^ (2 : ℕ) * ‖z‖ ^ (p - 2) := by
        calc
          ‖z‖ ^ p - ‖z‖ ^ (2 : ℕ) * (‖z‖ ^ (2 : ℕ) + δ ^ (2 : ℕ)) ^ ((p - 2) / 2)
            = ‖z‖ ^ (2 : ℕ) * (‖z‖ ^ (p - 2) - (‖z‖ ^ (2 : ℕ) + δ ^ (2 : ℕ)) ^ ((p - 2) / 2)) := by
              rw [hzp]; ring
          _ ≤ ‖z‖ ^ (2 : ℕ) * ((1 - p / 2) * δ ^ (2 : ℕ) * ‖z‖ ^ (p - 4)) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (1 - p / 2) * δ ^ (2 : ℕ) * ‖z‖ ^ (p - 2) := by
              have : ‖z‖ ^ (2 : ℕ) * ‖z‖ ^ (p - 4) = ‖z‖ ^ (p - 2) := by
                rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hpos]; congr 1; push_cast; ring
              calc
                ‖z‖ ^ (2 : ℕ) * ((1 - p / 2) * δ ^ (2 : ℕ) * ‖z‖ ^ (p - 4))
                  = (1 - p / 2) * δ ^ (2 : ℕ) * (‖z‖ ^ (2 : ℕ) * ‖z‖ ^ (p - 4)) := by ring
                _ = _ := by rw [this]
      refine hdiff_le.trans ?_
      have hz_pm2 : ‖z‖ ^ (p - 2) ≤ δ ^ (p - 2) :=
        Real.rpow_le_rpow_of_nonpos hδ hcmp.le (by linarith)
      calc
        (1 - p / 2) * δ ^ (2 : ℕ) * ‖z‖ ^ (p - 2)
          ≤ 1 * δ ^ (2 : ℕ) * δ ^ (p - 2) := by
            refine mul_le_mul ?_ hz_pm2 (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = δ ^ p := by
            rw [one_mul, ← Real.rpow_natCast δ 2, ← Real.rpow_add hδ]; congr 1; push_cast; ring
  · -- ‖w‖^(p/(p-1)) <= ‖z‖^p
    have hwnorm : ‖w‖ = ‖z‖ * (‖z‖ ^ (2 : ℕ) + δ ^ (2 : ℕ)) ^ ((p - 2) / 2) := by
      dsimp [w]
      rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hwnorm]
    rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hzpos
    · rw [← hz0, zero_mul, Real.zero_rpow (by positivity), Real.zero_rpow (by linarith)]
    · have hle : (‖z‖ ^ (2 : ℕ) + δ ^ (2 : ℕ)) ^ ((p - 2) / 2) ≤ ‖z‖ ^ (p - 2) := by
        calc
          (‖z‖ ^ (2 : ℕ) + δ ^ (2 : ℕ)) ^ ((p - 2) / 2)
            ≤ (‖z‖ ^ (2 : ℕ)) ^ ((p - 2) / 2) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [sq_nonneg δ]) (by linarith)
          _ = ‖z‖ ^ (p - 2) := by
              rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hzpos.le]; congr 1; push_cast; ring
      have hw_le : ‖z‖ * (‖z‖ ^ (2 : ℕ) + δ ^ (2 : ℕ)) ^ ((p - 2) / 2) ≤ ‖z‖ ^ (p - 1) := by
        calc
          ‖z‖ * (‖z‖ ^ (2 : ℕ) + δ ^ (2 : ℕ)) ^ ((p - 2) / 2)
            ≤ ‖z‖ * ‖z‖ ^ (p - 2) := mul_le_mul_of_nonneg_left hle hzpos.le
          _ = ‖z‖ ^ (p - 1) := by
              have h1 : ‖z‖ * ‖z‖ ^ (p - 2) = ‖z‖ ^ (1 : ℝ) * ‖z‖ ^ (p - 2) := by rw [Real.rpow_one]
              rw [h1, ← Real.rpow_add hzpos]; congr 1; ring
      have hp := Real.rpow_le_rpow (by positivity) hw_le (by positivity : 0 ≤ p / (p - 1))
      rw [← Real.rpow_mul hzpos.le, mul_div_cancel₀ _ (by linarith : p - 1 ≠ 0)] at hp
      exact hp

private theorem norm_comb4_le (a b c d : ℂ) :
    ‖a - b + Complex.I * c - Complex.I * d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have h1 := norm_sub_le (a - b + Complex.I * c) (Complex.I * d)
  have h2 := norm_add_le (a - b) (Complex.I * c)
  have h3 := norm_sub_le a b
  have hn2 : ‖Complex.I * c‖ = ‖c‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  have hn3 : ‖Complex.I * d‖ = ‖d‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  linarith

private theorem recon_comb4 (z : ℂ) {t : ℝ} (ht : t ≠ 0) :
    z = Complex.ofReal t *
      (Complex.ofReal (max (z.re / t) 0) - Complex.ofReal (max (-(z.re / t)) 0) +
       Complex.I * Complex.ofReal (max (z.im / t) 0) -
       Complex.I * Complex.ofReal (max (-(z.im / t)) 0)) := by
  have hmax : ∀ s : ℝ, max s 0 - max (-s) 0 = s := fun s => by
    rcases le_total s 0 with hs | hs
    · rw [max_eq_right hs, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hs, max_eq_right (by linarith)]; ring
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.add_re, Complex.I_re, Complex.I_im, zero_mul, sub_zero, one_mul, add_zero]
    calc z.re = t * (z.re / t) := by field_simp
      _ = t * (max (z.re / t) 0 - max (-(z.re / t)) 0) := by rw [hmax]
      _ = _ := by ring
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
      Complex.add_im, Complex.I_re, Complex.I_im, zero_mul, add_zero, one_mul, sub_zero]
    calc z.im = t * (z.im / t) := by field_simp
      _ = t * (max (z.im / t) 0 - max (-(z.im / t)) 0) := by rw [hmax]
      _ = _ := by ring

private theorem Lp_comb4_le {r : ℝ} (hr : 1 ≤ r) {a b c d : (Fin 3 → ℝ) → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Lp r (fun x => a x - b x + Complex.I * c x - Complex.I * d x) ≤
      Lp r a + Lp r b + Lp r c + Lp r d := by
  have h1 := Lp_sub_le hr
    (f := fun x => a x - b x + Complex.I * c x) (g := fun x => Complex.I * d x)
    ((ha.sub hb).add (continuous_const.mul hc)) (continuous_const.mul hd)
  have h2 := Lp_add_le hr
    (f := fun x => a x - b x) (g := fun x => Complex.I * c x)
    (ha.sub hb) (continuous_const.mul hc)
  have h3 := Lp_sub_le hr (f := a) (g := b) ha hb
  have hn2 : Lp r (fun x => Complex.I * c x) = Lp r c := by rw [Lp_smul (by linarith) Complex.I]; simp
  have hn3 : Lp r (fun x => Complex.I * d x) = Lp r d := by rw [Lp_smul (by linarith) Complex.I]; simp
  linarith

private theorem smooth_trunc_decomp {q' p' CK A t : ℝ}
    (hq'1 : 1 < q') (hp'1 : 1 < p') (hp'q' : p' = 2 * q')
    (hCK_pos : 0 < CK) (hA_pos : 0 < A) (ht_pos : 0 < t)
    (hCK_le : ∀ c : (Fin 3 → ℤ) →₀ ℂ, Lp q' (poly (K c)) ≤ CK * Lp q' (poly c))
    (hA_all : ∀ v : (Fin 3 → ℤ) →₀ ℂ,
      (∀ x ∈ Set.Icc (0 : Fin 3 → ℝ) 1,
        (poly v x).im = 0 ∧ 0 ≤ (poly v x).re ∧ (poly v x).re ≤ 1) →
      ∃ φ : (Fin 3 → ℤ) →₀ ℂ, (∀ k ∈ φ.support, ∀ i, 0 ≤ k i) ∧
        (∀ x ∈ Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly φ x‖ ≤ A) ∧
        Lp q' (poly (K v - φ)) ≤ A * Lp p' (poly v) ^ (2 : ℕ))
    {g1 : (Fin 3 → ℤ) →₀ ℂ} (hg1_K : K g1 = g1) (hg1_Lp : Lp p' (poly g1) ≤ 1) :
    ∃ φ : (Fin 3 → ℤ) →₀ ℂ,
      (∀ k ∈ φ.support, ∀ i, 0 ≤ k i) ∧
      (∀ x ∈ Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly φ x‖ ≤ 4 * A * t) ∧
      Lp q' (poly (g1 - φ)) ≤ (2 * CK + 4 * A) / t := by
  let h : (Fin 3 → ℝ) → ℂ := fun x => Complex.ofReal (min 1 (t / ‖poly g1 x‖)) * poly g1 x
  have hh_cont : Continuous h := by
    have hsc : Continuous (fun x => min 1 (t / ‖poly g1 x‖) • poly g1 x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : poly g1 x = 0
      · rw [ContinuousAt, show min 1 (t / ‖poly g1 x‖) • poly g1 x = 0 by simp [hx], Metric.tendsto_nhds]
        intro r hr
        have hev : ∀ᶠ y in nhds x, ‖poly g1 y‖ < r := by
          have := ((poly_cont g1).tendsto x).eventually (Metric.ball_mem_nhds _ hr)
          filter_upwards [this] with y hy
          simpa [hx, dist_zero_right] using hy
        filter_upwards [hev] with y hy
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (le_min zero_le_one (div_nonneg ht_pos.le (norm_nonneg _)))]
        exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans_eq (one_mul _)) hy
      · have hne : ‖poly g1 x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        exact ((continuousAt_const.min (continuousAt_const.div (poly_cont g1).norm.continuousAt hne)).smul
          (poly_cont g1).continuousAt)
    convert hsc using 1; ext x; simp [h, Complex.real_smul]
  have hh_per : ∀ x (m : Fin 3 → ℤ), h (x + fun i => (m i : ℝ)) = h x := fun x m => by
    dsimp [h]; rw [poly_periodic g1 x m]
  have hh_norm_le_g1 : ∀ x, ‖h x‖ ≤ ‖poly g1 x‖ := fun x => by
    dsimp [h]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_min zero_le_one (by positivity))]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans_eq (one_mul _)
  have hh_norm_le_t : ∀ x, ‖h x‖ ≤ t := fun x => by
    dsimp [h]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_min zero_le_one (by positivity))]
    by_cases hx : ‖poly g1 x‖ = 0
    · simp [hx, ht_pos.le]
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans_eq (div_mul_cancel₀ t hx)
  have hh_err : Lp q' (fun x => poly g1 x - h x) ≤ t⁻¹ := by
    have hpt : ∀ x, ‖poly g1 x - h x‖ ≤ t⁻¹ * ‖poly g1 x‖ ^ (2 : ℕ) := fun x => by
      by_cases hle : ‖poly g1 x‖ ≤ t
      · by_cases hx : ‖poly g1 x‖ = 0
        · simp [h, norm_eq_zero.mp hx]
        · have hmin : min 1 (t / ‖poly g1 x‖) = 1 :=
            min_eq_left ((one_le_div (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))).mpr hle)
          simp [h, hmin]; positivity
      · push Not at hle
        have hpos : 0 < ‖poly g1 x‖ := ht_pos.trans hle
        have hmin : min 1 (t / ‖poly g1 x‖) = t / ‖poly g1 x‖ :=
          min_eq_right ((div_le_one hpos).mpr hle.le)
        have hsub_eq : poly g1 x - h x = Complex.ofReal (1 - t / ‖poly g1 x‖) * poly g1 x := by
          dsimp [h]; rw [hmin]; push_cast; ring
        have hcoef_nn : 0 ≤ 1 - t / ‖poly g1 x‖ := by
          have : t / ‖poly g1 x‖ ≤ 1 := (div_le_one hpos).mpr hle.le
          linarith
        rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoef_nn]
        calc (1 - t / ‖poly g1 x‖) * ‖poly g1 x‖ = ‖poly g1 x‖ - t := by field_simp
          _ ≤ ‖poly g1 x‖ := by linarith
          _ ≤ ‖poly g1 x‖ * (‖poly g1 x‖ / t) := by
              have : 1 ≤ ‖poly g1 x‖ / t := (one_le_div ht_pos).mpr hle.le
              nlinarith
          _ = t⁻¹ * ‖poly g1 x‖ ^ (2 : ℕ) := by ring
    calc Lp q' (fun x => poly g1 x - h x)
        ≤ Lp q' (fun x => Complex.ofReal (t⁻¹ * ‖poly g1 x‖ ^ (2 : ℕ))) :=
          Lp_mono (by linarith) ((poly_cont g1).sub hh_cont)
            (Complex.continuous_ofReal.comp (continuous_const.mul ((poly_cont g1).norm.pow 2)))
            fun x _ => by
              rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr ht_pos.le) (sq_nonneg _))]
              exact hpt x
      _ = t⁻¹ * Lp q' (fun x => Complex.ofReal (‖poly g1 x‖ ^ (2 : ℕ))) := by
          have : (fun x => Complex.ofReal (t⁻¹ * ‖poly g1 x‖ ^ (2 : ℕ))) =
              fun x => Complex.ofReal t⁻¹ * Complex.ofReal (‖poly g1 x‖ ^ (2 : ℕ)) := by ext x; push_cast; rfl
          rw [this, Lp_smul (by linarith), Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ = t⁻¹ * Lp p' (poly g1) ^ (2 : ℕ) := by
          congr 1; unfold Lp
          have heq_p : ∀ x, ‖Complex.ofReal (‖poly g1 x‖ ^ (2 : ℕ))‖ ^ q' = ‖poly g1 x‖ ^ p' := fun x => by
            rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
              ← Real.rpow_natCast ‖poly g1 x‖ 2, ← Real.rpow_mul (norm_nonneg _),
              show ((2 : ℕ) : ℝ) * q' = p' by rw [hp'q']; push_cast; ring]
          simp_rw [heq_p]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _),
            show (1 / p') * ((2 : ℕ) : ℝ) = 1 / q' by rw [hp'q']; push_cast; field_simp]
      _ ≤ t⁻¹ * 1 ^ (2 : ℕ) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Lp_nonneg _ _) hg1_Lp 2) (by positivity)
      _ = t⁻¹ := by simp
  let w : Fin 4 → (Fin 3 → ℝ) → ℂ := fun j x =>
    match j with
    | 0 => Complex.ofReal (max ((h x).re / t) 0)
    | 1 => Complex.ofReal (max (-((h x).re / t)) 0)
    | 2 => Complex.ofReal (max ((h x).im / t) 0)
    | 3 => Complex.ofReal (max (-((h x).im / t)) 0)
  have hw_props : ∀ j : Fin 4, Continuous (w j) ∧
      (∀ x (m : Fin 3 → ℤ), w j (x + fun i => (m i : ℝ)) = w j x) ∧
      (∀ x, (w j x).im = 0) ∧ (∀ x, 0 ≤ (w j x).re) ∧ (∀ x, (w j x).re ≤ 1) ∧ Lp p' (w j) ≤ t⁻¹ := by
    intro j
    have hre_le : ∀ x, |(h x).re / t| ≤ 1 ∧ |(h x).im / t| ≤ 1 := fun x =>
      ⟨by rw [abs_div, abs_of_pos ht_pos, div_le_one ht_pos]; exact (Complex.abs_re_le_norm _).trans (hh_norm_le_t x),
       by rw [abs_div, abs_of_pos ht_pos, div_le_one ht_pos]; exact (Complex.abs_im_le_norm _).trans (hh_norm_le_t x)⟩
    have hnorm_le : ∀ x, ‖w j x‖ ≤ t⁻¹ * ‖poly g1 x‖ := fun x => by
      fin_cases j
      · change ‖Complex.ofReal (max ((h x).re / t) 0)‖ ≤ _
        rw [Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
        refine max_le ?_ (by positivity)
        rw [inv_mul_eq_div, div_le_div_iff_of_pos_right ht_pos]
        exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hh_norm_le_g1 x))
      · change ‖Complex.ofReal (max (-((h x).re / t)) 0)‖ ≤ _
        rw [Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
        refine max_le ?_ (by positivity)
        rw [show -((h x).re / t) = -(h x).re / t by ring, inv_mul_eq_div, div_le_div_iff_of_pos_right ht_pos]
        exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hh_norm_le_g1 x))
      · change ‖Complex.ofReal (max ((h x).im / t) 0)‖ ≤ _
        rw [Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
        refine max_le ?_ (by positivity)
        rw [inv_mul_eq_div, div_le_div_iff_of_pos_right ht_pos]
        exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hh_norm_le_g1 x))
      · change ‖Complex.ofReal (max (-((h x).im / t)) 0)‖ ≤ _
        rw [Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
        refine max_le ?_ (by positivity)
        rw [show -((h x).im / t) = -(h x).im / t by ring, inv_mul_eq_div, div_le_div_iff_of_pos_right ht_pos]
        exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (hh_norm_le_g1 x))
    have hcont : Continuous (w j) := by fin_cases j <;> (dsimp [w]; fun_prop)
    have hper : ∀ x (m : Fin 3 → ℤ), w j (x + fun i => (m i : ℝ)) = w j x := fun x m => by
      fin_cases j <;> (dsimp [w]; rw [hh_per x m])
    have him : ∀ x, (w j x).im = 0 := fun x => by fin_cases j <;> exact Complex.ofReal_im _
    have hre0 : ∀ x, 0 ≤ (w j x).re := fun x => by fin_cases j <;> exact le_max_right _ _
    have hre1 : ∀ x, (w j x).re ≤ 1 := fun x => by
      fin_cases j
      · exact max_le ((le_abs_self _).trans (hre_le x).1) zero_le_one
      · exact max_le ((neg_le_abs _).trans (hre_le x).1) zero_le_one
      · exact max_le ((le_abs_self _).trans (hre_le x).2) zero_le_one
      · exact max_le ((neg_le_abs _).trans (hre_le x).2) zero_le_one
    refine ⟨hcont, hper, him, hre0, hre1, ?_⟩
    calc Lp p' (w j) ≤ Lp p' (fun x => Complex.ofReal t⁻¹ * poly g1 x) :=
          Lp_mono (by linarith) hcont (continuous_const.mul (poly_cont g1)) fun x _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hnorm_le x
      _ = t⁻¹ * Lp p' (poly g1) := by
          rw [Lp_smul (by linarith), Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ t⁻¹ := (mul_le_mul_of_nonneg_left hg1_Lp (by positivity)).trans_eq (mul_one _)
  let η : ℝ := 1 / (4 * t ^ (2 : ℕ))
  have hv_ex : ∀ j : Fin 4, ∃ vj : (Fin 3 → ℤ) →₀ ℂ,
      (∀ x : Fin 3 → ℝ, ‖w j x - poly vj x‖ ≤ η) ∧
      (∀ x ∈ Set.Icc (0 : Fin 3 → ℝ) 1, (poly vj x).im = 0 ∧ 0 ≤ (poly vj x).re ∧ (poly vj x).re ≤ 1) ∧
      Lp p' (poly vj) ≤ t⁻¹ := fun j => by
    obtain ⟨hc, hp, him, hre0, hre1, hlp⟩ := hw_props j
    obtain ⟨vj, hunif, hv_im, hv_re0, hv_re1, hv_lp⟩ := fejer_approx hc hp (by positivity : 0 < η)
    exact ⟨vj, hunif, fun x _ => ⟨hv_im him x, hv_re0 hre0 x, hv_re1 hre1 x⟩, (hv_lp p' hp'1.le).trans hlp⟩
  obtain ⟨v0, hv0_u, hv0_r, hv0_l⟩ := hv_ex 0
  obtain ⟨v1, hv1_u, hv1_r, hv1_l⟩ := hv_ex 1
  obtain ⟨v2, hv2_u, hv2_r, hv2_l⟩ := hv_ex 2
  obtain ⟨v3, hv3_u, hv3_r, hv3_l⟩ := hv_ex 3
  have hφ_ex : ∀ vj : (Fin 3 → ℤ) →₀ ℂ,
      (∀ x ∈ Set.Icc (0 : Fin 3 → ℝ) 1, (poly vj x).im = 0 ∧ 0 ≤ (poly vj x).re ∧ (poly vj x).re ≤ 1) →
      Lp p' (poly vj) ≤ t⁻¹ →
      ∃ φj : (Fin 3 → ℤ) →₀ ℂ, (∀ k ∈ φj.support, ∀ i, 0 ≤ k i) ∧
        (∀ x ∈ Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly φj x‖ ≤ A) ∧
        Lp q' (poly (K vj - φj)) ≤ A / t ^ (2 : ℕ) := fun vj hvr hvl => by
    obtain ⟨φj, hsupp, hbd, herr⟩ := hA_all vj hvr
    refine ⟨φj, hsupp, hbd, herr.trans ?_⟩
    have hsq := pow_le_pow_left₀ (Lp_nonneg _ _) hvl 2
    calc A * Lp p' (poly vj) ^ (2 : ℕ) ≤ A * (t⁻¹) ^ (2 : ℕ) := mul_le_mul_of_nonneg_left hsq hA_pos.le
      _ = A / t ^ (2 : ℕ) := by rw [inv_pow, div_eq_mul_inv]
  obtain ⟨φ0, hφ0_s, hφ0_b, hφ0_e⟩ := hφ_ex v0 hv0_r hv0_l
  obtain ⟨φ1, hφ1_s, hφ1_b, hφ1_e⟩ := hφ_ex v1 hv1_r hv1_l
  obtain ⟨φ2, hφ2_s, hφ2_b, hφ2_e⟩ := hφ_ex v2 hv2_r hv2_l
  obtain ⟨φ3, hφ3_s, hφ3_b, hφ3_e⟩ := hφ_ex v3 hv3_r hv3_l
  let vtot : (Fin 3 → ℤ) →₀ ℂ := Complex.ofReal t • (v0 - v1 + Complex.I • v2 - Complex.I • v3)
  let φ : (Fin 3 → ℤ) →₀ ℂ := Complex.ofReal t • (φ0 - φ1 + Complex.I • φ2 - Complex.I • φ3)
  have hφ_supp : ∀ k ∈ φ.support, ∀ i, 0 ≤ k i := fun k hk => by
    rcases Finset.mem_union.mp (Finsupp.support_sub (Finsupp.support_smul hk)) with h2 | h2
    · rcases Finset.mem_union.mp (Finsupp.support_add h2) with h3 | h3
      · rcases Finset.mem_union.mp (Finsupp.support_sub h3) with h4 | h4
        · exact hφ0_s k h4
        · exact hφ1_s k h4
      · exact hφ2_s k (Finsupp.support_smul h3)
    · exact hφ3_s k (Finsupp.support_smul h2)
  have hφ_bd : ∀ x ∈ Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly φ x‖ ≤ 4 * A * t := fun x hx => by
    have heq : poly φ x = Complex.ofReal t *
        (poly φ0 x - poly φ1 x + Complex.I * poly φ2 x - Complex.I * poly φ3 x) := by
      dsimp only [φ]; rw [poly_smul, poly_sub, poly_add, poly_sub, poly_smul, poly_smul]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have h4 := norm_comb4_le (poly φ0 x) (poly φ1 x) (poly φ2 x) (poly φ3 x)
    calc t * ‖poly φ0 x - poly φ1 x + Complex.I * poly φ2 x - Complex.I * poly φ3 x‖
        ≤ t * (4 * A) := mul_le_mul_of_nonneg_left
          (by linarith [hφ0_b x hx, hφ1_b x hx, hφ2_b x hx, hφ3_b x hx]) ht_pos.le
      _ = 4 * A * t := by ring
  have hdiff_hv : Lp q' (fun x => h x - poly vtot x) ≤ t⁻¹ := by
    refine Lp_le_of_bound (by linarith) (hh_cont.sub (poly_cont vtot)) (by positivity) fun x _ => ?_
    have heq : h x - poly vtot x = Complex.ofReal t *
        ((w 0 x - poly v0 x) - (w 1 x - poly v1 x) +
         Complex.I * (w 2 x - poly v2 x) - Complex.I * (w 3 x - poly v3 x)) := by
      have hr := recon_comb4 (h x) ht_pos.ne'
      have hv : poly vtot x = Complex.ofReal t *
          (poly v0 x - poly v1 x + Complex.I * poly v2 x - Complex.I * poly v3 x) := by
        dsimp only [vtot]; rw [poly_smul, poly_sub, poly_add, poly_sub, poly_smul, poly_smul]
      rw [hv]; conv_lhs => rw [hr]
      dsimp only [w]; ring
    change ‖h x - poly vtot x‖ ≤ t⁻¹
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have h4 := norm_comb4_le (w 0 x - poly v0 x) (w 1 x - poly v1 x) (w 2 x - poly v2 x) (w 3 x - poly v3 x)
    calc t * ‖(w 0 x - poly v0 x) - (w 1 x - poly v1 x) +
            Complex.I * (w 2 x - poly v2 x) - Complex.I * (w 3 x - poly v3 x)‖
        ≤ t * (4 * η) := mul_le_mul_of_nonneg_left
          (by linarith [hv0_u x, hv1_u x, hv2_u x, hv3_u x]) ht_pos.le
      _ = t⁻¹ := by dsimp [η]; field_simp
  have hdiff_g1_v : Lp q' (poly (g1 - vtot)) ≤ 2 / t := by
    have heq : poly (g1 - vtot) = fun x => (poly g1 x - h x) + (h x - poly vtot x) := by
      ext x; rw [poly_sub]; ring
    rw [heq]
    have htri := Lp_add_le hq'1.le
      (f := fun x => poly g1 x - h x) (g := fun x => h x - poly vtot x)
      ((poly_cont g1).sub hh_cont) (hh_cont.sub (poly_cont vtot))
    have h2t : t⁻¹ + t⁻¹ = 2 / t := by ring
    linarith [htri, hh_err, hdiff_hv, h2t]
  have hdiff_g1_Kv : Lp q' (poly (g1 - K vtot)) ≤ 2 * CK / t := by
    rw [show g1 - K vtot = K (g1 - vtot) by rw [K_sub, hg1_K]]
    calc Lp q' (poly (K (g1 - vtot))) ≤ CK * Lp q' (poly (g1 - vtot)) := hCK_le (g1 - vtot)
      _ ≤ CK * (2 / t) := mul_le_mul_of_nonneg_left hdiff_g1_v hCK_pos.le
      _ = 2 * CK / t := by ring
  have hdiff_Kv_φ : Lp q' (poly (K vtot - φ)) ≤ 4 * A / t := by
    have hKv_eq : K vtot - φ = Complex.ofReal t •
        ((K v0 - φ0) - (K v1 - φ1) + Complex.I • (K v2 - φ2) - Complex.I • (K v3 - φ3)) := by
      dsimp only [vtot, φ]; simp only [K_smul, K_sub, K_add]
      ext k; simp only [Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.add_apply, smul_eq_mul]; ring
    have hpoly_eq : poly (K vtot - φ) = fun x => Complex.ofReal t *
        (poly (K v0 - φ0) x - poly (K v1 - φ1) x +
         Complex.I * poly (K v2 - φ2) x - Complex.I * poly (K v3 - φ3) x) := by
      ext x; rw [hKv_eq, poly_smul, poly_sub, poly_add, poly_sub, poly_smul, poly_smul]
    rw [hpoly_eq, Lp_smul (by linarith), Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have h4 := Lp_comb4_le hq'1.le (poly_cont (K v0 - φ0)) (poly_cont (K v1 - φ1))
      (poly_cont (K v2 - φ2)) (poly_cont (K v3 - φ3))
    calc t * Lp q' (fun x => poly (K v0 - φ0) x - poly (K v1 - φ1) x +
            Complex.I * poly (K v2 - φ2) x - Complex.I * poly (K v3 - φ3) x)
        ≤ t * (4 * (A / t ^ (2 : ℕ))) := mul_le_mul_of_nonneg_left
          (by linarith [hφ0_e, hφ1_e, hφ2_e, hφ3_e]) ht_pos.le
      _ = 4 * A / t := by field_simp
  refine ⟨φ, hφ_supp, hφ_bd, ?_⟩
  have heq : poly (g1 - φ) = fun x => poly (g1 - K vtot) x + poly (K vtot - φ) x := by
    ext x; simp only [poly_sub]; ring
  rw [heq]
  have htri := Lp_add_le hq'1.le
    (f := poly (g1 - K vtot)) (g := poly (K vtot - φ))
    (poly_cont (g1 - K vtot)) (poly_cont (K vtot - φ))
  have hsum : 2 * CK / t + 4 * A / t = (2 * CK + 4 * A) / t := by ring
  linarith [htri, hdiff_g1_Kv, hdiff_Kv_φ, hsum]

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_threefold_riesz_projection_interpolation_inequality_p_0102_R1.H2 := by
  intro hRiesz hA0 hApos n
  dsimp only
  let q : ℝ := 1 + 1 / ((n : ℝ) + 1)
  let p : ℝ := 2 / (1 + 1 / q)
  let q' : ℝ := (n : ℝ) + 2
  let p' : ℝ := 2 * ((n : ℝ) + 2)
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hq_eq : q = ((n : ℝ) + 2) / ((n : ℝ) + 1) := by dsimp [q]; field_simp; ring
  have hq1 : 1 < q := by
    dsimp [q]
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hq2 : q ≤ 2 := by
    rw [hq_eq, div_le_iff₀ (by positivity)]; linarith
  have hp_eq : p = 2 * ((n : ℝ) + 2) / (2 * (n : ℝ) + 3) := by
    dsimp [p]; rw [hq_eq]; field_simp; ring
  have hp1 : 1 < p := by
    rw [hp_eq, one_lt_div (by positivity)]; linarith
  have hp2 : p < 2 := by
    rw [hp_eq, div_lt_iff₀ (by positivity)]; linarith
  have hq'1 : 1 < q' := by dsimp [q']; linarith
  have hp'1 : 1 < p' := by dsimp [p']; linarith
  have hqq' : 1 / q + 1 / q' = 1 := by dsimp [q']; rw [hq_eq]; field_simp; ring
  have hpp' : 1 / p + 1 / p' = 1 := by dsimp [p']; rw [hp_eq]; field_simp; ring
  have hp'_eq : p' = p / (p - 1) := by dsimp [p']; rw [hp_eq]; field_simp; ring
  have hCK : ∃ C : ℝ, 0 < C ∧ ∀ c : (Fin 3 → ℤ) →₀ ℂ, Lp q' (poly (K c)) ≤ C * Lp q' (poly c) := by
    rcases n.eq_zero_or_pos with rfl | hnpos
    · refine ⟨1, zero_lt_one, fun c => ?_⟩
      simpa [q'] using Lp_two_K_le c
    · obtain ⟨C, hC, hCall⟩ := hRiesz (n + 2) (by omega)
      refine ⟨C, hC, fun c => ?_⟩
      have : ((n + 2 : ℕ) : ℝ) = q' := by dsimp [q']; push_cast; ring
      simpa [this] using hCall c
  obtain ⟨CK, hCK_pos, hCK_le⟩ := hCK
  obtain ⟨CK2, hCK2_pos, hCK2_le⟩ : ∃ C : ℝ, 0 < C ∧
      ∀ c : (Fin 3 → ℤ) →₀ ℂ, Lp p' (poly (K c)) ≤ C * Lp p' (poly c) := by
    obtain ⟨C, hC, hCall⟩ := hRiesz (2 * n + 4) (by omega)
    refine ⟨C, hC, fun c => ?_⟩
    have : ((2 * n + 4 : ℕ) : ℝ) = p' := by dsimp [p']; push_cast; ring
    simpa [this] using hCall c
  have hA : ∃ A : ℝ, 0 < A ∧ ∀ v : (Fin 3 → ℤ) →₀ ℂ,
      (∀ x ∈ Set.Icc (0 : Fin 3 → ℝ) 1,
        (poly v x).im = 0 ∧ 0 ≤ (poly v x).re ∧ (poly v x).re ≤ 1) →
      ∃ φ : (Fin 3 → ℤ) →₀ ℂ, (∀ k ∈ φ.support, ∀ i, 0 ≤ k i) ∧
        (∀ x ∈ Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly φ x‖ ≤ A) ∧
        Lp q' (poly (K v - φ)) ≤ A * Lp p' (poly v) ^ (2 : ℕ) := by
    rcases n.eq_zero_or_pos with rfl | hnpos
    · obtain ⟨A, hA_pos, hA_all⟩ := hA0
      refine ⟨A, hA_pos, fun v hv => ?_⟩
      obtain ⟨φ, hsupp, hbd, herr⟩ := hA_all v hv
      refine ⟨φ, hsupp, hbd, ?_⟩
      dsimp only [q', p']
      norm_num
      exact herr
    · obtain ⟨A, hA_pos, hA_all⟩ := hApos n (by omega)
      refine ⟨A, hA_pos, fun v hv => ?_⟩
      obtain ⟨φ, hsupp, hbd, herr⟩ := hA_all v hv
      refine ⟨φ, hsupp, hbd, ?_⟩
      dsimp only [q', p']
      rw [show 2 * ((n : ℝ) + 2) = 2 * (n : ℝ) + 4 by ring]
      exact herr
  obtain ⟨A, hA_pos, hA_all⟩ := hA
  let B : ℝ := CK2 * (2 * CK + 8 * A)
  have hB_pos : 0 < B := by positivity
  refine ⟨B ^ (2 : ℕ), by positivity, fun c => ?_⟩
  let f : (Fin 3 → ℝ) → ℂ := poly (K c)
  let X : ℝ := Lp p f
  let U : ℝ := Lp 1 (poly c)
  let V : ℝ := Lp q f
  have hX_nn : 0 ≤ X := Lp_nonneg _ _
  have hU_nn : 0 ≤ U := Lp_nonneg _ _
  have hV_nn : 0 ≤ V := Lp_nonneg _ _
  rcases hX_nn.eq_or_lt with hX0 | hX_pos
  · change X ^ (2 : ℕ) ≤ B ^ (2 : ℕ) * U * V
    rw [← hX0, zero_pow (by norm_num)]
    exact mul_nonneg (mul_nonneg (sq_nonneg B) hU_nn) hV_nn
  have hKc_ne : K c ≠ 0 := fun h => hX_pos.ne' (by
    dsimp [X, f]; rw [h, poly_zero]; unfold Lp
    simp [Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by positivity : p⁻¹ ≠ 0)])
  have hc_ne : c ≠ 0 := fun h => hKc_ne (by rw [h, K_zero])
  have hU_pos : 0 < U := lt_of_le_of_ne hU_nn (Ne.symm fun h => hc_ne (poly_eq_zero_of_Lp_eq_zero zero_lt_one c h))
  have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm fun h => hKc_ne (poly_eq_zero_of_Lp_eq_zero (by linarith) (K c) h))
  have hX_le : X ≤ B * Real.sqrt (U * V) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    -- choose δ > 0 with δ^p / X^(p-1) <= ε / 2
    let δ : ℝ := (ε / 2 * X ^ (p - 1)) ^ (1 / p)
    have hδ_pos : 0 < δ := by positivity
    have hδp : δ ^ p / X ^ (p - 1) = ε / 2 := by
      dsimp [δ]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]
      field_simp
    -- smooth dualizing function gcont, continuous & Z^3-periodic
    let ψ : (Fin 3 → ℝ) → ℂ := fun x =>
      starRingEnd ℂ (f x) * (((‖f x‖ ^ (2 : ℕ) + δ ^ (2 : ℕ)) ^ ((p - 2) / 2) : ℝ) : ℂ)
    let gcont : (Fin 3 → ℝ) → ℂ := fun x => ((X ^ (p - 1) : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (ψ x)
    have hψ_cont : Continuous ψ := by
      refine (Complex.continuous_conj.comp (poly_cont (K c))).mul ?_
      refine Complex.continuous_ofReal.comp ?_
      refine (((poly_cont (K c)).norm.pow 2).add continuous_const).rpow_const fun x => Or.inl ?_
      exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hδ_pos 2)).ne'
    have hgcont_cont : Continuous gcont := continuous_const.mul (Complex.continuous_conj.comp hψ_cont)
    have hgcont_per : ∀ x (m : Fin 3 → ℤ), gcont (x + fun i => (m i : ℝ)) = gcont x := by
      intro x m; dsimp [gcont, ψ, f]; rw [poly_periodic (K c) x m]
    have hgcont_Lp : Lp p' gcont ≤ 1 := by
      have hψ_Lp : Lp p' ψ ≤ X ^ (p - 1) := by
        unfold Lp
        have hint : ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖ψ x‖ ^ p' ≤
            ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖f x‖ ^ p := by
          refine MeasureTheory.setIntegral_mono_on
            ((hψ_cont.norm.rpow_const fun _ => Or.inr (by linarith)).continuousOn.integrableOn_compact isCompact_Icc)
            (((poly_cont (K c)).norm.rpow_const fun _ => Or.inr (by linarith)).continuousOn.integrableOn_compact isCompact_Icc)
            measurableSet_Icc fun x _ => ?_
          rw [hp'_eq]
          exact (smooth_dual_bound hp1 hp2 hδ_pos (z := f x)).2.2.2
        refine (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hint (by positivity)).trans_eq ?_
        dsimp [X, Lp]
        rw [← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
        congr 1
        rw [hp'_eq]; field_simp [show p - 1 ≠ 0 by linarith]
      rw [show Lp p' gcont = ‖((X ^ (p - 1) : ℝ) : ℂ)⁻¹‖ * Lp p' (fun x => starRingEnd ℂ (ψ x)) from
        Lp_smul (by linarith) _ _]
      rw [Lp_conj, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc
        (X ^ (p - 1))⁻¹ * Lp p' ψ ≤ (X ^ (p - 1))⁻¹ * X ^ (p - 1) :=
          mul_le_mul_of_nonneg_left hψ_Lp (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have hpair_ge : X - ε / 2 ≤
        (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * starRingEnd ℂ (gcont x)).re := by
      have hrew : ∀ x, (f x * starRingEnd ℂ (gcont x)).re = (X ^ (p - 1))⁻¹ * (f x * ψ x).re := by
        intro x; dsimp [gcont]
        simp [mul_left_comm, Complex.mul_re]
      have hre_int : (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * starRingEnd ℂ (gcont x)).re =
          ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, (X ^ (p - 1))⁻¹ * (f x * ψ x).re := by
        have hi : Integrable (fun x => f x * starRingEnd ℂ (gcont x)) (volume.restrict (Set.Icc (0 : Fin 3 → ℝ) 1)) :=
          ((poly_cont (K c)).mul (Complex.continuous_conj.comp hgcont_cont)).continuousOn.integrableOn_compact isCompact_Icc
        have hcomm := Complex.reCLM.integral_comp_comm hi
        change Complex.reCLM (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * starRingEnd ℂ (gcont x)) = _
        rw [← hcomm]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ => hrew x
      rw [hre_int, MeasureTheory.integral_const_mul]
      have hlb : (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖f x‖ ^ p) - δ ^ p ≤
          ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, (f x * ψ x).re := by
        have hpt : ∀ x, ‖f x‖ ^ p - δ ^ p ≤ (f x * ψ x).re := fun x => by
          linarith [(smooth_dual_bound hp1 hp2 hδ_pos (z := f x)).2.2.1]
        have hi1 : IntegrableOn (fun x => ‖f x‖ ^ p - δ ^ p) (Set.Icc (0 : Fin 3 → ℝ) 1) :=
          (((poly_cont (K c)).norm.rpow_const fun _ => Or.inr (by linarith)).sub continuous_const).continuousOn.integrableOn_compact isCompact_Icc
        have hi2 : IntegrableOn (fun x => (f x * ψ x).re) (Set.Icc (0 : Fin 3 → ℝ) 1) :=
          (Complex.continuous_re.comp ((poly_cont (K c)).mul hψ_cont)).continuousOn.integrableOn_compact isCompact_Icc
        have h := MeasureTheory.setIntegral_mono_on hi1 hi2 measurableSet_Icc fun x _ => hpt x
        have hsub_i : ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, (‖f x‖ ^ p - δ ^ p) =
            (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖f x‖ ^ p) - δ ^ p := by
          have hia : IntegrableOn (fun x => ‖f x‖ ^ p) (Set.Icc (0 : Fin 3 → ℝ) 1) :=
            ((poly_cont (K c)).norm.rpow_const fun _ => Or.inr (by linarith)).continuousOn.integrableOn_compact isCompact_Icc
          have hib : IntegrableOn (fun _ : Fin 3 → ℝ => δ ^ p) (Set.Icc (0 : Fin 3 → ℝ) 1) :=
            continuous_const.continuousOn.integrableOn_compact isCompact_Icc
          rw [MeasureTheory.integral_sub hia hib]
          simp [Measure.real, volume_Icc3_eq_one]
        rw [hsub_i] at h; exact h
      have hXp : ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖f x‖ ^ p = X ^ p := by
        dsimp [X, Lp]
        rw [← Real.rpow_mul (integral_nonneg fun _ => by positivity),
          one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]
      have hlb' : X ^ p - δ ^ p ≤ ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, (f x * ψ x).re := by
        linarith [hlb, hXp]
      calc
        X - ε / 2 = (X ^ (p - 1))⁻¹ * (X ^ p - δ ^ p) := by
          rw [← hδp, mul_sub, show (X ^ (p - 1))⁻¹ * X ^ p = X by
            rw [← Real.rpow_neg hX_pos.le, ← Real.rpow_add hX_pos]; simp]
          ring
        _ ≤ (X ^ (p - 1))⁻¹ * ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, (f x * ψ x).re :=
          mul_le_mul_of_nonneg_left hlb' (by positivity)
    -- Fejér approximate gcont by trig poly g0 with Lp p' (poly g0) <= 1 and pairing error <= ε/2
    let η0 : ℝ := ε / (2 * (X + 1))
    obtain ⟨g0, hg0_unif, _, _, _, hg0_Lp⟩ := fejer_approx hgcont_cont hgcont_per (by positivity : 0 < η0)
    have hg0_Lp_le : Lp p' (poly g0) ≤ 1 := (hg0_Lp p' hp'1.le).trans hgcont_Lp
    have hpair_g0 : X - ε ≤
        ‖∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * starRingEnd ℂ (poly g0 x)‖ := by
      have hdiff_le : ‖∫ x in Set.Icc (0 : Fin 3 → ℝ) 1,
          f x * starRingEnd ℂ (gcont x - poly g0 x)‖ ≤ ε / 2 := by
        calc
          ‖∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * starRingEnd ℂ (gcont x - poly g0 x)‖
            ≤ ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖f x‖ * ‖gcont x - poly g0 x‖ := by
              refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
              refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
              rw [norm_mul, Complex.norm_conj]
          _ ≤ ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖f x‖ * η0 :=
              MeasureTheory.setIntegral_mono_on
                (((poly_cont (K c)).norm.mul (hgcont_cont.sub (poly_cont g0)).norm).continuousOn.integrableOn_compact isCompact_Icc)
                (((poly_cont (K c)).norm.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc)
                measurableSet_Icc fun x _ => mul_le_mul_of_nonneg_left (hg0_unif x) (norm_nonneg _)
          _ = Lp 1 f * η0 := by
              rw [MeasureTheory.integral_mul_const]; unfold Lp; simp
          _ ≤ X * η0 := mul_le_mul_of_nonneg_right (Lp_le_Lp_of_le zero_lt_one hp1.le (poly_cont (K c))) (by positivity)
          _ ≤ ε / 2 := by
              dsimp [η0]
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith
      have hsplit : (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * starRingEnd ℂ (gcont x)) -
          (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * starRingEnd ℂ (poly g0 x)) =
          ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * starRingEnd ℂ (gcont x - poly g0 x) := by
        have hia : IntegrableOn (fun x => f x * starRingEnd ℂ (gcont x)) (Set.Icc (0 : Fin 3 → ℝ) 1) :=
          ((poly_cont (K c)).mul (Complex.continuous_conj.comp hgcont_cont)).continuousOn.integrableOn_compact isCompact_Icc
        have hib : IntegrableOn (fun x => f x * starRingEnd ℂ (poly g0 x)) (Set.Icc (0 : Fin 3 → ℝ) 1) :=
          ((poly_cont (K c)).mul (Complex.continuous_conj.comp (poly_cont g0))).continuousOn.integrableOn_compact isCompact_Icc
        rw [← MeasureTheory.integral_sub hia hib]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ => by simp [mul_sub]
      have h1 : X - ε / 2 ≤ ‖∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * starRingEnd ℂ (gcont x)‖ :=
        hpair_ge.trans (Complex.re_le_norm _)
      have h2 := norm_add_le
        (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * starRingEnd ℂ (poly g0 x))
        (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * starRingEnd ℂ (gcont x - poly g0 x))
      rw [← hsplit, add_sub_cancel] at h2
      rw [hsplit] at h2
      linarith
    -- replace g0 by analytic g1 = CK2^-1 • K g0
    let g1 : (Fin 3 → ℤ) →₀ ℂ := ((CK2 : ℂ)⁻¹) • K g0
    have hg1_supp : ∀ k ∈ g1.support, ∀ i, 0 ≤ k i := fun k hk => by
      have : k ∈ (K g0).support := Finsupp.support_smul hk
      exact K_support this
    have hg1_K : K g1 = g1 := K_eq_self_of_support hg1_supp
    have hg1_Lp : Lp p' (poly g1) ≤ 1 := by
      have hrew : poly g1 = fun x => ((CK2 : ℂ)⁻¹) * poly (K g0) x := by ext x; exact poly_smul _ _ _
      rw [hrew, Lp_smul (by linarith), norm_inv, Complex.norm_real, Real.norm_of_nonneg hCK2_pos.le]
      calc
        CK2⁻¹ * Lp p' (poly (K g0)) ≤ CK2⁻¹ * (CK2 * Lp p' (poly g0)) :=
          mul_le_mul_of_nonneg_left (hCK2_le g0) (by positivity)
        _ = Lp p' (poly g0) := by field_simp
        _ ≤ 1 := hg0_Lp_le
    have hpair_g1 : CK2⁻¹ * (X - ε) ≤
        ‖∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * starRingEnd ℂ (poly g1 x)‖ := by
      have hrew : ∀ x, f x * starRingEnd ℂ (poly g1 x) =
          ((CK2 : ℂ)⁻¹) * (f x * starRingEnd ℂ (poly (K g0) x)) := by
        intro x; rw [poly_smul]; simp [mul_left_comm]
      simp_rw [hrew, MeasureTheory.integral_const_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hCK2_pos.le]
      have horth : ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * starRingEnd ℂ (poly (K g0) x) =
          ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * starRingEnd ℂ (poly g0 x) := by
        have h1 := integral_poly_K_mul_conj g0 (K c) (fun k hk => K_support hk)
        have h2 := congrArg (starRingEnd ℂ) h1
        have hconj_i : ∀ d : (Fin 3 → ℤ) →₀ ℂ,
            starRingEnd ℂ (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, poly d x * starRingEnd ℂ (f x)) =
            ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * starRingEnd ℂ (poly d x) := by
          intro d
          have hi : Integrable (fun x => poly d x * starRingEnd ℂ (f x)) (volume.restrict (Set.Icc (0 : Fin 3 → ℝ) 1)) :=
            ((poly_cont d).mul (Complex.continuous_conj.comp (poly_cont (K c)))).continuousOn.integrableOn_compact isCompact_Icc
          have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hi
          change Complex.conjCLE.toContinuousLinearMap (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, poly d x * starRingEnd ℂ (f x)) = _
          rw [← hcomm]
          exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ => by simp [mul_comm]
        rw [hconj_i, hconj_i] at h2
        exact h2
      rw [horth]
      exact mul_le_mul_of_nonneg_left hpair_g0 (by positivity)
    -- truncate poly g1 smoothly at t = sqrt(V / U)
    let t : ℝ := Real.sqrt (V / U)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hV_pos hU_pos)
    obtain ⟨φ, hφ_supp, hφ_bd, hdiff_g1_φ⟩ := smooth_trunc_decomp hq'1 hp'1
      rfl hCK_pos hA_pos ht_pos hCK_le hA_all hg1_K hg1_Lp
    -- combine Term 1 (orthogonality + L^1-L^∞) and Term 2 (Hölder L^q-L^{q'})
    have hsplit_pair : ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * starRingEnd ℂ (poly g1 x) =
        (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, poly c x * starRingEnd ℂ (poly φ x)) +
        (∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * starRingEnd ℂ (poly (g1 - φ) x)) := by
      rw [← integral_poly_K_mul_conj c φ hφ_supp]
      have hia : IntegrableOn (fun x => f x * starRingEnd ℂ (poly φ x)) (Set.Icc (0 : Fin 3 → ℝ) 1) :=
        ((poly_cont (K c)).mul (Complex.continuous_conj.comp (poly_cont φ))).continuousOn.integrableOn_compact isCompact_Icc
      have hib : IntegrableOn (fun x => f x * starRingEnd ℂ (poly (g1 - φ) x)) (Set.Icc (0 : Fin 3 → ℝ) 1) :=
        ((poly_cont (K c)).mul (Complex.continuous_conj.comp (poly_cont (g1 - φ)))).continuousOn.integrableOn_compact isCompact_Icc
      rw [← MeasureTheory.integral_add hia hib]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
      rw [poly_sub, map_sub]; ring
    have hterm1 : ‖∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, poly c x * starRingEnd ℂ (poly φ x)‖ ≤
        4 * A * t * U := by
      calc
        ‖∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, poly c x * starRingEnd ℂ (poly φ x)‖
          ≤ ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly c x‖ * ‖poly φ x‖ := by
            refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
            exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ => by
              rw [norm_mul, Complex.norm_conj]
        _ ≤ ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly c x‖ * (4 * A * t) :=
            MeasureTheory.setIntegral_mono_on
              (((poly_cont c).norm.mul (poly_cont φ).norm).continuousOn.integrableOn_compact isCompact_Icc)
              (((poly_cont c).norm.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc)
              measurableSet_Icc fun x hx => mul_le_mul_of_nonneg_left (hφ_bd x hx) (norm_nonneg _)
        _ = 4 * A * t * U := by
            rw [MeasureTheory.integral_mul_const]
            dsimp [U, Lp]
            rw [one_div_one, Real.rpow_one]
            simp_rw [Real.rpow_one]
            ring
    have hterm2 : ‖∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * starRingEnd ℂ (poly (g1 - φ) x)‖ ≤
        (2 * CK + 4 * A) / t * V := by
      calc
        ‖∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * starRingEnd ℂ (poly (g1 - φ) x)‖
          ≤ Lp q f * Lp q' (fun x => starRingEnd ℂ (poly (g1 - φ) x)) :=
            norm_integral_mul_le_Lp hq1 hq'1 hqq' (poly_cont (K c))
              (Complex.continuous_conj.comp (poly_cont (g1 - φ)))
        _ = V * Lp q' (poly (g1 - φ)) := by rw [Lp_conj]
        _ ≤ V * ((2 * CK + 4 * A) / t) := mul_le_mul_of_nonneg_left hdiff_g1_φ hV_nn
        _ = (2 * CK + 4 * A) / t * V := by ring
    have hcomb : CK2⁻¹ * (X - ε) ≤ 4 * A * t * U + (2 * CK + 4 * A) / t * V := by
      calc
        CK2⁻¹ * (X - ε) ≤ ‖∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * starRingEnd ℂ (poly g1 x)‖ := hpair_g1
        _ ≤ ‖∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, poly c x * starRingEnd ℂ (poly φ x)‖ +
            ‖∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, f x * starRingEnd ℂ (poly (g1 - φ) x)‖ := by
            rw [hsplit_pair]; exact norm_add_le _ _
        _ ≤ 4 * A * t * U + (2 * CK + 4 * A) / t * V := add_le_add hterm1 hterm2
    have htu : t * U = Real.sqrt (U * V) := by
      dsimp [t]
      calc
        Real.sqrt (V / U) * U = Real.sqrt (V / U) * Real.sqrt (U ^ (2 : ℕ)) := by
          rw [Real.sqrt_sq hU_nn]
        _ = Real.sqrt (V / U * U ^ (2 : ℕ)) := (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (U * V) := by congr 1; field_simp
    have hvt : V / t = Real.sqrt (U * V) := by
      dsimp [t]
      have : V = Real.sqrt (V ^ (2 : ℕ)) := (Real.sqrt_sq hV_nn).symm
      calc
        V / Real.sqrt (V / U) = Real.sqrt (V ^ (2 : ℕ)) / Real.sqrt (V / U) := by rw [← this]
        _ = Real.sqrt (V ^ (2 : ℕ) / (V / U)) := (Real.sqrt_div (by positivity) _).symm
        _ = Real.sqrt (U * V) := by congr 1; field_simp
    have hrhs : 4 * A * t * U + (2 * CK + 4 * A) / t * V = (2 * CK + 8 * A) * Real.sqrt (U * V) := by
      rw [show 4 * A * t * U = 4 * A * (t * U) by ring,
        show (2 * CK + 4 * A) / t * V = (2 * CK + 4 * A) * (V / t) by ring, htu, hvt]
      ring
    rw [hrhs] at hcomb
    have hmul := mul_le_mul_of_nonneg_left hcomb hCK2_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hCK2_pos.ne', one_mul] at hmul
    dsimp [B]
    linarith
  have hsq := pow_le_pow_left₀ hX_nn hX_le 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hU_nn hV_nn), ← mul_assoc] at hsq
  exact hsq

end OMA.R_threefold_riesz_projection_interpolation_inequality_p_0102_R1_H2_R1
