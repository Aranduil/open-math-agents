import OMAStatements.S_mo_182628_c2

namespace OMA.Proof_mo_182628_c2

open OMA.S_mo_182628_c2
open Polynomial MeasureTheory

/-! ### Section 1: Logarithmic Weight Integrability, Exact Moments, and Positive Definiteness -/

private lemma log_one_div_eq (x : ℝ) : Real.log (1 / x) = -Real.log x := by
  rw [one_div, Real.log_inv]

private lemma log_one_div_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Real.log (1 / x) := by
  rw [log_one_div_eq]
  exact neg_pos.mpr (Real.log_neg hx.1 hx.2)

private lemma intervalIntegrable_mul_log_one_div {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.uIcc 0 1)) :
    IntervalIntegrable (fun x => g x * Real.log (1 / x)) volume 0 1 := by
  have h1 : IntervalIntegrable (fun x => g x * Real.log x) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.continuousOn_mul hg
  have hfun : (fun x => g x * Real.log (1 / x)) = fun x => -(g x * Real.log x) := by
    ext x; rw [log_one_div_eq, mul_neg]
  rw [hfun]
  exact h1.neg

private lemma integrableOn_Ioo_mul_log_one_div {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.uIcc 0 1)) :
    IntegrableOn (fun x => g x * Real.log (1 / x)) (Set.Ioo 0 1) volume := by
  have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
    (intervalIntegrable_mul_log_one_div hg)
  exact h1.mono_set Set.Ioo_subset_Ioc_self

private lemma logMoment_integral (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k * Real.log (1 / x)) (Set.Ioo 0 1) volume ∧
    (∫ x in Set.Ioo (0 : ℝ) 1, x ^ k * Real.log (1 / x)) = logMoment k := by
  refine ⟨integrableOn_Ioo_mul_log_one_div (continuous_pow k).continuousOn, ?_⟩
  set c : ℝ := (k : ℝ) + 1
  have hc : 0 < c := by positivity
  have hc0 : c ≠ 0 := hc.ne'
  set F : ℝ → ℝ := fun x => -(x ^ (k + 1) / c) * Real.log x + x ^ (k + 1) / c ^ 2
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (x ^ k * Real.log (1 / x)) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hp : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (c * x ^ k) x := by
      simpa [c, Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (k + 1) x
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ (k + 1) / c)) (-(c * x ^ k / c)) x :=
      (hp.div_const c).neg
    have h2 : HasDerivAt (fun t : ℝ => -(t ^ (k + 1) / c) * Real.log t)
        (-(c * x ^ k / c) * Real.log x + -(x ^ (k + 1) / c) * x⁻¹) x :=
      h1.mul (Real.hasDerivAt_log hx0)
    have h3 : HasDerivAt (fun t : ℝ => t ^ (k + 1) / c ^ 2) (c * x ^ k / c ^ 2) x :=
      hp.div_const (c ^ 2)
    have hdeq : -(c * x ^ k / c) * Real.log x + -(x ^ (k + 1) / c) * x⁻¹ + c * x ^ k / c ^ 2 =
        x ^ k * Real.log (1 / x) := by
      rw [log_one_div_eq]
      field_simp [hc0, hx0]
      ring
    exact hdeq ▸ h2.add h3
  have ht0 : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hlog : Filter.Tendsto (fun x : ℝ => Real.log x * x ^ ((k + 1 : ℕ) : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_log_mul_rpow_nhdsGT_zero (by positivity)
    have ht1 : Filter.Tendsto (fun x : ℝ => -(x ^ (k + 1) / c) * Real.log x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hmul := (hlog.const_mul (-1 / c))
      simp only [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Real.rpow_natCast]
      ring
    have ht2 : Filter.Tendsto (fun x : ℝ => x ^ (k + 1) / c ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hcont : Continuous (fun x : ℝ => x ^ (k + 1) / c ^ 2) :=
        (continuous_pow (k + 1)).div_const _
      have hval : (0 : ℝ) ^ (k + 1) / c ^ 2 = 0 := by simp
      simpa [hval] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa [F] using ht1.add ht2
  have ht1 : Filter.Tendsto F (nhdsWithin 1 (Set.Iio 1)) (nhds (logMoment k)) := by
    have hcont : ContinuousAt F 1 := by
      refine ContinuousAt.add ?_ ?_
      · exact ((((continuous_pow (k + 1)).div_const c).neg).continuousAt).mul
          (Real.continuousAt_log one_ne_zero)
      · exact ((continuous_pow (k + 1)).div_const (c ^ 2)).continuousAt
    have hval : F 1 = logMoment k := by
      simp [F, logMoment, c]
    simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hint : IntervalIntegrable (fun x : ℝ => x ^ k * Real.log (1 / x)) volume 0 1 :=
    intervalIntegrable_mul_log_one_div (continuous_pow k).continuousOn
  have hival := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    zero_lt_one hderiv hint ht0 ht1
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hival
  simpa using hival

private lemma logInner_integrable (f g : Polynomial ℝ) :
    IntegrableOn (fun x => f.eval x * g.eval x * Real.log (1 / x)) (Set.Ioo 0 1) volume :=
  integrableOn_Ioo_mul_log_one_div (f.continuous.mul g.continuous).continuousOn

private lemma logInner_symm (f g : Polynomial ℝ) : logInner f g = logInner g f := by
  unfold logInner
  congr 1; ext x; ring

private lemma logInner_add_left (f₁ f₂ g : Polynomial ℝ) :
    logInner (f₁ + f₂) g = logInner f₁ g + logInner f₂ g := by
  unfold logInner
  have hfun : (fun x => (f₁ + f₂).eval x * g.eval x * Real.log (1 / x)) =
      (fun x => f₁.eval x * g.eval x * Real.log (1 / x) +
        f₂.eval x * g.eval x * Real.log (1 / x)) := by
    ext x; simp only [Polynomial.eval_add]; ring
  rw [hfun, integral_add (logInner_integrable f₁ g) (logInner_integrable f₂ g)]

private lemma logInner_add_right (f g₁ g₂ : Polynomial ℝ) :
    logInner f (g₁ + g₂) = logInner f g₁ + logInner f g₂ := by
  rw [logInner_symm, logInner_add_left, logInner_symm, logInner_symm g₂ f]

private lemma logInner_smul_left (c : ℝ) (f g : Polynomial ℝ) :
    logInner (c • f) g = c * logInner f g := by
  unfold logInner
  have hfun : (fun x => (c • f).eval x * g.eval x * Real.log (1 / x)) =
      (fun x => c * (f.eval x * g.eval x * Real.log (1 / x))) := by
    ext x; simp [Polynomial.eval_smul, smul_eq_mul, mul_assoc]
  rw [hfun, integral_const_mul]

private lemma logInner_smul_right (c : ℝ) (f g : Polynomial ℝ) :
    logInner f (c • g) = c * logInner f g := by
  rw [logInner_symm, logInner_smul_left, logInner_symm]

private lemma logInner_zero_left (g : Polynomial ℝ) : logInner 0 g = 0 := by
  simp [logInner]

private lemma logInner_zero_right (f : Polynomial ℝ) : logInner f 0 = 0 := by
  simp [logInner]

private lemma logInner_neg_left (f g : Polynomial ℝ) : logInner (-f) g = -logInner f g := by
  have := logInner_smul_left (-1) f g
  simpa using this

private lemma logInner_sub_left (f₁ f₂ g : Polynomial ℝ) :
    logInner (f₁ - f₂) g = logInner f₁ g - logInner f₂ g := by
  rw [sub_eq_add_neg, logInner_add_left, logInner_neg_left, ← sub_eq_add_neg]

private lemma logInner_sub_right (f g₁ g₂ : Polynomial ℝ) :
    logInner f (g₁ - g₂) = logInner f g₁ - logInner f g₂ := by
  rw [logInner_symm, logInner_sub_left, logInner_symm, logInner_symm g₂ f]

private lemma logInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ)
    (g : Polynomial ℝ) :
    logInner (∑ i ∈ s, f i) g = ∑ i ∈ s, logInner (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logInner_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, logInner_add_left, ih, Finset.sum_insert ha]

private lemma logInner_sum_right {ι : Type*} (s : Finset ι) (f : Polynomial ℝ)
    (g : ι → Polynomial ℝ) :
    logInner f (∑ i ∈ s, g i) = ∑ i ∈ s, logInner f (g i) := by
  rw [logInner_symm, logInner_sum_left]
  exact Finset.sum_congr rfl (fun i _ => logInner_symm _ _)

private lemma logInner_mul_X (f g : Polynomial ℝ) :
    logInner (X * f) g = logInner f (X * g) := by
  unfold logInner
  congr 1; ext x; simp only [Polynomial.eval_mul, Polynomial.eval_X]; ring

private lemma logInner_X_pow (i j : ℕ) :
    logInner (X ^ i) (X ^ j) = logMoment (i + j) := by
  unfold logInner
  have hfun : (fun x : ℝ => (X ^ i : Polynomial ℝ).eval x *
      (X ^ j : Polynomial ℝ).eval x * Real.log (1 / x)) =
      (fun x : ℝ => x ^ (i + j) * Real.log (1 / x)) := by
    ext x; simp only [Polynomial.eval_pow, Polynomial.eval_X, pow_add]
  rw [hfun]
  exact (logMoment_integral (i + j)).2

private lemma poly_eq_zero_of_ae_eq_zero_Ioo (h : Polynomial ℝ)
    (hae : Filter.Eventually (fun x => h.eval x = 0)
      (MeasureTheory.ae (volume.restrict (Set.Ioo (0 : ℝ) 1)))) :
    h = 0 := by
  by_contra hne
  have hnull1 : volume ({x : ℝ | h.eval x = 0}) = 0 := by
    have hfin : ({x : ℝ | h.eval x = 0} : Set ℝ).Finite := by
      refine (h.roots.toFinset.finite_toSet).subset ?_
      intro x hx
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hx
    exact hfin.measure_zero volume
  have hnull2 : volume (Set.Ioo (0 : ℝ) 1 ∩ {x : ℝ | h.eval x ≠ 0}) = 0 := by
    rw [MeasureTheory.ae_iff] at hae
    rw [Measure.restrict_apply_eq_zero' measurableSet_Ioo] at hae
    rwa [Set.inter_comm]
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆
      {x : ℝ | h.eval x = 0} ∪ (Set.Ioo (0 : ℝ) 1 ∩ {x : ℝ | h.eval x ≠ 0}) := by
    intro x hx
    by_cases h0 : h.eval x = 0
    · exact Or.inl h0
    · exact Or.inr ⟨hx, h0⟩
  have hvol0 : volume (Set.Ioo (0 : ℝ) 1) = 0 := by
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff]
    exact ⟨hnull1, hnull2⟩
  have hvol1 : volume (Set.Ioo (0 : ℝ) 1) = 1 := by
    simp [Real.volume_Ioo]
  rw [hvol1] at hvol0
  exact one_ne_zero hvol0

private lemma integral_poly_nonneg_pos (h : Polynomial ℝ) (hne : h ≠ 0)
    (hnn : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ h.eval x) :
    0 < ∫ x in Set.Ioo (0 : ℝ) 1, h.eval x * Real.log (1 / x) := by
  have hint : IntegrableOn (fun x => h.eval x * Real.log (1 / x)) (Set.Ioo 0 1) volume :=
    integrableOn_Ioo_mul_log_one_div h.continuous.continuousOn
  have hae_nn : Filter.EventuallyLE (MeasureTheory.ae (volume.restrict (Set.Ioo (0 : ℝ) 1)))
      0 (fun x => h.eval x * Real.log (1 / x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (hnn x hx) (log_one_div_pos hx).le
  have hge : 0 ≤ ∫ x in Set.Ioo (0 : ℝ) 1, h.eval x * Real.log (1 / x) :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioo
      (fun x hx => mul_nonneg (hnn x hx) (log_one_div_pos hx).le)
  refine lt_of_le_of_ne hge (fun heq => hne ?_)
  have hz : Filter.EventuallyEq (MeasureTheory.ae (volume.restrict (Set.Ioo (0 : ℝ) 1)))
      (fun x => h.eval x * Real.log (1 / x)) 0 :=
    (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae hae_nn hint).mp heq.symm
  refine poly_eq_zero_of_ae_eq_zero_Ioo h ?_
  filter_upwards [hz, ae_restrict_mem measurableSet_Ioo] with x hxz hx
  have hlog : Real.log (1 / x) ≠ 0 := (log_one_div_pos hx).ne'
  exact (mul_eq_zero.mp hxz).resolve_right hlog

private lemma integral_poly_const_sign_ne_zero (h : Polynomial ℝ) (hne : h ≠ 0)
    (hsign : (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ h.eval x) ∨
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, h.eval x ≤ 0)) :
    (∫ x in Set.Ioo (0 : ℝ) 1, h.eval x * Real.log (1 / x)) ≠ 0 := by
  rcases hsign with hpos | hneg
  · exact (integral_poly_nonneg_pos h hne hpos).ne'
  · have hpos' : 0 < ∫ x in Set.Ioo (0 : ℝ) 1, (-h).eval x * Real.log (1 / x) :=
      integral_poly_nonneg_pos (-h) (neg_ne_zero.mpr hne)
        (fun x hx => by simpa using neg_nonneg.mpr (hneg x hx))
    have heq : (∫ x in Set.Ioo (0 : ℝ) 1, (-h).eval x * Real.log (1 / x)) =
        -(∫ x in Set.Ioo (0 : ℝ) 1, h.eval x * Real.log (1 / x)) := by
      simp only [Polynomial.eval_neg, neg_mul, integral_neg]
    linarith

private lemma logInner_self_nonneg (f : Polynomial ℝ) : 0 ≤ logInner f f := by
  unfold logInner
  exact MeasureTheory.setIntegral_nonneg measurableSet_Ioo
    (fun x hx => mul_nonneg (mul_self_nonneg _) (log_one_div_pos hx).le)

private lemma logInner_self_pos {f : Polynomial ℝ} (hf : f ≠ 0) : 0 < logInner f f := by
  have h := integral_poly_nonneg_pos (f * f) (mul_ne_zero hf hf)
    (fun x _ => by simpa [Polynomial.eval_mul] using mul_self_nonneg (f.eval x))
  simpa [logInner, Polynomial.eval_mul] using h

private lemma logInner_self_eq_zero_iff (f : Polynomial ℝ) : logInner f f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    by_contra hf
    exact (logInner_self_pos hf).ne' h0
  · rintro rfl
    exact logInner_zero_left 0

private noncomputable def polyOfVec {n : ℕ} (v : Fin n → ℝ) : Polynomial ℝ :=
  ∑ i : Fin n, v i • X ^ i.1

private lemma polyOfVec_coeff {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    (polyOfVec v).coeff i.1 = v i := by
  unfold polyOfVec
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_smul, Polynomial.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm)
    simp [this]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma polyOfVec_eq_zero_iff {n : ℕ} (v : Fin n → ℝ) :
    polyOfVec v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have := congr_arg (fun p : Polynomial ℝ => p.coeff i.1) h
    simpa [polyOfVec_coeff] using this
  · rintro rfl
    simp [polyOfVec]

private lemma logInner_polyOfVec {n : ℕ} (v w : Fin n → ℝ) :
    logInner (polyOfVec v) (polyOfVec w) =
      ∑ i : Fin n, ∑ j : Fin n, v i * hankelMat n i j * w j := by
  unfold polyOfVec
  rw [logInner_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [logInner_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [logInner_smul_left, logInner_smul_right, logInner_X_pow]
  simp only [hankelMat, Matrix.of_apply]
  ring

private lemma hankelMat_posDef (n : ℕ) : (hankelMat n).PosDef := by
  have hherm : (hankelMat n).IsHermitian := by
    ext i j
    simp [hankelMat, add_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm ?_
  intro v hv
  have hne : polyOfVec v ≠ 0 := fun h => hv ((polyOfVec_eq_zero_iff v).mp h)
  have hpos : 0 < logInner (polyOfVec v) (polyOfVec v) := logInner_self_pos hne
  rw [logInner_polyOfVec] at hpos
  have heq : dotProduct (star v) ((hankelMat n).mulVec v) =
      ∑ i : Fin n, ∑ j : Fin n, v i * hankelMat n i j * v j := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rwa [heq]

private lemma part1 :
    (∀ k : ℕ,
      IntegrableOn (fun x : ℝ => x ^ k * Real.log (1 / x)) (Set.Ioo 0 1) volume ∧
      (∫ x in Set.Ioo (0 : ℝ) 1, x ^ k * Real.log (1 / x)) = logMoment k) ∧
    (∀ f : Polynomial ℝ, 0 ≤ logInner f f ∧ (logInner f f = 0 ↔ f = 0)) ∧
    (∀ n : ℕ,
      (∀ v : Fin n → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, v i * hankelMat n i j * v j) ∧
      0 < hankelDet n) := by
  refine ⟨logMoment_integral,
    fun f => ⟨logInner_self_nonneg f, logInner_self_eq_zero_iff f⟩,
    fun n => ⟨?_, (hankelMat_posDef n).det_pos⟩⟩
  intro v hv
  have hne : polyOfVec v ≠ 0 := fun h => hv ((polyOfVec_eq_zero_iff v).mp h)
  simpa [logInner_polyOfVec] using logInner_self_pos hne

/-! ### Section 2: Gram-Schmidt Monic & Orthonormal Polynomials -/

private noncomputable def monicP : ℕ → Polynomial ℝ
  | n => X ^ n -
      ∑ k : Fin n,
        (logInner (X ^ n) (monicP k.1) / logInner (monicP k.1) (monicP k.1)) • monicP k.1

private lemma monicP_spec (n : ℕ) :
    (monicP n).natDegree = n ∧
    (monicP n).Monic ∧
    (∀ k, k < n → logInner (monicP n) (monicP k) = 0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hdef : monicP n = X ^ n -
        ∑ k : Fin n,
          (logInner (X ^ n) (monicP k.1) / logInner (monicP k.1) (monicP k.1)) • monicP k.1 := by
      conv_lhs => unfold monicP
    set S : Polynomial ℝ := ∑ k : Fin n,
      (logInner (X ^ n) (monicP k.1) / logInner (monicP k.1) (monicP k.1)) • monicP k.1
    have hSdeg : S.degree < (X ^ n : Polynomial ℝ).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k _ => ?_
      refine lt_of_le_of_lt (Polynomial.degree_smul_le _ _) ?_
      have hkm : (monicP k.1).Monic := (ih k.1 k.2).2.1
      rw [Polynomial.degree_eq_natDegree hkm.ne_zero, (ih k.1 k.2).1]
      exact WithBot.coe_lt_coe.mpr k.2
    have hmon : (monicP n).Monic := by
      rw [hdef]
      exact (Polynomial.monic_X_pow n).sub_of_left hSdeg
    have hdeg : (monicP n).natDegree = n := by
      have hd : (monicP n).degree = (n : WithBot ℕ) := by
        rw [hdef, Polynomial.degree_sub_eq_left_of_degree_lt hSdeg, Polynomial.degree_X_pow]
      exact Polynomial.natDegree_eq_of_degree_eq_some hd
    refine ⟨hdeg, hmon, ?_⟩
    intro j hj
    rw [hdef, logInner_sub_left, logInner_sum_left]
    have hsum : ∑ k : Fin n, logInner
        ((logInner (X ^ n) (monicP k.1) / logInner (monicP k.1) (monicP k.1)) • monicP k.1)
        (monicP j) = logInner (X ^ n) (monicP j) := by
      rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin n)]
      · rw [logInner_smul_left]
        have hpos : logInner (monicP j) (monicP j) ≠ 0 :=
          (logInner_self_pos (ih j hj).2.1.ne_zero).ne'
        exact div_mul_cancel₀ _ hpos
      · intro k _ hkj
        rw [logInner_smul_left]
        have horth : logInner (monicP k.1) (monicP j) = 0 := by
          rcases lt_or_gt_of_ne (fun h : k.1 = j => hkj (Fin.ext h)) with hlt | hgt
          · rw [logInner_symm]
            exact (ih j hj).2.2 k.1 hlt
          · exact (ih k.1 k.2).2.2 j hgt
        rw [horth, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum, sub_self]

private lemma monicP_natDegree (n : ℕ) : (monicP n).natDegree = n := (monicP_spec n).1
private lemma monicP_monic (n : ℕ) : (monicP n).Monic := (monicP_spec n).2.1
private lemma monicP_ne_zero (n : ℕ) : monicP n ≠ 0 := (monicP_monic n).ne_zero
private lemma monicP_orth_lt_idx {n k : ℕ} (hk : k < n) :
    logInner (monicP n) (monicP k) = 0 := (monicP_spec n).2.2 k hk

private lemma monicP_orth_ne {n m : ℕ} (hnm : n ≠ m) :
    logInner (monicP n) (monicP m) = 0 := by
  rcases lt_or_gt_of_ne hnm with hlt | hgt
  · rw [logInner_symm]; exact monicP_orth_lt_idx hlt
  · exact monicP_orth_lt_idx hgt

private lemma poly_eq_sum_basis (q : ℕ → Polynomial ℝ) (hdeg : ∀ k, (q k).natDegree = k)
    (hle : ∀ k, (q k).leadingCoeff ≠ 0) :
    ∀ (n : ℕ) (f : Polynomial ℝ), (f = 0 ∨ f.natDegree < n) →
      ∃ c : Fin n → ℝ, f = ∑ k : Fin n, c k • q k.1 := by
  intro n
  induction n with
  | zero =>
    intro f hf
    rcases hf with rfl | hlt
    · exact ⟨Fin.elim0, by simp⟩
    · exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro f hf
    by_cases hlow : f = 0 ∨ f.natDegree < n
    · obtain ⟨c, hc⟩ := ih f hlow
      refine ⟨Fin.snoc c 0, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, hc]
    · push Not at hlow
      have hfn : f.natDegree = n := by
        rcases hf with h0 | hlt
        · exact absurd h0 hlow.1
        · omega
      set α : ℝ := f.leadingCoeff / (q n).leadingCoeff
      set g : Polynomial ℝ := f - α • q n
      have hg : g = 0 ∨ g.natDegree < n := by
        by_cases hg0 : g = 0
        · exact Or.inl hg0
        · refine Or.inr ?_
          rw [Polynomial.natDegree_lt_iff_degree_lt hg0]
          have hle_deg : g.degree ≤ (n : WithBot ℕ) := by
            refine le_trans (Polynomial.degree_sub_le _ _) (max_le ?_ ?_)
            · rw [Polynomial.degree_eq_natDegree hlow.1, hfn]
            · refine le_trans (Polynomial.degree_smul_le _ _) ?_
              have hqn0 : q n ≠ 0 := by
                intro h0; exact hle n (by simp [h0])
              rw [Polynomial.degree_eq_natDegree hqn0, hdeg n]
          refine lt_of_le_of_ne hle_deg ?_
          intro hge
          have hgn : g.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hge
          have hcoeff : g.coeff n = 0 := by
            simp only [g, Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul, α]
            have h1 : f.coeff n = f.leadingCoeff := by rw [Polynomial.leadingCoeff, hfn]
            have h2 : (q n).coeff n = (q n).leadingCoeff := by rw [Polynomial.leadingCoeff, hdeg n]
            rw [h1, h2, div_mul_cancel₀ _ (hle n), sub_self]
          have hlead : g.coeff n ≠ 0 := by
            rw [← hgn]; exact Polynomial.leadingCoeff_ne_zero.mpr hg0
          exact hlead hcoeff
      obtain ⟨c, hc⟩ := ih g hg
      refine ⟨Fin.snoc c α, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      rw [← hc]
      simp only [g]
      abel

private lemma monicP_orth_of_lt (n : ℕ) (f : Polynomial ℝ) (hf : f = 0 ∨ f.natDegree < n) :
    logInner (monicP n) f = 0 := by
  obtain ⟨c, rfl⟩ := poly_eq_sum_basis monicP monicP_natDegree
    (fun k => by rw [(monicP_monic k).leadingCoeff]; exact one_ne_zero) n f hf
  rw [logInner_sum_right]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [logInner_smul_right, monicP_orth_lt_idx k.2, mul_zero]

private noncomputable def orthoP (n : ℕ) : Polynomial ℝ :=
  (Real.sqrt (logInner (monicP n) (monicP n)))⁻¹ • monicP n

private lemma orthoP_scale_pos (n : ℕ) :
    0 < (Real.sqrt (logInner (monicP n) (monicP n)))⁻¹ :=
  inv_pos.mpr (Real.sqrt_pos.mpr (logInner_self_pos (monicP_ne_zero n)))

private lemma orthoP_natDegree (n : ℕ) : (orthoP n).natDegree = n := by
  unfold orthoP
  rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul (orthoP_scale_pos n).ne',
    monicP_natDegree]

private lemma orthoP_leadingCoeff (n : ℕ) :
    (orthoP n).leadingCoeff = (Real.sqrt (logInner (monicP n) (monicP n)))⁻¹ := by
  unfold orthoP
  rw [Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    (monicP_monic n).leadingCoeff, mul_one]

private lemma orthoP_isLogOrthonormal : IsLogOrthonormal orthoP := by
  refine ⟨orthoP_natDegree, fun n => ?_, fun n m => ?_⟩
  · rw [orthoP_leadingCoeff]; exact orthoP_scale_pos n
  · unfold orthoP
    rw [logInner_smul_left, logInner_smul_right]
    by_cases hnm : n = m
    · subst hnm
      simp only [ite_true]
      have hpos : 0 < logInner (monicP n) (monicP n) := logInner_self_pos (monicP_ne_zero n)
      have hsq : Real.sqrt (logInner (monicP n) (monicP n)) *
          Real.sqrt (logInner (monicP n) (monicP n)) = logInner (monicP n) (monicP n) :=
        Real.mul_self_sqrt hpos.le
      have hne : Real.sqrt (logInner (monicP n) (monicP n)) ≠ 0 :=
        (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hne]
      linarith
    · simp only [hnm, ite_false]
      rw [monicP_orth_ne hnm, mul_zero, mul_zero]

private lemma orth_expansion {p : ℕ → Polynomial ℝ} (hp : IsLogOrthonormal p)
    (n : ℕ) (f : Polynomial ℝ) (hf : f = 0 ∨ f.natDegree < n) :
    f = ∑ k : Fin n, (logInner f (p k.1)) • p k.1 := by
  obtain ⟨c, rfl⟩ := poly_eq_sum_basis p hp.1 (fun k => (hp.2.1 k).ne') n f hf
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [logInner_sum_left, Finset.sum_eq_single j]
  · rw [logInner_smul_left, hp.2.2 j.1 j.1]
    simp
  · intro k _ hkj
    have hne : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
    rw [logInner_smul_left, hp.2.2 k.1 j.1, if_neg hne, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

private lemma isLogOrthonormal_orth_lt {p : ℕ → Polynomial ℝ} (hp : IsLogOrthonormal p)
    (n : ℕ) (f : Polynomial ℝ) (hf : f = 0 ∨ f.natDegree < n) :
    logInner (p n) f = 0 := by
  obtain ⟨c, rfl⟩ := poly_eq_sum_basis p hp.1 (fun k => (hp.2.1 k).ne') n f hf
  rw [logInner_sum_right]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [logInner_smul_right, hp.2.2 n k.1, if_neg (ne_of_gt k.2), mul_zero]

private lemma isLogOrthonormal_unique {p q : ℕ → Polynomial ℝ}
    (hp : IsLogOrthonormal p) (hq : IsLogOrthonormal q) : q = p := by
  funext n
  have hexp := orth_expansion hp (n + 1) (q n) (Or.inr (by rw [hq.1 n]; omega))
  rw [Fin.sum_univ_castSucc] at hexp
  simp only [Fin.val_castSucc, Fin.val_last] at hexp
  have hzero : ∑ k : Fin n, logInner (q n) (p k.1) • p k.1 = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have horth : logInner (q n) (p k.1) = 0 :=
      isLogOrthonormal_orth_lt hq n (p k.1) (Or.inr (by rw [hp.1 k.1]; exact k.2))
    rw [horth, zero_smul]
  rw [hzero, zero_add] at hexp
  set α : ℝ := logInner (q n) (p n)
  have hqeq : q n = α • p n := by simpa [α] using hexp
  have hαsq : α ^ 2 = 1 := by
    have h1 := hq.2.2 n n
    simp only [ite_true] at h1
    rw [hqeq, logInner_smul_left, logInner_smul_right, hp.2.2 n n] at h1
    simp only [ite_true, mul_one] at h1
    linarith [sq α]
  have hαpos : 0 < α := by
    have hlead : (q n).leadingCoeff = α * (p n).leadingCoeff := by
      rw [hqeq, Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    have hqp : 0 < (q n).leadingCoeff := hq.2.1 n
    have hpp : 0 < (p n).leadingCoeff := hp.2.1 n
    nlinarith
  have hα1 : α = 1 := by nlinarith
  rw [hqeq, hα1, one_smul]

/-! ### Section 3: Three-Term Recurrence & Uniqueness -/

private noncomputable def recA (n : ℕ) : ℝ := logInner (X * orthoP n) (orthoP n)
private noncomputable def recB (n : ℕ) : ℝ := logInner (X * orthoP n) (orthoP (n + 1))

private lemma orthoP_ne_zero (n : ℕ) : orthoP n ≠ 0 := by
  intro h0
  have := orthoP_isLogOrthonormal.2.1 n
  simp [h0] at this

private lemma natDegree_X_mul_orthoP (n : ℕ) : (X * orthoP n).natDegree = n + 1 := by
  rw [Polynomial.natDegree_X_mul (orthoP_ne_zero n), orthoP_natDegree]

private lemma rec_zero : X * orthoP 0 = recB 0 • orthoP 1 + recA 0 • orthoP 0 := by
  have hexp := orth_expansion orthoP_isLogOrthonormal 2 (X * orthoP 0)
    (Or.inr (by rw [natDegree_X_mul_orthoP]; omega))
  rw [Fin.sum_univ_two] at hexp
  simpa [recA, recB, add_comm] using hexp

private lemma rec_succ (n : ℕ) :
    X * orthoP (n + 1) =
      recB (n + 1) • orthoP (n + 2) + recA (n + 1) • orthoP (n + 1) + recB n • orthoP n := by
  have hexp := orth_expansion orthoP_isLogOrthonormal (n + 3) (X * orthoP (n + 1))
    (Or.inr (by rw [natDegree_X_mul_orthoP]; omega))
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hexp
  simp only [Fin.val_castSucc, Fin.val_last] at hexp
  have hzero : ∑ k : Fin n, logInner (X * orthoP (n + 1)) (orthoP k.1) • orthoP k.1 = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have horth : logInner (X * orthoP (n + 1)) (orthoP k.1) = 0 := by
      rw [logInner_mul_X]
      exact isLogOrthonormal_orth_lt orthoP_isLogOrthonormal (n + 1) (X * orthoP k.1)
        (Or.inr (by rw [natDegree_X_mul_orthoP]; omega))
    rw [horth, zero_smul]
  rw [hzero, zero_add] at hexp
  have hb : logInner (X * orthoP (n + 1)) (orthoP n) = recB n := by
    rw [logInner_mul_X, logInner_symm]; rfl
  rw [hb] at hexp
  rw [hexp]
  simp only [recA, recB]
  abel

private lemma recB_eq_ratio (n : ℕ) :
    recB n = (orthoP n).leadingCoeff / (orthoP (n + 1)).leadingCoeff := by
  have hcoeff : (X * orthoP n).coeff (n + 1) = recB n * (orthoP (n + 1)).coeff (n + 1) := by
    cases n with
    | zero =>
      have h := congr_arg (fun f : Polynomial ℝ => f.coeff 1) rec_zero
      simp only [Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul] at h
      have h0 : (orthoP 0).coeff 1 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [orthoP_natDegree]; omega)
      rw [h0, mul_zero, add_zero] at h
      exact h
    | succ m =>
      have h := congr_arg (fun f : Polynomial ℝ => f.coeff (m + 2)) (rec_succ m)
      simp only [Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul] at h
      have h1 : (orthoP (m + 1)).coeff (m + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [orthoP_natDegree]; omega)
      have h0 : (orthoP m).coeff (m + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [orthoP_natDegree]; omega)
      rw [h1, h0, mul_zero, mul_zero, add_zero, add_zero] at h
      exact h
  have hlhs : (X * orthoP n).coeff (n + 1) = (orthoP n).leadingCoeff := by
    rw [Polynomial.coeff_X_mul, Polynomial.leadingCoeff, orthoP_natDegree]
  have hrhs : (orthoP (n + 1)).coeff (n + 1) = (orthoP (n + 1)).leadingCoeff := by
    rw [Polynomial.leadingCoeff, orthoP_natDegree]
  rw [hlhs, hrhs] at hcoeff
  have hpos : (orthoP (n + 1)).leadingCoeff ≠ 0 := (orthoP_isLogOrthonormal.2.1 (n + 1)).ne'
  rw [eq_div_iff hpos]
  exact hcoeff.symm

private lemma recB_pos (n : ℕ) : 0 < recB n := by
  rw [recB_eq_ratio]
  exact div_pos (orthoP_isLogOrthonormal.2.1 n) (orthoP_isLogOrthonormal.2.1 (n + 1))

private lemma rec_unique (a' b' : ℕ → ℝ)
    (h0 : X * orthoP 0 = b' 0 • orthoP 1 + a' 0 • orthoP 0)
    (hs : ∀ n, X * orthoP (n + 1) =
      b' (n + 1) • orthoP (n + 2) + a' (n + 1) • orthoP (n + 1) + b' n • orthoP n) :
    a' = recA ∧ b' = recB := by
  have horth := orthoP_isLogOrthonormal.2.2
  constructor
  · funext n
    cases n with
    | zero =>
      have h := congr_arg (fun f => logInner f (orthoP 0)) h0
      simp only [logInner_add_left, logInner_smul_left, horth] at h
      simpa [recA] using h.symm
    | succ n =>
      have h := congr_arg (fun f => logInner f (orthoP (n + 1))) (hs n)
      simp only [logInner_add_left, logInner_smul_left, horth] at h
      have h1 : n + 2 ≠ n + 1 := by omega
      have h2 : n ≠ n + 1 := by omega
      simp only [if_neg h1, if_neg h2, ite_true, mul_zero, mul_one, zero_add, add_zero] at h
      exact h.symm
  · funext n
    cases n with
    | zero =>
      have h := congr_arg (fun f => logInner f (orthoP 1)) h0
      simp only [logInner_add_left, logInner_smul_left, horth] at h
      simpa [recB] using h.symm
    | succ n =>
      have h := congr_arg (fun f => logInner f (orthoP (n + 2))) (hs n)
      simp only [logInner_add_left, logInner_smul_left, horth] at h
      have h1 : n + 1 ≠ n + 2 := by omega
      have h2 : n ≠ n + 2 := by omega
      simp only [if_neg h1, if_neg h2, ite_true, mul_zero, mul_one, add_zero] at h
      exact h.symm

/-! ### Section 4: Teschl / Remling Hankel-Determinant Formulas -/

private lemma poly_eq_polyOfVec_of_lt {n : ℕ} (f : Polynomial ℝ) (hf : f.natDegree < n) :
    f = polyOfVec (fun i : Fin n => f.coeff i.1) := by
  ext k
  by_cases hk : k < n
  · exact (polyOfVec_coeff (fun i : Fin n => f.coeff i.1) ⟨k, hk⟩).symm
  · have h1 : f.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : (polyOfVec (fun i : Fin n => f.coeff i.1)).coeff k = 0 := by
      unfold polyOfVec
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : k ≠ i.1 := by omega
      simp [Polynomial.coeff_smul, Polynomial.coeff_X_pow, hne]
    rw [h1, h2]

private lemma hankelDet_eq_prod_normSq (n : ℕ) :
    hankelDet n = ∏ k : Fin n, logInner (monicP k.1) (monicP k.1) := by
  set U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (monicP i.1).coeff j.1
  have hlt : U.IsLowerTriangular := by
    intro i j hij
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [monicP_natDegree]; exact hij)
  have hUdet : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hlt]
    refine Finset.prod_eq_one fun i _ => ?_
    change (monicP i.1).coeff i.1 = 1
    have h := (monicP_monic i.1).leadingCoeff
    rw [Polynomial.leadingCoeff, monicP_natDegree] at h
    exact h
  have hmat : U * hankelMat n * U.transpose =
      Matrix.diagonal (fun k : Fin n => logInner (monicP k.1) (monicP k.1)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    have hsum : ∑ l : Fin n, (∑ k : Fin n, U i k * hankelMat n k l) * U j l =
        ∑ k : Fin n, ∑ l : Fin n, (monicP i.1).coeff k.1 * hankelMat n k l *
          (monicP j.1).coeff l.1 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp [U]
    rw [hsum, ← logInner_polyOfVec]
    rw [← poly_eq_polyOfVec_of_lt (monicP i.1) (by rw [monicP_natDegree]; exact i.2),
        ← poly_eq_polyOfVec_of_lt (monicP j.1) (by rw [monicP_natDegree]; exact j.2)]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ite_false]
      exact monicP_orth_ne (fun h => hij (Fin.ext h))
  have hdet := congr_arg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hUdet, one_mul, mul_one,
    Matrix.det_diagonal] at hdet
  exact hdet

private lemma hankelDet_succ (n : ℕ) :
    hankelDet (n + 1) = hankelDet n * logInner (monicP n) (monicP n) := by
  rw [hankelDet_eq_prod_normSq (n + 1), Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [← hankelDet_eq_prod_normSq n]

private lemma normSq_eq_hankelDet_ratio (n : ℕ) :
    logInner (monicP n) (monicP n) = hankelDet (n + 1) / hankelDet n := by
  have hpos : hankelDet n ≠ 0 := (hankelMat_posDef n).det_pos.ne'
  rw [hankelDet_succ n, mul_div_cancel_left₀ _ hpos]

private lemma orthoP_leadingCoeff_sq (n : ℕ) :
    (orthoP n).leadingCoeff ^ 2 = hankelDet n / hankelDet (n + 1) := by
  rw [orthoP_leadingCoeff, inv_pow,
    Real.sq_sqrt (logInner_self_nonneg (monicP n)),
    normSq_eq_hankelDet_ratio n, inv_div]

private lemma recB_sq_formula (n : ℕ) :
    (recB n) ^ 2 = hankelDet (n + 2) * hankelDet n / (hankelDet (n + 1)) ^ 2 := by
  rw [recB_eq_ratio, div_pow, orthoP_leadingCoeff_sq n, orthoP_leadingCoeff_sq (n + 1)]
  have h1 : hankelDet (n + 1) ≠ 0 := (hankelMat_posDef (n + 1)).det_pos.ne'
  have h2 : hankelDet (n + 2) ≠ 0 := (hankelMat_posDef (n + 2)).det_pos.ne'
  field_simp [h1, h2]

private lemma monicP_sublead (m : ℕ) :
    (monicP (m + 1)).coeff m = - shiftedColDet (m + 1) / hankelDet (m + 1) := by
  have hdecomp : monicP (m + 1) =
      X ^ (m + 1) + polyOfVec (fun j : Fin (m + 1) => (monicP (m + 1)).coeff j.1) := by
    ext k
    by_cases hk : k < m + 1
    · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega : k ≠ m + 1),
        zero_add, polyOfVec_coeff _ ⟨k, hk⟩]
    · by_cases hkeq : k = m + 1
      · subst hkeq
        have h1 : (monicP (m + 1)).coeff (m + 1) = 1 := by
          have h := (monicP_monic (m + 1)).leadingCoeff
          rw [Polynomial.leadingCoeff, monicP_natDegree] at h
          exact h
        have h2 : (polyOfVec (fun j : Fin (m + 1) => (monicP (m + 1)).coeff j.1)).coeff (m + 1) = 0 := by
          unfold polyOfVec
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun j _ => ?_
          have : m + 1 ≠ j.1 := by omega
          simp [Polynomial.coeff_smul, Polynomial.coeff_X_pow, this]
        simp [h1, h2]
      · have h1 : (monicP (m + 1)).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [monicP_natDegree]; omega)
        have h2 : (polyOfVec (fun j : Fin (m + 1) => (monicP (m + 1)).coeff j.1)).coeff k = 0 := by
          unfold polyOfVec
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun j _ => ?_
          have : k ≠ j.1 := by omega
          simp [Polynomial.coeff_smul, Polynomial.coeff_X_pow, this]
        rw [h1, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg hkeq, h2, add_zero]
  have hrow : ∀ i : Fin (m + 1),
      ∑ k : Fin (m + 1), (monicP (m + 1)).coeff k.1 • hankelMat (m + 1) i k =
        - logMoment (i.1 + (m + 1)) := by
    intro i
    have horth : logInner (monicP (m + 1)) (X ^ i.1) = 0 :=
      monicP_orth_of_lt (m + 1) (X ^ i.1)
        (Or.inr (by rw [Polynomial.natDegree_X_pow]; exact i.2))
    rw [hdecomp, logInner_add_left, logInner_X_pow] at horth
    unfold polyOfVec at horth
    rw [logInner_sum_left] at horth
    have hsum : ∑ k : Fin (m + 1), logInner ((monicP (m + 1)).coeff k.1 • X ^ k.1) (X ^ i.1) =
        ∑ k : Fin (m + 1), (monicP (m + 1)).coeff k.1 • hankelMat (m + 1) i k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [logInner_smul_left, logInner_X_pow, smul_eq_mul]
      simp [hankelMat, add_comm]
    have hcomm : logMoment (m + 1 + i.1) = logMoment (i.1 + (m + 1)) := by
      congr 1; omega
    rw [hsum, hcomm] at horth
    linarith
  have hcramer := Matrix.det_updateCol_sum (hankelMat (m + 1)) (Fin.last m)
    (fun k : Fin (m + 1) => (monicP (m + 1)).coeff k.1)
  have hcol : (fun i : Fin (m + 1) =>
      ∑ k : Fin (m + 1), (monicP (m + 1)).coeff k.1 • hankelMat (m + 1) i k) =
      (-1 : ℝ) • (fun i : Fin (m + 1) => logMoment (i.1 + (m + 1))) := by
    funext i
    rw [hrow i]
    simp
  rw [hcol, Matrix.det_updateCol_smul] at hcramer
  have hmat : (hankelMat (m + 1)).updateCol (Fin.last m)
      (fun i : Fin (m + 1) => logMoment (i.1 + (m + 1))) = shiftedColMat (m + 1) := by
    ext i j
    by_cases hj : j = Fin.last m
    · subst hj
      simp [Matrix.updateCol_self, shiftedColMat]
    · have hlt : j.1 < m := by
        have hne : j.1 ≠ m := fun h => hj (Fin.ext h)
        omega
      simp [Matrix.updateCol_ne hj, shiftedColMat, hankelMat, hlt]
  rw [hmat] at hcramer
  have hdet : hankelDet (m + 1) ≠ 0 := (hankelMat_posDef (m + 1)).det_pos.ne'
  have hG : shiftedColDet (m + 1) = (shiftedColMat (m + 1)).det := by
    simp [shiftedColDet]
  rw [← hG] at hcramer
  simp only [Fin.val_last, smul_eq_mul, neg_one_mul] at hcramer
  rw [eq_div_iff hdet]
  change (monicP (m + 1)).coeff m * (hankelMat (m + 1)).det = -shiftedColDet (m + 1)
  exact hcramer.symm

private lemma recA_formula (n : ℕ) :
    recA n = shiftedColDet (n + 1) / hankelDet (n + 1) - shiftedColDet n / hankelDet n := by
  cases n with
  | zero =>
    have h0 : (orthoP 0).leadingCoeff • (X * monicP 0) =
        (orthoP 0).leadingCoeff • (monicP 1 + recA 0 • monicP 0) := by
      have h := rec_zero
      have hp0 : orthoP 0 = (orthoP 0).leadingCoeff • monicP 0 := by
        rw [orthoP_leadingCoeff]; rfl
      have hp1 : orthoP 1 = (orthoP 1).leadingCoeff • monicP 1 := by
        rw [orthoP_leadingCoeff]; rfl
      rw [hp0, hp1, recB_eq_ratio 0] at h
      have h1ne : (orthoP 1).leadingCoeff ≠ 0 := (orthoP_isLogOrthonormal.2.1 1).ne'
      calc (orthoP 0).leadingCoeff • (X * monicP 0)
          = X * ((orthoP 0).leadingCoeff • monicP 0) := (mul_smul_comm _ _ _).symm
        _ = ((orthoP 0).leadingCoeff / (orthoP 1).leadingCoeff) •
              ((orthoP 1).leadingCoeff • monicP 1) +
              recA 0 • ((orthoP 0).leadingCoeff • monicP 0) := h
        _ = (orthoP 0).leadingCoeff • monicP 1 +
              (orthoP 0).leadingCoeff • (recA 0 • monicP 0) := by
            rw [smul_smul, div_mul_cancel₀ _ h1ne, smul_smul, smul_smul, mul_comm]
        _ = (orthoP 0).leadingCoeff • (monicP 1 + recA 0 • monicP 0) := by rw [smul_add]
    have hmon : X * monicP 0 = monicP 1 + recA 0 • monicP 0 := by
      have h0ne : (orthoP 0).leadingCoeff ≠ 0 := (orthoP_isLogOrthonormal.2.1 0).ne'
      have h0' := congr_arg ((orthoP 0).leadingCoeff⁻¹ • ·) h0
      rw [smul_smul, smul_smul, inv_mul_cancel₀ h0ne, one_smul, one_smul] at h0'
      exact h0'
    have hc := congr_arg (fun f : Polynomial ℝ => f.coeff 0) hmon
    have hm0 : (monicP 0).coeff 0 = 1 := by
      have h := (monicP_monic 0).leadingCoeff
      rw [Polynomial.leadingCoeff, monicP_natDegree] at h
      exact h
    simp only [Polynomial.coeff_X_mul_zero, Polynomial.coeff_add, Polynomial.coeff_smul,
      smul_eq_mul, hm0, mul_one] at hc
    have hsub : (monicP 1).coeff 0 = -(shiftedColDet 1 / hankelDet 1) := by
      simpa [neg_div] using monicP_sublead 0
    have hG0 : shiftedColDet 0 = 0 := by simp [shiftedColDet]
    show recA 0 = shiftedColDet 1 / hankelDet 1 - shiftedColDet 0 / hankelDet 0
    rw [hG0, zero_div, sub_zero]
    linarith
  | succ m =>
    have hpos1 : (orthoP (m + 1)).leadingCoeff ≠ 0 := (orthoP_isLogOrthonormal.2.1 (m + 1)).ne'
    have hpos2 : (orthoP (m + 2)).leadingCoeff ≠ 0 := (orthoP_isLogOrthonormal.2.1 (m + 2)).ne'
    have hp : ∀ k, orthoP k = (orthoP k).leadingCoeff • monicP k := fun k => by
      rw [orthoP_leadingCoeff]; rfl
    have h := rec_succ m
    rw [hp m, hp (m + 1), hp (m + 2), recB_eq_ratio (m + 1)] at h
    have hc := congr_arg (fun f : Polynomial ℝ => f.coeff (m + 1)) h
    simp only [mul_smul_comm, Polynomial.coeff_add, Polynomial.coeff_smul,
      smul_eq_mul, Polynomial.coeff_X_mul] at hc
    have hm0 : (monicP m).coeff (m + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [monicP_natDegree]; omega)
    have hm1 : (monicP (m + 1)).coeff (m + 1) = 1 := by
      have h := (monicP_monic (m + 1)).leadingCoeff
      rw [Polynomial.leadingCoeff, monicP_natDegree] at h
      exact h
    rw [hm0, hm1, mul_zero, mul_zero, add_zero, mul_one] at hc
    have hsimp : (orthoP (m + 1)).leadingCoeff / (orthoP (m + 2)).leadingCoeff *
        ((orthoP (m + 2)).leadingCoeff * (monicP (m + 2)).coeff (m + 1)) =
        (orthoP (m + 1)).leadingCoeff * (monicP (m + 2)).coeff (m + 1) := by
      field_simp [hpos2]
    rw [hsimp] at hc
    have hcancel : (monicP (m + 1)).coeff m = (monicP (m + 2)).coeff (m + 1) + recA (m + 1) := by
      have : (orthoP (m + 1)).leadingCoeff * (monicP (m + 1)).coeff m =
          (orthoP (m + 1)).leadingCoeff * ((monicP (m + 2)).coeff (m + 1) + recA (m + 1)) := by
        linarith
      exact mul_left_cancel₀ hpos1 this
    have hsub1 : (monicP (m + 1)).coeff m = -(shiftedColDet (m + 1) / hankelDet (m + 1)) := by
      simpa [neg_div] using monicP_sublead m
    have hsub2 : (monicP (m + 2)).coeff (m + 1) = -(shiftedColDet (m + 2) / hankelDet (m + 2)) := by
      simpa [neg_div] using monicP_sublead (m + 1)
    show recA (m + 1) = shiftedColDet (m + 2) / hankelDet (m + 2) -
      shiftedColDet (m + 1) / hankelDet (m + 1)
    linarith

/-! ### Section 5: Christoffel-Darboux Identity -/

private lemma christoffel_darboux (n : ℕ) (x y : ℝ) :
    (x - y) * (∑ k ∈ Finset.range (n + 1), (orthoP k).eval x * (orthoP k).eval y) =
      recB n * ((orthoP (n + 1)).eval x * (orthoP n).eval y -
        (orthoP n).eval x * (orthoP (n + 1)).eval y) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one]
    have hx := congr_arg (Polynomial.eval x) rec_zero
    have hy := congr_arg (Polynomial.eval y) rec_zero
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_smul, smul_eq_mul] at hx hy
    have h1 := congr_arg (· * (orthoP 0).eval y) hx
    have h2 := congr_arg (· * (orthoP 0).eval x) hy
    linarith
  | succ n ih =>
    show (x - y) * (∑ k ∈ Finset.range (n + 2), (orthoP k).eval x * (orthoP k).eval y) =
      recB (n + 1) * ((orthoP (n + 2)).eval x * (orthoP (n + 1)).eval y -
        (orthoP (n + 1)).eval x * (orthoP (n + 2)).eval y)
    rw [Finset.sum_range_succ, mul_add, ih]
    have hx := congr_arg (Polynomial.eval x) (rec_succ n)
    have hy := congr_arg (Polynomial.eval y) (rec_succ n)
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_smul, smul_eq_mul] at hx hy
    have h1 := congr_arg (· * (orthoP (n + 1)).eval y) hx
    have h2 := congr_arg (· * (orthoP (n + 1)).eval x) hy
    linarith

/-! ### Section 6: Explicit Low-Degree Values -/

private lemma hankelDet_0 : hankelDet 0 = 1 := by
  simp [hankelDet]

private lemma hankelDet_1 : hankelDet 1 = 1 := by
  simp [hankelDet, hankelMat, logMoment]

private lemma hankelDet_2 : hankelDet 2 = 7 / 144 := by
  simp [hankelDet, hankelMat, Matrix.det_fin_two, logMoment]
  norm_num

private lemma hankelDet_3 : hankelDet 3 = 647 / 4665600 := by
  simp [hankelDet, hankelMat, Matrix.det_fin_three, logMoment]
  norm_num

private lemma hankelDet_4 : hankelDet 4 = 10849 / 451584000000 := by
  unfold hankelDet
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hs0 : (0 : Fin 4).succAbove 0 = 1 ∧ (0 : Fin 4).succAbove 1 = 2 ∧
      (0 : Fin 4).succAbove 2 = 3 := by decide
  have hs1 : (1 : Fin 4).succAbove 0 = 0 ∧ (1 : Fin 4).succAbove 1 = 2 ∧
      (1 : Fin 4).succAbove 2 = 3 := by decide
  have hs2 : (2 : Fin 4).succAbove 0 = 0 ∧ (2 : Fin 4).succAbove 1 = 1 ∧
      (2 : Fin 4).succAbove 2 = 3 := by decide
  have hs3 : (3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧
      (3 : Fin 4).succAbove 2 = 2 := by decide
  have hsu : (Fin.succ (0 : Fin 3) = 1) ∧ (Fin.succ (1 : Fin 3) = 2) ∧
      (Fin.succ (2 : Fin 3) = 3) := by decide
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply,
    hs0.1, hs0.2.1, hs0.2.2, hs1.1, hs1.2.1, hs1.2.2,
    hs2.1, hs2.2.1, hs2.2.2, hs3.1, hs3.2.1, hs3.2.2,
    hsu.1, hsu.2.1, hsu.2.2, hankelMat, Matrix.of_apply, logMoment]
  norm_num

private lemma shiftedColDet_0 : shiftedColDet 0 = 0 := by
  simp [shiftedColDet]

private lemma shiftedColDet_1 : shiftedColDet 1 = 1 / 4 := by
  simp [shiftedColDet, shiftedColMat, logMoment]
  norm_num

private lemma shiftedColDet_2 : shiftedColDet 2 = 5 / 144 := by
  simp [shiftedColDet, shiftedColMat, Matrix.det_fin_two, logMoment]
  norm_num

private lemma shiftedColDet_3 : shiftedColDet 3 = 23 / 138240 := by
  simp [shiftedColDet, shiftedColMat, Matrix.det_fin_three, logMoment]
  norm_num

private lemma explicit_a0 : recA 0 = 1 / 4 := by
  rw [recA_formula 0, shiftedColDet_1, hankelDet_1, shiftedColDet_0, hankelDet_0]
  norm_num

private lemma explicit_b0_sq : recB 0 ^ 2 = 7 / 144 := by
  rw [recB_sq_formula 0, hankelDet_2, hankelDet_0, hankelDet_1]
  norm_num

private lemma explicit_a1 : recA 1 = 13 / 28 := by
  rw [recA_formula 1, shiftedColDet_2, hankelDet_2, shiftedColDet_1, hankelDet_1]
  norm_num

private lemma explicit_b1_sq : recB 1 ^ 2 = 647 / 11025 := by
  rw [recB_sq_formula 1, hankelDet_3, hankelDet_1, hankelDet_2]
  norm_num

private lemma explicit_a2 : recA 2 = 8795 / 18116 := by
  rw [recA_formula 2, shiftedColDet_3, hankelDet_3, shiftedColDet_2, hankelDet_2]
  norm_num

private lemma explicit_b2_sq : recB 2 ^ 2 = 71180289 / 1172105200 := by
  rw [recB_sq_formula 2, hankelDet_4, hankelDet_2, hankelDet_3]
  norm_num

private lemma explicit_p0 : orthoP 0 = 1 := by
  have hm0 : monicP 0 = 1 := by
    unfold monicP
    simp
  have hn0 : logInner (monicP 0) (monicP 0) = 1 := by
    rw [normSq_eq_hankelDet_ratio 0, hankelDet_1, hankelDet_0, div_one]
  unfold orthoP
  rw [hn0, hm0, Real.sqrt_one, inv_one, one_smul]

private lemma explicit_b0 : recB 0 = Real.sqrt 7 / 12 := by
  have hpos : 0 < recB 0 := recB_pos 0
  have hsq : (Real.sqrt 7 / 12) ^ 2 = 7 / 144 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
    norm_num
  have hrpos : 0 < Real.sqrt 7 / 12 := by positivity
  nlinarith [explicit_b0_sq]

private lemma explicit_p1 : orthoP 1 = (12 / Real.sqrt 7) • (X - C (1 / 4 : ℝ)) := by
  have h := rec_zero
  rw [explicit_p0, explicit_a0, explicit_b0, mul_one] at h
  have hsub : (Real.sqrt 7 / 12) • orthoP 1 = X - C (1 / 4 : ℝ) := by
    have hC : (1 / 4 : ℝ) • (1 : Polynomial ℝ) = C (1 / 4 : ℝ) := by
      simp [Polynomial.smul_eq_C_mul]
    rw [hC] at h
    exact eq_sub_of_add_eq h.symm
  have hinv : (12 / Real.sqrt 7) * (Real.sqrt 7 / 12) = 1 := by
    have hne : Real.sqrt 7 ≠ 0 := by positivity
    field_simp [hne]
  calc orthoP 1 = (1 : ℝ) • orthoP 1 := (one_smul _ _).symm
    _ = ((12 / Real.sqrt 7) * (Real.sqrt 7 / 12)) • orthoP 1 := by rw [hinv]
    _ = (12 / Real.sqrt 7) • ((Real.sqrt 7 / 12) • orthoP 1) := by rw [mul_smul]
    _ = (12 / Real.sqrt 7) • (X - C (1 / 4 : ℝ)) := by rw [hsub]

private lemma explicit_b1 : recB 1 = Real.sqrt 647 / 105 := by
  have hpos : 0 < recB 1 := recB_pos 1
  have hsq : (Real.sqrt 647 / 105) ^ 2 = 647 / 11025 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 647)]
    norm_num
  have hrpos : 0 < Real.sqrt 647 / 105 := by positivity
  nlinarith [explicit_b1_sq]

private lemma explicit_p2 :
    orthoP 2 = (180 * Real.sqrt (7 / 647)) • (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ)) := by
  have h := rec_succ 0
  rw [show (0 + 2 : ℕ) = 2 from rfl, explicit_p0, explicit_p1,
    explicit_a1, explicit_b0, explicit_b1] at h
  have hne7 : Real.sqrt 7 ≠ 0 := by positivity
  have hne647 : Real.sqrt 647 ≠ 0 := by positivity
  have hsq7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
  have htarget : X * ((12 / Real.sqrt 7) • (X - C (1 / 4 : ℝ))) =
      (Real.sqrt 647 / 105) • ((180 * Real.sqrt (7 / 647)) •
        (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ))) +
      (13 / 28 : ℝ) • ((12 / Real.sqrt 7) • (X - C (1 / 4 : ℝ))) +
      (Real.sqrt 7 / 12) • (1 : Polynomial ℝ) := by
    simp only [Polynomial.smul_eq_C_mul]
    have hc2 : (Real.sqrt 647 / 105) * (180 * Real.sqrt (7 / 647)) = 12 / Real.sqrt 7 := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 7)]
      field_simp [hne7, hne647]
      nlinarith [hsq7]
    have hc1 : (Real.sqrt 647 / 105) * (180 * Real.sqrt (7 / 647)) * (-(5 / 7 : ℝ)) +
        (13 / 28 : ℝ) * (12 / Real.sqrt 7) = -(12 / Real.sqrt 7) * (1 / 4 : ℝ) := by
      rw [hc2]; ring
    have hc0 : (Real.sqrt 647 / 105) * (180 * Real.sqrt (7 / 647)) * (17 / 252 : ℝ) +
        (13 / 28 : ℝ) * (12 / Real.sqrt 7) * (-(1 / 4 : ℝ)) + Real.sqrt 7 / 12 = 0 := by
      rw [hc2]
      field_simp [hne7]
      nlinarith [hsq7]
    have hpoly : ∀ (a b c : ℝ),
        C a * (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ)) +
        C b * (X - C (1 / 4 : ℝ)) + C c * 1 =
        C a * X ^ 2 + C (a * (-(5 / 7 : ℝ)) + b) * X +
        C (a * (17 / 252 : ℝ) + b * (-(1 / 4 : ℝ)) + c) := by
      intro a b c
      simp only [map_add, map_mul, map_neg]
      ring
    conv_rhs =>
      rw [← mul_assoc (C (Real.sqrt 647 / 105)), ← map_mul,
          ← mul_assoc (C (13 / 28 : ℝ)), ← map_mul, hpoly, hc1, hc0, hc2]
    simp only [map_zero, add_zero, map_mul, map_neg]
    ring
  have hdiff : (Real.sqrt 647 / 105) • orthoP 2 =
      (Real.sqrt 647 / 105) • ((180 * Real.sqrt (7 / 647)) •
        (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ))) := by
    have h1 : (Real.sqrt 647 / 105) • orthoP 2 +
        ((13 / 28 : ℝ) • ((12 / Real.sqrt 7) • (X - C (1 / 4 : ℝ))) +
          (Real.sqrt 7 / 12) • (1 : Polynomial ℝ)) =
        (Real.sqrt 647 / 105) • ((180 * Real.sqrt (7 / 647)) •
          (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ))) +
        ((13 / 28 : ℝ) • ((12 / Real.sqrt 7) • (X - C (1 / 4 : ℝ))) +
          (Real.sqrt 7 / 12) • (1 : Polynomial ℝ)) := by
      rw [← add_assoc, ← add_assoc, ← h, htarget]
    exact add_right_cancel h1
  have hinv : (105 / Real.sqrt 647) * (Real.sqrt 647 / 105) = 1 := by field_simp [hne647]
  calc orthoP 2 = ((105 / Real.sqrt 647) * (Real.sqrt 647 / 105)) • orthoP 2 := by
        rw [hinv, one_smul]
    _ = (105 / Real.sqrt 647) • ((Real.sqrt 647 / 105) • orthoP 2) := by rw [mul_smul]
    _ = (105 / Real.sqrt 647) • ((Real.sqrt 647 / 105) • ((180 * Real.sqrt (7 / 647)) •
          (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ)))) := by rw [hdiff]
    _ = (180 * Real.sqrt (7 / 647)) • (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ)) := by
          rw [← mul_smul, hinv, one_smul]

/-! ### Section 7: Universal Spectral Bounds -/

private lemma recA_pos (n : ℕ) : 0 < recA n := by
  have hne : X * orthoP n * orthoP n ≠ 0 :=
    mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (orthoP_ne_zero n)) (orthoP_ne_zero n)
  have hpos := integral_poly_nonneg_pos (X * orthoP n * orthoP n) hne fun x hx => by
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    have : x * (orthoP n).eval x * (orthoP n).eval x =
        x * ((orthoP n).eval x * (orthoP n).eval x) := by ring
    rw [this]
    exact mul_nonneg hx.1.le (mul_self_nonneg _)
  simpa [recA, logInner, Polynomial.eval_mul, Polynomial.eval_X, mul_assoc] using hpos

private lemma recA_lt_one (n : ℕ) : recA n < 1 := by
  have h1X : (1 - X : Polynomial ℝ) ≠ 0 := by
    intro h0
    have := congr_arg (Polynomial.eval 0) h0
    simp at this
  have hne : (1 - X) * orthoP n * orthoP n ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1X (orthoP_ne_zero n)) (orthoP_ne_zero n)
  have hpos := integral_poly_nonneg_pos ((1 - X) * orthoP n * orthoP n) hne fun x hx => by
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    have : (1 - x) * (orthoP n).eval x * (orthoP n).eval x =
        (1 - x) * ((orthoP n).eval x * (orthoP n).eval x) := by ring
    rw [this]
    exact mul_nonneg (sub_nonneg.mpr hx.2.le) (mul_self_nonneg _)
  have heq : (∫ x in Set.Ioo (0 : ℝ) 1,
      ((1 - X) * orthoP n * orthoP n).eval x * Real.log (1 / x)) = 1 - recA n := by
    have hnorm : logInner (orthoP n) (orthoP n) = 1 := by
      simpa using orthoP_isLogOrthonormal.2.2 n n
    conv_rhs => rw [← hnorm, recA, ← logInner_sub_left]
    unfold logInner
    congr 1; ext x
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X]
    ring
  linarith

private lemma logInner_X_self_lt_recA (n : ℕ) :
    logInner (X * orthoP n) (X * orthoP n) < recA n := by
  have h1X : (1 - X : Polynomial ℝ) ≠ 0 := by
    intro h0
    have := congr_arg (Polynomial.eval 0) h0
    simp at this
  have hne : X * (1 - X) * orthoP n * orthoP n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero h1X) (orthoP_ne_zero n))
      (orthoP_ne_zero n)
  have hpos := integral_poly_nonneg_pos (X * (1 - X) * orthoP n * orthoP n) hne fun x hx => by
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    have : x * (1 - x) * (orthoP n).eval x * (orthoP n).eval x =
        x * (1 - x) * ((orthoP n).eval x * (orthoP n).eval x) := by ring
    rw [this]
    exact mul_nonneg (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)) (mul_self_nonneg _)
  have heq : (∫ x in Set.Ioo (0 : ℝ) 1,
      (X * (1 - X) * orthoP n * orthoP n).eval x * Real.log (1 / x)) =
      recA n - logInner (X * orthoP n) (X * orthoP n) := by
    rw [recA, ← logInner_sub_right]
    unfold logInner
    congr 1; ext x
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X]
    ring
  linarith

private lemma spectral_bound_zero : recB 0 ^ 2 < recA 0 * (1 - recA 0) := by
  have horth := orthoP_isLogOrthonormal.2.2
  have hsq : logInner (X * orthoP 0) (X * orthoP 0) = recB 0 ^ 2 + recA 0 ^ 2 := by
    rw [rec_zero, logInner_add_left, logInner_add_right, logInner_add_right]
    simp only [logInner_smul_left, logInner_smul_right, horth]
    norm_num
    ring
  have hlt := logInner_X_self_lt_recA 0
  nlinarith

private lemma spectral_bound_succ (n : ℕ) :
    recB (n + 1) ^ 2 + recB n ^ 2 < recA (n + 1) * (1 - recA (n + 1)) := by
  have horth := orthoP_isLogOrthonormal.2.2
  have h12 : n + 1 ≠ n + 2 := by omega
  have h02 : n ≠ n + 2 := by omega
  have h01 : n ≠ n + 1 := by omega
  have hsq : logInner (X * orthoP (n + 1)) (X * orthoP (n + 1)) =
      recB (n + 1) ^ 2 + recA (n + 1) ^ 2 + recB n ^ 2 := by
    rw [rec_succ n]
    simp only [logInner_add_left, logInner_add_right, logInner_smul_left, logInner_smul_right,
      horth, ite_true, if_neg h12, if_neg h12.symm, if_neg h02, if_neg h02.symm,
      if_neg h01, if_neg h01.symm]
    ring
  have hlt := logInner_X_self_lt_recA (n + 1)
  nlinarith

private lemma recB_lt_half (n : ℕ) : recB n < 1 / 2 := by
  have hpos := recB_pos n
  have hsq : recB n ^ 2 < 1 / 4 := by
    cases n with
    | zero =>
      have h0 := spectral_bound_zero
      nlinarith [sq_nonneg (recA 0 - 1 / 2)]
    | succ m =>
      have hm := spectral_bound_succ m
      nlinarith [sq_nonneg (recA (m + 1) - 1 / 2), sq_nonneg (recB m)]
  nlinarith

/-! ### Section 8: Simple Zeros in (0, 1), Endpoint Sign, and Strict Interlacing -/

private lemma exists_sign_change_roots :
    ∀ (d : ℕ) (f : Polynomial ℝ), f ≠ 0 → f.natDegree ≤ d →
      ∃ S : Finset ℝ,
        (∀ r ∈ S, r ∈ Set.Ioo (0 : ℝ) 1) ∧
        S.card ≤ f.natDegree ∧
        (∏ r ∈ S, (X - C r)) ∣ f ∧
        ((∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ (f * ∏ r ∈ S, (X - C r)).eval x) ∨
         (∀ x ∈ Set.Ioo (0 : ℝ) 1, (f * ∏ r ∈ S, (X - C r)).eval x ≤ 0)) := by
  intro d
  induction d with
  | zero =>
    intro f hf hdeg
    refine ⟨∅, by simp, by simp, by simp, ?_⟩
    have hconst : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)
    rcases le_total 0 (f.coeff 0) with hnn | hnp
    · left; intro x _; simp only [Finset.prod_empty, mul_one]; rw [hconst, Polynomial.eval_C]; exact hnn
    · right; intro x _; simp only [Finset.prod_empty, mul_one]; rw [hconst, Polynomial.eval_C]; exact hnp
  | succ d ih =>
    intro f hf hdeg
    by_cases hroot : ∃ r ∈ Set.Ioo (0 : ℝ) 1, f.eval r = 0
    · obtain ⟨r, hr, hfr⟩ := hroot
      have hdvd1 : (X - C r) ∣ f := Polynomial.dvd_iff_isRoot.mpr hfr
      obtain ⟨g, hfg⟩ := hdvd1
      have hg0 : g ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hfg; exact hf hfg
      have hgdeg : f.natDegree = g.natDegree + 1 := by
        rw [hfg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hg0,
          Polynomial.natDegree_X_sub_C, add_comm]
      by_cases hgr : g.eval r = 0
      · have hdvd2 : (X - C r) ∣ g := Polynomial.dvd_iff_isRoot.mpr hgr
        obtain ⟨h, hgh⟩ := hdvd2
        have hh0 : h ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hgh; exact hg0 hgh
        have hhdeg : g.natDegree = h.natDegree + 1 := by
          rw [hgh, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hh0,
            Polynomial.natDegree_X_sub_C, add_comm]
        obtain ⟨S, hSmem, hScard, hSdvd, hSsign⟩ := ih h hh0 (by omega)
        refine ⟨S, hSmem, by omega, ?_, ?_⟩
        · obtain ⟨u, hu⟩ := hSdvd
          exact ⟨(X - C r) * (X - C r) * u, by rw [hfg, hgh, hu]; ring⟩
        · have heval : ∀ x : ℝ, (f * ∏ s ∈ S, (X - C s)).eval x =
              (x - r) ^ 2 * (h * ∏ s ∈ S, (X - C s)).eval x := by
            intro x
            rw [hfg, hgh]
            simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C]
            ring
          rcases hSsign with hpos | hneg
          · left; intro x hx; rw [heval x]; exact mul_nonneg (sq_nonneg _) (hpos x hx)
          · right; intro x hx; rw [heval x]
            exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hneg x hx)
      · obtain ⟨S, hSmem, hScard, hSdvd, hSsign⟩ := ih g hg0 (by omega)
        have hrnot : r ∉ S := by
          intro hmem
          obtain ⟨u, hu⟩ := hSdvd
          have h0 : (∏ s ∈ S, (X - C s)).eval r = 0 := by
            rw [Polynomial.eval_prod]
            exact Finset.prod_eq_zero hmem (by simp)
          apply hgr
          rw [hu, Polynomial.eval_mul, h0, zero_mul]
        refine ⟨insert r S, ?_, ?_, ?_, ?_⟩
        · intro s hs
          rcases Finset.mem_insert.mp hs with rfl | hs'
          · exact hr
          · exact hSmem s hs'
        · rw [Finset.card_insert_of_notMem hrnot]; omega
        · rw [Finset.prod_insert hrnot]
          obtain ⟨u, hu⟩ := hSdvd
          exact ⟨u, by rw [hfg, hu]; ring⟩
        · have heval : ∀ x : ℝ, (f * ∏ s ∈ insert r S, (X - C s)).eval x =
              (x - r) ^ 2 * (g * ∏ s ∈ S, (X - C s)).eval x := by
            intro x
            rw [Finset.prod_insert hrnot, hfg]
            simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C]
            ring
          rcases hSsign with hpos | hneg
          · left; intro x hx; rw [heval x]; exact mul_nonneg (sq_nonneg _) (hpos x hx)
          · right; intro x hx; rw [heval x]
            exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hneg x hx)
    · push Not at hroot
      refine ⟨∅, by simp, by simp, by simp, ?_⟩
      simp only [Finset.prod_empty, mul_one]
      have hmid : f.eval (1 / 2) ≠ 0 := hroot (1 / 2) (by norm_num)
      rcases lt_or_gt_of_ne hmid with hlt | hgt
      · right
        intro x hx
        by_contra hpos
        push Not at hpos
        rcases lt_or_gt_of_ne (show x ≠ 1 / 2 by intro h; rw [h] at hpos; linarith) with hxlt | hxgt
        · have hmem : (0 : ℝ) ∈ Set.Ioo (f.eval (1 / 2)) (f.eval x) := ⟨hlt, hpos⟩
          have hivt := intermediate_value_Ioo' hxlt.le f.continuous.continuousOn hmem
          obtain ⟨c, hc, hfc⟩ := hivt
          exact hroot c ⟨lt_trans hx.1 hc.1, lt_trans hc.2 (by norm_num)⟩ hfc
        · have hmem : (0 : ℝ) ∈ Set.Ioo (f.eval (1 / 2)) (f.eval x) := ⟨hlt, hpos⟩
          have hivt := intermediate_value_Ioo hxgt.le f.continuous.continuousOn hmem
          obtain ⟨c, hc, hfc⟩ := hivt
          exact hroot c ⟨lt_trans (by norm_num) hc.1, lt_trans hc.2 hx.2⟩ hfc
      · left
        intro x hx
        by_contra hneg
        push Not at hneg
        rcases lt_or_gt_of_ne (show x ≠ 1 / 2 by intro h; rw [h] at hneg; linarith) with hxlt | hxgt
        · have hmem : (0 : ℝ) ∈ Set.Ioo (f.eval x) (f.eval (1 / 2)) := ⟨hneg, hgt⟩
          have hivt := intermediate_value_Ioo hxlt.le f.continuous.continuousOn hmem
          obtain ⟨c, hc, hfc⟩ := hivt
          exact hroot c ⟨lt_trans hx.1 hc.1, lt_trans hc.2 (by norm_num)⟩ hfc
        · have hmem : (0 : ℝ) ∈ Set.Ioo (f.eval x) (f.eval (1 / 2)) := ⟨hneg, hgt⟩
          have hivt := intermediate_value_Ioo' hxgt.le f.continuous.continuousOn hmem
          obtain ⟨c, hc, hfc⟩ := hivt
          exact hroot c ⟨lt_trans (by norm_num) hc.1, lt_trans hc.2 hx.2⟩ hfc

private lemma orthoP_roots (n : ℕ) :
    ∃ r : Fin n → ℝ,
      StrictMono r ∧
      (∀ i, 0 < r i ∧ r i < 1) ∧
      orthoP n = C (orthoP n).leadingCoeff * ∏ i : Fin n, (X - C (r i)) := by
  obtain ⟨S, hSmem, hScard, hSdvd, hSsign⟩ :=
    exists_sign_change_roots n (orthoP n) (orthoP_ne_zero n) (orthoP_natDegree n).le
  set q : Polynomial ℝ := ∏ s ∈ S, (X - C s)
  have hqmon : q.Monic := Polynomial.monic_prod_of_monic S _ (fun s _ => Polynomial.monic_X_sub_C s)
  have hqdeg : q.natDegree = S.card := by
    rw [Polynomial.natDegree_prod_of_monic S _ (fun s _ => Polynomial.monic_X_sub_C s)]
    simp
  have hne : orthoP n * q ≠ 0 := mul_ne_zero (orthoP_ne_zero n) hqmon.ne_zero
  have hint_ne : logInner (orthoP n) q ≠ 0 := by
    have h := integral_poly_const_sign_ne_zero (orthoP n * q) hne hSsign
    simpa [logInner, Polynomial.eval_mul] using h
  have hcard : S.card = n := by
    by_contra hne_card
    have hlt : q.natDegree < n := by
      rw [hqdeg]
      have : S.card ≤ n := by rwa [orthoP_natDegree n] at hScard
      omega
    exact hint_ne (isLogOrthonormal_orth_lt orthoP_isLogOrthonormal n q (Or.inr hlt))
  obtain ⟨u, hu⟩ := hSdvd
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hu; exact orthoP_ne_zero n hu
  have hudeg : u.natDegree = 0 := by
    have h1 := congr_arg Polynomial.natDegree hu
    rw [orthoP_natDegree n, Polynomial.natDegree_mul hqmon.ne_zero hu0, hqdeg, hcard] at h1
    omega
  have huC : u = C (orthoP n).leadingCoeff := by
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hudeg
    have hlead : (orthoP n).leadingCoeff = u.coeff 0 := by
      conv_lhs => rw [hu, hC]
      rw [Polynomial.leadingCoeff_mul, hqmon.leadingCoeff, one_mul, Polynomial.leadingCoeff_C]
    rw [hC, hlead]
  set r : Fin n → ℝ := fun i => S.orderEmbOfFin hcard i
  refine ⟨r, (S.orderEmbOfFin hcard).strictMono, fun i => hSmem _ (S.orderEmbOfFin_mem hcard i), ?_⟩
  have hprod : ∏ i : Fin n, (X - C (r i)) = q := by
    unfold q r
    conv_rhs => rw [← Finset.image_orderEmbOfFin_univ S hcard]
    rw [Finset.prod_image (fun a _ b _ hab => (S.orderEmbOfFin hcard).injective hab)]
  rw [hprod]
  conv_lhs => rw [hu, huC]
  rw [mul_comm]

private lemma orthoP_endpoint_sign (n : ℕ) : 0 < (-1 : ℝ) ^ n * (orthoP n).eval 0 := by
  obtain ⟨r, _, hrmem, hfac⟩ := orthoP_roots n
  have hev : (orthoP n).eval 0 = (orthoP n).leadingCoeff * ∏ i : Fin n, (-r i) := by
    conv_lhs => rw [hfac]
    simp [Polynomial.eval_mul, Polynomial.eval_prod]
  rw [hev]
  have hprod : ∏ i : Fin n, (-r i) = (-1 : ℝ) ^ n * ∏ i : Fin n, r i := by
    rw [Finset.prod_neg]
    simp
  rw [hprod]
  have hneg : (-1 : ℝ) ^ n * ((orthoP n).leadingCoeff * ((-1 : ℝ) ^ n * ∏ i : Fin n, r i)) =
      (orthoP n).leadingCoeff * ∏ i : Fin n, r i := by
    have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1 : ℝ) ^ n * ((orthoP n).leadingCoeff * ((-1 : ℝ) ^ n * ∏ i : Fin n, r i))
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((orthoP n).leadingCoeff * ∏ i : Fin n, r i) := by ring
      _ = (orthoP n).leadingCoeff * ∏ i : Fin n, r i := by rw [hsq, one_mul]
  rw [hneg]
  exact mul_pos (orthoP_isLogOrthonormal.2.1 n) (Finset.prod_pos fun i _ => (hrmem i).1)

private lemma confluent_christoffel_darboux (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (orthoP k).eval x ^ 2 =
      recB n * ((Polynomial.derivative (orthoP (n + 1))).eval x * (orthoP n).eval x -
        (orthoP (n + 1)).eval x * (Polynomial.derivative (orthoP n)).eval x) := by
  set g : ℝ → ℝ := fun y =>
    (x - y) * ∑ k ∈ Finset.range (n + 1), (orthoP k).eval x * (orthoP k).eval y
  set h : ℝ → ℝ := fun y =>
    recB n * ((orthoP (n + 1)).eval x * (orthoP n).eval y -
      (orthoP n).eval x * (orthoP (n + 1)).eval y)
  have hgh : g = h := funext fun y => christoffel_darboux n x y
  have hderiv_eval : ∀ (f : Polynomial ℝ) (y : ℝ),
      HasDerivAt (fun t => f.eval t) ((Polynomial.derivative f).eval y) y := by
    intro f y
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using f.hasDerivAt_aeval y
  have hdg : HasDerivAt g
      (-(∑ k ∈ Finset.range (n + 1), (orthoP k).eval x ^ 2)) x := by
    have h1 : HasDerivAt (fun y => x - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub x
    have h2 : HasDerivAt
        (fun y => ∑ k ∈ Finset.range (n + 1), (orthoP k).eval x * (orthoP k).eval y)
        (∑ k ∈ Finset.range (n + 1),
          (orthoP k).eval x * (Polynomial.derivative (orthoP k)).eval x) x := by
      simpa using HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun k _ =>
        (hderiv_eval (orthoP k) x).const_mul ((orthoP k).eval x)
    have hdeq : (-1 : ℝ) * (∑ k ∈ Finset.range (n + 1), (orthoP k).eval x * (orthoP k).eval x) +
        (x - x) * (∑ k ∈ Finset.range (n + 1),
          (orthoP k).eval x * (Polynomial.derivative (orthoP k)).eval x) =
        -(∑ k ∈ Finset.range (n + 1), (orthoP k).eval x ^ 2) := by
      simp only [sub_self, zero_mul, add_zero, neg_one_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    exact hdeq ▸ h1.mul h2
  have hdh : HasDerivAt h
      (recB n * ((orthoP (n + 1)).eval x * (Polynomial.derivative (orthoP n)).eval x -
        (orthoP n).eval x * (Polynomial.derivative (orthoP (n + 1))).eval x)) x := by
    have h1 := (hderiv_eval (orthoP n) x).const_mul ((orthoP (n + 1)).eval x)
    have h2 := (hderiv_eval (orthoP (n + 1)) x).const_mul ((orthoP n).eval x)
    exact (h1.sub h2).const_mul (recB n)
  rw [hgh] at hdg
  have hu := hdg.unique hdh
  linarith

private lemma deriv_eval_factor_at_root {m : ℕ} {c : ℝ} {s : Fin m → ℝ} {f : Polynomial ℝ}
    (hf : f = C c * ∏ j : Fin m, (X - C (s j))) (j : Fin m) :
    (Polynomial.derivative f).eval (s j) =
      c * ∏ k ∈ Finset.univ.erase j, (s j - s k) := by
  have hsplit : ∏ k : Fin m, (X - C (s k)) =
      (X - C (s j)) * ∏ k ∈ Finset.univ.erase j, (X - C (s k)) :=
    (Finset.mul_prod_erase Finset.univ (fun k => X - C (s k)) (Finset.mem_univ j)).symm
  rw [hf, hsplit, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X, sub_self, zero_mul, add_zero, Polynomial.eval_prod]

private lemma strictMono_fin_eq_id {n : ℕ} (f : Fin n → Fin n) (hf : StrictMono f) :
    ∀ i : Fin n, f i = i := by
  have hge : ∀ (k : ℕ) (hk : k < n), k ≤ (f ⟨k, hk⟩).1 := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : (f ⟨k, by omega⟩).1 < (f ⟨k + 1, hk⟩).1 :=
        hf (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
      omega
  have hle : ∀ (d : ℕ) (i : Fin n), n - 1 - i.1 ≤ d → (f i).1 ≤ i.1 := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have : i.1 = n - 1 := by omega
      have hlt := (f i).2
      omega
    | succ d ih =>
      intro i hi
      by_cases hlast : i.1 + 1 < n
      · have h1 : (f ⟨i.1 + 1, hlast⟩).1 ≤ i.1 + 1 := ih ⟨i.1 + 1, hlast⟩ (by dsimp; omega)
        have h2 : (f i).1 < (f ⟨i.1 + 1, hlast⟩).1 :=
          hf (show i < ⟨i.1 + 1, hlast⟩ from Nat.lt_succ_self i.1)
        omega
      · have hlt := (f i).2
        omega
  intro i
  exact Fin.ext (le_antisymm (hle (n - 1 - i.1) i (le_refl _)) (hge i.1 i.2))

private lemma orthoP_interlacing (n : ℕ) (r : Fin n → ℝ) (s : Fin (n + 1) → ℝ)
    (hr : StrictMono r) (hs : StrictMono s)
    (hpr : orthoP n = C (orthoP n).leadingCoeff * ∏ i : Fin n, (X - C (r i)))
    (hps : orthoP (n + 1) = C (orthoP (n + 1)).leadingCoeff * ∏ j : Fin (n + 1), (X - C (s j))) :
    ∀ i : Fin n, s i.castSucc < r i ∧ r i < s i.succ := by
  have hprod_pos : ∀ j : Fin (n + 1),
      0 < (Polynomial.derivative (orthoP (n + 1))).eval (s j) * (orthoP n).eval (s j) := by
    intro j
    have hcd := confluent_christoffel_darboux n (s j)
    have hroot : (orthoP (n + 1)).eval (s j) = 0 := by
      rw [hps, Polynomial.eval_mul, Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp), mul_zero]
    rw [hroot, zero_mul, sub_zero] at hcd
    have hlhs : 0 < ∑ k ∈ Finset.range (n + 1), (orthoP k).eval (s j) ^ 2 := by
      have h0mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
      have h0val : (orthoP 0).eval (s j) ^ 2 = 1 := by simp [explicit_p0]
      have hle : (orthoP 0).eval (s j) ^ 2 ≤
          ∑ k ∈ Finset.range (n + 1), (orthoP k).eval (s j) ^ 2 :=
        Finset.single_le_sum (f := fun k => (orthoP k).eval (s j) ^ 2)
          (fun k _ => sq_nonneg _) h0mem
      linarith
    have hb : 0 < recB n := recB_pos n
    nlinarith
  have hderiv_opp : ∀ i : Fin n,
      (Polynomial.derivative (orthoP (n + 1))).eval (s i.castSucc) *
        (Polynomial.derivative (orthoP (n + 1))).eval (s i.succ) < 0 := by
    intro i
    rw [deriv_eval_factor_at_root hps i.castSucc, deriv_eval_factor_at_root hps i.succ]
    set c := (orthoP (n + 1)).leadingCoeff
    have hc : 0 < c := orthoP_isLogOrthonormal.2.1 (n + 1)
    have hne_idx : i.succ ≠ i.castSucc := by
      intro h; have := congr_arg Fin.val h; simp at this
    have hmem1 : i.succ ∈ Finset.univ.erase i.castSucc :=
      Finset.mem_erase.mpr ⟨hne_idx, Finset.mem_univ _⟩
    have hmem2 : i.castSucc ∈ Finset.univ.erase i.succ :=
      Finset.mem_erase.mpr ⟨hne_idx.symm, Finset.mem_univ _⟩
    have hsplit1 : ∏ k ∈ Finset.univ.erase i.castSucc, (s i.castSucc - s k) =
        (s i.castSucc - s i.succ) *
          ∏ k ∈ (Finset.univ.erase i.castSucc).erase i.succ, (s i.castSucc - s k) :=
      (Finset.mul_prod_erase _ _ hmem1).symm
    have hsplit2 : ∏ k ∈ Finset.univ.erase i.succ, (s i.succ - s k) =
        (s i.succ - s i.castSucc) *
          ∏ k ∈ (Finset.univ.erase i.succ).erase i.castSucc, (s i.succ - s k) :=
      (Finset.mul_prod_erase _ _ hmem2).symm
    set T := (Finset.univ.erase i.castSucc).erase i.succ
    have hT : (Finset.univ.erase i.succ).erase i.castSucc = T :=
      Finset.erase_right_comm
    rw [hsplit1, hsplit2, hT]
    have hcs : i.castSucc < i.succ := Fin.castSucc_lt_succ
    have hrem : 0 < (∏ k ∈ T, (s i.castSucc - s k)) * (∏ k ∈ T, (s i.succ - s k)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_pos fun k hk => ?_
      have hk1 : k ≠ i.succ := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ i.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hk_cases : k < i.castSucc ∨ i.succ < k := by
        have h1 : k.1 ≠ i.1 := fun h => hk2 (Fin.ext h)
        have h2 : k.1 ≠ i.1 + 1 := fun h => hk1 (Fin.ext h)
        rcases lt_or_gt_of_ne h1 with hlt | hgt
        · exact Or.inl hlt
        · exact Or.inr (show i.1 + 1 < k.1 by omega)
      rcases hk_cases with hlt | hgt
      · exact mul_pos (sub_pos.mpr (hs hlt))
          (sub_pos.mpr (hs (lt_trans hlt hcs)))
      · exact mul_pos_of_neg_of_neg
          (sub_neg.mpr (hs (lt_trans hcs hgt)))
          (sub_neg.mpr (hs hgt))
    have hpair : (s i.castSucc - s i.succ) * (s i.succ - s i.castSucc) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr (hs hcs)) (sub_pos.mpr (hs hcs))
    have hrew : (c * ((s i.castSucc - s i.succ) * ∏ k ∈ T, (s i.castSucc - s k))) *
        (c * ((s i.succ - s i.castSucc) * ∏ k ∈ T, (s i.succ - s k))) =
        (c * c) * ((s i.castSucc - s i.succ) * (s i.succ - s i.castSucc)) *
          ((∏ k ∈ T, (s i.castSucc - s k)) * (∏ k ∈ T, (s i.succ - s k))) := by ring
    rw [hrew]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hc hc) hpair) hrem
  have hp_opp : ∀ i : Fin n, (orthoP n).eval (s i.castSucc) * (orthoP n).eval (s i.succ) < 0 := by
    intro i
    have h1 := hprod_pos i.castSucc
    have h2 := hprod_pos i.succ
    have h3 := hderiv_opp i
    nlinarith
  have hex : ∀ i : Fin n, ∃ j : Fin n, s i.castSucc < r j ∧ r j < s i.succ := by
    intro i
    have hlt : s i.castSucc < s i.succ := hs Fin.castSucc_lt_succ
    have hopp := hp_opp i
    have hex_x : ∃ x ∈ Set.Ioo (s i.castSucc) (s i.succ), (orthoP n).eval x = 0 := by
      rcases lt_or_gt_of_ne (show (orthoP n).eval (s i.castSucc) ≠ 0 by
        intro h0; rw [h0, zero_mul] at hopp; exact lt_irrefl 0 hopp) with hneg | hpos
      · have hpos2 : 0 < (orthoP n).eval (s i.succ) := by nlinarith
        exact intermediate_value_Ioo hlt.le (orthoP n).continuous.continuousOn ⟨hneg, hpos2⟩
      · have hneg2 : (orthoP n).eval (s i.succ) < 0 := by nlinarith
        exact intermediate_value_Ioo' hlt.le (orthoP n).continuous.continuousOn ⟨hneg2, hpos⟩
    obtain ⟨x, hx, hfx⟩ := hex_x
    rw [hpr, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hfx
    have hprod0 : ∏ j : Fin n, (X - C (r j)).eval x = 0 :=
      (mul_eq_zero.mp hfx).resolve_left (orthoP_isLogOrthonormal.2.1 n).ne'
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod0
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
    exact ⟨j, hj ▸ hx.1, hj ▸ hx.2⟩
  choose f hf using hex
  have hf_mono : StrictMono f := by
    intro i₁ i₂ hlt
    have hle : s i₁.succ ≤ s i₂.castSucc := by
      exact hs.monotone (show i₁.succ ≤ i₂.castSucc from by
        change i₁.1 + 1 ≤ i₂.1; exact hlt)
    have hrf : r (f i₁) < r (f i₂) :=
      lt_trans (hf i₁).2 (lt_of_le_of_lt hle (hf i₂).1)
    exact hr.lt_iff_lt.mp hrf
  have hfid := strictMono_fin_eq_id f hf_mono
  intro i
  simpa [hfid i] using hf i

/-! ### Section 9: Non-Pearson Differential Equation Obstruction -/

private lemma factor_X_pow (f : Polynomial ℝ) (hf : f ≠ 0) :
    ∃ (k : ℕ) (g : Polynomial ℝ), f = X ^ k * g ∧ g.eval 0 ≠ 0 := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases h0 : f.eval 0 = 0
    · have hdvd : X ∣ f := by
        simpa using Polynomial.dvd_iff_isRoot.mpr h0
      obtain ⟨f', hf'⟩ := hdvd
      have hf'0 : f' ≠ 0 := by
        intro h; rw [h, mul_zero] at hf'; exact hf hf'
      have hdeg : f'.natDegree < n := by
        rw [← hn, hf', Polynomial.natDegree_X_mul hf'0]; omega
      obtain ⟨k, g, hg, hg0⟩ := ih f'.natDegree hdeg f' hf'0 rfl
      refine ⟨k + 1, g, ?_, hg0⟩
      rw [hf', hg, pow_succ', mul_assoc]
    · exact ⟨0, f, by simp, h0⟩

private lemma part3 :
    ¬ ∃ σ τ : Polynomial ℝ,
      (σ ≠ 0 ∨ τ ≠ 0) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        σ.eval x * (-1 / x) + (Polynomial.derivative σ).eval x * Real.log (1 / x) =
          τ.eval x * Real.log (1 / x) := by
  rintro ⟨σ, τ, hne, heq⟩
  set Q : Polynomial ℝ := τ - Polynomial.derivative σ
  have hrel : ∀ x ∈ Set.Ioo (0 : ℝ) 1, σ.eval x = x * Q.eval x * Real.log x := by
    intro x hx
    have h1 := heq x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hQ : Q.eval x = τ.eval x - (Polynomial.derivative σ).eval x := by simp [Q]
    rw [log_one_div_eq] at h1
    have h2 : σ.eval x * (-1 / x) = -(Q.eval x * Real.log x) := by
      rw [hQ]; linarith
    have h3 : σ.eval x = (-x) * (σ.eval x * (-1 / x)) := by
      field_simp [hx0]
    rw [h3, h2]
    ring
  have hQ0 : Q ≠ 0 := by
    intro hQ
    have hσ0 : σ = 0 := by
      refine poly_eq_zero_of_ae_eq_zero_Ioo σ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [hrel x hx, hQ]; simp
    have hτ0 : τ = 0 := by
      have : τ = Q + Polynomial.derivative σ := by simp [Q]
      rw [this, hQ, hσ0]; simp
    exact hne.elim (fun h => h hσ0) (fun h => h hτ0)
  have hσ0 : σ ≠ 0 := by
    intro hσ
    have hQ_zero : Q = 0 := by
      refine poly_eq_zero_of_ae_eq_zero_Ioo Q ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have h1 := hrel x hx
      rw [hσ, Polynomial.eval_zero] at h1
      have hlog : Real.log x ≠ 0 := (Real.log_neg hx.1 hx.2).ne
      have hxne : x ≠ 0 := hx.1.ne'
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · exact (mul_eq_zero.mp h2).resolve_left hxne
      · exact absurd h2 hlog
    exact hQ0 hQ_zero
  obtain ⟨a, σ₁, hσeq, hσ₁0⟩ := factor_X_pow σ hσ0
  obtain ⟨b, Q₁, hQeq, hQ₁0⟩ := factor_X_pow Q hQ0
  have hrel2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      x ^ a * σ₁.eval x = x ^ (b + 1) * Q₁.eval x * Real.log x := by
    intro x hx
    have h1 := hrel x hx
    rw [hσeq, hQeq] at h1
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h1
    rw [h1, pow_succ']
    ring
  have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT zero_lt_one
  by_cases hle : b + 1 ≤ a
  · have hev : Filter.EventuallyEq (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun x => |x ^ (a - (b + 1)) * σ₁.eval x|)
        (fun x => |Q₁.eval x * Real.log x|) := by
      filter_upwards [hIoo_mem] with x hx
      have h1 := hrel2 x hx
      have hpow : x ^ a = x ^ (b + 1) * x ^ (a - (b + 1)) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hpow, mul_assoc] at h1
      have hxp : x ^ (b + 1) ≠ 0 := pow_ne_zero _ hx.1.ne'
      have hcancel : x ^ (a - (b + 1)) * σ₁.eval x = Q₁.eval x * Real.log x := by
        have : x ^ (b + 1) * (x ^ (a - (b + 1)) * σ₁.eval x) =
            x ^ (b + 1) * (Q₁.eval x * Real.log x) := by linarith
        exact mul_left_cancel₀ hxp this
      rw [hcancel]
    have ht_fin : Filter.Tendsto (fun x : ℝ => |x ^ (a - (b + 1)) * σ₁.eval x|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (|(0 : ℝ) ^ (a - (b + 1)) * σ₁.eval 0|)) := by
      have hcont : Continuous (fun x : ℝ => |x ^ (a - (b + 1)) * σ₁.eval x|) :=
        ((continuous_pow _).mul σ₁.continuous).abs
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht_top : Filter.Tendsto (fun x : ℝ => |Q₁.eval x * Real.log x|)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      have hQabs : Filter.Tendsto (fun x : ℝ => |Q₁.eval x|)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds |Q₁.eval 0|) :=
        Q₁.continuous.abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlogabs : Filter.Tendsto (fun x : ℝ => |Real.log x|)
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
        Filter.tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      have hmul := Filter.Tendsto.pos_mul_atTop (abs_pos.mpr hQ₁0) hQabs hlogabs
      exact hmul.congr (fun x => (abs_mul _ _).symm)
    exact not_tendsto_nhds_of_tendsto_atTop ht_top _ (ht_fin.congr' hev)
  · push Not at hle
    set k : ℕ := b + 1 - a
    have hk : 0 < k := by omega
    have hev : Filter.EventuallyEq (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun x => σ₁.eval x)
        (fun x => Q₁.eval x * (Real.log x * x ^ (k : ℝ))) := by
      filter_upwards [hIoo_mem] with x hx
      have h1 := hrel2 x hx
      have hpow : x ^ (b + 1) = x ^ a * x ^ k := by
        rw [← pow_add]; congr 1; omega
      rw [hpow] at h1
      have hxp : x ^ a ≠ 0 := pow_ne_zero _ hx.1.ne'
      have hcancel : σ₁.eval x = x ^ k * Q₁.eval x * Real.log x := by
        have : x ^ a * σ₁.eval x = x ^ a * (x ^ k * Q₁.eval x * Real.log x) := by linarith
        exact mul_left_cancel₀ hxp this
      rw [hcancel, Real.rpow_natCast]
      ring
    have ht1 : Filter.Tendsto (fun x : ℝ => σ₁.eval x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ₁.eval 0)) :=
      (σ₁.continuous.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Filter.Tendsto (fun x : ℝ => Q₁.eval x * (Real.log x * x ^ (k : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hQ := (Q₁.continuous.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hlog := tendsto_log_mul_rpow_nhdsGT_zero (Nat.cast_pos.mpr hk)
      simpa [mul_zero] using hQ.mul hlog
    have heq0 : σ₁.eval 0 = 0 := tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
    exact hσ₁0 heq0

private lemma part2 :
    ∃ p : ℕ → Polynomial ℝ,
      IsLogOrthonormal p ∧
      (∀ q : ℕ → Polynomial ℝ, IsLogOrthonormal q → q = p) ∧
      ∃ a b : ℕ → ℝ,
        (∀ n, 0 < b n) ∧
        X * p 0 = b 0 • p 1 + a 0 • p 0 ∧
        (∀ n, X * p (n + 1) = b (n + 1) • p (n + 2) + a (n + 1) • p (n + 1) + b n • p n) ∧
        (∀ a' b' : ℕ → ℝ,
          X * p 0 = b' 0 • p 1 + a' 0 • p 0 →
          (∀ n, X * p (n + 1) = b' (n + 1) • p (n + 2) + a' (n + 1) • p (n + 1) + b' n • p n) →
          a' = a ∧ b' = b) ∧
        (∀ n, (p n).leadingCoeff ^ 2 = hankelDet n / hankelDet (n + 1)) ∧
        (∀ n, (b n) ^ 2 = hankelDet (n + 2) * hankelDet n / (hankelDet (n + 1)) ^ 2) ∧
        (∀ n, a n = shiftedColDet (n + 1) / hankelDet (n + 1) - shiftedColDet n / hankelDet n) ∧
        (∀ n x y,
          (x - y) * (∑ k ∈ Finset.range (n + 1), (p k).eval x * (p k).eval y) =
            b n * ((p (n + 1)).eval x * (p n).eval y - (p n).eval x * (p (n + 1)).eval y)) ∧
        p 0 = 1 ∧
        p 1 = (12 / Real.sqrt 7) • (X - C (1 / 4 : ℝ)) ∧
        p 2 = (180 * Real.sqrt (7 / 647)) • (X ^ 2 - C (5 / 7 : ℝ) * X + C (17 / 252 : ℝ)) ∧
        a 0 = 1 / 4 ∧ b 0 ^ 2 = 7 / 144 ∧
        a 1 = 13 / 28 ∧ b 1 ^ 2 = 647 / 11025 ∧
        a 2 = 8795 / 18116 ∧ b 2 ^ 2 = 71180289 / 1172105200 ∧
        (∀ n, 0 < a n ∧ a n < 1 ∧ 0 < b n ∧ b n < 1 / 2) ∧
        b 0 ^ 2 < a 0 * (1 - a 0) ∧
        (∀ n, b (n + 1) ^ 2 + b n ^ 2 < a (n + 1) * (1 - a (n + 1))) ∧
        (∀ n, ∃ r : Fin n → ℝ,
          StrictMono r ∧
          (∀ i, 0 < r i ∧ r i < 1) ∧
          p n = C (p n).leadingCoeff * ∏ i : Fin n, (X - C (r i))) ∧
        (∀ n, 0 < (-1 : ℝ) ^ n * (p n).eval 0) ∧
        (∀ (n : ℕ) (r : Fin n → ℝ) (s : Fin (n + 1) → ℝ),
          StrictMono r → StrictMono s →
          p n = C (p n).leadingCoeff * ∏ i : Fin n, (X - C (r i)) →
          p (n + 1) = C (p (n + 1)).leadingCoeff * ∏ j : Fin (n + 1), (X - C (s j)) →
          ∀ i : Fin n, s i.castSucc < r i ∧ r i < s i.succ) :=
  ⟨orthoP,
    orthoP_isLogOrthonormal,
    fun _ hq => isLogOrthonormal_unique orthoP_isLogOrthonormal hq,
    recA, recB,
    recB_pos,
    rec_zero,
    rec_succ,
    rec_unique,
    orthoP_leadingCoeff_sq,
    recB_sq_formula,
    recA_formula,
    christoffel_darboux,
    explicit_p0,
    explicit_p1,
    explicit_p2,
    explicit_a0,
    explicit_b0_sq,
    explicit_a1,
    explicit_b1_sq,
    explicit_a2,
    explicit_b2_sq,
    fun n => ⟨recA_pos n, recA_lt_one n, recB_pos n, recB_lt_half n⟩,
    spectral_bound_zero,
    spectral_bound_succ,
    orthoP_roots,
    orthoP_endpoint_sign,
    orthoP_interlacing⟩

end OMA.Proof_mo_182628_c2

theorem OMA.solution : type_of% @OMA.S_mo_182628_c2.main :=
  ⟨OMA.Proof_mo_182628_c2.part1,
   OMA.Proof_mo_182628_c2.part2,
   OMA.Proof_mo_182628_c2.part3⟩
