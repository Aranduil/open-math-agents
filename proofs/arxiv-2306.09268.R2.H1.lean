import OMAReductions.R_arxiv_2306_09268_R2
import Mathlib

/-!
# Proof of `arxiv-2306.09268.R2.H1` (Simplex Funk Volume Orthant Estimates)

We establish the simplex Funk volume formula `C k = (k + 1) * J k ((k + 1) * s)` (where
`s = exp r - 1` and `J k v = ∫_{w ≥ 0, ∑ w ≤ v} ∏ (1 + w_i)⁻¹ dw`), the derivative identity
`J_k'(v) = k * J_{k-1}(v) / (k + v)`, the log-concavity of `r ↦ log J_k(e^r)` by 1-D Cauchy MVT
induction, the Laplace-transform bound (7) with the Stirling/Gamma bound (8) for `n ≥ 6`, a direct
analytic derivative proof for `n = 2`, and a finite certified interval check for `n ∈ {3, 4, 5}`.
-/

namespace OMA.Proof_arxiv_2306_09268_R2_H1

open MeasureTheory Real Set Filter Topology
open scoped BigOperators ENNReal Matrix

noncomputable section

/-! ### Section 1: Standard Simplex Volume and Polar Volume -/

def simplex (k : ℕ) (v : ℝ) : Set (Fin k → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ v}

lemma measurableSet_simplex (k : ℕ) (v : ℝ) : MeasurableSet (simplex k v) := by
  have h : simplex k v = (⋂ i : Fin k, {y : Fin k → ℝ | 0 ≤ y i}) ∩ {y | ∑ i, y i ≤ v} := by
    ext y; simp [simplex]
  rw [h]
  exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)).inter
    (measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const)

lemma simplex_zero_eq (v : ℝ) (hv : 0 ≤ v) : simplex 0 v = univ := by
  ext y
  simp [simplex, hv]

lemma volume_simplex (k : ℕ) (v : ℝ) (hv : 0 ≤ v) :
    volume (simplex k v) = ENNReal.ofReal (v ^ k / (k.factorial : ℝ)) := by
  induction k generalizing v with
  | zero =>
    rw [simplex_zero_eq v hv]
    change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = ENNReal.ofReal ((v ^ 0) / ((Nat.factorial 0 : ℕ) : ℝ))
    rw [Measure.pi_univ]
    simp
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have himg : e '' simplex (k + 1) v =
        {p : ℝ × (Fin k → ℝ) | 0 ≤ p.1 ∧ p.1 ≤ v ∧ p.2 ∈ simplex k (v - p.1)} := by
      ext ⟨t, u⟩
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, ⟨hy0, hysum⟩, hy⟩
        have ht : y 0 = t := congrArg Prod.fst hy
        have hu : (fun j => y j.succ) = u := congrArg Prod.snd hy
        rw [Fin.sum_univ_succ] at hysum
        refine ⟨ht ▸ hy0 0, ?_, ?_, ?_⟩
        · have hrest : 0 ≤ ∑ j : Fin k, y j.succ := Finset.sum_nonneg fun j _ => hy0 j.succ
          linarith
        · intro j; rw [← hu]; exact hy0 j.succ
        · rw [← hu]; linarith
      · rintro ⟨ht0, htv, hu0, husum⟩
        refine ⟨Fin.cons t u, ⟨?_, ?_⟩, ?_⟩
        · intro i; refine Fin.cases ht0 hu0 i
        · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; linarith
        · ext
          · simp [e]
          · simp [e]
    have hvol : volume (simplex (k + 1) v) = volume (e '' simplex (k + 1) v) := by
      rw [← hmp.measure_preimage (e.measurableSet_image.mpr (measurableSet_simplex (k + 1) v)).nullMeasurableSet,
        e.injective.preimage_image]
    rw [hvol, himg]
    have hset : MeasurableSet {p : ℝ × (Fin k → ℝ) | 0 ≤ p.1 ∧ p.1 ≤ v ∧ p.2 ∈ simplex k (v - p.1)} := by
      have : {p : ℝ × (Fin k → ℝ) | 0 ≤ p.1 ∧ p.1 ≤ v ∧ p.2 ∈ simplex k (v - p.1)} =
          (Icc 0 v ×ˢ Set.univ) ∩ ((⋂ i : Fin k, {p : ℝ × (Fin k → ℝ) | 0 ≤ p.2 i}) ∩
            {p : ℝ × (Fin k → ℝ) | ∑ i, p.2 i ≤ v - p.1}) := by
        ext ⟨t, u⟩; simp [simplex, and_assoc]
      rw [this]
      refine (measurableSet_Icc.prod MeasurableSet.univ).inter (MeasurableSet.inter ?_ ?_)
      · exact MeasurableSet.iInter fun i =>
          measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd)
      · exact measurableSet_le
          (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd)
          (measurable_const.sub measurable_fst)
    rw [Measure.volume_eq_prod, Measure.prod_apply hset]
    have hslice : ∀ t : ℝ,
        volume (Prod.mk t ⁻¹' {p : ℝ × (Fin k → ℝ) | 0 ≤ p.1 ∧ p.1 ≤ v ∧ p.2 ∈ simplex k (v - p.1)}) =
        (Icc 0 v).indicator (fun t => ENNReal.ofReal ((v - t) ^ k / (k.factorial : ℝ))) t := by
      intro t
      by_cases ht : t ∈ Icc 0 v
      · rw [indicator_of_mem ht]
        have heq : Prod.mk t ⁻¹' {p : ℝ × (Fin k → ℝ) | 0 ≤ p.1 ∧ p.1 ≤ v ∧ p.2 ∈ simplex k (v - p.1)} =
            simplex k (v - t) := by
          ext u; simp [ht.1, ht.2]
        rw [heq, ih (v - t) (sub_nonneg.mpr ht.2)]
      · rw [indicator_of_notMem ht]
        have heq : Prod.mk t ⁻¹' {p : ℝ × (Fin k → ℝ) | 0 ≤ p.1 ∧ p.1 ≤ v ∧ p.2 ∈ simplex k (v - p.1)} = ∅ := by
          ext u; simp only [Set.mem_preimage, mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, _⟩; exact ht ⟨h1, h2⟩
        rw [heq, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Icc]
    have hnonneg : ∀ t ∈ Icc 0 v, 0 ≤ (v - t) ^ k / (k.factorial : ℝ) := fun t ht =>
      div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) k) (Nat.cast_nonneg _)
    have hint : IntegrableOn (fun t : ℝ => (v - t) ^ k / (k.factorial : ℝ)) (Icc 0 v) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Icc hnonneg)]
    congr 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hv]
    have hderiv : ∀ t ∈ uIcc 0 v,
        HasDerivAt (fun t : ℝ => -((v - t) ^ (k + 1) / ((k + 1).factorial : ℝ)))
          ((v - t) ^ k / (k.factorial : ℝ)) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => v - t) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub v
      have h2 := ((h1.pow (k + 1)).div_const ((k + 1).factorial : ℝ)).neg
      refine h2.congr_deriv ?_
      have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ k
      rw [hfac, Nat.add_sub_cancel]
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 v)]
    simp

/-- Matrix determinant of the rank-1 update linear map arising from polar of a shifted simplex. -/
lemma det_polar_linear {k : ℕ} (x : Fin k → ℝ) (hx : ∀ i, 0 < x i) (hsum : ∑ i, x i < 1) :
    let x0 := 1 - ∑ i, x i
    let L : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
      { toFun := fun u j => -(∑ i, u i) / x0 - u j / x j
        map_add' := fun u v => by ext j; simp [Finset.sum_add_distrib]; ring
        map_smul' := fun c u => by ext j; simp [← Finset.mul_sum]; ring }
    |LinearMap.det L| = (x0 * ∏ i, x i)⁻¹ := by
  intro x0 L
  have hx0 : 0 < x0 := sub_pos.mpr hsum
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun j i => -(x0⁻¹) - if j = i then (x j)⁻¹ else 0
  have hML : LinearMap.toMatrix' L = M := by
    ext j i
    simp [LinearMap.toMatrix'_apply, L, M, Pi.single_apply, div_eq_mul_inv]
  rw [← LinearMap.det_toMatrix', hML]
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun j => -(x j)⁻¹
  let A : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun j _ => x j / x0
  let B : Matrix (Fin 1) (Fin k) ℝ := Matrix.of fun _ i => 1
  have hM : M = D * (1 + A * B) := by
    ext j i
    simp only [M, D, A, B, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, mul_one, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hxj : x j ≠ 0 := (hx j).ne'
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte]; field_simp [hxj, hx0.ne']; ring
    · simp only [hji, ↓reduceIte, zero_add]; field_simp [hxj, hx0.ne']; ring
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_one_add_mul_comm]
  have hBA : (1 + B * A : Matrix (Fin 1) (Fin 1) ℝ).det = x0⁻¹ := by
    rw [Matrix.det_unique]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      Fin.default_eq_zero, ↓reduceIte, A, B, Matrix.of_apply, one_mul, ← Finset.sum_div]
    have : 1 + (∑ i : Fin k, x i) / x0 = x0⁻¹ := by
      have : x0 = 1 - ∑ i : Fin k, x i := rfl
      field_simp [hx0.ne']
      linarith
    exact this
  rw [hBA, abs_mul, Finset.abs_prod]
  have hprod : (∏ i : Fin k, |-(x i)⁻¹|) = (∏ i : Fin k, x i)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [abs_neg, abs_of_pos (inv_pos.mpr (hx i))]
  rw [hprod, abs_of_pos (inv_pos.mpr hx0), mul_inv, mul_comm]

/-- Exact characterization of the polar of `Δ_k - x` as an affine image of `Δ_k`. -/
lemma polar_simplex_eq {k : ℕ} (x : Fin k → ℝ) (hx : ∀ i, 0 < x i) (hsum : ∑ i, x i < 1) :
    let x0 := 1 - ∑ i, x i
    {z : Fin k → ℝ | ∀ w ∈ simplex k 1, ∑ i, z i * (w - x) i ≤ 1} =
      (fun u j => (1 - ∑ i, u i) / x0 - u j / x j) '' simplex k 1 := by
  intro x0
  have hx0 : 0 < x0 := sub_pos.mpr hsum
  ext z
  simp only [mem_ofPred_eq, mem_image]
  constructor
  · intro hz
    let u : Fin k → ℝ := fun j => x j * (1 - z j + ∑ i, z i * x i)
    refine ⟨u, ⟨?_, ?_⟩, ?_⟩
    · intro j
      have hej : Pi.single j (1 : ℝ) ∈ simplex k 1 := by
        refine ⟨fun i => by by_cases h : i = j <;> simp [h], ?_⟩
        simp [Pi.single_apply]
      have h := hz (Pi.single j 1) hej
      have hsum' : ∑ i, z i * (Pi.single (M := fun _ => ℝ) j (1 : ℝ) - x) i = z j - ∑ i, z i * x i := by
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum'] at h
      exact mul_nonneg (hx j).le (by linarith)
    · have h0 : (0 : Fin k → ℝ) ∈ simplex k 1 := ⟨fun _ => le_rfl, by simp⟩
      have h := hz 0 h0
      simp only [zero_sub, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at h
      have hsu : ∑ j, u j = (1 + ∑ i, z i * x i) * (1 - x0) - ∑ i, z i * x i := by
        simp only [u, x0]
        have : ∀ j, x j * (1 - z j + ∑ i, z i * x i) =
            (1 + ∑ i, z i * x i) * x j - z j * x j := fun j => by ring
        simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
      rw [hsu]
      nlinarith
    · ext j
      have hsu : 1 - ∑ i, u i = x0 * (1 + ∑ i, z i * x i) := by
        simp only [u, x0]
        have : ∀ i, x i * (1 - z i + ∑ l, z l * x l) =
            (1 + ∑ l, z l * x l) * x i - z i * x i := fun i => by ring
        simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
      rw [hsu, mul_div_cancel_left₀ _ hx0.ne']
      simp only [u]
      rw [mul_div_cancel_left₀ _ (hx j).ne']
      ring
  · rintro ⟨u, ⟨hu0, husum⟩, rfl⟩ w ⟨hw0, hwsum⟩
    have hzx : ∑ i, ((1 - ∑ l, u l) / x0 - u i / x i) * x i =
        (1 - ∑ l, u l) / x0 * (1 - x0) - ∑ i, u i := by
      have : ∀ i, ((1 - ∑ l, u l) / x0 - u i / x i) * x i =
          (1 - ∑ l, u l) / x0 * x i - u i := fun i => by
        rw [sub_mul, div_mul_cancel₀ _ (hx i).ne']
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have : ∑ i, x i = 1 - x0 := by simp [x0]
      rw [this]
    have hzw : ∑ i, ((1 - ∑ l, u l) / x0 - u i / x i) * w i =
        (1 - ∑ l, u l) / x0 * (∑ i, w i) - ∑ i, u i / x i * w i := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hdiff : ∑ i, ((1 - ∑ l, u l) / x0 - u i / x i) * (w - x) i =
        (1 - ∑ l, u l) / x0 * (∑ i, w i - (1 - x0)) + (∑ i, u i) - ∑ i, u i / x i * w i := by
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hzw, hzx]
      ring
    rw [hdiff]
    have h1 : 0 ≤ (1 - ∑ l, u l) / x0 := div_nonneg (sub_nonneg.mpr husum) hx0.le
    have h2 : ∑ i, w i - (1 - x0) ≤ x0 := by linarith
    have h3 : 0 ≤ ∑ i, u i / x i * w i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (div_nonneg (hu0 i) (hx i).le) (hw0 i)
    have h4 : (1 - ∑ l, u l) / x0 * (∑ i, w i - (1 - x0)) ≤ (1 - ∑ l, u l) / x0 * x0 :=
      mul_le_mul_of_nonneg_left h2 h1
    rw [div_mul_cancel₀ _ hx0.ne'] at h4
    linarith

/-- Normalized polar volume of the standard simplex at an interior point `x`. -/
lemma polar_volume_simplex {k : ℕ} (x : Fin k → ℝ) (hx : ∀ i, 0 < x i) (hsum : ∑ i, x i < 1) :
    (k.factorial : ℝ) *
      (volume {z : Fin k → ℝ | ∀ w ∈ simplex k 1, ∑ i, z i * (w - x) i ≤ 1}).toReal =
    ((1 - ∑ i, x i) * ∏ i, x i)⁻¹ := by
  let x0 := 1 - ∑ i, x i
  have hx0 : 0 < x0 := sub_pos.mpr hsum
  let L : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun u j => -(∑ i, u i) / x0 - u j / x j
      map_add' := fun u v => by ext j; simp [Finset.sum_add_distrib]; ring
      map_smul' := fun c u => by ext j; simp [← Finset.mul_sum]; ring }
  let c : Fin k → ℝ := fun _ => 1 / x0
  have heq : (fun u j => (1 - ∑ i, u i) / x0 - u j / x j) '' simplex k 1 =
      (fun z => c + z) '' (L '' simplex k 1) := by
    rw [← image_comp]
    congr 1
    ext u j
    simp only [Function.comp_apply, Pi.add_apply, c, L, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have hprod_pos : 0 < ∏ i, x i := Finset.prod_pos fun i _ => hx i
  have hinv_nn : 0 ≤ (x0 * ∏ i, x i)⁻¹ := inv_nonneg.mpr (mul_pos hx0 hprod_pos).le
  rw [polar_simplex_eq x hx hsum, heq, image_add_left, measure_preimage_add,
    Measure.addHaar_image_linearMap, det_polar_linear x hx hsum, volume_simplex k 1 zero_le_one]
  rw [one_pow, ← ENNReal.ofReal_mul hinv_nn, ENNReal.toReal_ofReal (mul_nonneg hinv_nn (by positivity))]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  change (k.factorial : ℝ) * ((x0 * ∏ i, x i)⁻¹ * (1 / (k.factorial : ℝ))) = (x0 * ∏ i, x i)⁻¹
  field_simp [hfac]

/-! ### Section 2: `J_k(v)`, Exact Formula for `C_k`, Convolution, and Derivative -/

def J (k : ℕ) (v : ℝ) : ℝ :=
  ∫ w in simplex k v, ∏ i : Fin k, (1 + w i)⁻¹

lemma J_zero (v : ℝ) (hv : 0 ≤ v) : J 0 v = 1 := by
  unfold J
  rw [simplex_zero_eq v hv]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real]
  have hvol : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
    change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
    rw [Measure.pi_univ]; simp
  simp [hvol]

lemma J_one (v : ℝ) (hv : 0 ≤ v) : J 1 v = log (1 + v) := by
  unfold J
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have himg : e '' simplex 1 v = Icc 0 v := by
    ext t
    simp only [Set.mem_image, simplex, Fin.forall_fin_one, Fin.sum_univ_one, Set.mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨y, ⟨h0, h1⟩, rfl⟩; exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩; exact ⟨fun _ => t, ⟨h0, h1⟩, rfl⟩
  have hset : simplex 1 v = e ⁻¹' Icc 0 v := by
    rw [← himg, e.injective.preimage_image]
  rw [hset]
  have hf : ∀ w : Fin 1 → ℝ, ∏ i : Fin 1, (1 + w i)⁻¹ = (1 + e w)⁻¹ := fun w => by simp [e]
  simp_rw [hf]
  rw [hmp.setIntegral_preimage_emb e.measurableEmbedding (fun t : ℝ => (1 + t)⁻¹) (Icc 0 v)]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hv]
  have hderiv : ∀ t ∈ uIcc 0 v, HasDerivAt (fun t : ℝ => log (1 + t)) (1 + t)⁻¹ t := by
    intro t ht
    rw [uIcc_of_le hv] at ht
    have hpos : 0 < 1 + t := by linarith [ht.1]
    simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log hpos.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hv]
    intro t ht
    exact ((continuous_const.add continuous_id).continuousAt.inv₀
      (by simp only [Pi.add_apply, id_eq]; linarith [ht.1])).continuousWithinAt

/-- Coordinate swap involution `w_j ↔ v - ∑ w` preserves `simplex k v` and `volume`. -/
lemma simplex_swap_integral {k : ℕ} (v : ℝ) (j : Fin k) (g : (Fin k → ℝ) → ℝ) :
    ∫ w in simplex k v, g (fun i => if i = j then v - ∑ l, w l else w i) =
    ∫ w in simplex k v, g w := by
  let L : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun w i => if i = j then -(∑ l, w l) else w i
      map_add' := fun u w => by
        ext i; by_cases hij : i = j <;> simp [hij, Finset.sum_add_distrib]; ring
      map_smul' := fun c w => by
        ext i; by_cases hij : i = j <;> simp [hij, ← Finset.mul_sum] }
  let c : Fin k → ℝ := fun i => if i = j then v else 0
  let φ : (Fin k → ℝ) → (Fin k → ℝ) := fun w i => if i = j then v - ∑ l, w l else w i
  have hφ_eq : φ = fun w => c + L w := by
    ext w i; simp [φ, c, L]; split_ifs <;> ring
  have hinv : Function.Involutive φ := by
    intro w
    ext i
    simp only [φ]
    split_ifs with h
    · subst h
      have hsum : ∑ l, (if l = i then v - ∑ m, w m else w l) = v - w i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have herase : ∑ l ∈ Finset.univ.erase i, (if l = i then v - ∑ m, w m else w l) =
            ∑ l ∈ Finset.univ.erase i, w l :=
          Finset.sum_congr rfl fun l hl => if_neg (Finset.ne_of_mem_erase hl)
        rw [herase]
        have htot := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
        linarith
      rw [hsum]; ring
    · rfl
  have hL_invol : L.comp L = LinearMap.id := by
    apply LinearMap.ext; intro w; ext i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, L, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h
    · subst h
      have hsum : ∑ l, (if l = i then -(∑ m, w m) else w l) = -w i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have herase : ∑ l ∈ Finset.univ.erase i, (if l = i then -(∑ m, w m) else w l) =
            ∑ l ∈ Finset.univ.erase i, w l :=
          Finset.sum_congr rfl fun l hl => if_neg (Finset.ne_of_mem_erase hl)
        rw [herase]
        have htot := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
        linarith
      rw [hsum, neg_neg]
    · rfl
  have hdet : |LinearMap.det L| = 1 := by
    have hsq : LinearMap.det L ^ 2 = 1 := by
      rw [sq, ← LinearMap.det_comp, hL_invol, LinearMap.det_id]
    have := sq_eq_one_iff.mp hsq
    rcases this with h | h <;> simp [h]
  let e : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) :=
    { toEquiv := hinv.toPerm
      measurable_toFun := by
        change Measurable φ
        refine measurable_pi_lambda _ fun i => ?_
        by_cases h : i = j
        · simp only [φ, h, ↓reduceIte]
          exact measurable_const.sub (Finset.measurable_sum _ fun l _ => measurable_pi_apply l)
        · simp only [φ, h, ↓reduceIte]
          exact measurable_pi_apply i
      measurable_invFun := by
        change Measurable φ
        refine measurable_pi_lambda _ fun i => ?_
        by_cases h : i = j
        · simp only [φ, h, ↓reduceIte]
          exact measurable_const.sub (Finset.measurable_sum _ fun l _ => measurable_pi_apply l)
        · simp only [φ, h, ↓reduceIte]
          exact measurable_pi_apply i }
  have hmp : MeasurePreserving e volume volume := by
    refine ⟨e.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply e.measurable hs]
    have hpre : e ⁻¹' s = φ '' s := by
      ext w
      simp only [mem_preimage, mem_image]
      constructor
      · intro hw; exact ⟨φ w, hw, hinv w⟩
      · rintro ⟨u, hu, rfl⟩; change φ (φ u) ∈ s; rwa [hinv u]
    rw [hpre, hφ_eq]
    have himg : (fun w => c + L w) '' s = (fun z => c + z) '' (L '' s) := by
      rw [← image_comp]; rfl
    rw [himg, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, hdet]
    simp
  have hsym : e ⁻¹' simplex k v = simplex k v := by
    ext w
    simp only [mem_preimage, simplex, mem_ofPred_eq]
    change ((∀ i, 0 ≤ φ w i) ∧ ∑ i, φ w i ≤ v) ↔ ((∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ v)
    have hsum_eq : ∀ u : Fin k → ℝ, ∑ i, φ u i = v - u j := by
      intro u
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [φ, ↓reduceIte]
      have herase : ∑ l ∈ Finset.univ.erase j, (if l = j then v - ∑ m, u m else u l) =
          ∑ l ∈ Finset.univ.erase j, u l :=
        Finset.sum_congr rfl fun l hl => if_neg (Finset.ne_of_mem_erase hl)
      rw [herase]
      have htot := Finset.add_sum_erase Finset.univ u (Finset.mem_univ j)
      linarith
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hij : i = j
        · subst hij; rw [hsum_eq w] at h2; linarith
        · simpa [φ, hij] using h1 i
      · have hj := h1 j; simp only [φ, ↓reduceIte] at hj; linarith
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hij : i = j
        · subst hij; simp only [φ, ↓reduceIte]; linarith
        · simp only [φ, hij, ↓reduceIte]; exact h1 i
      · rw [hsum_eq w]; linarith [h1 j]
  have := hmp.setIntegral_preimage_emb e.measurableEmbedding g (simplex k v)
  rw [hsym] at this
  exact this

/-- The simplex Funk volume `C k` equals `(k + 1) * J k ((k + 1) * (exp r - 1))`. -/
lemma C_eq_J {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (k.factorial : ℝ) * (∫ x in (fun y : Fin k → ℝ =>
        (fun _ => 1 / ((k : ℝ) + 1)) + (1 - exp (-r)) • (y - (fun _ => 1 / ((k : ℝ) + 1)))) ''
      simplex k 1,
      (volume {z : Fin k → ℝ | ∀ w ∈ simplex k 1, ∑ i, z i * (w - x) i ≤ 1}).toReal) =
    ((k : ℝ) + 1) * J k (((k : ℝ) + 1) * (exp r - 1)) := by
  let t := 1 - exp (-r)
  let s := exp r - 1
  have ht0 : 0 < t := by
    have : exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
    linarith
  have ht1 : 0 < 1 - t := by
    have : 1 - t = exp (-r) := by ring
    rw [this]; exact exp_pos _
  have hs : 0 < s := sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)
  have hts : t / (1 - t) = s := by
    have h1 : 1 - t = exp (-r) := by ring
    rw [h1, show t = 1 - exp (-r) from rfl, sub_div, div_self (exp_pos _).ne',
      one_div, ← exp_neg, neg_neg]
  let b : Fin k → ℝ := fun _ => 1 / ((k : ℝ) + 1)
  let ψ : (Fin k → ℝ) → (Fin k → ℝ) := fun y => b + t • (y - b)
  have hψ_eq : ψ = fun y => (1 - t) • b + t • y := by
    ext y i; simp [ψ, b]; ring
  have hψ_int : ∀ y ∈ simplex k 1,
      (∀ i, 0 < ψ y i) ∧ ∑ i, ψ y i < 1 := by
    intro y ⟨hy0, hysum⟩
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    constructor
    · intro i
      rw [hψ_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b]
      have h1 : 0 < (1 - t) * (1 / ((k : ℝ) + 1)) := by positivity
      have h2 : 0 ≤ t * y i := mul_nonneg ht0.le (hy0 i)
      linarith
    · rw [hψ_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hk_lt : (k : ℝ) * ((1 - t) * (1 / ((k : ℝ) + 1))) < 1 - t := by
        have : (k : ℝ) / ((k : ℝ) + 1) < 1 := (div_lt_one hk1).mpr (by linarith)
        have hrew : (k : ℝ) * ((1 - t) * (1 / ((k : ℝ) + 1))) = (1 - t) * ((k : ℝ) / ((k : ℝ) + 1)) := by ring
        rw [hrew]
        exact mul_lt_of_lt_one_right ht1 this
      have hty : t * ∑ i, y i ≤ t := mul_le_of_le_one_right ht0.le hysum
      linarith
  -- Change of variables x = ψ(y) = (1 - t) • b + t • y
  have hscale : ∫ x in ψ '' simplex k 1,
      (k.factorial : ℝ) * (volume {z : Fin k → ℝ | ∀ w ∈ simplex k 1, ∑ i, z i * (w - x) i ≤ 1}).toReal =
      t ^ k * ∫ y in simplex k 1,
        (k.factorial : ℝ) * (volume {z : Fin k → ℝ | ∀ w ∈ simplex k 1, ∑ i, z i * (w - ψ y) i ≤ 1}).toReal := by
    let f : (Fin k → ℝ) → ℝ := fun x =>
      (k.factorial : ℝ) * (volume {z : Fin k → ℝ | ∀ w ∈ simplex k 1, ∑ i, z i * (w - x) i ≤ 1}).toReal
    have himg : ψ '' simplex k 1 = (fun z => (1 - t) • b + z) '' ((fun y => t • y) '' simplex k 1) := by
      ext x; simp [hψ_eq, eq_neg_add_iff_add_eq]
    rw [himg]
    have hadd : ∫ x in (fun z => (1 - t) • b + z) '' ((fun y => t • y) '' simplex k 1), f x =
        ∫ z in (fun y => t • y) '' simplex k 1, f ((1 - t) • b + z) := by
      have hmp_add : MeasurePreserving (MeasurableEquiv.addLeft ((1 - t) • b)) volume volume :=
        measurePreserving_add_left volume ((1 - t) • b)
      have hpre_eq : (MeasurableEquiv.addLeft ((1 - t) • b)) ⁻¹'
          ((fun z => (1 - t) • b + z) '' ((fun y => t • y) '' simplex k 1)) =
          (fun y => t • y) '' simplex k 1 := by
        change (MeasurableEquiv.addLeft ((1 - t) • b)) ⁻¹'
          ((MeasurableEquiv.addLeft ((1 - t) • b)) '' ((fun y => t • y) '' simplex k 1)) = _
        exact (MeasurableEquiv.addLeft ((1 - t) • b)).injective.preimage_image _
      have := hmp_add.setIntegral_preimage_emb (MeasurableEquiv.addLeft ((1 - t) • b)).measurableEmbedding
        f ((fun z => (1 - t) • b + z) '' ((fun y => t • y) '' simplex k 1))
      rw [hpre_eq] at this
      exact this.symm
    rw [hadd]
    change ∫ z in (t • id) '' simplex k 1, f ((1 - t) • b + z) = _
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_simplex k 1)
      (f' := fun _ => t • ContinuousLinearMap.id ℝ (Fin k → ℝ))
      (fun y _ => ((hasFDerivAt_id y).const_smul t).hasFDerivWithinAt)
      (fun y₁ _ y₂ _ h => smul_right_injective _ ht0.ne' h)]
    have hdet : |((t • ContinuousLinearMap.id ℝ (Fin k → ℝ)).det)| = t ^ k := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
        LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_pi, Fintype.card_fin,
        abs_of_pos (pow_pos ht0 k)]
    simp_rw [hdet, smul_eq_mul]
    rw [integral_const_mul]
    congr 1
    refine setIntegral_congr_fun (measurableSet_simplex k 1) fun y _ => ?_
    change f ((1 - t) • b + t • y) = f (ψ y)
    rw [hψ_eq]
  rw [← integral_const_mul]
  change (∫ x in ψ '' simplex k 1,
    (k.factorial : ℝ) * (volume {z : Fin k → ℝ | ∀ w ∈ simplex k 1, ∑ i, z i * (w - x) i ≤ 1}).toReal) = _
  rw [hscale]
  have hcongr : ∫ y in simplex k 1,
      (k.factorial : ℝ) * (volume {z : Fin k → ℝ | ∀ w ∈ simplex k 1, ∑ i, z i * (w - ψ y) i ≤ 1}).toReal =
      ∫ y in simplex k 1, ((1 - ∑ i, ψ y i) * ∏ i, ψ y i)⁻¹ := by
    refine setIntegral_congr_fun (measurableSet_simplex k 1) fun y hy => ?_
    exact polar_volume_simplex (ψ y) (hψ_int y hy).1 (hψ_int y hy).2
  rw [hcongr]
  -- Substitute w = ((k + 1) * s) • y
  let α : ℝ := ((k : ℝ) + 1) * s
  have hα : 0 < α := by positivity
  have hdom : simplex k α = (fun y : Fin k → ℝ => α • y) '' simplex k 1 := by
    ext w
    simp only [mem_image, simplex, mem_ofPred_eq]
    constructor
    · rintro ⟨hw0, hwsum⟩
      refine ⟨α⁻¹ • w, ⟨fun i => mul_nonneg (inv_nonneg.mpr hα.le) (hw0 i), ?_⟩, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [inv_mul_le_iff₀ hα]; linarith
      · ext i; simp [mul_inv_cancel_left₀ hα.ne']
    · rintro ⟨y, ⟨hy0, hysum⟩, rfl⟩
      refine ⟨fun i => mul_nonneg hα.le (hy0 i), ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact mul_le_of_le_one_right hα.le hysum
  have hval : ∀ y ∈ simplex k 1,
      t ^ k * ((1 - ∑ i, ψ y i) * ∏ i, ψ y i)⁻¹ =
      α ^ k * (((k : ℝ) + 1) * (1 + s)) *
        ((1 + (α - ∑ i, (α • y) i)) * ∏ i, (1 + (α • y) i))⁻¹ := by
    intro y _
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h1 : ∀ i, ψ y i = (1 - t) / ((k : ℝ) + 1) * (1 + (α • y) i) := by
      intro i
      rw [hψ_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b, α]
      rw [← hts]
      field_simp [hk1, ht1.ne']
    have h2 : 1 - ∑ i, ψ y i = (1 - t) / ((k : ℝ) + 1) * (1 + (α - ∑ i, (α • y) i)) := by
      simp_rw [h1]
      rw [← Finset.mul_sum]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, α]
      rw [← hts]
      field_simp [hk1, ht1.ne']
      ring
    rw [h2]
    have hprod : (∏ i : Fin k, ψ y i) = ((1 - t) / ((k : ℝ) + 1)) ^ k * ∏ i : Fin k, (1 + (α • y) i) := by
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    have hpow_eq : t ^ k * (((1 - t) / ((k : ℝ) + 1)) * ((1 - t) / ((k : ℝ) + 1)) ^ k)⁻¹ =
        α ^ k * (((k : ℝ) + 1) * (1 + s)) := by
      have hs1 : 1 + s = (1 - t)⁻¹ := by
        rw [← hts]; field_simp [ht1.ne']; ring
      have hαt : α = ((k : ℝ) + 1) * t / (1 - t) := by
        simp only [α, ← hts]; ring
      rw [hs1, hαt]
      simp only [div_pow, mul_pow]
      have hA : (1 - t) / ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hA, ht1.ne', hk1]
    rw [show ((1 - t) / ((k : ℝ) + 1) * (1 + (α - ∑ i, (α • y) i)) *
        (((1 - t) / ((k : ℝ) + 1)) ^ k * ∏ i, (1 + (α • y) i)))⁻¹ =
      (((1 - t) / ((k : ℝ) + 1)) * ((1 - t) / ((k : ℝ) + 1)) ^ k)⁻¹ *
        ((1 + (α - ∑ i, (α • y) i)) * ∏ i, (1 + (α • y) i))⁻¹ by
      rw [← mul_inv]; congr 1; ring]
    rw [← mul_assoc, hpow_eq]
  rw [← integral_const_mul]
  rw [setIntegral_congr_fun (measurableSet_simplex k 1) hval]
  have hchg : ∫ w in simplex k α,
      (((k : ℝ) + 1) * (1 + s)) * ((1 + (α - ∑ i, w i)) * ∏ i, (1 + w i))⁻¹ =
      ∫ y in simplex k 1,
        α ^ k * (((k : ℝ) + 1) * (1 + s)) *
          ((1 + (α - ∑ i, (α • y) i)) * ∏ i, (1 + (α • y) i))⁻¹ := by
    rw [hdom]
    have hsmul_id : (fun y : Fin k → ℝ => α • y) = (α • id : (Fin k → ℝ) → (Fin k → ℝ)) := rfl
    rw [hsmul_id, integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_simplex k 1)
      (f' := fun _ => α • ContinuousLinearMap.id ℝ (Fin k → ℝ))
      (fun y _ => ((hasFDerivAt_id y).const_smul α).hasFDerivWithinAt)
      (fun y₁ _ y₂ _ h => smul_right_injective _ hα.ne' h)]
    refine setIntegral_congr_fun (measurableSet_simplex k 1) fun y _ => ?_
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_pi, Fintype.card_fin,
      abs_of_pos (pow_pos hα k), smul_eq_mul]
    change α ^ k * ((((k : ℝ) + 1) * (1 + s)) * ((1 + (α - ∑ i, (α • y) i)) * ∏ i, (1 + (α • y) i))⁻¹) = _
    ring
  rw [← hchg]
  -- Split numerator (k + 1) * (1 + s) = (1 + (α - ∑ w)) + ∑_j (1 + w_j)
  have hsplit : ∀ w ∈ simplex k α,
      (((k : ℝ) + 1) * (1 + s)) * ((1 + (α - ∑ i, w i)) * ∏ i, (1 + w i))⁻¹ =
      (∏ i, (1 + w i)⁻¹) +
        ∑ j : Fin k, ((1 + (α - ∑ i, w i))⁻¹ * ∏ i ∈ Finset.univ.erase j, (1 + w i)⁻¹) := by
    intro w ⟨hw0, hwsum⟩
    have hnum : ((k : ℝ) + 1) * (1 + s) = (1 + (α - ∑ i, w i)) + ∑ j : Fin k, (1 + w j) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, α]
      ring
    have hpos0 : 0 < 1 + (α - ∑ i, w i) := by linarith
    have hpos : ∀ i, 0 < 1 + w i := fun i => by linarith [hw0 i]
    have hprod_ne : (∏ i : Fin k, (1 + w i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hpos i).ne'
    rw [hnum, add_mul, Finset.sum_mul]
    congr 1
    · rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hpos0.ne', one_mul, Finset.prod_inv_distrib]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_inv, ← Finset.mul_prod_erase Finset.univ (fun i => 1 + w i) (Finset.mem_univ j),
        mul_inv, Finset.prod_inv_distrib]
      have hjne : 1 + w j ≠ 0 := (hpos j).ne'
      field_simp [hpos0.ne', hjne]
  rw [setIntegral_congr_fun (measurableSet_simplex k α) hsplit]
  have hint_term : IntegrableOn (fun w : Fin k → ℝ => ∏ i : Fin k, (1 + w i)⁻¹) (simplex k α) volume := by
    have hfin : volume (simplex k α) < ⊤ := by
      rw [volume_simplex k α hα.le]; exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure (volume.restrict (simplex k α)) := ⟨by simpa using hfin⟩
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
    · exact (Finset.measurable_prod _ fun i _ =>
        (measurable_const.add (measurable_pi_apply i)).inv).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_simplex k α)] with w ⟨hw0, _⟩
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (by linarith [hw0 i]))]
      exact Finset.prod_le_one (fun i _ => inv_nonneg.mpr (by linarith [hw0 i]))
        (fun i _ => inv_le_one_of_one_le₀ (by linarith [hw0 i]))
  have hint_j : ∀ j : Fin k, IntegrableOn
      (fun w : Fin k → ℝ => (1 + (α - ∑ i, w i))⁻¹ * ∏ i ∈ Finset.univ.erase j, (1 + w i)⁻¹)
      (simplex k α) volume := by
    intro j
    have hfin : volume (simplex k α) < ⊤ := by
      rw [volume_simplex k α hα.le]; exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure (volume.restrict (simplex k α)) := ⟨by simpa using hfin⟩
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
    · exact (((measurable_const.add (measurable_const.sub
        (Finset.measurable_sum _ fun i _ => measurable_pi_apply i))).inv).mul
        (Finset.measurable_prod _ fun i _ =>
          (measurable_const.add (measurable_pi_apply i)).inv)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_simplex k α)] with w ⟨hw0, hwsum⟩
      have h0 : 0 ≤ (1 + (α - ∑ i, w i))⁻¹ := inv_nonneg.mpr (by linarith)
      have h1 : (1 + (α - ∑ i, w i))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have h2 : 0 ≤ ∏ i ∈ Finset.univ.erase j, (1 + w i)⁻¹ :=
        Finset.prod_nonneg fun i _ => inv_nonneg.mpr (by linarith [hw0 i])
      have h3 : ∏ i ∈ Finset.univ.erase j, (1 + w i)⁻¹ ≤ 1 :=
        Finset.prod_le_one (fun i _ => inv_nonneg.mpr (by linarith [hw0 i]))
          (fun i _ => inv_le_one_of_one_le₀ (by linarith [hw0 i]))
      rw [Real.norm_of_nonneg (mul_nonneg h0 h2)]
      nlinarith
  rw [integral_add hint_term (integrable_finsetSum _ fun j _ => hint_j j),
    integral_finsetSum _ fun j _ => hint_j j]
  have heach : ∀ j : Fin k,
      (∫ w in simplex k α, (1 + (α - ∑ i, w i))⁻¹ * ∏ i ∈ Finset.univ.erase j, (1 + w i)⁻¹) =
      J k α := by
    intro j
    unfold J
    rw [← simplex_swap_integral α j (fun w => ∏ i : Fin k, (1 + w i)⁻¹)]
    refine setIntegral_congr_fun (measurableSet_simplex k α) fun w _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [Finset.ne_of_mem_erase hi]
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold J
  ring

/-- Convolution recursion for `J (k + 1) v`. -/
lemma J_succ_conv (k : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    J (k + 1) v = ∫ y in Icc 0 v, J k (v - y) / (1 + y) := by
  unfold J
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  let S : Set (ℝ × (Fin k → ℝ)) := {p | 0 ≤ p.1 ∧ p.1 ≤ v ∧ p.2 ∈ simplex k (v - p.1)}
  have himg : e '' simplex (k + 1) v = S := by
    ext ⟨t, u⟩
    simp only [mem_image, S, mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨hy0, hysum⟩, hy⟩
      have ht : y 0 = t := congrArg Prod.fst hy
      have hu : (fun j => y j.succ) = u := congrArg Prod.snd hy
      rw [Fin.sum_univ_succ] at hysum
      refine ⟨ht ▸ hy0 0, ?_, ?_, ?_⟩
      · have hrest : 0 ≤ ∑ j : Fin k, y j.succ := Finset.sum_nonneg fun j _ => hy0 j.succ
        linarith
      · intro j; rw [← hu]; exact hy0 j.succ
      · rw [← hu]; linarith
    · rintro ⟨ht0, htv, hu0, husum⟩
      refine ⟨Fin.cons t u, ⟨?_, ?_⟩, ?_⟩
      · intro i; refine Fin.cases ht0 hu0 i
      · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; linarith
      · ext
        · simp [e]
        · simp [e]
  have hpre : simplex (k + 1) v = e ⁻¹' S := by rw [← himg, e.injective.preimage_image]
  have hfn : ∀ w : Fin (k + 1) → ℝ,
      ∏ i : Fin (k + 1), (1 + w i)⁻¹ =
      (1 + (e w).1)⁻¹ * ∏ j : Fin k, (1 + (e w).2 j)⁻¹ := by
    intro w
    simp [e, Fin.prod_univ_succ, Fin.tail, mul_comm]
  rw [hpre]
  simp_rw [hfn]
  rw [hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun p : ℝ × (Fin k → ℝ) => (1 + p.1)⁻¹ * ∏ j : Fin k, (1 + p.2 j)⁻¹) S]
  have hS_meas : MeasurableSet S := by
    have : S = (Icc 0 v ×ˢ Set.univ) ∩ ((⋂ i : Fin k, {p : ℝ × (Fin k → ℝ) | 0 ≤ p.2 i}) ∩
        {p : ℝ × (Fin k → ℝ) | ∑ i, p.2 i ≤ v - p.1}) := by
      ext ⟨t, u⟩; simp [S, simplex, and_assoc]
    rw [this]
    refine (measurableSet_Icc.prod MeasurableSet.univ).inter (MeasurableSet.inter ?_ ?_)
    · exact MeasurableSet.iInter fun i =>
        measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd)
    · exact measurableSet_le
        (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd)
        (measurable_const.sub measurable_fst)
  rw [← integral_indicator hS_meas]
  have hint_prod : Integrable (S.indicator fun p : ℝ × (Fin k → ℝ) =>
      (1 + p.1)⁻¹ * ∏ j : Fin k, (1 + p.2 j)⁻¹) (volume.prod volume) := by
    have hvolS : (volume.prod volume) S < ⊤ := by
      rw [← Measure.volume_eq_prod, ← hmp.measure_preimage hS_meas.nullMeasurableSet,
        ← hpre, volume_simplex (k + 1) v hv]
      exact ENNReal.ofReal_lt_top
    refine Integrable.mono' ((integrable_indicator_iff hS_meas).mpr
      (integrableOn_const (C := (1 : ℝ)) (hs := hvolS.ne))) ?_ ?_
    · exact (((measurable_const.add measurable_fst).inv.mul
        (Finset.measurable_prod _ fun j _ =>
          (measurable_const.add ((measurable_pi_apply j).comp measurable_snd)).inv)).indicator
        hS_meas).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun p => ?_
      by_cases hp : p ∈ S
      · rw [indicator_of_mem hp, indicator_of_mem hp]
        have h1 : 0 ≤ (1 + p.1)⁻¹ := inv_nonneg.mpr (by linarith [hp.1])
        have h2 : (1 + p.1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hp.1])
        have h3 : 0 ≤ ∏ j : Fin k, (1 + p.2 j)⁻¹ :=
          Finset.prod_nonneg fun j _ => inv_nonneg.mpr (by linarith [hp.2.2.1 j])
        have h4 : ∏ j : Fin k, (1 + p.2 j)⁻¹ ≤ 1 :=
          Finset.prod_le_one (fun j _ => inv_nonneg.mpr (by linarith [hp.2.2.1 j]))
            (fun j _ => inv_le_one_of_one_le₀ (by linarith [hp.2.2.1 j]))
        rw [Real.norm_of_nonneg (mul_nonneg h1 h3)]
        nlinarith
      · simp [indicator_of_notMem hp]
  rw [Measure.volume_eq_prod, integral_prod _ hint_prod]
  rw [← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases hy : y ∈ Icc 0 v
  · rw [indicator_of_mem hy]
    have hslice : (fun u : Fin k → ℝ => S.indicator
        (fun p : ℝ × (Fin k → ℝ) => (1 + p.1)⁻¹ * ∏ j : Fin k, (1 + p.2 j)⁻¹) (y, u)) =
        (simplex k (v - y)).indicator (fun u => (1 + y)⁻¹ * ∏ j : Fin k, (1 + u j)⁻¹) := by
      ext u
      by_cases hu : u ∈ simplex k (v - y)
      · have hp : (y, u) ∈ S := ⟨hy.1, hy.2, hu⟩
        simp [indicator_of_mem hp, indicator_of_mem hu]
      · have hp : (y, u) ∉ S := fun h => hu h.2.2
        simp [indicator_of_notMem hp, indicator_of_notMem hu]
    rw [hslice, integral_indicator (measurableSet_simplex k (v - y)), integral_const_mul, div_eq_inv_mul]
  · rw [indicator_of_notMem hy]
    have hslice : (fun u : Fin k → ℝ => S.indicator
        (fun p : ℝ × (Fin k → ℝ) => (1 + p.1)⁻¹ * ∏ j : Fin k, (1 + p.2 j)⁻¹) (y, u)) = 0 := by
      ext u
      have hp : (y, u) ∉ S := fun h => hy ⟨h.1, h.2.1⟩
      simp [indicator_of_notMem hp]
    rw [hslice]
    exact integral_zero (Fin k → ℝ) ℝ

/-- Integral representation `J (k + 1) v = ∫ t in 0..v, (k + 1) * J k t / (k + 1 + t)`. -/
lemma J_eq_integral_deriv (k : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    J (k + 1) v = ∫ t in (0 : ℝ)..v, ((k + 1 : ℝ) * J k t / ((k + 1 : ℝ) + t)) := by
  unfold J
  -- Unitriangular shear: u_j = w_{j.succ}, t = ∑ w_i, so w_0 = t - ∑ u_j
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  let sh : ℝ × (Fin k → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
    { toFun := fun p => (p.1 + ∑ j, p.2 j, p.2)
      invFun := fun p => (p.1 - ∑ j, p.2 j, p.2)
      left_inv := fun ⟨a, u⟩ => by simp
      right_inv := fun ⟨t, u⟩ => by simp
      measurable_toFun :=
        (measurable_fst.add (Finset.measurable_sum _ fun j _ =>
          (measurable_pi_apply j).comp measurable_snd)).prodMk measurable_snd
      measurable_invFun :=
        (measurable_fst.sub (Finset.measurable_sum _ fun j _ =>
          (measurable_pi_apply j).comp measurable_snd)).prodMk measurable_snd }
  have hsh_mp : MeasurePreserving sh (volume.prod volume) (volume.prod volume) := by
    refine ⟨sh.measurable, ?_⟩
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [Measure.map_apply sh.measurable (hs.prod ht)]
    have hpre : sh ⁻¹' (s ×ˢ t) = {p : ℝ × (Fin k → ℝ) | p.1 + ∑ j, p.2 j ∈ s ∧ p.2 ∈ t} := by
      ext ⟨a, u⟩; simp [sh]
    rw [hpre, Measure.prod_apply_symm (hpre ▸ sh.measurable (hs.prod ht))]
    have hslice : ∀ u : Fin k → ℝ,
        volume ((fun a : ℝ => (a, u)) ⁻¹' {p : ℝ × (Fin k → ℝ) | p.1 + ∑ j, p.2 j ∈ s ∧ p.2 ∈ t}) =
        t.indicator (fun _ => volume s) u := by
      intro u
      by_cases hu : u ∈ t
      · rw [indicator_of_mem hu]
        have heq : (fun a => (a, u)) ⁻¹' {p : ℝ × (Fin k → ℝ) | p.1 + ∑ j, p.2 j ∈ s ∧ p.2 ∈ t} =
            (fun a => a + ∑ j, u j) ⁻¹' s := by ext a; simp [hu]
        rw [heq, measure_preimage_add_right]
      · rw [indicator_of_notMem hu]
        have heq : (fun a => (a, u)) ⁻¹' {p : ℝ × (Fin k → ℝ) | p.1 + ∑ j, p.2 j ∈ s ∧ p.2 ∈ t} = ∅ := by
          ext a; simp [hu]
        rw [heq, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator ht, setLIntegral_const, mul_comm]
  let φ : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) := e.trans sh
  have hφ_mp : MeasurePreserving φ volume (volume.prod volume) :=
    hsh_mp.comp (by
      have h := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
      rwa [Measure.volume_eq_prod] at h)
  let T : Set (ℝ × (Fin k → ℝ)) := {p | 0 ≤ p.1 ∧ p.1 ≤ v ∧ p.2 ∈ simplex k p.1}
  have himg : φ '' simplex (k + 1) v = T := by
    ext ⟨t, u⟩
    simp only [Set.mem_image, T, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨hy0, hysum⟩, hy⟩
      have ht : y 0 + ∑ j : Fin k, y j.succ = t := congrArg Prod.fst hy
      have hu : (fun j => y j.succ) = u := congrArg Prod.snd hy
      rw [← Fin.sum_univ_succ] at ht
      refine ⟨ht ▸ Finset.sum_nonneg fun i _ => hy0 i, ht ▸ hysum, ?_, ?_⟩
      · intro j; rw [← hu]; exact hy0 j.succ
      · rw [← hu, ← ht, Fin.sum_univ_succ]; linarith [hy0 0]
    · rintro ⟨ht0, htv, hu0, husum⟩
      refine ⟨Fin.cons (t - ∑ j, u j) u, ⟨?_, ?_⟩, ?_⟩
      · intro i; refine Fin.cases (by simp; linarith) (fun j => by simp; exact hu0 j) i
      · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; linarith
      · ext
        · simp [φ, e, sh]
        · simp [φ, e, sh]
  have hpre : simplex (k + 1) v = φ ⁻¹' T := by rw [← himg, φ.injective.preimage_image]
  have hfn : ∀ w : Fin (k + 1) → ℝ,
      ∏ i : Fin (k + 1), (1 + w i)⁻¹ =
      (1 + ((φ w).1 - ∑ j, (φ w).2 j))⁻¹ * ∏ j : Fin k, (1 + (φ w).2 j)⁻¹ := by
    intro w
    simp [φ, e, sh, Fin.prod_univ_succ, Fin.tail, mul_comm]
  rw [hpre]
  simp_rw [hfn]
  rw [hφ_mp.setIntegral_preimage_emb φ.measurableEmbedding
    (fun p : ℝ × (Fin k → ℝ) => (1 + (p.1 - ∑ j, p.2 j))⁻¹ * ∏ j : Fin k, (1 + p.2 j)⁻¹) T]
  have hT_meas : MeasurableSet T := by
    have : T = (Icc 0 v ×ˢ Set.univ) ∩ ((⋂ i : Fin k, {p : ℝ × (Fin k → ℝ) | 0 ≤ p.2 i}) ∩
        {p : ℝ × (Fin k → ℝ) | ∑ i, p.2 i ≤ p.1}) := by
      ext ⟨t, u⟩; simp [T, simplex, and_assoc]
    rw [this]
    refine (measurableSet_Icc.prod MeasurableSet.univ).inter (MeasurableSet.inter ?_ ?_)
    · exact MeasurableSet.iInter fun i =>
        measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd)
    · exact measurableSet_le
        (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd)
        measurable_fst
  rw [← integral_indicator hT_meas]
  have hint_prod : Integrable (T.indicator fun p : ℝ × (Fin k → ℝ) =>
      (1 + (p.1 - ∑ j, p.2 j))⁻¹ * ∏ j : Fin k, (1 + p.2 j)⁻¹) (volume.prod volume) := by
    have hvolT : (volume.prod volume) T < ⊤ := by
      rw [← hφ_mp.measure_preimage hT_meas.nullMeasurableSet, ← hpre,
        volume_simplex (k + 1) v hv]
      exact ENNReal.ofReal_lt_top
    refine Integrable.mono' ((integrable_indicator_iff hT_meas).mpr
      (integrableOn_const (C := (1 : ℝ)) (hs := hvolT.ne))) ?_ ?_
    · exact (((measurable_const.add (measurable_fst.sub
        (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_snd))).inv.mul
        (Finset.measurable_prod _ fun j _ =>
          (measurable_const.add ((measurable_pi_apply j).comp measurable_snd)).inv)).indicator
        hT_meas).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun p => ?_
      by_cases hp : p ∈ T
      · rw [indicator_of_mem hp, indicator_of_mem hp]
        have h1 : 0 ≤ (1 + (p.1 - ∑ j, p.2 j))⁻¹ := inv_nonneg.mpr (by linarith [hp.2.2.2])
        have h2 : (1 + (p.1 - ∑ j, p.2 j))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hp.2.2.2])
        have h3 : 0 ≤ ∏ j : Fin k, (1 + p.2 j)⁻¹ :=
          Finset.prod_nonneg fun j _ => inv_nonneg.mpr (by linarith [hp.2.2.1 j])
        have h4 : ∏ j : Fin k, (1 + p.2 j)⁻¹ ≤ 1 :=
          Finset.prod_le_one (fun j _ => inv_nonneg.mpr (by linarith [hp.2.2.1 j]))
            (fun j _ => inv_le_one_of_one_le₀ (by linarith [hp.2.2.1 j]))
        rw [Real.norm_of_nonneg (mul_nonneg h1 h3)]
        nlinarith
      · simp [indicator_of_notMem hp]
  rw [integral_prod _ hint_prod, intervalIntegral.integral_of_le hv,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  by_cases ht : t ∈ Icc 0 v
  · rw [indicator_of_mem ht]
    have hslice : (fun u : Fin k → ℝ => T.indicator
        (fun p : ℝ × (Fin k → ℝ) => (1 + (p.1 - ∑ j, p.2 j))⁻¹ * ∏ j : Fin k, (1 + p.2 j)⁻¹) (t, u)) =
        (simplex k t).indicator (fun u => (1 + (t - ∑ j, u j))⁻¹ * ∏ j : Fin k, (1 + u j)⁻¹) := by
      ext u
      by_cases hu : u ∈ simplex k t
      · have hp : (t, u) ∈ T := ⟨ht.1, ht.2, hu⟩
        simp [indicator_of_mem hp, indicator_of_mem hu]
      · have hp : (t, u) ∉ T := fun h => hu h.2.2
        simp [indicator_of_notMem hp, indicator_of_notMem hu]
    rw [hslice, integral_indicator (measurableSet_simplex k t)]
    -- Multiply by (k + 1 + t) and split into k + 1 symmetric copies of J k t
    have hkt : (0 : ℝ) < (k + 1 : ℝ) + t := by linarith [ht.1]
    rw [eq_div_iff hkt.ne', mul_comm _ ((k + 1 : ℝ) + t), ← integral_const_mul]
    have hsplit : ∀ u ∈ simplex k t,
        ((k + 1 : ℝ) + t) * ((1 + (t - ∑ j, u j))⁻¹ * ∏ j : Fin k, (1 + u j)⁻¹) =
        (∏ j : Fin k, (1 + u j)⁻¹) +
          ∑ j : Fin k, ((1 + (t - ∑ l, u l))⁻¹ * ∏ i ∈ Finset.univ.erase j, (1 + u i)⁻¹) := by
      intro u ⟨hu0, husum⟩
      have hnum : (k + 1 : ℝ) + t = (1 + (t - ∑ j, u j)) + ∑ j : Fin k, (1 + u j) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      have hpos0 : 0 < 1 + (t - ∑ j, u j) := by linarith
      have hpos : ∀ i, 0 < 1 + u i := fun i => by linarith [hu0 i]
      rw [hnum, add_mul, Finset.sum_mul]
      congr 1
      · rw [← mul_assoc, mul_inv_cancel₀ hpos0.ne', one_mul]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ (fun i => (1 + u i)⁻¹) (Finset.mem_univ j)]
        have hjne : 1 + u j ≠ 0 := (hpos j).ne'
        field_simp [hpos0.ne', hjne]
    rw [setIntegral_congr_fun (measurableSet_simplex k t) hsplit]
    have hfin : volume (simplex k t) < ⊤ := by
      rw [volume_simplex k t ht.1]; exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure (volume.restrict (simplex k t)) := ⟨by simpa using hfin⟩
    have hint0 : IntegrableOn (fun u : Fin k → ℝ => ∏ j : Fin k, (1 + u j)⁻¹) (simplex k t) volume := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
      · exact (Finset.measurable_prod _ fun i _ =>
          (measurable_const.add (measurable_pi_apply i)).inv).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (measurableSet_simplex k t)] with u ⟨hu0, _⟩
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (by linarith [hu0 i]))]
        exact Finset.prod_le_one (fun i _ => inv_nonneg.mpr (by linarith [hu0 i]))
          (fun i _ => inv_le_one_of_one_le₀ (by linarith [hu0 i]))
    have hintj : ∀ j : Fin k, IntegrableOn
        (fun u : Fin k → ℝ => (1 + (t - ∑ l, u l))⁻¹ * ∏ i ∈ Finset.univ.erase j, (1 + u i)⁻¹)
        (simplex k t) volume := by
      intro j
      refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
      · exact (((measurable_const.add (measurable_const.sub
          (Finset.measurable_sum _ fun i _ => measurable_pi_apply i))).inv).mul
          (Finset.measurable_prod _ fun i _ =>
            (measurable_const.add (measurable_pi_apply i)).inv)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (measurableSet_simplex k t)] with u ⟨hu0, husum⟩
        have h0 : 0 ≤ (1 + (t - ∑ l, u l))⁻¹ := inv_nonneg.mpr (by linarith)
        have h1 : (1 + (t - ∑ l, u l))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have h2 : 0 ≤ ∏ i ∈ Finset.univ.erase j, (1 + u i)⁻¹ :=
          Finset.prod_nonneg fun i _ => inv_nonneg.mpr (by linarith [hu0 i])
        have h3 : ∏ i ∈ Finset.univ.erase j, (1 + u i)⁻¹ ≤ 1 :=
          Finset.prod_le_one (fun i _ => inv_nonneg.mpr (by linarith [hu0 i]))
            (fun i _ => inv_le_one_of_one_le₀ (by linarith [hu0 i]))
        rw [Real.norm_of_nonneg (mul_nonneg h0 h2)]
        nlinarith
    rw [integral_add hint0 (integrable_finsetSum _ fun j _ => hintj j),
      integral_finsetSum _ fun j _ => hintj j]
    have heach : ∀ j : Fin k,
        (∫ u in simplex k t, (1 + (t - ∑ l, u l))⁻¹ * ∏ i ∈ Finset.univ.erase j, (1 + u i)⁻¹) =
        ∫ u in simplex k t, ∏ i : Fin k, (1 + u i)⁻¹ := by
      intro j
      rw [← simplex_swap_integral t j (fun u => ∏ i : Fin k, (1 + u i)⁻¹)]
      refine setIntegral_congr_fun (measurableSet_simplex k t) fun u _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [Finset.ne_of_mem_erase hi]
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · rw [indicator_of_notMem ht]
    have hslice : (fun u : Fin k → ℝ => T.indicator
        (fun p : ℝ × (Fin k → ℝ) => (1 + (p.1 - ∑ j, p.2 j))⁻¹ * ∏ j : Fin k, (1 + p.2 j)⁻¹) (t, u)) = 0 := by
      ext u
      have hp : (t, u) ∉ T := fun h => ht ⟨h.1, h.2.1⟩
      simp [indicator_of_notMem hp]
    rw [hslice]
    exact integral_zero (Fin k → ℝ) ℝ

/-! ### Basic Bounds, Continuity, and Differentiability of `J` -/

lemma J_nonneg (k : ℕ) (v : ℝ) : 0 ≤ J k v := by
  unfold J
  refine setIntegral_nonneg (measurableSet_simplex k v) fun w hw => ?_
  exact Finset.prod_nonneg fun i _ => inv_nonneg.mpr (by linarith [hw.1 i])

lemma J_le_upper (k : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    J k v ≤ v ^ k / (k.factorial : ℝ) := by
  unfold J
  have hfin : volume (simplex k v) < ⊤ := by
    rw [volume_simplex k v hv]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (simplex k v)) := ⟨by simpa using hfin⟩
  have hle : ∫ w in simplex k v, ∏ i : Fin k, (1 + w i)⁻¹ ≤ ∫ _ in simplex k v, (1 : ℝ) := by
    refine setIntegral_mono_on ?_ (integrableOn_const (hs := hfin.ne)) (measurableSet_simplex k v) ?_
    · refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
      · exact (Finset.measurable_prod _ fun i _ =>
          (measurable_const.add (measurable_pi_apply i)).inv).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (measurableSet_simplex k v)] with w ⟨hw0, _⟩
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (by linarith [hw0 i]))]
        exact Finset.prod_le_one (fun i _ => inv_nonneg.mpr (by linarith [hw0 i]))
          (fun i _ => inv_le_one_of_one_le₀ (by linarith [hw0 i]))
    · intro w ⟨hw0, _⟩
      exact Finset.prod_le_one (fun i _ => inv_nonneg.mpr (by linarith [hw0 i]))
        (fun i _ => inv_le_one_of_one_le₀ (by linarith [hw0 i]))
  refine hle.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_simplex k v hv,
    ENNReal.toReal_ofReal (by positivity)]

lemma J_ge_lower (k : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    v ^ k / ((k.factorial : ℝ) * (1 + v) ^ k) ≤ J k v := by
  unfold J
  have hfin : volume (simplex k v) < ⊤ := by
    rw [volume_simplex k v hv]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (simplex k v)) := ⟨by simpa using hfin⟩
  have hge : ∫ _ in simplex k v, ((1 + v) ^ k)⁻¹ ≤ ∫ w in simplex k v, ∏ i : Fin k, (1 + w i)⁻¹ := by
    refine setIntegral_mono_on (integrableOn_const (hs := hfin.ne)) ?_ (measurableSet_simplex k v) ?_
    · refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
      · exact (Finset.measurable_prod _ fun i _ =>
          (measurable_const.add (measurable_pi_apply i)).inv).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (measurableSet_simplex k v)] with w ⟨hw0, _⟩
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (by linarith [hw0 i]))]
        exact Finset.prod_le_one (fun i _ => inv_nonneg.mpr (by linarith [hw0 i]))
          (fun i _ => inv_le_one_of_one_le₀ (by linarith [hw0 i]))
    · intro w ⟨hw0, hwsum⟩
      have hconst : ((1 + v) ^ k)⁻¹ = ∏ _i : Fin k, (1 + v)⁻¹ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
      rw [hconst]
      refine Finset.prod_le_prod (fun i _ => inv_nonneg.mpr (by linarith)) fun i _ => ?_
      have hwi : w i ≤ v := (Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)).trans hwsum
      exact inv_anti₀ (by linarith [hw0 i]) (by linarith)
  refine le_trans ?_ hge
  rw [setIntegral_const, smul_eq_mul, Measure.real, volume_simplex k v hv,
    ENNReal.toReal_ofReal (by positivity)]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h1v : (1 + v) ^ k ≠ 0 := by positivity
  rw [div_eq_mul_inv, mul_inv, mul_comm ((k.factorial : ℝ)⁻¹), ← mul_assoc,
    show v ^ k * ((1 + v) ^ k)⁻¹ * (k.factorial : ℝ)⁻¹ = v ^ k / (k.factorial : ℝ) * ((1 + v) ^ k)⁻¹ by
      field_simp [hfac, h1v]]

lemma J_pos (k : ℕ) {v : ℝ} (hv : 0 < v) : 0 < J k v := by
  have h := J_ge_lower k hv.le
  have hpos : 0 < v ^ k / ((k.factorial : ℝ) * (1 + v) ^ k) := by
    have : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    positivity
  linarith

lemma J_zero_at_zero {k : ℕ} (hk : 1 ≤ k) : J k 0 = 0 := by
  have h1 := J_nonneg k 0
  have h2 := J_le_upper k le_rfl
  rw [zero_pow (by omega : k ≠ 0), zero_div] at h2
  linarith

lemma continuousOn_J (k : ℕ) : ContinuousOn (J k) (Ici 0) := by
  induction k with
  | zero =>
    refine continuousOn_const.congr fun v hv => J_zero v hv
  | succ k ih =>
    have hcont_f : ContinuousOn (fun t : ℝ => ((k + 1 : ℝ) * J k t / ((k + 1 : ℝ) + t))) (Ici 0) := by
      refine (continuousOn_const.mul ih).div (continuousOn_const.add continuousOn_id) fun t ht => ?_
      have : (0 : ℝ) ≤ t := ht
      linarith
    intro v hv
    have hv0 : 0 ≤ v := hv
    have hloc : ContinuousOn (fun t : ℝ => ∫ u in (0 : ℝ)..t, ((k + 1 : ℝ) * J k u / ((k + 1 : ℝ) + u)))
        (Icc 0 (v + 1)) := by
      have hint_ivl : IntegrableOn (fun t : ℝ => ((k + 1 : ℝ) * J k t / ((k + 1 : ℝ) + t))) (uIcc 0 (v + 1)) volume := by
        rw [uIcc_of_le (by linarith)]
        exact (hcont_f.mono (fun t ht => ht.1)).integrableOn_Icc
      simpa [uIcc_of_le (by linarith : (0 : ℝ) ≤ v + 1)] using
        intervalIntegral.continuousOn_primitive_interval hint_ivl
    have hnhds : Icc 0 (v + 1) ∈ 𝓝[Ici 0] v := by
      rw [mem_nhdsWithin]
      refine ⟨Iio (v + 1), isOpen_Iio, by simp, fun t ⟨ht1, ht2⟩ => ⟨ht2, le_of_lt ht1⟩⟩
    have hca : ContinuousWithinAt
        (fun t : ℝ => ∫ u in (0 : ℝ)..t, ((k + 1 : ℝ) * J k u / ((k + 1 : ℝ) + u))) (Ici 0) v :=
      (hloc v ⟨hv0, by linarith⟩).mono_of_mem_nhdsWithin hnhds
    exact hca.congr (fun t ht => J_eq_integral_deriv k ht) (J_eq_integral_deriv k hv0)

lemma hasDerivAt_J_succ (k : ℕ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (J (k + 1)) ((k + 1 : ℝ) * J k v / ((k + 1 : ℝ) + v)) v := by
  let f : ℝ → ℝ := fun t => ((k + 1 : ℝ) * J k t / ((k + 1 : ℝ) + t))
  have hcont_f : ContinuousOn f (Ici 0) := by
    refine (continuousOn_const.mul (continuousOn_J k)).div
      (continuousOn_const.add continuousOn_id) fun t ht => by linarith [show (0 : ℝ) ≤ t from ht]
  have hint : IntervalIntegrable f volume 0 v :=
    (hcont_f.mono (by rw [uIcc_of_le hv.le]; exact fun t ht => ht.1)).intervalIntegrable
  have hca : ContinuousAt f v :=
    hcont_f.continuousAt (Filter.mem_of_superset (Ioi_mem_nhds hv) Ioi_subset_Ici_self)
  have hsm : StronglyMeasurableAtFilter f (𝓝 v) volume :=
    (hcont_f.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi v hv
  have hftc := intervalIntegral.integral_hasDerivAt_right hint hsm hca
  refine hftc.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hv] with t ht
  exact J_eq_integral_deriv k ht.le

lemma J_mono (k : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : J k u ≤ J k v := by
  cases k with
  | zero => rw [J_zero u hu, J_zero v (hu.trans huv)]
  | succ k =>
    rw [J_eq_integral_deriv k hu, J_eq_integral_deriv k (hu.trans huv)]
    have hcont : ContinuousOn (fun t : ℝ => (k + 1 : ℝ) * J k t / ((k + 1 : ℝ) + t)) (Ici 0) :=
      (continuousOn_const.mul (continuousOn_J k)).div
        (continuousOn_const.add continuousOn_id) fun t ht => by linarith [show (0 : ℝ) ≤ t from ht]
    have h1 : IntervalIntegrable (fun t : ℝ => (k + 1 : ℝ) * J k t / ((k + 1 : ℝ) + t)) volume 0 u :=
      (hcont.mono (by rw [uIcc_of_le hu]; exact fun t ht => ht.1)).intervalIntegrable
    have h2 : IntervalIntegrable (fun t : ℝ => (k + 1 : ℝ) * J k t / ((k + 1 : ℝ) + t)) volume u v :=
      (hcont.mono (by rw [uIcc_of_le huv]; exact fun t ht => hu.trans ht.1)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hnn : 0 ≤ ∫ t in u..v, (k + 1 : ℝ) * J k t / ((k + 1 : ℝ) + t) := by
      refine intervalIntegral.integral_nonneg huv fun t ht => ?_
      have ht0 : 0 ≤ t := hu.trans ht.1
      exact div_nonneg (mul_nonneg (by positivity) (J_nonneg k t)) (by linarith)
    linarith

/-! ### Section 3: Elasticity Monotonicity and Supporting-Line Bound (6) -/

/-- Cauchy MVT monotone-ratio lemma: if `A 0 = B 0 = 0`, `A' > 0`, and `B'/A'` is antitone on
`(0, ∞)`, then `B/A` is antitone on `(0, ∞)`. -/
lemma antitoneOn_div_of_deriv_ratio {A B A' B' : ℝ → ℝ}
    (hAc : ContinuousOn A (Ici 0)) (hBc : ContinuousOn B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hAd : ∀ x > 0, HasDerivAt A (A' x) x) (hBd : ∀ x > 0, HasDerivAt B (B' x) x)
    (hApos : ∀ x > 0, 0 < A x) (hA'pos : ∀ x > 0, 0 < A' x)
    (hanti : AntitoneOn (fun x => B' x / A' x) (Ioi 0)) :
    AntitoneOn (fun x => B x / A x) (Ioi 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  have h1 := exists_ratio_deriv_eq_ratio_slope B ha
    (hBc.mono fun t ht => ht.1) (fun t ht => (hBd t ht.1).differentiableAt.differentiableWithinAt)
    A (hAc.mono fun t ht => ht.1) (fun t ht => (hAd t ht.1).differentiableAt.differentiableWithinAt)
  obtain ⟨c, hc, hceq⟩ := h1
  have h2 := exists_ratio_deriv_eq_ratio_slope B hlt
    (hBc.mono fun t ht => ha.le.trans ht.1)
    (fun t ht => (hBd t (ha.trans ht.1)).differentiableAt.differentiableWithinAt)
    A (hAc.mono fun t ht => ha.le.trans ht.1)
    (fun t ht => (hAd t (ha.trans ht.1)).differentiableAt.differentiableWithinAt)
  obtain ⟨d, hd, hdeq⟩ := h2
  rw [hA0, hB0, sub_zero, sub_zero, (hBd c hc.1).deriv, (hAd c hc.1).deriv] at hceq
  rw [(hBd d (ha.trans hd.1)).deriv, (hAd d (ha.trans hd.1)).deriv] at hdeq
  have hcd : c ≤ d := (hc.2.trans hd.1).le
  have hrat : B' d / A' d ≤ B' c / A' c := hanti hc.1 (ha.trans hd.1) hcd
  have hrc : B' c / A' c = B a / A a := by
    rw [div_eq_div_iff (hA'pos c hc.1).ne' (hApos a ha).ne']
    linarith
  have hAb_gt : 0 < A b - A a := by
    have hmv := exists_deriv_eq_slope A hlt
      (hAc.mono fun t ht => ha.le.trans ht.1)
      (fun t ht => (hAd t (ha.trans ht.1)).differentiableAt.differentiableWithinAt)
    obtain ⟨m, hm, hmeq⟩ := hmv
    rw [(hAd m (ha.trans hm.1)).deriv] at hmeq
    have : 0 < (A b - A a) / (b - a) := hmeq ▸ hA'pos m (ha.trans hm.1)
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp this
  have hrd : B' d / A' d = (B b - B a) / (A b - A a) := by
    rw [div_eq_div_iff (hA'pos d (ha.trans hd.1)).ne' hAb_gt.ne']
    linarith
  rw [hrc, hrd] at hrat
  rw [div_le_div_iff₀ (hApos b hb) (hApos a ha)]
  rw [div_le_div_iff₀ hAb_gt (hApos a ha)] at hrat
  linarith

def elast (k : ℕ) (v : ℝ) : ℝ :=
  v * ((k : ℝ) * J (k - 1) v / ((k : ℝ) + v)) / J k v

lemma elast_antitone (k : ℕ) (hk : 1 ≤ k) : AntitoneOn (elast k) (Ioi 0) := by
  induction k, hk using Nat.le_induction with
  | base =>
    -- k = 1: elast 1 v = v / ((1 + v) * log (1 + v))
    have h1 : ∀ v > 0, elast 1 v = (v / (1 + v)) / log (1 + v) := by
      intro v hv
      simp only [elast, Nat.cast_one, Nat.sub_self, J_zero v hv.le, J_one v hv.le, mul_one]
      ring
    have hA : ContinuousOn (fun v => log (1 + v)) (Ici 0) :=
      ContinuousOn.log (continuousOn_const.add continuousOn_id) fun v hv => by linarith [show (0 : ℝ) ≤ v from hv]
    have hB : ContinuousOn (fun v : ℝ => v / (1 + v)) (Ici 0) := by
      refine continuousOn_id.div ((continuousOn_const (c := (1 : ℝ))).add continuousOn_id) ?_
      intro v hv
      have : (0 : ℝ) ≤ v := hv
      change 1 + v ≠ 0
      linarith
    have hanti := antitoneOn_div_of_deriv_ratio
      (A := fun v => log (1 + v)) (B := fun v => v / (1 + v))
      (A' := fun v => (1 + v)⁻¹) (B' := fun v => (1 + v) ^ (-(2 : ℤ)))
      hA hB (by simp) (by simp)
      (fun v hv => by
        simpa using ((hasDerivAt_id' v).const_add (1 : ℝ)).log (by linarith : 1 + v ≠ 0))
      (fun v hv => by
        have hd := (hasDerivAt_id' v).div ((hasDerivAt_id' v).const_add (1 : ℝ))
          (by linarith : 1 + v ≠ 0)
        refine hd.congr_deriv ?_
        have hpos : (1 + v) ≠ 0 := by linarith
        rw [zpow_neg, zpow_two]
        field_simp [hpos]; ring)
      (fun v hv => Real.log_pos (by linarith))
      (fun v hv => inv_pos.mpr (by linarith))
      (by
        intro a ha b hb hab
        dsimp only
        have hsim : ∀ v : ℝ, 0 < v → (1 + v) ^ (-(2 : ℤ)) / (1 + v)⁻¹ = (1 + v)⁻¹ := by
          intro v hv
          rw [zpow_neg, zpow_two, mul_inv, mul_div_cancel_right₀ _ (inv_ne_zero (by linarith))]
        rw [hsim a ha, hsim b hb]
        exact inv_anti₀ (by linarith [show (0 : ℝ) < a from ha]) (by linarith))
    intro a ha b hb hab
    rw [h1 a ha, h1 b hb]
    exact hanti ha hb hab
  | succ k hk ih =>
    -- Inductive step: B(v) = v * J_{k+1}'(v), A(v) = J_{k+1}(v), B'(v)/A'(v) = (k+1)/(k+1+v) + elast k v
    let A : ℝ → ℝ := J (k + 1)
    let B : ℝ → ℝ := fun v => v * ((k + 1 : ℝ) * J k v / ((k + 1 : ℝ) + v))
    let A' : ℝ → ℝ := fun v => (k + 1 : ℝ) * J k v / ((k + 1 : ℝ) + v)
    let B' : ℝ → ℝ := fun v =>
      ((k + 1 : ℝ) ^ 2 / ((k + 1 : ℝ) + v) ^ 2) * J k v +
      (v * (k + 1 : ℝ) / ((k + 1 : ℝ) + v)) * ((k : ℝ) * J (k - 1) v / ((k : ℝ) + v))
    have hAc : ContinuousOn A (Ici 0) := continuousOn_J (k + 1)
    have hBc : ContinuousOn B (Ici 0) :=
      continuousOn_id.mul ((continuousOn_const.mul (continuousOn_J k)).div
        (continuousOn_const.add continuousOn_id) fun v hv => by linarith [show (0 : ℝ) ≤ v from hv])
    have hAd : ∀ v > 0, HasDerivAt A (A' v) v := fun v hv => hasDerivAt_J_succ k hv
    have hBd : ∀ v > 0, HasDerivAt B (B' v) v := by
      intro v hv
      have hk1 : (0 : ℝ) < (k + 1 : ℝ) + v := by positivity
      have hfrac : HasDerivAt (fun t => t * (k + 1 : ℝ) / ((k + 1 : ℝ) + t))
          ((k + 1 : ℝ) ^ 2 / ((k + 1 : ℝ) + v) ^ 2) v := by
        have hd := ((hasDerivAt_id' v).mul_const (k + 1 : ℝ)).div
          ((hasDerivAt_id' v).const_add (k + 1 : ℝ)) hk1.ne'
        refine hd.congr_deriv ?_
        field_simp [hk1.ne']; ring
      have hJ : HasDerivAt (J k) ((k : ℝ) * J (k - 1) v / ((k : ℝ) + v)) v := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        simpa [Nat.cast_succ] using hasDerivAt_J_succ m hv
      have hprod := hfrac.mul hJ
      have hBeq : B = fun t => (t * (k + 1 : ℝ) / ((k + 1 : ℝ) + t)) * J k t := by
        ext t; simp [B]; ring
      rw [hBeq]
      exact hprod
    have hrat : ∀ v > 0, B' v / A' v = (k + 1 : ℝ) / ((k + 1 : ℝ) + v) + elast k v := by
      intro v hv
      have hkt : (0 : ℝ) < (k + 1 : ℝ) + v := by positivity
      have hk1p : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have hJkp : 0 < J k v := J_pos k hv
      dsimp [B', A', elast]
      field_simp [hkt.ne', hk1p.ne', hJkp.ne']
    have hanti_rat : AntitoneOn (fun v => B' v / A' v) (Ioi 0) := by
      intro a ha b hb hab
      dsimp only
      rw [hrat a ha, hrat b hb]
      have h1 : (k + 1 : ℝ) / ((k + 1 : ℝ) + b) ≤ (k + 1 : ℝ) / ((k + 1 : ℝ) + a) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith [show (0 : ℝ) < a from ha]) (by linarith)
      have h2 := ih ha hb hab
      linarith
    have hres := antitoneOn_div_of_deriv_ratio hAc hBc (J_zero_at_zero (by omega))
      (by simp [B]) hAd hBd (fun v hv => J_pos (k + 1) hv)
      (fun v hv => by dsimp [A']; exact div_pos (mul_pos (by positivity) (J_pos k hv)) (by linarith))
      hanti_rat
    intro a ha b hb hab
    have heq : ∀ v, elast (k + 1) v = B v / A v := fun v => by simp [elast, A, B]
    rw [heq a, heq b]
    exact hres ha hb hab

/-- Equation (6): Supporting power and exponential bounds for `J k`. -/
lemma J_le_pow_bound {k : ℕ} (hk : 1 ≤ k) {x v : ℝ} (hx : 0 < x) (hv : 0 < v) :
    J k v ≤ J k x * (v / x) ^ (elast k x) := by
  let p := elast k x
  let g : ℝ → ℝ := fun t => log (J k t) - p * log t
  have hgd : ∀ t > 0, HasDerivAt g ((elast k t - p) / t) t := by
    intro t ht
    have hJ : HasDerivAt (J k) ((k : ℝ) * J (k - 1) t / ((k : ℝ) + t)) t := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simpa [Nat.cast_succ] using hasDerivAt_J_succ m ht
    have hd := (hJ.log (J_pos k ht).ne').sub ((hasDerivAt_log ht.ne').const_mul p)
    refine hd.congr_deriv ?_
    dsimp [elast]
    field_simp [ht.ne', (J_pos k ht).ne']
  have hgle : g v ≤ g x := by
    rcases le_total v x with hle | hge
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      have hmv := exists_hasDerivAt_eq_slope g (fun t => (elast k t - p) / t) hlt
        (fun t ht => (hgd t (hv.trans_le ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => hgd t (hv.trans ht.1))
      obtain ⟨c, hc, hceq⟩ := hmv
      have hge0 : 0 ≤ (elast k c - p) / c :=
        div_nonneg (sub_nonneg.mpr (elast_antitone k hk (hv.trans hc.1) hx hc.2.le))
          (hv.trans hc.1).le
      have : 0 ≤ (g x - g v) / (x - v) := hceq ▸ hge0
      have : 0 ≤ g x - g v := (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith)
      linarith
    · rcases eq_or_lt_of_le hge with rfl | hlt
      · exact le_rfl
      have hmv := exists_hasDerivAt_eq_slope g (fun t => (elast k t - p) / t) hlt
        (fun t ht => (hgd t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => hgd t (hx.trans ht.1))
      obtain ⟨c, hc, hceq⟩ := hmv
      have hle0 : (elast k c - p) / c ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (elast_antitone k hk hx (hx.trans hc.1) hc.1.le))
          (hx.trans hc.1).le
      have : (g v - g x) / (v - x) ≤ 0 := hceq ▸ hle0
      have : g v - g x ≤ 0 := by
        by_contra! hpos
        have := div_pos hpos (sub_pos.mpr hlt)
        linarith
      linarith
  have hlog : log (J k v) ≤ log (J k x * (v / x) ^ p) := by
    rw [log_mul (J_pos k hx).ne' (rpow_pos_of_pos (div_pos hv hx) p).ne',
      log_rpow (div_pos hv hx), log_div hv.ne' hx.ne']
    dsimp [g] at hgle
    linarith
  exact (Real.log_le_log_iff (J_pos k hv) (mul_pos (J_pos k hx) (rpow_pos_of_pos (div_pos hv hx) p))).mp hlog

lemma elast_pos {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) : 0 < elast k x := by
  unfold elast
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hJ1 : 0 < J (k - 1) x := J_pos (k - 1) hx
  have hJ2 : 0 < J k x := J_pos k hx
  positivity

lemma J_le_exp_bound {k : ℕ} (hk : 1 ≤ k) {x v : ℝ} (hx : 0 < x) (hv : 0 < v) :
    J k v ≤ J k x * exp ((elast k x / x) * (v - x)) := by
  refine (J_le_pow_bound hk hx hv).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (J_nonneg k x)
  rw [rpow_def_of_pos (div_pos hv hx)]
  apply exp_le_exp.mpr
  have hlog := Real.log_le_sub_one_of_pos (div_pos hv hx)
  have hp := (elast_pos hk hx).le
  have hmul := mul_le_mul_of_nonneg_right hlog hp
  have heq : (v / x - 1) * elast k x = elast k x / x * (v - x) := by field_simp [hx.ne']
  linarith

/-! ### Section 4: Laplace Bound (7) and Gamma Bound (8) -/

def L (lam : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), exp (-lam * y) / (1 + y)

lemma integrableOn_L {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun y : ℝ => exp (-lam * y) / (1 + y)) (Ioi 0) volume := by
  have hint_exp : IntegrableOn (fun y : ℝ => exp (-lam * y)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0
  refine hint_exp.mono' ?_ ?_
  · exact ((measurable_const.mul measurable_id).exp.div
      (measurable_const.add measurable_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hpos : 0 < 1 + y := by linarith [show (0 : ℝ) < y from hy]
    rw [Real.norm_of_nonneg (div_nonneg (exp_pos _).le hpos.le)]
    exact div_le_self (exp_pos _).le (by linarith [show (0 : ℝ) < y from hy])

lemma L_nonneg (lam : ℝ) : 0 ≤ L lam := by
  unfold L
  refine setIntegral_nonneg measurableSet_Ioi fun y hy =>
    div_nonneg (exp_pos _).le (by linarith [show (0 : ℝ) < y from hy])

lemma J_succ_le_exp_L {k : ℕ} (hk : 1 ≤ k) {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    J (k + 1) (x + s) ≤ J k x * exp ((elast k x / x) * s) * L (elast k x / x) := by
  let lam := elast k x / x
  have hlam : 0 < lam := div_pos (elast_pos hk hx) hx
  rw [J_succ_conv k (by linarith : 0 ≤ x + s), MeasureTheory.integral_Icc_eq_integral_Ioc]
  have h1 : ∫ y in Ioc 0 (x + s), J k (x + s - y) / (1 + y) ≤
      ∫ y in Ioc 0 (x + s), (J k x * exp (lam * s)) * (exp (-lam * y) / (1 + y)) := by
    have hcont : ContinuousOn (fun y => J k (x + s - y) / (1 + y)) (Icc 0 (x + s)) := by
      refine ((continuousOn_J k).comp (continuousOn_const.sub continuousOn_id)
        (fun y hy => show 0 ≤ x + s - y by linarith [hy.2])).div
        (continuousOn_const.add continuousOn_id) (fun y hy => show 1 + y ≠ 0 by linarith [hy.1])
    have hint1 : IntegrableOn (fun y => J k (x + s - y) / (1 + y)) (Ioc 0 (x + s)) volume :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun y => (J k x * exp (lam * s)) * (exp (-lam * y) / (1 + y)))
        (Ioc 0 (x + s)) volume :=
      ((integrableOn_L hlam).mono_set Ioc_subset_Ioi_self).const_mul _
    refine setIntegral_mono_ae_restrict hint1 hint2 ?_
    have hne : ∀ᵐ y ∂(volume.restrict (Ioc 0 (x + s))), y ∈ Ioo 0 (x + s) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hdiff : Ioc 0 (x + s) \ Ioo 0 (x + s) ⊆ {x + s} := by
        intro y ⟨⟨h1, h2⟩, hnot⟩
        simp only [mem_Ioo, not_and, not_lt] at hnot
        exact mem_singleton_iff.mpr (le_antisymm h2 (hnot h1))
      have hnull : volume (Ioc 0 (x + s) \ Ioo 0 (x + s)) = 0 :=
        measure_mono_null hdiff (measure_singleton _)
      filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy hyIoc
      by_contra hnot
      exact hy ⟨hyIoc, hnot⟩
    filter_upwards [hne] with y ⟨hy0, hylt⟩
    have hbd := J_le_exp_bound hk hx (sub_pos.mpr hylt)
    have hexp : exp (lam * (x + s - y - x)) = exp (lam * s) * exp (-lam * y) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp] at hbd
    have hdiv := div_le_div_of_nonneg_right hbd (by linarith : (0 : ℝ) ≤ 1 + y)
    linarith [show J k x * (exp (lam * s) * exp (-lam * y)) / (1 + y) =
      J k x * exp (lam * s) * (exp (-lam * y) / (1 + y)) by ring]
  refine h1.trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (J_nonneg k x) (exp_pos _).le)
  exact setIntegral_mono_set (integrableOn_L hlam)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy =>
      div_nonneg (exp_pos _).le (by linarith [show (0 : ℝ) < y from hy]))
    Ioc_subset_Ioi_self.eventuallyLE

private lemma integrableOn_exp_neg_mul_rpow_Ioi {p lam : ℝ} (hp : -1 < p) (hlam : 0 < lam) :
    IntegrableOn (fun u : ℝ => exp (-lam * u) * u ^ p) (Ioi 0) volume := by
  have hG : IntegrableOn (fun x : ℝ => exp (-x) * x ^ p) (Ioi 0) volume := by
    simpa [add_sub_cancel_right] using Real.GammaIntegral_convergent (show 0 < p + 1 by linarith)
  have hsc := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ => exp (-x) * x ^ p) 0 hlam).mpr (by simpa [mul_zero] using hG)
  have hmul : IntegrableOn (fun u : ℝ => lam ^ (-p) * (exp (-(lam * u)) * (lam * u) ^ p)) (Ioi 0) volume :=
    hsc.const_mul (lam ^ (-p))
  refine hmul.congr_fun (fun u hu => ?_) measurableSet_Ioi
  dsimp only
  rw [mul_rpow hlam.le (le_of_lt hu), neg_mul]
  have hcancel : lam ^ (-p) * lam ^ p = 1 := by rw [← rpow_add hlam, neg_add_cancel, rpow_zero]
  calc lam ^ (-p) * (exp (-(lam * u)) * (lam ^ p * u ^ p))
      = (lam ^ (-p) * lam ^ p) * (exp (-(lam * u)) * u ^ p) := by ring
    _ = exp (-(lam * u)) * u ^ p := by rw [hcancel, one_mul]

/-- Laplace identity `∫_{v > 0} λ e^{-λ v} J_k(v) dv = L(λ)^k` by induction on `k`. -/
lemma laplace_J (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (∫ v in Ioi (0 : ℝ), lam * exp (-lam * v) * J k v) = L lam ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    have hcongr : ∫ v in Ioi (0 : ℝ), lam * exp (-lam * v) * J 0 v =
        ∫ v in Ioi (0 : ℝ), lam * exp (-lam * v) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv => by
        rw [J_zero v (le_of_lt hv), mul_one]
    rw [hcongr, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0]
    simp [mul_inv_cancel₀ hlam.ne']
  | succ k ih =>
    rw [pow_succ]
    have hcongr : ∫ v in Ioi (0 : ℝ), lam * exp (-lam * v) * J (k + 1) v =
        ∫ v in Ioi (0 : ℝ), ∫ y in Icc 0 v, lam * exp (-lam * v) * (J k (v - y) / (1 + y)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      rw [J_succ_conv k (le_of_lt hv), ← integral_const_mul]
    rw [hcongr]
    -- Use the measure-preserving bijection (u, y) ↦ (u + y, y) from (Ioi 0 × Ioi 0) onto {0 < y < v}
    let A : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1}
    have hA_meas : MeasurableSet A :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)
    let f : ℝ × ℝ → ℝ := fun p => lam * exp (-lam * p.1) * (J k (p.1 - p.2) / (1 + p.2))
    let sh : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      { toFun := fun p => (p.1 + p.2, p.2)
        invFun := fun p => (p.1 - p.2, p.2)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp
        measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_snd
        measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd }
    have hsh_mp : MeasurePreserving sh (volume.prod volume) (volume.prod volume) := by
      refine ⟨sh.measurable, ?_⟩
      symm
      refine Measure.prod_eq fun s t hs ht => ?_
      rw [Measure.map_apply sh.measurable (hs.prod ht)]
      have hpre : sh ⁻¹' (s ×ˢ t) = {p : ℝ × ℝ | p.1 + p.2 ∈ s ∧ p.2 ∈ t} := by ext ⟨a, b⟩; simp [sh]
      rw [hpre, Measure.prod_apply_symm (hpre ▸ sh.measurable (hs.prod ht))]
      have hslice : ∀ b : ℝ, volume ((fun a => (a, b)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ∈ s ∧ p.2 ∈ t}) =
          t.indicator (fun _ => volume s) b := by
        intro b
        by_cases hb : b ∈ t
        · rw [indicator_of_mem hb]
          have heq : (fun a => (a, b)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ∈ s ∧ p.2 ∈ t} =
              (fun a => a + b) ⁻¹' s := by ext a; simp [hb]
          rw [heq, measure_preimage_add_right]
        · rw [indicator_of_notMem hb]
          have heq : (fun a => (a, b)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ∈ s ∧ p.2 ∈ t} = ∅ := by
            ext a; simp [hb]
          rw [heq, measure_empty]
      simp_rw [hslice]
      rw [lintegral_indicator ht, setLIntegral_const, mul_comm]
    have himg : sh '' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) = A := by
      ext ⟨v, y⟩
      simp only [mem_image, mem_prod, mem_Ioi, A, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨u, y'⟩, ⟨hu, hy'⟩, h⟩
        have h1 : u + y' = v := congrArg Prod.fst h
        have h2 : y' = y := congrArg Prod.snd h
        subst h2; exact ⟨hy', by linarith⟩
      · rintro ⟨hy, hyv⟩
        exact ⟨(v - y, y), ⟨sub_pos.mpr hyv, hy⟩, by simp [sh]⟩
    have hpreA : sh ⁻¹' A = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
      rw [← himg, sh.injective.preimage_image]
    have hJ_int : IntegrableOn (fun u : ℝ => lam * exp (-lam * u) * J k u) (Ioi 0) volume := by
      have hbd : IntegrableOn (fun u : ℝ => lam * exp (-lam * u) * (u ^ k / (k.factorial : ℝ)))
          (Ioi 0) volume := by
        have hpow : IntegrableOn (fun u : ℝ => exp (-lam * u) * u ^ k) (Ioi 0) volume := by
          have h := integrableOn_exp_neg_mul_rpow_Ioi
            (show (-1 : ℝ) < (k : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k]) hlam
          refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
          dsimp only; rw [Real.rpow_natCast]
        have hrew : (fun u : ℝ => lam * exp (-lam * u) * (u ^ k / (k.factorial : ℝ))) =
            fun u => (lam / (k.factorial : ℝ)) * (exp (-lam * u) * u ^ k) := by
          ext u; ring
        rw [hrew]
        exact hpow.const_mul _
      refine hbd.mono' ?_ ?_
      · have hJmeas : AEStronglyMeasurable (J k) (volume.restrict (Ioi 0)) :=
          ((continuousOn_J k).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
        exact ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).aestronglyMeasurable.mul hJmeas)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 ≤ u := le_of_lt hu
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hlam.le (exp_pos _).le) (J_nonneg k u))]
        exact mul_le_mul_of_nonneg_left (J_le_upper k hu0) (mul_nonneg hlam.le (exp_pos _).le)
    have hcomp_int : IntegrableOn (f ∘ sh) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (volume.prod volume) := by
      have hfeq : f ∘ sh = fun p : ℝ × ℝ =>
          (lam * exp (-lam * p.1) * J k p.1) * (exp (-lam * p.2) / (1 + p.2)) := by
        ext ⟨u, y⟩
        change lam * exp (-lam * (u + y)) * (J k (u + y - y) / (1 + y)) = _
        rw [add_sub_cancel_right]
        have hexp : exp (-lam * (u + y)) = exp (-lam * u) * exp (-lam * y) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      rw [hfeq, IntegrableOn, ← Measure.prod_restrict]
      exact hJ_int.mul_prod (integrableOn_L hlam)
    have hfA_int : Integrable (A.indicator f) (volume.prod volume) := by
      rw [integrable_indicator_iff hA_meas]
      exact (hsh_mp.integrableOn_comp_preimage sh.measurableEmbedding).mp (by rwa [hpreA])
    have hprod_eq : (∫ p in A, f p ∂(volume.prod volume)) = L lam ^ k * L lam := by
      rw [← hsh_mp.setIntegral_preimage_emb sh.measurableEmbedding f A, hpreA]
      have hfeq : ∀ p : ℝ × ℝ, f (sh p) =
          (lam * exp (-lam * p.1) * J k p.1) * (exp (-lam * p.2) / (1 + p.2)) := by
        intro ⟨u, y⟩
        change lam * exp (-lam * (u + y)) * (J k (u + y - y) / (1 + y)) = _
        rw [add_sub_cancel_right]
        have hexp : exp (-lam * (u + y)) = exp (-lam * u) * exp (-lam * y) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      simp_rw [hfeq]
      rw [← Measure.prod_restrict,
        integral_prod_mul (f := fun u : ℝ => lam * exp (-lam * u) * J k u)
          (g := fun y : ℝ => exp (-lam * y) / (1 + y)), ih]
      rfl
    rw [← hprod_eq, ← integral_indicator hA_meas, integral_prod _ hfA_int,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    by_cases hv : v ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hv]
      have hslice : (fun y => A.indicator f (v, y)) = (Ioo 0 v).indicator (fun y => f (v, y)) := by
        ext y
        by_cases hy : y ∈ Ioo 0 v
        · have hp : (v, y) ∈ A := ⟨hy.1, hy.2⟩
          simp [indicator_of_mem hp, indicator_of_mem hy]
        · have hp : (v, y) ∉ A := fun h => hy ⟨h.1, h.2⟩
          simp [indicator_of_notMem hp, indicator_of_notMem hy]
      rw [hslice, integral_indicator measurableSet_Ioo,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    · rw [indicator_of_notMem hv]
      have hslice : (fun y => A.indicator f (v, y)) = 0 := by
        ext y
        have hp : (v, y) ∉ A := fun h => hv (h.1.trans h.2)
        simp [indicator_of_notMem hp]
      rw [hslice]
      exact (integral_zero ℝ ℝ).symm

lemma L_pow_le_Gamma {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    L (elast k x / x) ^ k ≤ J k x * Real.Gamma (elast k x + 1) / (elast k x) ^ (elast k x) := by
  let p := elast k x
  let lam := p / x
  have hp : 0 < p := elast_pos hk hx
  have hlam : 0 < lam := div_pos hp hx
  rw [← laplace_J k hlam]
  have hbound : ∫ v in Ioi (0 : ℝ), lam * exp (-lam * v) * J k v ≤
      ∫ v in Ioi (0 : ℝ), (J k x * x ^ (-p)) * (lam * exp (-lam * v) * v ^ p) := by
    have hint1 : IntegrableOn (fun v : ℝ => lam * exp (-lam * v) * J k v) (Ioi 0) volume := by
      have hbd : IntegrableOn (fun u : ℝ => lam * exp (-lam * u) * (u ^ k / (k.factorial : ℝ)))
          (Ioi 0) volume := by
        have hpow : IntegrableOn (fun u : ℝ => exp (-lam * u) * u ^ k) (Ioi 0) volume := by
          have h := integrableOn_exp_neg_mul_rpow_Ioi
            (show (-1 : ℝ) < (k : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k]) hlam
          refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
          dsimp only; rw [Real.rpow_natCast]
        have hrew : (fun u : ℝ => lam * exp (-lam * u) * (u ^ k / (k.factorial : ℝ))) =
            fun u => (lam / (k.factorial : ℝ)) * (exp (-lam * u) * u ^ k) := by ext u; ring
        rw [hrew]; exact hpow.const_mul _
      refine hbd.mono' ?_ ?_
      · exact ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).aestronglyMeasurable.mul
          (((continuousOn_J k).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hlam.le (exp_pos _).le) (J_nonneg k u))]
        exact mul_le_mul_of_nonneg_left (J_le_upper k (le_of_lt hu)) (mul_nonneg hlam.le (exp_pos _).le)
    have hint2 : IntegrableOn (fun v : ℝ => (J k x * x ^ (-p)) * (lam * exp (-lam * v) * v ^ p))
        (Ioi 0) volume := by
      have h := integrableOn_exp_neg_mul_rpow_Ioi (show (-1 : ℝ) < p by linarith) hlam
      have hrew : (fun v : ℝ => (J k x * x ^ (-p)) * (lam * exp (-lam * v) * v ^ p)) =
          fun v => (J k x * x ^ (-p) * lam) * (exp (-lam * v) * v ^ p) := by ext v; ring
      rw [hrew]; exact h.const_mul _
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun v hv => ?_
    have h6 := J_le_pow_bound hk hx hv
    rw [div_rpow (le_of_lt hv) hx.le, div_eq_mul_inv, ← rpow_neg hx.le] at h6
    have := mul_le_mul_of_nonneg_left h6 (mul_nonneg hlam.le (exp_pos (-lam * v)).le)
    linarith [show lam * exp (-lam * v) * (J k x * (v ^ p * x ^ (-p))) =
      J k x * x ^ (-p) * (lam * exp (-lam * v) * v ^ p) by ring]
  refine hbound.trans_eq ?_
  rw [integral_const_mul]
  -- Substitute u = lam * v in ∫_{v > 0} lam * exp(-lam * v) * v ^ p dv
  have hgam : ∫ v in Ioi (0 : ℝ), lam * exp (-lam * v) * v ^ p =
      lam ^ (-p) * Real.Gamma (p + 1) := by
    rw [Real.Gamma_eq_integral (by linarith : 0 < p + 1)]
    simp only [add_sub_cancel_right]
    have hchg := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ => exp (-u) * u ^ p) 0 hlam
    simp only [mul_zero, smul_eq_mul] at hchg
    have hrew : ∫ v in Ioi (0 : ℝ), lam * exp (-lam * v) * v ^ p =
        lam ^ (-p) * ∫ v in Ioi (0 : ℝ), lam * (exp (-(lam * v)) * (lam * v) ^ p) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      rw [mul_rpow hlam.le (le_of_lt hv), neg_mul]
      have : lam ^ (-p) * lam ^ p = 1 := by
        rw [← rpow_add hlam, neg_add_cancel, rpow_zero]
      calc lam * exp (-(lam * v)) * v ^ p
          = (lam ^ (-p) * lam ^ p) * (lam * exp (-(lam * v)) * v ^ p) := by rw [this, one_mul]
        _ = lam ^ (-p) * (lam * (exp (-(lam * v)) * (lam ^ p * v ^ p))) := by ring
    rw [hrew, integral_const_mul, hchg]
    field_simp [hlam.ne']
  rw [hgam]
  have hxp : x ^ (-p) * lam ^ (-p) = (p ^ p)⁻¹ := by
    rw [← mul_rpow hx.le hlam.le]
    have hxla : x * lam = p := by dsimp [lam]; field_simp [hx.ne']
    rw [hxla, rpow_neg hp.le]
  calc J k x * x ^ (-p) * (lam ^ (-p) * Real.Gamma (p + 1))
      = J k x * (x ^ (-p) * lam ^ (-p)) * Real.Gamma (p + 1) := by ring
    _ = J k x * Real.Gamma (p + 1) / p ^ p := by rw [hxp]; ring

/-- Equation (7): The Laplace-transform ratio bound for all `k ≥ 1` and `s > 0`. -/
lemma eq7_bound {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) :
    let n : ℝ := (k : ℝ) + 1
    let p : ℝ := elast k (n * s)
    ((n + 1) * J (k + 1) ((n + 1) * s)) ^ k / (n * J k (n * s)) ^ (k + 1) ≤
      ((n + 1) / n) ^ k / n * exp (-p / n) * (exp p * Real.Gamma (p + 1) / p ^ p) := by
  intro n p
  have hn : 0 < n := by positivity
  have hx : 0 < n * s := mul_pos hn hs
  have hp : 0 < p := elast_pos hk hx
  have hlam_s : p / (n * s) * s = p / n := by field_simp [hn.ne', hs.ne']
  have h1 := J_succ_le_exp_L hk hx hs
  have h1' : J (k + 1) ((n + 1) * s) ≤ J k (n * s) * exp (p / n) * L (p / (n * s)) := by
    have heq : n * s + s = (n + 1) * s := by ring
    rw [heq, hlam_s] at h1
    exact h1
  have h2 := L_pow_le_Gamma hk hx
  have hpow : J (k + 1) ((n + 1) * s) ^ k ≤
      J k (n * s) ^ (k + 1) * exp ((k : ℝ) * (p / n)) * (Real.Gamma (p + 1) / p ^ p) := by
    calc J (k + 1) ((n + 1) * s) ^ k
        ≤ (J k (n * s) * exp (p / n) * L (p / (n * s))) ^ k :=
          pow_le_pow_left₀ (J_nonneg _ _) h1' k
      _ = J k (n * s) ^ k * exp (p / n) ^ k * L (p / (n * s)) ^ k := by ring
      _ ≤ J k (n * s) ^ k * exp (p / n) ^ k * (J k (n * s) * Real.Gamma (p + 1) / p ^ p) := by
          exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (pow_nonneg (J_nonneg _ _) k) (pow_nonneg (exp_pos _).le k))
      _ = J k (n * s) ^ (k + 1) * exp ((k : ℝ) * (p / n)) * (Real.Gamma (p + 1) / p ^ p) := by
          rw [← Real.exp_nat_mul, pow_succ]; ring
  have hkp : (k : ℝ) * (p / n) = p + (-p / n) := by
    have : (k : ℝ) = n - 1 := by dsimp [n]; ring
    rw [this]; field_simp [hn.ne']; ring
  rw [hkp, Real.exp_add] at hpow
  have hJk_pos : 0 < J k (n * s) := J_pos k hx
  rw [div_le_iff₀ (pow_pos (mul_pos hn hJk_pos) (k + 1))]
  have hrew : ((n + 1) * J (k + 1) ((n + 1) * s)) ^ k = (n + 1) ^ k * J (k + 1) ((n + 1) * s) ^ k :=
    mul_pow _ _ _
  rw [hrew]
  refine (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq ?_
  rw [div_pow, mul_pow, pow_succ n k]
  field_simp [hn.ne', hJk_pos.ne']

/-- Equation (8): Sharp Stirling upper bound `exp p * Γ(p + 1) / p^p ≤ √(2 π (p + 1/4))`. -/
lemma gamma_upper_bound {p : ℝ} (hp : 0 < p) :
    exp p * Real.Gamma (p + 1) / p ^ p ≤ √(2 * π * (p + 1 / 4)) := by
  let g : ℝ → ℝ := fun x => 2 - 2 * x * log (1 + 1 / x) - log ((x + 5 / 4) / (x + 1 / 4))
  let g' : ℝ → ℝ := fun x =>
    -2 * log (1 + 1 / x) + 2 / (x + 1) - 1 / (x + 5 / 4) + 1 / (x + 1 / 4)
  let g'' : ℝ → ℝ := fun x =>
    2 / (x * (x + 1) ^ 2) - (2 * x + 3 / 2) / ((x + 1 / 4) ^ 2 * (x + 5 / 4) ^ 2)
  have hg' : ∀ x > 0, HasDerivAt g (g' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => 1 + 1 / t) (-(x ^ 2)⁻¹) x := by
      have hinv : HasDerivAt (fun t : ℝ => 1 / t) (-(x ^ 2)⁻¹) x := by
        simpa [one_div] using hasDerivAt_inv hx.ne'
      simpa using hinv.const_add (1 : ℝ)
    have hlog1 : HasDerivAt (fun t : ℝ => log (1 + 1 / t)) (-(x ^ 2)⁻¹ / (1 + 1 / x)) x :=
      h1.log (by positivity)
    have hterm1 : HasDerivAt (fun t : ℝ => 2 * t * log (1 + 1 / t))
        (2 * log (1 + 1 / x) + 2 * x * (-(x ^ 2)⁻¹ / (1 + 1 / x))) x := by
      have hd := ((hasDerivAt_id' x).const_mul 2).mul hlog1
      refine hd.congr_deriv ?_; ring
    have hlog2 : HasDerivAt (fun t : ℝ => log ((t + 5 / 4) / (t + 1 / 4)))
        (1 / (x + 5 / 4) - 1 / (x + 1 / 4)) x := by
      have ha : HasDerivAt (fun t : ℝ => log (t + 5 / 4)) (1 / (x + 5 / 4)) x := by
        simpa [one_div] using ((hasDerivAt_id' x).add_const (5 / 4 : ℝ)).log (by linarith)
      have hb : HasDerivAt (fun t : ℝ => log (t + 1 / 4)) (1 / (x + 1 / 4)) x := by
        simpa [one_div] using ((hasDerivAt_id' x).add_const (1 / 4 : ℝ)).log (by linarith)
      refine (ha.sub hb).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact Real.log_div (by linarith [show (0 : ℝ) < t from ht])
        (by linarith [show (0 : ℝ) < t from ht])
    have hd := (hterm1.const_sub (2 : ℝ)).sub hlog2
    refine hd.congr_deriv ?_
    dsimp [g']
    have hne1 : x + 1 ≠ 0 := by linarith
    field_simp [hx.ne', hne1]; ring
  have hg'' : ∀ x > 0, HasDerivAt g' (g'' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => 1 + 1 / t) (-(x ^ 2)⁻¹) x := by
      have hinv : HasDerivAt (fun t : ℝ => 1 / t) (-(x ^ 2)⁻¹) x := by
        simpa [one_div] using hasDerivAt_inv hx.ne'
      simpa using hinv.const_add (1 : ℝ)
    have hlog1 : HasDerivAt (fun t : ℝ => -2 * log (1 + 1 / t))
        (-2 * (-(x ^ 2)⁻¹ / (1 + 1 / x))) x := (h1.log (by positivity)).const_mul (-2)
    have h2 : HasDerivAt (fun t : ℝ => 2 / (t + 1)) (-(2 / (x + 1) ^ 2)) x := by
      have hd := (hasDerivAt_const x (2 : ℝ)).div ((hasDerivAt_id' x).add_const (1 : ℝ)) (by linarith)
      refine hd.congr_deriv ?_; ring
    have h3 : HasDerivAt (fun t : ℝ => 1 / (t + 5 / 4)) (-(1 / (x + 5 / 4) ^ 2)) x := by
      have hd := (hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id' x).add_const (5 / 4 : ℝ)) (by linarith)
      refine hd.congr_deriv ?_; ring
    have h4 : HasDerivAt (fun t : ℝ => 1 / (t + 1 / 4)) (-(1 / (x + 1 / 4) ^ 2)) x := by
      have hd := (hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id' x).add_const (1 / 4 : ℝ)) (by linarith)
      refine hd.congr_deriv ?_; ring
    have hd := ((hlog1.add h2).sub h3).add h4
    refine hd.congr_deriv ?_
    dsimp [g'']
    have hne1 : x + 1 ≠ 0 := by linarith
    have hne2 : x + 1 / 4 ≠ 0 := by linarith
    have hne3 : x + 5 / 4 ≠ 0 := by linarith
    field_simp [hx.ne', hne1, hne2, hne3]; ring
  have hg''_pos : ∀ x > 0, 0 < g'' x := by
    intro x hx
    dsimp [g'']
    rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  have hg'_strictMono : StrictMonoOn g' (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x hx => (hg'' x hx).continuousAt.continuousWithinAt)
      (fun x hx => by rw [interior_Ioi] at hx; rw [(hg'' x hx).deriv]; exact hg''_pos x hx)
  have hg'_tendsto : Tendsto g' atTop (𝓝 0) := by
    have hinv0 : Tendsto (fun x : ℝ => (x : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h1div : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by simpa [one_div] using hinv0
    have hlog0 : Tendsto (fun x : ℝ => log (1 + 1 / x)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => 1 + 1 / x) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add h1div
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    have hshift : ∀ c : ℝ, Tendsto (fun x : ℝ => 1 / (x + c)) atTop (𝓝 0) := fun c => by
      simpa [one_div, Function.comp_def] using hinv0.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun x : ℝ => 2 / (x + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_comm] using (hshift 1).const_mul 2
    have hsum := (((hlog0.const_mul (-2)).add h2).sub (hshift (5 / 4))).add (hshift (1 / 4))
    simpa [g'] using hsum
  have hg'_neg : ∀ x > 0, g' x < 0 := by
    intro x hx
    by_contra! hge
    have hgt : ∀ y, x + 1 ≤ y → g' (x + 1) ≤ g' y := fun y hy =>
      hg'_strictMono.monotoneOn (show (0 : ℝ) < x + 1 by linarith) (show (0 : ℝ) < y by linarith) hy
    have hpos1 : 0 < g' (x + 1) := hge.trans_lt (hg'_strictMono hx (show (0 : ℝ) < x + 1 by linarith) (by linarith))
    have hlim : g' (x + 1) ≤ 0 :=
      ge_of_tendsto hg'_tendsto (by
        filter_upwards [eventually_ge_atTop (x + 1)] with y hy
        exact hgt y hy)
    linarith
  have hg_strictAnti : StrictAntiOn g (Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun x hx => (hg' x hx).continuousAt.continuousWithinAt)
      (fun x hx => by rw [interior_Ioi] at hx; rw [(hg' x hx).deriv]; exact hg'_neg x hx)
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    have hinv0 : Tendsto (fun x : ℝ => (x : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hshift : Tendsto (fun x : ℝ => 1 / (x + 1)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using hinv0.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have h2x : Tendsto (fun x : ℝ => 2 * x * log (1 + 1 / x)) atTop (𝓝 2) := by
      have hlo_lim : Tendsto (fun x : ℝ => 2 - 2 / (x + 1)) atTop (𝓝 2) := by
        have h2s : Tendsto (fun x : ℝ => 2 / (x + 1)) atTop (𝓝 0) := by
          have := hshift.const_mul 2
          simpa [div_eq_mul_inv, mul_comm] using this
        simpa using tendsto_const_nhds.sub h2s
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun x : ℝ => 2 - 2 / (x + 1)) (h := fun _ : ℝ => (2 : ℝ))
        hlo_lim tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hpos : 0 < x / (x + 1) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hpos
        have hrew : log (x / (x + 1)) = -log (1 + 1 / x) := by
          rw [← Real.log_inv]
          congr 1; field_simp [hx.ne', show x + 1 ≠ 0 by linarith]
        rw [hrew] at hlog
        have hlb : 1 / (x + 1) ≤ log (1 + 1 / x) := by
          have : 1 - x / (x + 1) = 1 / (x + 1) := by field_simp [show x + 1 ≠ 0 by linarith]; ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlb (by linarith : (0 : ℝ) ≤ 2 * x)
        have hrew2 : 2 * x * (1 / (x + 1)) = 2 - 2 / (x + 1) := by
          field_simp [show x + 1 ≠ 0 by linarith]; ring
        linarith
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hub := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / x by positivity)
        have hmul := mul_le_mul_of_nonneg_left (show log (1 + 1 / x) ≤ 1 / x by linarith)
          (by linarith : (0 : ℝ) ≤ 2 * x)
        have hrew : 2 * x * (1 / x) = 2 := by field_simp [hx.ne']
        linarith
    have hq : Tendsto (fun x : ℝ => (x + 5 / 4) / (x + 1 / 4)) atTop (𝓝 1) := by
      have hshift4 : Tendsto (fun x : ℝ => 1 / (x + 1 / 4)) atTop (𝓝 0) := by
        simpa [one_div, Function.comp_def] using hinv0.comp (tendsto_id.atTop_add tendsto_const_nhds)
      have heq : ∀ᶠ x : ℝ in atTop, (x + 5 / 4) / (x + 1 / 4) = 1 + 1 / (x + 1 / 4) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        field_simp [show x + 1 / 4 ≠ 0 by linarith]; ring
      exact (tendsto_const_nhds.add hshift4).congr' (heq.mono fun x hx => hx.symm) |>.trans (by simp)
    have hlogq : Tendsto (fun x : ℝ => log ((x + 5 / 4) / (x + 1 / 4))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hq
    have hsub := ((tendsto_const_nhds (x := (2 : ℝ))).sub h2x).sub hlogq
    simpa [g] using hsub
  have hg_pos : ∀ x > 0, 0 < g x := by
    intro x hx
    by_contra! hle
    have hlt : g (x + 1) < 0 := (hg_strictAnti hx (show (0 : ℝ) < x + 1 by linarith) (by linarith)).trans_le hle
    have hle_lim : 0 ≤ g (x + 1) :=
      le_of_tendsto hg_tendsto (by
        filter_upwards [eventually_ge_atTop (x + 1)] with y hy
        exact hg_strictAnti.antitoneOn (show (0 : ℝ) < x + 1 by linarith) (show (0 : ℝ) < y by linarith) hy)
    linarith
  -- Step ratio R(x) = exp x * Gamma (x + 1) / (x ^ x * sqrt (2 * pi * (x + 1/4)))
  let R : ℝ → ℝ := fun x => exp x * Real.Gamma (x + 1) / (x ^ x * √(2 * π * (x + 1 / 4)))
  have hR_pos : ∀ x > 0, 0 < R x := fun x hx => by
    have hG : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hxp : 0 < x ^ x := rpow_pos_of_pos hx x
    have hsq : 0 < √(2 * π * (x + 1 / 4)) := Real.sqrt_pos.mpr (by positivity)
    exact div_pos (mul_pos (exp_pos x) hG) (mul_pos hxp hsq)
  have hR_step : ∀ x > 0, R x ≤ R (x + 1) := by
    intro x hx
    have hlog_inc : 2 * log (R (x + 1)) - 2 * log (R x) = g x := by
      have hG1 : Real.Gamma (x + 1 + 1) = (x + 1) * Real.Gamma (x + 1) :=
        Real.Gamma_add_one (by linarith)
      have hGpos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hxp : 0 < x ^ x := rpow_pos_of_pos hx x
      have hx1p : 0 < (x + 1) ^ (x + 1) := rpow_pos_of_pos (by linarith) (x + 1)
      have hsq1 : 0 < √(2 * π * (x + 1 / 4)) := Real.sqrt_pos.mpr (by positivity)
      have hsq2 : 0 < √(2 * π * (x + 1 + 1 / 4)) := Real.sqrt_pos.mpr (by positivity)
      have hlogR : ∀ y > 0, 2 * log (R y) =
          2 * y + 2 * log (Real.Gamma (y + 1)) - 2 * y * log y - log (2 * π * (y + 1 / 4)) := by
        intro y hy
        have hGy : 0 < Real.Gamma (y + 1) := Real.Gamma_pos_of_pos (by linarith)
        have hyp : 0 < y ^ y := rpow_pos_of_pos hy y
        have hsqy : 0 < √(2 * π * (y + 1 / 4)) := Real.sqrt_pos.mpr (by positivity)
        dsimp [R]
        rw [log_div (mul_pos (exp_pos y) hGy).ne' (mul_pos hyp hsqy).ne',
          log_mul (exp_pos y).ne' hGy.ne', log_exp,
          log_mul hyp.ne' hsqy.ne', log_rpow hy, log_sqrt (by positivity)]
        ring
      rw [hlogR (x + 1) (by linarith), hlogR x hx, hG1,
        log_mul (by linarith : x + 1 ≠ 0) hGpos.ne']
      have hlog_rat1 : log (x + 1) - log x = log (1 + 1 / x) := by
        rw [← log_div (by linarith) hx.ne']
        congr 1; field_simp [hx.ne']
      have hlog_rat2 : log (2 * π * (x + 1 + 1 / 4)) - log (2 * π * (x + 1 / 4)) =
          log ((x + 5 / 4) / (x + 1 / 4)) := by
        rw [← log_div (by positivity) (by positivity)]
        congr 1; field_simp [Real.pi_pos.ne', show x + 1 / 4 ≠ 0 by linarith]; ring
      dsimp [g]
      have hxlog : 2 * x * log (1 + 1 / x) = 2 * x * log (x + 1) - 2 * x * log x := by
        rw [← hlog_rat1]; ring
      linarith [hxlog, hlog_rat2]
    have hpos_g := hg_pos x hx
    have hle : log (R x) ≤ log (R (x + 1)) := by linarith
    exact (Real.log_le_log_iff (hR_pos x hx) (hR_pos (x + 1) (by linarith))).mp hle
  have hR_shift : ∀ N : ℕ, R p ≤ R (p + N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.trans (hR_step (p + N) (by positivity))
  -- Upper bound R(p + N) via Gautschi (log-convexity of Gamma) + Stirling
  let m : ℕ := Nat.floor p
  let θ : ℝ := p - m
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hp.le)
  have hθ1 : θ < 1 := by
    have := Nat.lt_floor_add_one p
    dsimp [θ, m]; linarith
  let U : ℕ → ℝ := fun q =>
    (Stirling.stirlingSeq q / √π) *
      (exp θ * (((q : ℝ) + 1) / ((q : ℝ) + θ)) ^ θ / (1 + θ / (q : ℝ)) ^ q)
  have hRU : ∀ N : ℕ, 1 ≤ N → R (p + N) ≤ U (m + N) := by
    intro N hN
    let q : ℕ := m + N
    have hq1 : 1 ≤ q := by omega
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
    have hpN : p + (N : ℝ) = (q : ℝ) + θ := by
      dsimp [q, θ]; push_cast; ring
    rw [hpN]
    -- Log-convexity of Gamma gives Gamma(q + 1 + θ) ≤ Gamma(q + 1) * (q + 1)^θ
    have hgam_le : Real.Gamma ((q : ℝ) + θ + 1) ≤ (q.factorial : ℝ) * ((q : ℝ) + 1) ^ θ := by
      have hconv := Real.convexOn_log_Gamma
      have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
      have hq2_pos : (0 : ℝ) < (q : ℝ) + 2 := by linarith
      have hcomb : (1 - θ) • ((q : ℝ) + 1) + θ • ((q : ℝ) + 2) = (q : ℝ) + θ + 1 := by
        simp only [smul_eq_mul]; ring
      have hcv := hconv.2 (show (q : ℝ) + 1 ∈ Ioi 0 from hq1_pos)
        (show (q : ℝ) + 2 ∈ Ioi 0 from hq2_pos) (sub_nonneg.mpr hθ1.le) hθ0 (by ring)
      rw [hcomb] at hcv
      simp only [Function.comp_apply, smul_eq_mul] at hcv
      have hG2 : Real.Gamma ((q : ℝ) + 2) = ((q : ℝ) + 1) * Real.Gamma ((q : ℝ) + 1) := by
        rw [show (q : ℝ) + 2 = (q : ℝ) + 1 + 1 by ring]
        exact Real.Gamma_add_one hq1_pos.ne'
      have hGq : Real.Gamma ((q : ℝ) + 1) = (q.factorial : ℝ) := Real.Gamma_nat_eq_factorial q
      rw [hG2, hGq, log_mul hq1_pos.ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q))] at hcv
      have hlog_le : log (Real.Gamma ((q : ℝ) + θ + 1)) ≤ log ((q.factorial : ℝ) * ((q : ℝ) + 1) ^ θ) := by
        rw [log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q))
          (rpow_pos_of_pos hq1_pos θ).ne', log_rpow hq1_pos]
        linarith
      exact (Real.log_le_log_iff (Real.Gamma_pos_of_pos (by linarith))
        (mul_pos (by exact_mod_cast Nat.factorial_pos q) (rpow_pos_of_pos hq1_pos θ))).mp hlog_le
    have hpow_eq : ((q : ℝ) + θ) ^ ((q : ℝ) + θ) =
        (q : ℝ) ^ q * (1 + θ / (q : ℝ)) ^ q * ((q : ℝ) + θ) ^ θ := by
      rw [rpow_add (by linarith : (0 : ℝ) < (q : ℝ) + θ), rpow_natCast]
      have h1 : (q : ℝ) + θ = (q : ℝ) * (1 + θ / (q : ℝ)) := by field_simp [hqpos.ne']
      conv_lhs => rw [h1, mul_pow]
      rw [← h1]
    have hsq_le : √(2 * π * (q : ℝ)) ≤ √(2 * π * ((q : ℝ) + θ + 1 / 4)) :=
      Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, hθ0])
    have hR_le : R ((q : ℝ) + θ) ≤
        exp ((q : ℝ) + θ) * ((q.factorial : ℝ) * ((q : ℝ) + 1) ^ θ) /
        (((q : ℝ) + θ) ^ ((q : ℝ) + θ) * √(2 * π * (q : ℝ))) := by
      dsimp [R]
      refine div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hgam_le (exp_pos _).le)
        (mul_pos (rpow_pos_of_pos (by linarith) _) (Real.sqrt_pos.mpr (by positivity)))
        (mul_le_mul_of_nonneg_left hsq_le (rpow_pos_of_pos (by linarith) _).le)
    refine hR_le.trans_eq ?_
    dsimp [U, Stirling.stirlingSeq]
    rw [Real.exp_add, hpow_eq, div_rpow (by linarith : (0 : ℝ) ≤ (q : ℝ) + 1) (by linarith : (0 : ℝ) ≤ (q : ℝ) + θ)]
    have hsqrt_split : √(2 * π * (q : ℝ)) = √(2 * (q : ℝ)) * √π := by
      rw [show (2 : ℝ) * π * (q : ℝ) = (2 * (q : ℝ)) * π by ring, Real.sqrt_mul (by positivity)]
    have hexp_pow : (exp 1) ^ q = exp (q : ℝ) := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hsqrt_split, div_pow, show (exp 1) ^ (m + N) = exp ((m + N : ℕ) : ℝ) from hexp_pow]
    have hqpow_ne : (q : ℝ) ^ q ≠ 0 := (pow_pos hqpos q).ne'
    have h1θ_ne : (1 + θ / (q : ℝ)) ^ q ≠ 0 := (pow_pos (by positivity) q).ne'
    have hqθ_ne : ((q : ℝ) + θ) ^ θ ≠ 0 := (rpow_pos_of_pos (by linarith) θ).ne'
    have hsq2q_ne : √(2 * (q : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsqpi_ne : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hexpq_ne : exp (q : ℝ) ≠ 0 := (exp_pos _).ne'
    change exp (q : ℝ) * exp θ * ((q.factorial : ℝ) * ((q : ℝ) + 1) ^ θ) /
        ((q : ℝ) ^ q * (1 + θ / (q : ℝ)) ^ q * ((q : ℝ) + θ) ^ θ * (√(2 * (q : ℝ)) * √π)) =
      (q.factorial : ℝ) / (√(2 * (q : ℝ)) * ((q : ℝ) ^ q / exp (q : ℝ))) / √π *
        (exp θ * (((q : ℝ) + 1) ^ θ / ((q : ℝ) + θ) ^ θ) / (1 + θ / (q : ℝ)) ^ q)
    field_simp [hqpow_ne, h1θ_ne, hqθ_ne, hsq2q_ne, hsqpi_ne, hexpq_ne]
  have hU_tendsto : Tendsto U atTop (𝓝 1) := by
    have h1 : Tendsto (fun q : ℕ => Stirling.stirlingSeq q / √π) atTop (𝓝 (√π / √π)) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.div_const √π
    rw [div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'] at h1
    have h2 : Tendsto (fun q : ℕ => (1 + θ / (q : ℝ)) ^ q) atTop (𝓝 (exp θ)) :=
      Real.tendsto_one_add_div_pow_exp θ
    have h3 : Tendsto (fun q : ℕ => (((q : ℝ) + 1) / ((q : ℝ) + θ)) ^ θ) atTop (𝓝 1) := by
      have hbase : Tendsto (fun q : ℕ => ((q : ℝ) + 1) / ((q : ℝ) + θ)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun q : ℕ => (1 - θ) / ((q : ℝ) + θ)) atTop (𝓝 0) := by
          have h0 : Tendsto (fun q : ℕ => ((q : ℝ) + θ)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [div_eq_mul_inv] using h0.const_mul (1 - θ)
        have heq : ∀ᶠ q : ℕ in atTop, ((q : ℝ) + 1) / ((q : ℝ) + θ) = 1 + (1 - θ) / ((q : ℝ) + θ) := by
          filter_upwards [eventually_ge_atTop 1] with q hq
          have hqpos : (0 : ℝ) < (q : ℝ) + θ := by
            have : (1 : ℝ) ≤ q := by exact_mod_cast hq
            linarith
          field_simp [hqpos.ne']; ring
        exact (tendsto_const_nhds.add hinv).congr' (heq.mono fun q hq => hq.symm) |>.trans (by simp)
      simpa [Function.comp_def] using (Real.continuousAt_rpow_const (1 : ℝ) θ (Or.inl one_ne_zero)).tendsto.comp hbase
    have h4 : Tendsto (fun q : ℕ => exp θ * (((q : ℝ) + 1) / ((q : ℝ) + θ)) ^ θ /
        (1 + θ / (q : ℝ)) ^ q) atTop (𝓝 (exp θ * 1 / exp θ)) :=
      ((tendsto_const_nhds.mul h3).div h2 (exp_pos θ).ne')
    rw [mul_one, div_self (exp_pos θ).ne'] at h4
    simpa [U] using h1.mul h4
  have hR_le_one : R p ≤ 1 := by
    refine ge_of_tendsto (hU_tendsto.comp (tendsto_add_atTop_nat m)) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    change R p ≤ U (N + m)
    rw [add_comm N m]
    exact (hR_shift N).trans (hRU N hN)
  dsimp [R] at hR_le_one
  have hden : 0 < p ^ p * √(2 * π * (p + 1 / 4)) :=
    mul_pos (rpow_pos_of_pos hp p) (Real.sqrt_pos.mpr (by positivity))
  rw [div_le_one hden] at hR_le_one
  rw [div_le_iff₀ (rpow_pos_of_pos hp p)]
  linarith

/-- Combined (7)+(8) bound for any `k ≥ 1` and `s > 0`. -/
lemma eq78_bound {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) :
    let n : ℝ := (k : ℝ) + 1
    let p : ℝ := elast k (n * s)
    ((n + 1) * J (k + 1) ((n + 1) * s)) ^ k / (n * J k (n * s)) ^ (k + 1) ≤
      ((n + 1) / n) ^ k / n * exp (-p / n) * √(2 * π * (p + 1 / 4)) := by
  intro n p
  have hn : 0 < n := by positivity
  have hp : 0 < p := elast_pos hk (mul_pos hn hs)
  refine (eq7_bound hk hs).trans ?_
  exact mul_le_mul_of_nonneg_left (gamma_upper_bound hp) (by positivity)

/-- Log-form bound valid for all `k ≥ 1` and `s > 0` (proves the `6 ≤ k + 1` branch of `H1`). -/
lemma high_dim_bound {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) :
    let n : ℝ := (k : ℝ) + 1
    let D : ℝ := (k : ℝ) * log ((n + 1) * J (k + 1) ((n + 1) * s)) - n * log (n * J k (n * s))
    2 * D ≤ 2 * (n - 1) * log ((n + 1) / n) - log n + log π + 1 / (2 * n) - 1 := by
  intro n D
  let p : ℝ := elast k (n * s)
  have hn : 0 < n := by positivity
  have h1 := eq78_bound hk hs
  have hpos_lhs : 0 < ((n + 1) * J (k + 1) ((n + 1) * s)) ^ k / (n * J k (n * s)) ^ (k + 1) :=
    div_pos (pow_pos (mul_pos (by linarith) (J_pos (k + 1) (by positivity))) k)
      (pow_pos (mul_pos hn (J_pos k (by positivity))) (k + 1))
  -- Maximize exp(-2p/n) * (p + 1/4) using u * exp(-u) ≤ exp(-1) at u = 2(p + 1/4)/n
  have hpeak : exp (-p / n) * √(2 * π * (p + 1 / 4)) ≤ √(π * n * exp (1 / (2 * n) - 1)) := by
    have hp : 0 < p := elast_pos hk (mul_pos hn hs)
    have hsq : (exp (-p / n) * √(2 * π * (p + 1 / 4))) ^ 2 ≤ π * n * exp (1 / (2 * n) - 1) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      let u : ℝ := 2 * (p + 1 / 4) / n
      have hu : u ≤ exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
      have hu_exp : u * exp (-u) ≤ exp (-1) := by
        have h := mul_le_mul_of_nonneg_right hu (exp_pos (-u)).le
        rw [← Real.exp_add] at h
        simpa [show u - 1 + -u = -1 by ring] using h
      have hrew1 : (2 : ℕ) * (-p / n) = 1 / (2 * n) - u := by
        dsimp [u]; field_simp [hn.ne']; ring
      have hrew2 : 2 * π * (p + 1 / 4) = π * n * u := by
        dsimp [u]; field_simp [hn.ne']
      rw [hrew1, hrew2, sub_eq_add_neg, Real.exp_add]
      have hmul := mul_le_mul_of_nonneg_left hu_exp (show 0 ≤ π * n * exp (1 / (2 * n)) by positivity)
      rw [sub_eq_add_neg, Real.exp_add]
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  have hcomb : ((n + 1) * J (k + 1) ((n + 1) * s)) ^ k / (n * J k (n * s)) ^ (k + 1) ≤
      ((n + 1) / n) ^ k / n * √(π * n * exp (1 / (2 * n) - 1)) := by
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hpeak (by positivity)
  have hlog := Real.log_le_log hpos_lhs hcomb
  have hD_eq : D = log (((n + 1) * J (k + 1) ((n + 1) * s)) ^ k / (n * J k (n * s)) ^ (k + 1)) := by
    rw [log_div (pow_pos (mul_pos (by linarith) (J_pos (k + 1) (by positivity))) k).ne'
      (pow_pos (mul_pos hn (J_pos k (by positivity))) (k + 1)).ne',
      log_pow, log_pow]
    dsimp [D, n]; push_cast; ring
  rw [← hD_eq] at hlog
  rw [log_mul (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne',
    log_div (by positivity) hn.ne', log_pow, log_sqrt (by positivity),
    log_mul (by positivity) (exp_pos _).ne', log_mul Real.pi_pos.ne' hn.ne', log_exp] at hlog
  have hkn : (k : ℝ) = n - 1 := by dsimp [n]; ring
  rw [hkn] at hlog
  linarith

/-! ### Section 5: Small Dimensions `n ∈ {2, 3, 4, 5}` -/

/-- Padé lower bound `2 u / (2 + u) ≤ log (1 + u)` for all `u ≥ 0`. -/
lemma pade_log_lower {u : ℝ} (hu : 0 ≤ u) : 2 * u / (2 + u) ≤ log (1 + u) := by
  let f : ℝ → ℝ := fun t => log (1 + t) - 2 * t / (2 + t)
  have hf0 : f 0 = 0 := by simp [f]
  have hfd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (t ^ 2 / ((1 + t) * (2 + t) ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have h1 : HasDerivAt (fun t : ℝ => log (1 + t)) (1 + t)⁻¹ t := by
      simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log (by linarith)
    have h2 : HasDerivAt (fun t : ℝ => 2 * t / (2 + t)) (4 / (2 + t) ^ 2) t := by
      have hd := ((hasDerivAt_id' t).const_mul 2).div
        ((hasDerivAt_id' t).const_add (2 : ℝ)) (by linarith)
      refine hd.congr_deriv ?_
      field_simp [show 2 + t ≠ 0 by linarith]; ring
    refine (h1.sub h2).congr_deriv ?_
    field_simp [show 1 + t ≠ 0 by linarith, show 2 + t ≠ 0 by linarith]; ring
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hfd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hfd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' : 0 ≤ t := interior_subset ht
        rw [(hfd t ht').deriv]; positivity)
  have hle := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp [f] at hle hf0
  linarith

/-- Analytic proof for `n = 2` (`k = 1`): `3 * J 2 (3 * s) < (2 * J 1 (2 * s))^2`. -/
lemma dim2_lt {s : ℝ} (hs : 0 < s) :
    3 * J 2 (3 * s) < (2 * J 1 (2 * s)) ^ 2 := by
  let f : ℝ → ℝ := fun t => (2 * log (1 + 2 * t)) ^ 2 - 3 * J 2 (3 * t)
  have hf0 : f 0 = 0 := by simp [f, J_zero_at_zero (by omega : 1 ≤ 2)]
  have hfd : ∀ t > 0, HasDerivAt f
      (16 * log (1 + 2 * t) / (1 + 2 * t) - 18 * log (1 + 3 * t) / (2 + 3 * t)) t := by
    intro t ht
    have hlog : HasDerivAt (fun u : ℝ => 2 * log (1 + 2 * u)) (4 / (1 + 2 * t)) t := by
      have h1 : HasDerivAt (fun u : ℝ => 1 + 2 * u) 2 t := by
        simpa using ((hasDerivAt_id' t).const_mul 2).const_add (1 : ℝ)
      have h2 := (h1.log (by linarith)).const_mul 2
      refine h2.congr_deriv ?_; ring
    have hsq : HasDerivAt (fun u : ℝ => (2 * log (1 + 2 * u)) ^ 2)
        (16 * log (1 + 2 * t) / (1 + 2 * t)) t := by
      refine (hlog.pow 2).congr_deriv ?_; ring
    have hJ2 : HasDerivAt (fun u : ℝ => 3 * J 2 (3 * u)) (18 * log (1 + 3 * t) / (2 + 3 * t)) t := by
      have hcomp := (hasDerivAt_J_succ 1 (by linarith : 0 < 3 * t)).comp t
        ((hasDerivAt_id' t).const_mul 3)
      have hmul := hcomp.const_mul 3
      rw [J_one (3 * t) (by linarith)] at hmul
      refine hmul.congr_deriv ?_; ring
    exact hsq.sub hJ2
  have hf'_pos : ∀ t > 0, 0 < 16 * log (1 + 2 * t) / (1 + 2 * t) - 18 * log (1 + 3 * t) / (2 + 3 * t) := by
    intro t ht
    rw [sub_pos, div_lt_div_iff₀ (by linarith) (by linarith)]
    have hlog_step : log (1 + 3 * t) - log (1 + 2 * t) ≤ t / (1 + 2 * t) := by
      rw [← log_div (by linarith) (by linarith)]
      have h := Real.log_le_sub_one_of_pos (show 0 < (1 + 3 * t) / (1 + 2 * t) by positivity)
      have hrew : (1 + 3 * t) / (1 + 2 * t) - 1 = t / (1 + 2 * t) := by
        field_simp [show 1 + 2 * t ≠ 0 by linarith]; ring
      linarith
    have h1 : 9 * (1 + 2 * t) * log (1 + 3 * t) ≤ 9 * (1 + 2 * t) * log (1 + 2 * t) + 9 * t := by
      have hmul := mul_le_mul_of_nonneg_left hlog_step (by linarith : (0 : ℝ) ≤ 9 * (1 + 2 * t))
      have hrew : 9 * (1 + 2 * t) * (t / (1 + 2 * t)) = 9 * t := by
        field_simp [show 1 + 2 * t ≠ 0 by linarith]
      linarith
    have hpade := pade_log_lower (show 0 ≤ 2 * t by linarith)
    have hpade' : 2 * t / (1 + t) ≤ log (1 + 2 * t) := by
      convert hpade using 1
      field_simp [show 1 + t ≠ 0 by linarith, show 2 + 2 * t ≠ 0 by linarith]
    have h2 : 9 * t < (7 + 6 * t) * log (1 + 2 * t) := by
      have hmul := mul_le_mul_of_nonneg_left hpade' (by linarith : (0 : ℝ) ≤ 7 + 6 * t)
      have hlt : 9 * t < (7 + 6 * t) * (2 * t / (1 + t)) := by
        rw [← mul_div_assoc, lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + t)]
        nlinarith
      linarith
    linarith
  have hf_cont : ContinuousOn f (Ici 0) := by
    refine (ContinuousOn.pow (continuousOn_const.mul (ContinuousOn.log
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun t ht => by simp only [Pi.add_apply, Pi.mul_apply, id_eq]; linarith [show (0 : ℝ) ≤ t from ht])) 2).sub ?_
    exact continuousOn_const.mul ((continuousOn_J 2).comp (continuousOn_const.mul continuousOn_id)
      fun t ht => by simp only [mem_Ici]; linarith [show (0 : ℝ) ≤ t from ht])
  have hmono : StrictMonoOn f (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hf_cont fun t ht => by
      rw [interior_Ici] at ht
      rw [(hfd t ht).deriv]
      exact hf'_pos t ht
  have hpos := hmono (Set.mem_Ici.mpr le_rfl) hs.le hs
  rw [hf0] at hpos
  dsimp [f] at hpos
  rw [J_one (2 * s) (by linarith)]
  linarith

/-! ### Exact `Nat` Interval Certificates for `n = 3, 4, 5` -/

private def D_scale : ℕ := 1000000000000000
private def S_den : ℕ := 1000000
private def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

private def iterPow {α : Type*} (f : α → α) : ℕ → α → α
  | 0, x => f x
  | d + 1, x => iterPow f d (iterPow f d x)

private lemma J_step_upper (k : ℕ) (hk : 1 ≤ k) {v1 v2 : ℝ} (hv1 : 0 ≤ v1) (h12 : v1 ≤ v2) :
    J k v2 ≤ J k v1 + (k : ℝ) * (v2 - v1) / ((k : ℝ) + v1) * J (k - 1) v2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [J_eq_integral_deriv m hv1, J_eq_integral_deriv m (hv1.trans h12)]
  have hcont : ContinuousOn (fun t : ℝ => (m + 1 : ℝ) * J m t / ((m + 1 : ℝ) + t)) (Ici 0) :=
    (continuousOn_const.mul (continuousOn_J m)).div
      (continuousOn_const.add continuousOn_id) fun t ht => by linarith [show (0 : ℝ) ≤ t from ht]
  have h1 : IntervalIntegrable (fun t : ℝ => (m + 1 : ℝ) * J m t / ((m + 1 : ℝ) + t)) volume 0 v1 :=
    (hcont.mono (by rw [uIcc_of_le hv1]; exact fun t ht => ht.1)).intervalIntegrable
  have h2 : IntervalIntegrable (fun t : ℝ => (m + 1 : ℝ) * J m t / ((m + 1 : ℝ) + t)) volume v1 v2 :=
    (hcont.mono (by rw [uIcc_of_le h12]; exact fun t ht => hv1.trans ht.1)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hbd : ∫ t in v1..v2, (m + 1 : ℝ) * J m t / ((m + 1 : ℝ) + t) ≤
      ∫ _t in v1..v2, ((m + 1 : ℝ) * J m v2 / ((m + 1 : ℝ) + v1)) := by
    refine intervalIntegral.integral_mono_on h12 h2 intervalIntegrable_const fun t ht => ?_
    have ht0 : 0 ≤ t := hv1.trans ht.1
    refine div_le_div₀ (mul_nonneg (by positivity) (J_nonneg m v2))
      (mul_le_mul_of_nonneg_left (J_mono m ht0 ht.2) (by positivity))
      (by linarith) (by linarith [ht.1])
  rw [intervalIntegral.integral_const, smul_eq_mul] at hbd
  rw [Nat.succ_sub_one]
  push_cast
  linarith [show (v2 - v1) * (((m : ℝ) + 1) * J m v2 / ((m : ℝ) + 1 + v1)) =
    ((m : ℝ) + 1) * (v2 - v1) / ((m : ℝ) + 1 + v1) * J m v2 by ring]

private lemma J_step_lower (k : ℕ) (hk : 1 ≤ k) {v1 v2 : ℝ} (hv1 : 0 ≤ v1) (h12 : v1 ≤ v2) :
    J k v1 + (k : ℝ) * (v2 - v1) / ((k : ℝ) + v2) * J (k - 1) v1 ≤ J k v2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [J_eq_integral_deriv m hv1, J_eq_integral_deriv m (hv1.trans h12)]
  have hcont : ContinuousOn (fun t : ℝ => (m + 1 : ℝ) * J m t / ((m + 1 : ℝ) + t)) (Ici 0) :=
    (continuousOn_const.mul (continuousOn_J m)).div
      (continuousOn_const.add continuousOn_id) fun t ht => by linarith [show (0 : ℝ) ≤ t from ht]
  have h1 : IntervalIntegrable (fun t : ℝ => (m + 1 : ℝ) * J m t / ((m + 1 : ℝ) + t)) volume 0 v1 :=
    (hcont.mono (by rw [uIcc_of_le hv1]; exact fun t ht => ht.1)).intervalIntegrable
  have h2 : IntervalIntegrable (fun t : ℝ => (m + 1 : ℝ) * J m t / ((m + 1 : ℝ) + t)) volume v1 v2 :=
    (hcont.mono (by rw [uIcc_of_le h12]; exact fun t ht => hv1.trans ht.1)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hbd : ∫ _t in v1..v2, ((m + 1 : ℝ) * J m v1 / ((m + 1 : ℝ) + v2)) ≤
      ∫ t in v1..v2, (m + 1 : ℝ) * J m t / ((m + 1 : ℝ) + t) := by
    refine intervalIntegral.integral_mono_on h12 intervalIntegrable_const h2 fun t ht => ?_
    refine div_le_div₀ (mul_nonneg (by positivity) (J_nonneg m t))
      (mul_le_mul_of_nonneg_left (J_mono m hv1 ht.1) (by positivity))
      (by linarith [hv1, ht.1]) (by linarith [ht.2])
  rw [intervalIntegral.integral_const, smul_eq_mul] at hbd
  rw [Nat.succ_sub_one]
  push_cast
  linarith [show (v2 - v1) * (((m : ℝ) + 1) * J m v1 / ((m : ℝ) + 1 + v2)) =
    ((m : ℝ) + 1) * (v2 - v1) / ((m : ℝ) + 1 + v2) * J m v1 by ring]

private lemma cast_le_ceilDiv {num den : ℕ} (hden : 0 < den) :
    (num : ℝ) / (den : ℝ) ≤ (ceilDiv num den : ℝ) := by
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  rw [div_le_iff₀ hdenR]
  have hnat : num ≤ ceilDiv num den * den := by
    unfold ceilDiv
    have hmod := Nat.div_add_mod (num + den - 1) den
    have hlt := Nat.mod_lt (num + den - 1) hden
    rw [mul_comm] at hmod
    omega
  exact_mod_cast hnat

private lemma floorDiv_le_cast {num den : ℕ} (hden : 0 < den) :
    ((num / den : ℕ) : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  rw [le_div_iff₀ hdenR]
  have hnat : (num / den) * den ≤ num := Nat.div_mul_le_self num den
  exact_mod_cast hnat

private lemma step_upper_sound (k b a da u uprev : ℕ) (hk : 1 ≤ k) (hb : 1 ≤ b)
    (hu : J k ((b * a : ℕ) / (S_den : ℝ)) ≤ (u : ℝ) / (D_scale : ℝ))
    (huprev : J (k - 1) ((b * (a + da) : ℕ) / (S_den : ℝ)) ≤ (uprev : ℝ) / (D_scale : ℝ)) :
    J k ((b * (a + da) : ℕ) / (S_den : ℝ)) ≤
      ((u + ceilDiv (k * b * da * uprev) (k * S_den + b * a) : ℕ) : ℝ) / (D_scale : ℝ) := by
  have hD : (0 : ℝ) < D_scale := by unfold D_scale; positivity
  have hS : (0 : ℝ) < S_den := by unfold S_den; positivity
  have hv1 : (0 : ℝ) ≤ (b * a : ℕ) / (S_den : ℝ) := by positivity
  have hv12 : (b * a : ℕ) / (S_den : ℝ) ≤ (b * (a + da) : ℕ) / (S_den : ℝ) := by
    apply div_le_div_of_nonneg_right _ hS.le
    exact_mod_cast Nat.mul_le_mul_left b (Nat.le_add_right a da)
  have hst := J_step_upper k hk hv1 hv12
  have hdiff : ((b * (a + da) : ℕ) : ℝ) / (S_den : ℝ) - ((b * a : ℕ) : ℝ) / (S_den : ℝ) =
      (b : ℝ) * (da : ℝ) / (S_den : ℝ) := by
    push_cast; ring
  have hterm : (k : ℝ) * (((b * (a + da) : ℕ) : ℝ) / (S_den : ℝ) - ((b * a : ℕ) : ℝ) / (S_den : ℝ)) /
      ((k : ℝ) + ((b * a : ℕ) : ℝ) / (S_den : ℝ)) * J (k - 1) (((b * (a + da) : ℕ) : ℝ) / (S_den : ℝ)) ≤
      ((ceilDiv (k * b * da * uprev) (k * S_den + b * a) : ℕ) : ℝ) / (D_scale : ℝ) := by
    have hden_pos : 0 < k * S_den + b * a := by
      have : 0 < S_den := by unfold S_den; omega
      have : 0 < k * S_den := Nat.mul_pos (by omega) this
      omega
    have hfrac : (k : ℝ) * ((b : ℝ) * (da : ℝ) / (S_den : ℝ)) /
        ((k : ℝ) + ((b * a : ℕ) : ℝ) / (S_den : ℝ)) * ((uprev : ℝ) / (D_scale : ℝ)) =
        (((k * b * da * uprev : ℕ) : ℝ) / ((k * S_den + b * a : ℕ) : ℝ)) / (D_scale : ℝ) := by
      push_cast; field_simp [hS.ne', hD.ne']
    rw [hdiff]
    refine (mul_le_mul_of_nonneg_left huprev (by positivity)).trans ?_
    rw [hfrac]
    exact div_le_div_of_nonneg_right (cast_le_ceilDiv hden_pos) hD.le
  have hcast : ((u + ceilDiv (k * b * da * uprev) (k * S_den + b * a) : ℕ) : ℝ) / (D_scale : ℝ) =
      (u : ℝ) / (D_scale : ℝ) + ((ceilDiv (k * b * da * uprev) (k * S_den + b * a) : ℕ) : ℝ) / (D_scale : ℝ) := by
    push_cast; ring
  rw [hcast]
  linarith

private lemma step_lower_sound (k b a da l lprev : ℕ) (hk : 1 ≤ k) (hb : 1 ≤ b)
    (hl : (l : ℝ) / (D_scale : ℝ) ≤ J k ((b * a : ℕ) / (S_den : ℝ)))
    (hlprev : (lprev : ℝ) / (D_scale : ℝ) ≤ J (k - 1) ((b * a : ℕ) / (S_den : ℝ))) :
    ((l + (k * b * da * lprev) / (k * S_den + b * (a + da)) : ℕ) : ℝ) / (D_scale : ℝ) ≤
      J k ((b * (a + da) : ℕ) / (S_den : ℝ)) := by
  have hD : (0 : ℝ) < D_scale := by unfold D_scale; positivity
  have hS : (0 : ℝ) < S_den := by unfold S_den; positivity
  have hv1 : (0 : ℝ) ≤ (b * a : ℕ) / (S_den : ℝ) := by positivity
  have hv12 : (b * a : ℕ) / (S_den : ℝ) ≤ (b * (a + da) : ℕ) / (S_den : ℝ) := by
    apply div_le_div_of_nonneg_right _ hS.le
    exact_mod_cast Nat.mul_le_mul_left b (Nat.le_add_right a da)
  have hst := J_step_lower k hk hv1 hv12
  have hdiff : ((b * (a + da) : ℕ) : ℝ) / (S_den : ℝ) - ((b * a : ℕ) : ℝ) / (S_den : ℝ) =
      (b : ℝ) * (da : ℝ) / (S_den : ℝ) := by
    push_cast; ring
  have hden_pos : 0 < k * S_den + b * (a + da) := by
    have : 0 < S_den := by unfold S_den; omega
    have : 0 < k * S_den := Nat.mul_pos (by omega) this
    omega
  have hterm : (((k * b * da * lprev) / (k * S_den + b * (a + da)) : ℕ) : ℝ) / (D_scale : ℝ) ≤
      (k : ℝ) * (((b * (a + da) : ℕ) : ℝ) / (S_den : ℝ) - ((b * a : ℕ) : ℝ) / (S_den : ℝ)) /
        ((k : ℝ) + ((b * (a + da) : ℕ) : ℝ) / (S_den : ℝ)) * J (k - 1) (((b * a : ℕ) : ℝ) / (S_den : ℝ)) := by
    have hfrac : (((k * b * da * lprev : ℕ) : ℝ) / ((k * S_den + b * (a + da) : ℕ) : ℝ)) / (D_scale : ℝ) =
        (k : ℝ) * ((b : ℝ) * (da : ℝ) / (S_den : ℝ)) /
          ((k : ℝ) + ((b * (a + da) : ℕ) : ℝ) / (S_den : ℝ)) * ((lprev : ℝ) / (D_scale : ℝ)) := by
      push_cast; field_simp [hS.ne', hD.ne']
    refine (div_le_div_of_nonneg_right (floorDiv_le_cast hden_pos) hD.le).trans ?_
    rw [hfrac, hdiff]
    exact mul_le_mul_of_nonneg_left hlprev (by positivity)
  have hcast : ((l + (k * b * da * lprev) / (k * S_den + b * (a + da)) : ℕ) : ℝ) / (D_scale : ℝ) =
      (l : ℝ) / (D_scale : ℝ) + (((k * b * da * lprev) / (k * S_den + b * (a + da)) : ℕ) : ℝ) / (D_scale : ℝ) := by
    push_cast; ring
  rw [hcast]
  linarith

private lemma init_upper_sound (k b a : ℕ) :
    J k ((b * a : ℕ) / (S_den : ℝ)) ≤
      ((ceilDiv ((b * a) ^ k * D_scale) (k.factorial * S_den ^ k) : ℕ) : ℝ) / (D_scale : ℝ) := by
  have hD : (0 : ℝ) < D_scale := by unfold D_scale; positivity
  have hS : (0 : ℝ) < S_den := by unfold S_den; positivity
  have hden : 0 < k.factorial * S_den ^ k := Nat.mul_pos (Nat.factorial_pos k) (pow_pos (by unfold S_den; omega) k)
  refine (J_le_upper k (by positivity)).trans ?_
  have hrew : (((b * a : ℕ) : ℝ) / (S_den : ℝ)) ^ k / (k.factorial : ℝ) =
      ((((b * a) ^ k * D_scale : ℕ) : ℝ) / ((k.factorial * S_den ^ k : ℕ) : ℝ)) / (D_scale : ℝ) := by
    push_cast; rw [div_pow]; field_simp [hS.ne', hD.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  rw [hrew]
  exact div_le_div_of_nonneg_right (cast_le_ceilDiv hden) hD.le

private lemma init_lower_sound (k b a : ℕ) :
    ((((b * a) ^ k * D_scale) / (k.factorial * (S_den + b * a) ^ k) : ℕ) : ℝ) / (D_scale : ℝ) ≤
      J k ((b * a : ℕ) / (S_den : ℝ)) := by
  have hD : (0 : ℝ) < D_scale := by unfold D_scale; positivity
  have hS : (0 : ℝ) < S_den := by unfold S_den; positivity
  have hden : 0 < k.factorial * (S_den + b * a) ^ k :=
    Nat.mul_pos (Nat.factorial_pos k) (pow_pos (by unfold S_den; omega) k)
  refine le_trans ?_ (J_ge_lower k (by positivity))
  refine (div_le_div_of_nonneg_right (floorDiv_le_cast hden) hD.le).trans_eq ?_
  push_cast
  have h1 : 1 + (b : ℝ) * (a : ℝ) / (S_den : ℝ) = ((S_den : ℝ) + (b : ℝ) * (a : ℝ)) / (S_den : ℝ) := by
    field_simp [hS.ne']
  rw [h1, div_pow, div_pow]
  field_simp [hS.ne', hD.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

/-- Monotonicity of `p ↦ exp(-p/n) * √(2 π (p + 1/4))` on `(0, n/2 - 1/4]`, yielding the large-`s`
cutoff from `elast (n-1) (n*s) ≤ p_crit`. -/
private lemma large_s_cutoff {k : ℕ} (hk : 1 ≤ k) {pCrit : ℝ}
    (hp0 : 0 < pCrit) (hple : pCrit ≤ ((k : ℝ) + 1) / 2 - 1 / 4)
    (hstrict : ((((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ k / ((k : ℝ) + 1)) ^ 2 *
      (2 * π * (pCrit + 1 / 4)) < exp (2 * pCrit / ((k : ℝ) + 1)))
    {s : ℝ} (hs : 0 < s) (hel : elast k (((k : ℝ) + 1) * s) ≤ pCrit) :
    (((k : ℝ) + 2) * J (k + 1) (((k : ℝ) + 2) * s)) ^ k <
      (((k : ℝ) + 1) * J k (((k : ℝ) + 1) * s)) ^ (k + 1) := by
  let n : ℝ := (k : ℝ) + 1
  have hn : 0 < n := by positivity
  let p : ℝ := elast k (n * s)
  have hp : 0 < p := elast_pos hk (mul_pos hn hs)
  have h78 := eq78_bound hk hs
  have hmono : exp (-2 * p / n) * (p + 1 / 4) ≤ exp (-2 * pCrit / n) * (pCrit + 1 / 4) := by
    let φ : ℝ → ℝ := fun t => exp (-2 * t / n) * (t + 1 / 4)
    have hφd : ∀ t : ℝ, HasDerivAt φ (exp (-2 * t / n) * (1 - 2 * (t + 1 / 4) / n)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => -2 * t / n) (-2 / n) t := by
        have hd := ((hasDerivAt_id' t).const_mul (-2)).div_const n
        refine hd.congr_deriv ?_; ring
      have h2 := (h1.exp).mul ((hasDerivAt_id' t).add_const (1 / 4 : ℝ))
      refine h2.congr_deriv ?_; ring
    have hinc : MonotoneOn φ (Icc 0 (n / 2 - 1 / 4)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t _ => (hφd t).continuousAt.continuousWithinAt)
        (fun t _ => (hφd t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hφd t).deriv]
          refine mul_nonneg (exp_pos _).le ?_
          rw [sub_nonneg, div_le_one hn]
          linarith [ht.2])
    exact hinc ⟨hp.le, hel.trans hple⟩ ⟨hp0.le, hple⟩ hel
  have hlt1 : ((n + 1) / n) ^ k / n * exp (-p / n) * √(2 * π * (p + 1 / 4)) < 1 := by
    have hsq : (((n + 1) / n) ^ k / n * exp (-p / n) * √(2 * π * (p + 1 / 4))) ^ 2 < 1 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      have heq : (2 : ℕ) * (-p / n) = -2 * p / n := by push_cast; ring
      rw [heq]
      have hmul : (((n + 1) / n) ^ k / n) ^ 2 * (exp (-2 * p / n) * (2 * π * (p + 1 / 4))) ≤
          (((n + 1) / n) ^ k / n) ^ 2 * (exp (-2 * pCrit / n) * (2 * π * (pCrit + 1 / 4))) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have := mul_le_mul_of_nonneg_left hmono (show 0 ≤ 2 * π by positivity)
        linarith
      have hreassoc : (((n + 1) / n) ^ k / n) ^ 2 * exp (-2 * p / n) * (2 * π * (p + 1 / 4)) =
          (((n + 1) / n) ^ k / n) ^ 2 * (exp (-2 * p / n) * (2 * π * (p + 1 / 4))) := by ring
      rw [hreassoc]
      refine hmul.trans_lt ?_
      have hexp_inv : exp (-2 * pCrit / n) = (exp (2 * pCrit / n))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hexp_inv]
      have hstrict' : (((n + 1) / n) ^ k / n) ^ 2 * (2 * π * (pCrit + 1 / 4)) < exp (2 * pCrit / n) := by
        have hk2 : (k : ℝ) + 2 = n + 1 := by dsimp [n]; ring
        rwa [← hk2]
      have hmul' := mul_lt_mul_of_pos_right hstrict' (inv_pos.mpr (exp_pos (2 * pCrit / n)))
      rw [mul_inv_cancel₀ (exp_pos _).ne'] at hmul'
      linarith
    nlinarith [show 0 ≤ ((n + 1) / n) ^ k / n * exp (-p / n) * √(2 * π * (p + 1 / 4)) by positivity]
  have hlt2 : ((n + 1) * J (k + 1) ((n + 1) * s)) ^ k / (n * J k (n * s)) ^ (k + 1) < 1 :=
    h78.trans_lt hlt1
  have hden_pos : 0 < (n * J k (n * s)) ^ (k + 1) := pow_pos (mul_pos hn (J_pos k (mul_pos hn hs))) (k + 1)
  rw [div_lt_one hden_pos] at hlt2
  have hk2 : (k : ℝ) + 2 = n + 1 := by dsimp [n]; ring
  rw [hk2]
  exact hlt2

private lemma iterPow_preserves {α : Type*} {P : α → Prop} {f : α → α}
    (hf : ∀ x, P x → P (f x)) (d : ℕ) : ∀ x, P x → P (iterPow f d x) := by
  induction d with
  | zero => intro x hx; exact hf x hx
  | succ d ih => intro x hx; exact ih _ (ih x hx)

private lemma elast_le_of_nat {k n a ul ll pNum : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (ha : 0 < a)
    (hul : J (k - 1) ((n * a : ℕ) / (S_den : ℝ)) ≤ (ul : ℝ) / (D_scale : ℝ))
    (hll : (ll : ℝ) / (D_scale : ℝ) ≤ J k ((n * a : ℕ) / (S_den : ℝ)))
    (hineq : n * a * k * ul * 100 ≤ (k * S_den + n * a) * ll * pNum) :
    elast k ((n : ℝ) * ((a : ℝ) / (S_den : ℝ))) ≤ (pNum : ℝ) / 100 := by
  have hD : (0 : ℝ) < D_scale := by unfold D_scale; positivity
  have hS : (0 : ℝ) < S_den := by unfold S_den; positivity
  have hv_eq : (n : ℝ) * ((a : ℝ) / (S_den : ℝ)) = ((n * a : ℕ) : ℝ) / (S_den : ℝ) := by
    push_cast; ring
  rw [hv_eq]
  have hv_pos : (0 : ℝ) < ((n * a : ℕ) : ℝ) / (S_den : ℝ) := by
    have : 0 < n * a := Nat.mul_pos (by omega) ha
    positivity
  have hJk_pos : 0 < J k (((n * a : ℕ) : ℝ) / (S_den : ℝ)) := J_pos k hv_pos
  have hJk1_pos : 0 < J (k - 1) (((n * a : ℕ) : ℝ) / (S_den : ℝ)) := J_pos (k - 1) hv_pos
  have hll_pos : 0 < ll := by
    by_contra h0
    have hll0 : ll = 0 := by omega
    rw [hll0, mul_zero, zero_mul] at hineq
    have hmul_pos : 0 < n * a * k := Nat.mul_pos (Nat.mul_pos (by omega) ha) (by omega)
    have hul0 : ul = 0 := by
      by_contra hul_ne
      have : 0 < n * a * k * ul * 100 := by positivity
      omega
    rw [hul0, Nat.cast_zero, zero_div] at hul
    linarith
  have hden_pos : (0 : ℝ) < (k : ℝ) + ((n * a : ℕ) : ℝ) / (S_den : ℝ) := by positivity
  unfold elast
  rw [div_le_div_iff₀ hJk_pos (by norm_num : (0 : ℝ) < 100)]
  have hlhs : ((n * a : ℕ) : ℝ) / (S_den : ℝ) *
      ((k : ℝ) * J (k - 1) (((n * a : ℕ) : ℝ) / (S_den : ℝ)) /
        ((k : ℝ) + ((n * a : ℕ) : ℝ) / (S_den : ℝ))) * 100 ≤
      ((n * a * k * ul * 100 : ℕ) : ℝ) / (((k * S_den + n * a : ℕ) : ℝ) * (D_scale : ℝ)) := by
    have hstep := mul_le_mul_of_nonneg_left hul
      (show 0 ≤ ((n * a : ℕ) : ℝ) / (S_den : ℝ) * ((k : ℝ) / ((k : ℝ) + ((n * a : ℕ) : ℝ) / (S_den : ℝ))) * 100 by positivity)
    have hreassoc : ((n * a : ℕ) : ℝ) / (S_den : ℝ) *
        ((k : ℝ) * J (k - 1) (((n * a : ℕ) : ℝ) / (S_den : ℝ)) / ((k : ℝ) + ((n * a : ℕ) : ℝ) / (S_den : ℝ))) * 100 =
        ((n * a : ℕ) : ℝ) / (S_den : ℝ) * ((k : ℝ) / ((k : ℝ) + ((n * a : ℕ) : ℝ) / (S_den : ℝ))) * 100 *
          J (k - 1) (((n * a : ℕ) : ℝ) / (S_den : ℝ)) := by ring
    rw [hreassoc]
    refine hstep.trans_eq ?_
    push_cast
    have hkS : (k : ℝ) * (S_den : ℝ) + (n : ℝ) * (a : ℝ) ≠ 0 := by positivity
    field_simp [hS.ne', hD.ne', hden_pos.ne', hkS]
  have hrhs : ((pNum : ℝ) * ((ll : ℝ) / (D_scale : ℝ))) ≤ (pNum : ℝ) * J k (((n * a : ℕ) : ℝ) / (S_den : ℝ)) :=
    mul_le_mul_of_nonneg_left hll (by positivity)
  refine hlhs.trans (le_trans ?_ hrhs)
  have hkS_pos : (0 : ℝ) < ((k * S_den + n * a : ℕ) : ℝ) := by
    have : 0 < k * S_den := Nat.mul_pos (by omega) (by unfold S_den; omega)
    positivity
  rw [div_le_iff₀ (mul_pos hkS_pos hD)]
  have hineqR : ((n * a * k * ul * 100 : ℕ) : ℝ) ≤ (((k * S_den + n * a) * ll * pNum : ℕ) : ℝ) := by
    exact_mod_cast hineq
  refine hineqR.trans_eq ?_
  push_cast
  field_simp [hD.ne']

private lemma interval_pow_lt_of_nat {k a a2 uh ll : ℕ} {s : ℝ}
    (hs1 : ((a : ℝ) / (S_den : ℝ)) ≤ s) (hs2 : s ≤ (a2 : ℝ) / (S_den : ℝ))
    (huh : J (k + 1) (((k + 2) * a2 : ℕ) / (S_den : ℝ)) ≤ (uh : ℝ) / (D_scale : ℝ))
    (hll : (ll : ℝ) / (D_scale : ℝ) ≤ J k (((k + 1) * a : ℕ) / (S_den : ℝ)))
    (hcheck : ((k + 2) * uh) ^ k * D_scale < ((k + 1) * ll) ^ (k + 1)) :
    (((k : ℝ) + 2) * J (k + 1) (((k : ℝ) + 2) * s)) ^ k <
      (((k : ℝ) + 1) * J k (((k : ℝ) + 1) * s)) ^ (k + 1) := by
  have hD : (0 : ℝ) < D_scale := by unfold D_scale; positivity
  have hS : (0 : ℝ) < S_den := by unfold S_den; positivity
  have hs0 : 0 ≤ s := (by positivity : (0 : ℝ) ≤ (a : ℝ) / (S_den : ℝ)).trans hs1
  have hJu : J (k + 1) (((k : ℝ) + 2) * s) ≤ (uh : ℝ) / (D_scale : ℝ) := by
    have hle : ((k : ℝ) + 2) * s ≤ (((k + 2) * a2 : ℕ) : ℝ) / (S_den : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hs2 (show (0 : ℝ) ≤ (k : ℝ) + 2 by positivity)
      rw [← mul_div_assoc] at hm
      simpa [Nat.cast_mul, Nat.cast_add] using hm
    exact (J_mono (k + 1) (by positivity) hle).trans huh
  have hJl : (ll : ℝ) / (D_scale : ℝ) ≤ J k (((k : ℝ) + 1) * s) := by
    have hle : (((k + 1) * a : ℕ) : ℝ) / (S_den : ℝ) ≤ ((k : ℝ) + 1) * s := by
      have hm := mul_le_mul_of_nonneg_left hs1 (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
      rw [← mul_div_assoc] at hm
      simpa [Nat.cast_mul, Nat.cast_add] using hm
    exact hll.trans (J_mono k (by positivity) hle)
  have hpow1 : (((k : ℝ) + 2) * J (k + 1) (((k : ℝ) + 2) * s)) ^ k ≤
      ((((k + 2) * uh : ℕ) : ℝ) / (D_scale : ℝ)) ^ k := by
    apply pow_le_pow_left₀ (mul_nonneg (by positivity) (J_nonneg _ _))
    have hm := mul_le_mul_of_nonneg_left hJu (show (0 : ℝ) ≤ (k : ℝ) + 2 by positivity)
    rw [← mul_div_assoc] at hm
    simpa [Nat.cast_mul, Nat.cast_add] using hm
  have hpow2 : ((((k + 1) * ll : ℕ) : ℝ) / (D_scale : ℝ)) ^ (k + 1) ≤
      (((k : ℝ) + 1) * J k (((k : ℝ) + 1) * s)) ^ (k + 1) := by
    apply pow_le_pow_left₀ (by positivity)
    have hm := mul_le_mul_of_nonneg_left hJl (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
    rw [← mul_div_assoc] at hm
    simpa [Nat.cast_mul, Nat.cast_add] using hm
  have hnatR : ((((k + 2) * uh : ℕ) : ℝ) ^ k) * (D_scale : ℝ) <
      ((((k + 1) * ll : ℕ) : ℝ) ^ (k + 1)) := by exact_mod_cast hcheck
  have hlt_div : ((((k + 2) * uh : ℕ) : ℝ) / (D_scale : ℝ)) ^ k <
      ((((k + 1) * ll : ℕ) : ℝ) / (D_scale : ℝ)) ^ (k + 1) := by
    rw [div_pow, div_pow, div_lt_div_iff₀ (pow_pos hD k) (pow_pos hD (k + 1)), pow_succ]
    have hmul := mul_lt_mul_of_pos_left hnatR (pow_pos hD k)
    linarith
  linarith

private lemma small_s_bound (k : ℕ) {s sMax : ℝ} (hs : 0 < s) (hsle : s ≤ sMax)
    (hconst : ((k : ℝ) + 2) ^ (k * (k + 2)) * (k.factorial : ℝ) * (1 + ((k : ℝ) + 1) * sMax) ^ (k * (k + 1)) <
      ((k : ℝ) + 1) ^ (k * k + 3 * k + 1)) :
    (((k : ℝ) + 2) * J (k + 1) (((k : ℝ) + 2) * s)) ^ k <
      (((k : ℝ) + 1) * J k (((k : ℝ) + 1) * s)) ^ (k + 1) := by
  set n : ℝ := (k : ℝ) + 1
  have hn : 0 < n := by positivity
  have hn1 : 0 < n + 1 := by positivity
  have hfac_k : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hfac_k1 : (((k + 1).factorial : ℕ) : ℝ) = n * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hU := J_le_upper (k + 1) (show 0 ≤ (n + 1) * s by positivity)
  have hL := J_ge_lower k (show 0 ≤ n * s by positivity)
  have hLHS : ((n + 1) * J (k + 1) ((n + 1) * s)) ^ k ≤
      ((n + 1) * (((n + 1) * s) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ))) ^ k :=
    pow_le_pow_left₀ (mul_nonneg hn1.le (J_nonneg _ _))
      (mul_le_mul_of_nonneg_left hU hn1.le) k
  have hRHS : (n * ((n * s) ^ k / ((k.factorial : ℝ) * (1 + n * s) ^ k))) ^ (k + 1) ≤
      (n * J k (n * s)) ^ (k + 1) :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hL hn.le) (k + 1)
  have hbase_le : (1 + n * s) ^ (k * (k + 1)) ≤ (1 + n * sMax) ^ (k * (k + 1)) :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hconst_s : (n + 1) ^ (k * (k + 2)) * (k.factorial : ℝ) * (1 + n * s) ^ (k * (k + 1)) <
      n ^ (k * k + 3 * k + 1) := by
    have h1 : (n + 1) ^ (k * (k + 2)) * (k.factorial : ℝ) * (1 + n * s) ^ (k * (k + 1)) ≤
        (n + 1) ^ (k * (k + 2)) * (k.factorial : ℝ) * (1 + n * sMax) ^ (k * (k + 1)) :=
      mul_le_mul_of_nonneg_left hbase_le (by positivity)
    refine h1.trans_lt ?_
    have hn1_eq : n + 1 = (k : ℝ) + 2 := by dsimp [n]; ring
    rw [hn1_eq]
    exact hconst
  have hmid : ((n + 1) * (((n + 1) * s) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ))) ^ k <
      (n * ((n * s) ^ k / ((k.factorial : ℝ) * (1 + n * s) ^ k))) ^ (k + 1) := by
    rw [hfac_k1]
    have hL_rew : ((n + 1) * (((n + 1) * s) ^ (k + 1) / (n * (k.factorial : ℝ)))) ^ k =
        s ^ (k * (k + 1)) * (n + 1) ^ (k * (k + 2)) / (n ^ k * (k.factorial : ℝ) ^ k) := by
      rw [mul_pow, div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← mul_div_assoc, mul_pow]
      have h1 : (n + 1) ^ k * ((n + 1) ^ ((k + 1) * k) * s ^ ((k + 1) * k)) =
          s ^ (k * (k + 1)) * (n + 1) ^ (k * (k + 2)) := by
        rw [← mul_assoc, ← pow_add, mul_comm (k + 1) k, show k + k * (k + 1) = k * (k + 2) by ring, mul_comm]
      rw [h1]
    have hR_rew : (n * ((n * s) ^ k / ((k.factorial : ℝ) * (1 + n * s) ^ k))) ^ (k + 1) =
        s ^ (k * (k + 1)) * n ^ ((k + 1) * (k + 1)) /
          ((k.factorial : ℝ) ^ (k + 1) * (1 + n * s) ^ (k * (k + 1))) := by
      rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← mul_div_assoc]
      have h1 : n ^ (k + 1) * (n ^ (k * (k + 1)) * s ^ (k * (k + 1))) =
          s ^ (k * (k + 1)) * n ^ ((k + 1) * (k + 1)) := by
        rw [← mul_assoc, ← pow_add, show (k + 1) + k * (k + 1) = (k + 1) * (k + 1) by ring, mul_comm]
      rw [h1]
    rw [hL_rew, hR_rew, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpow_fac : (k.factorial : ℝ) ^ (k + 1) = (k.factorial : ℝ) ^ k * (k.factorial : ℝ) := pow_succ _ _
    have hpow_n : n ^ ((k + 1) * (k + 1)) * n ^ k = n ^ (k * k + 3 * k + 1) := by
      rw [← pow_add]; congr 1; ring
    have hmul := mul_lt_mul_of_pos_left hconst_s (show 0 < s ^ (k * (k + 1)) * (k.factorial : ℝ) ^ k by positivity)
    rw [hpow_fac]
    calc s ^ (k * (k + 1)) * (n + 1) ^ (k * (k + 2)) *
          ((k.factorial : ℝ) ^ k * (k.factorial : ℝ) * (1 + n * s) ^ (k * (k + 1)))
        = s ^ (k * (k + 1)) * (k.factorial : ℝ) ^ k *
          ((n + 1) ^ (k * (k + 2)) * (k.factorial : ℝ) * (1 + n * s) ^ (k * (k + 1))) := by ring
      _ < s ^ (k * (k + 1)) * (k.factorial : ℝ) ^ k * n ^ (k * k + 3 * k + 1) := hmul
      _ = s ^ (k * (k + 1)) * n ^ ((k + 1) * (k + 1)) * (n ^ k * (k.factorial : ℝ) ^ k) := by
          rw [← hpow_n]; ring
  have hL_eq : ((k : ℝ) + 2) = n + 1 := by dsimp [n]; ring
  rw [hL_eq]
  linarith

-- Dimension 3 certificate
private structure St3 where
  a : ℕ
  uh1 : ℕ
  uh2 : ℕ
  uh3 : ℕ
  ll1 : ℕ
  ll2 : ℕ
  ul1 : ℕ
  ok : Bool
  done : Bool

private def step3 : St3 → St3
  | ⟨a, uh1, uh2, uh3, ll1, ll2, ul1, ok, done⟩ =>
    if !ok || done then ⟨a, uh1, uh2, uh3, ll1, ll2, ul1, ok, done⟩ else
    let da := a / 48
    let a2 := a + da
    let uh1' := uh1 + ceilDiv (4 * da * D_scale) (S_den + 4 * a)
    let uh2' := uh2 + ceilDiv (8 * da * uh1') (2 * S_den + 4 * a)
    let uh3' := uh3 + ceilDiv (12 * da * uh2') (3 * S_den + 4 * a)
    let ll2' := ll2 + (6 * da * ll1) / (2 * S_den + 3 * a2)
    let ll1' := ll1 + (3 * da * D_scale) / (S_den + 3 * a2)
    let ul1' := ul1 + ceilDiv (3 * da * D_scale) (S_den + 3 * a)
    let ok' := if a2 > 16000 then (4 * uh3') ^ 2 * D_scale < (3 * ll2) ^ 3 else true
    let done' := 3 * a2 * 2 * ul1' * 100 ≤ (2 * S_den + 3 * a2) * ll2' * 28
    ⟨a2, uh1', uh2', uh3', ll1', ll2', ul1', ok', done'⟩

private def init3 : St3 :=
  let a := 2000
  ⟨a,
   ceilDiv (4 * a * D_scale) S_den,
   ceilDiv ((4 * a) ^ 2 * D_scale) (2 * S_den ^ 2),
   ceilDiv ((4 * a) ^ 3 * D_scale) (6 * S_den ^ 3),
   (3 * a * D_scale) / (S_den + 3 * a),
   ((3 * a) ^ 2 * D_scale) / (2 * (S_den + 3 * a) ^ 2),
   ceilDiv (3 * a * D_scale) S_den,
   true, false⟩

set_option maxRecDepth 20000 in
private theorem cert3_dec : (iterPow step3 10 init3).ok = true ∧ (iterPow step3 10 init3).done = true := by
  decide

private def Inv3 (st : St3) : Prop :=
  st.ok = true →
    0 < st.a ∧
    J 1 ((4 * st.a : ℕ) / (S_den : ℝ)) ≤ (st.uh1 : ℝ) / (D_scale : ℝ) ∧
    J 2 ((4 * st.a : ℕ) / (S_den : ℝ)) ≤ (st.uh2 : ℝ) / (D_scale : ℝ) ∧
    J 3 ((4 * st.a : ℕ) / (S_den : ℝ)) ≤ (st.uh3 : ℝ) / (D_scale : ℝ) ∧
    (st.ll1 : ℝ) / (D_scale : ℝ) ≤ J 1 ((3 * st.a : ℕ) / (S_den : ℝ)) ∧
    (st.ll2 : ℝ) / (D_scale : ℝ) ≤ J 2 ((3 * st.a : ℕ) / (S_den : ℝ)) ∧
    J 1 ((3 * st.a : ℕ) / (S_den : ℝ)) ≤ (st.ul1 : ℝ) / (D_scale : ℝ) ∧
    (∀ s : ℝ, (16000 : ℝ) / (S_den : ℝ) < s → s ≤ (st.a : ℝ) / (S_den : ℝ) →
      (4 * J 3 (4 * s)) ^ 2 < (3 * J 2 (3 * s)) ^ 3) ∧
    (st.done = true → elast 2 (3 * ((st.a : ℝ) / (S_den : ℝ))) ≤ 28 / 100)

private lemma inv3_init : Inv3 init3 := by
  intro _
  refine ⟨by decide,
    by simpa [init3] using init_upper_sound 1 4 2000,
    by simpa [init3, Nat.factorial] using init_upper_sound 2 4 2000,
    by simpa [init3, Nat.factorial] using init_upper_sound 3 4 2000,
    by simpa [init3] using init_lower_sound 1 3 2000,
    by simpa [init3, Nat.factorial] using init_lower_sound 2 3 2000,
    by simpa [init3] using init_upper_sound 1 3 2000, ?_, ?_⟩
  · intro s hs1 hs2
    have hS : (0 : ℝ) < S_den := by unfold S_den; positivity
    have : (16000 : ℝ) / (S_den : ℝ) < (2000 : ℝ) / (S_den : ℝ) := hs1.trans_le hs2
    rw [div_lt_div_iff_of_pos_right hS] at this
    linarith
  · intro h; simp [init3] at h

private lemma inv3_step (st : St3) (h : Inv3 st) : Inv3 (step3 st) := by
  rcases st with ⟨a, uh1, uh2, uh3, ll1, ll2, ul1, ok, done⟩
  intro hok'
  dsimp only [step3] at hok' ⊢
  by_cases hstop : (!ok || done) = true
  · rw [if_pos hstop] at hok' ⊢
    exact h hok'
  · rw [if_neg hstop] at hok' ⊢
    have hok : ok = true := by cases ok <;> simp at hstop ⊢
    obtain ⟨ha0, hu1, hu2, hu3, hl1, hl2, hul1, hcov, _⟩ := h hok
    dsimp only at ha0 hu1 hu2 hu3 hl1 hl2 hul1 hcov hok'
    let da := a / 48
    let a2 := a + da
    let uh1' := uh1 + ceilDiv (4 * da * D_scale) (S_den + 4 * a)
    let uh2' := uh2 + ceilDiv (8 * da * uh1') (2 * S_den + 4 * a)
    let uh3' := uh3 + ceilDiv (12 * da * uh2') (3 * S_den + 4 * a)
    let ll2' := ll2 + (6 * da * ll1) / (2 * S_den + 3 * a2)
    let ll1' := ll1 + (3 * da * D_scale) / (S_den + 3 * a2)
    let ul1' := ul1 + ceilDiv (3 * da * D_scale) (S_den + 3 * a)
    have ha2_pos : 0 < a2 := by dsimp [a2]; omega
    have h0 : J 0 ((4 * (a + da) : ℕ) / (S_den : ℝ)) ≤ (D_scale : ℝ) / (D_scale : ℝ) := by
      rw [J_zero _ (by positivity), div_self (by unfold D_scale; positivity)]
    have h0l : (D_scale : ℝ) / (D_scale : ℝ) ≤ J 0 ((3 * a : ℕ) / (S_den : ℝ)) := by
      rw [J_zero _ (by positivity), div_self (by unfold D_scale; positivity)]
    have h0ul : J 0 ((3 * (a + da) : ℕ) / (S_den : ℝ)) ≤ (D_scale : ℝ) / (D_scale : ℝ) := by
      rw [J_zero _ (by positivity), div_self (by unfold D_scale; positivity)]
    have hu1' : J 1 ((4 * a2 : ℕ) / (S_den : ℝ)) ≤ (uh1' : ℝ) / (D_scale : ℝ) := by
      simpa only [a2, uh1', one_mul] using step_upper_sound 1 4 a da uh1 D_scale le_rfl (by omega) hu1 h0
    have hu2' : J 2 ((4 * a2 : ℕ) / (S_den : ℝ)) ≤ (uh2' : ℝ) / (D_scale : ℝ) := by
      simpa only [a2, uh2', show 2 * 4 = 8 by rfl] using step_upper_sound 2 4 a da uh2 uh1' (by omega) (by omega) hu2 hu1'
    have hu3' : J 3 ((4 * a2 : ℕ) / (S_den : ℝ)) ≤ (uh3' : ℝ) / (D_scale : ℝ) := by
      simpa only [a2, uh3', show 3 * 4 = 12 by rfl] using step_upper_sound 3 4 a da uh3 uh2' (by omega) (by omega) hu3 hu2'
    have hl2' : (ll2' : ℝ) / (D_scale : ℝ) ≤ J 2 ((3 * a2 : ℕ) / (S_den : ℝ)) := by
      simpa only [a2, ll2', show 2 * 3 = 6 by rfl] using step_lower_sound 2 3 a da ll2 ll1 (by omega) (by omega) hl2 hl1
    have hl1' : (ll1' : ℝ) / (D_scale : ℝ) ≤ J 1 ((3 * a2 : ℕ) / (S_den : ℝ)) := by
      simpa only [a2, ll1', one_mul] using step_lower_sound 1 3 a da ll1 D_scale le_rfl (by omega) hl1 h0l
    have hul1' : J 1 ((3 * a2 : ℕ) / (S_den : ℝ)) ≤ (ul1' : ℝ) / (D_scale : ℝ) := by
      simpa only [a2, ul1', one_mul] using step_upper_sound 1 3 a da ul1 D_scale le_rfl (by omega) hul1 h0ul
    refine ⟨ha2_pos, hu1', hu2', hu3', hl1', hl2', hul1', ?_, ?_⟩
    · intro s hs1 hs2
      dsimp only at hs2
      by_cases hsa : s ≤ (a : ℝ) / (S_den : ℝ)
      · exact hcov s hs1 hsa
      · push Not at hsa
        have ha2_gt : a + a / 48 > 16000 := by
          have hS : (0 : ℝ) < S_den := by unfold S_den; positivity
          have : (16000 : ℝ) / (S_den : ℝ) < ((a + a / 48 : ℕ) : ℝ) / (S_den : ℝ) := hs1.trans_le hs2
          rw [div_lt_div_iff_of_pos_right hS] at this
          exact_mod_cast this
        simp only [ha2_gt, ↓reduceIte, decide_eq_true_eq] at hok'
        have hlt := interval_pow_lt_of_nat (k := 2) hsa.le hs2 hu3' hl2 hok'
        norm_num at hlt; exact hlt
    · intro hdone
      dsimp only at hdone
      simp only [decide_eq_true_eq] at hdone
      have hel := elast_le_of_nat (k := 2) (n := 3) (pNum := 28) (by omega) (by omega) ha2_pos hul1' hl2' hdone
      simpa only [Nat.cast_ofNat] using hel

private lemma dim3_lt {s : ℝ} (hs : 0 < s) :
    (4 * J 3 (4 * s)) ^ 2 < (3 * J 2 (3 * s)) ^ 3 := by
  have hpkg : ∃ aEnd : ℕ, 0 < aEnd ∧
      (∀ t : ℝ, (16000 : ℝ) / (S_den : ℝ) < t → t ≤ (aEnd : ℝ) / (S_den : ℝ) →
        (4 * J 3 (4 * t)) ^ 2 < (3 * J 2 (3 * t)) ^ 3) ∧
      elast 2 (3 * ((aEnd : ℝ) / (S_den : ℝ))) ≤ 28 / 100 := by
    have hinv := iterPow_preserves inv3_step 10 init3 inv3_init cert3_dec.1
    exact ⟨(iterPow step3 10 init3).a, hinv.1, hinv.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2 cert3_dec.2⟩
  obtain ⟨aEnd, ha0, hcov, hel_end⟩ := hpkg
  by_cases hs1 : s ≤ (16000 : ℝ) / (S_den : ℝ)
  · have hsm := small_s_bound 2 hs hs1 (by unfold S_den; norm_num [Nat.factorial])
    norm_num at hsm; exact hsm
  · push Not at hs1
    by_cases hs2 : s ≤ (aEnd : ℝ) / (S_den : ℝ)
    · exact hcov s hs1 hs2
    · push Not at hs2
      have hS : (0 : ℝ) < S_den := by unfold S_den; positivity
      have haR : (0 : ℝ) < (aEnd : ℝ) := by exact_mod_cast ha0
      have hel : elast 2 (3 * s) ≤ 28 / 100 :=
        (elast_antitone 2 (by omega) (show (0 : ℝ) < 3 * ((aEnd : ℝ) / (S_den : ℝ)) by positivity)
          (show (0 : ℝ) < 3 * s by positivity) (by linarith)).trans hel_end
      have hstrict : ((((2 : ℕ) : ℝ) + 2) / (((2 : ℕ) : ℝ) + 1)) ^ 2 / (((2 : ℕ) : ℝ) + 1) |> fun x =>
          x ^ 2 * (2 * π * ((28 / 100 : ℝ) + 1 / 4)) < exp (2 * (28 / 100 : ℝ) / (((2 : ℕ) : ℝ) + 1)) := by
        have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * (28 / 100 : ℝ) / (((2 : ℕ) : ℝ) + 1) by norm_num) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at hexp ⊢
        linarith [Real.pi_lt_d4]
      have hcut := large_s_cutoff (k := 2) (by omega) (pCrit := 28 / 100) (by norm_num) (by norm_num)
        hstrict hs (by rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num]; exact hel)
      norm_num at hcut; exact hcut

-- Dimension 4 certificate
private structure St4 where
  a : ℕ
  uh1 : ℕ
  uh2 : ℕ
  uh3 : ℕ
  uh4 : ℕ
  ll1 : ℕ
  ll2 : ℕ
  ll3 : ℕ
  ul1 : ℕ
  ul2 : ℕ
  ok : Bool
  done : Bool

private def step4 : St4 → St4
  | ⟨a, uh1, uh2, uh3, uh4, ll1, ll2, ll3, ul1, ul2, ok, done⟩ =>
    if !ok || done then ⟨a, uh1, uh2, uh3, uh4, ll1, ll2, ll3, ul1, ul2, ok, done⟩ else
    let da := a / 96
    let a2 := a + da
    let uh1' := uh1 + ceilDiv (5 * da * D_scale) (S_den + 5 * a)
    let uh2' := uh2 + ceilDiv (10 * da * uh1') (2 * S_den + 5 * a)
    let uh3' := uh3 + ceilDiv (15 * da * uh2') (3 * S_den + 5 * a)
    let uh4' := uh4 + ceilDiv (20 * da * uh3') (4 * S_den + 5 * a)
    let ll3' := ll3 + (12 * da * ll2) / (3 * S_den + 4 * a2)
    let ll2' := ll2 + (8 * da * ll1) / (2 * S_den + 4 * a2)
    let ll1' := ll1 + (4 * da * D_scale) / (S_den + 4 * a2)
    let ul1' := ul1 + ceilDiv (4 * da * D_scale) (S_den + 4 * a)
    let ul2' := ul2 + ceilDiv (8 * da * ul1') (2 * S_den + 4 * a)
    let ok' := if a2 > 8000 then (5 * uh4') ^ 3 * D_scale < (4 * ll3) ^ 4 else true
    let done' := 4 * a2 * 3 * ul2' * 100 ≤ (3 * S_den + 4 * a2) * ll3' * 65
    ⟨a2, uh1', uh2', uh3', uh4', ll1', ll2', ll3', ul1', ul2', ok', done'⟩

private def init4 : St4 :=
  let a := 1500
  ⟨a,
   ceilDiv (5 * a * D_scale) S_den,
   ceilDiv ((5 * a) ^ 2 * D_scale) (2 * S_den ^ 2),
   ceilDiv ((5 * a) ^ 3 * D_scale) (6 * S_den ^ 3),
   ceilDiv ((5 * a) ^ 4 * D_scale) (24 * S_den ^ 4),
   (4 * a * D_scale) / (S_den + 4 * a),
   ((4 * a) ^ 2 * D_scale) / (2 * (S_den + 4 * a) ^ 2),
   ((4 * a) ^ 3 * D_scale) / (6 * (S_den + 4 * a) ^ 3),
   ceilDiv (4 * a * D_scale) S_den,
   ceilDiv ((4 * a) ^ 2 * D_scale) (2 * S_den ^ 2),
   true, false⟩

set_option maxRecDepth 20000 in
private theorem cert4_dec : (iterPow step4 10 init4).ok = true ∧ (iterPow step4 10 init4).done = true := by
  decide

private def Inv4 (st : St4) : Prop :=
  st.ok = true →
    0 < st.a ∧
    J 1 ((5 * st.a : ℕ) / (S_den : ℝ)) ≤ (st.uh1 : ℝ) / (D_scale : ℝ) ∧
    J 2 ((5 * st.a : ℕ) / (S_den : ℝ)) ≤ (st.uh2 : ℝ) / (D_scale : ℝ) ∧
    J 3 ((5 * st.a : ℕ) / (S_den : ℝ)) ≤ (st.uh3 : ℝ) / (D_scale : ℝ) ∧
    J 4 ((5 * st.a : ℕ) / (S_den : ℝ)) ≤ (st.uh4 : ℝ) / (D_scale : ℝ) ∧
    (st.ll1 : ℝ) / (D_scale : ℝ) ≤ J 1 ((4 * st.a : ℕ) / (S_den : ℝ)) ∧
    (st.ll2 : ℝ) / (D_scale : ℝ) ≤ J 2 ((4 * st.a : ℕ) / (S_den : ℝ)) ∧
    (st.ll3 : ℝ) / (D_scale : ℝ) ≤ J 3 ((4 * st.a : ℕ) / (S_den : ℝ)) ∧
    J 1 ((4 * st.a : ℕ) / (S_den : ℝ)) ≤ (st.ul1 : ℝ) / (D_scale : ℝ) ∧
    J 2 ((4 * st.a : ℕ) / (S_den : ℝ)) ≤ (st.ul2 : ℝ) / (D_scale : ℝ) ∧
    (∀ s : ℝ, (8000 : ℝ) / (S_den : ℝ) < s → s ≤ (st.a : ℝ) / (S_den : ℝ) →
      (5 * J 4 (5 * s)) ^ 3 < (4 * J 3 (4 * s)) ^ 4) ∧
    (st.done = true → elast 3 (4 * ((st.a : ℝ) / (S_den : ℝ))) ≤ 65 / 100)

private lemma inv4_init : Inv4 init4 := by
  intro _
  refine ⟨by decide,
    by simpa [init4] using init_upper_sound 1 5 1500,
    by simpa [init4, Nat.factorial] using init_upper_sound 2 5 1500,
    by simpa [init4, Nat.factorial] using init_upper_sound 3 5 1500,
    by simpa [init4, Nat.factorial] using init_upper_sound 4 5 1500,
    by simpa [init4] using init_lower_sound 1 4 1500,
    by simpa [init4, Nat.factorial] using init_lower_sound 2 4 1500,
    by simpa [init4, Nat.factorial] using init_lower_sound 3 4 1500,
    by simpa [init4] using init_upper_sound 1 4 1500,
    by simpa [init4, Nat.factorial] using init_upper_sound 2 4 1500, ?_, ?_⟩
  · intro s hs1 hs2
    have hS : (0 : ℝ) < S_den := by unfold S_den; positivity
    have : (8000 : ℝ) / (S_den : ℝ) < (1500 : ℝ) / (S_den : ℝ) := hs1.trans_le hs2
    rw [div_lt_div_iff_of_pos_right hS] at this
    linarith
  · intro h; simp [init4] at h

private lemma inv4_step (st : St4) (h : Inv4 st) : Inv4 (step4 st) := by
  rcases st with ⟨a, uh1, uh2, uh3, uh4, ll1, ll2, ll3, ul1, ul2, ok, done⟩
  intro hok'
  dsimp only [step4] at hok' ⊢
  by_cases hstop : (!ok || done) = true
  · rw [if_pos hstop] at hok' ⊢
    exact h hok'
  · rw [if_neg hstop] at hok' ⊢
    have hok : ok = true := by cases ok <;> simp at hstop ⊢
    obtain ⟨ha0, hu1, hu2, hu3, hu4, hl1, hl2, hl3, hul1, hul2, hcov, _⟩ := h hok
    dsimp only at ha0 hu1 hu2 hu3 hu4 hl1 hl2 hl3 hul1 hul2 hcov hok'
    let da := a / 96
    let a2 := a + da
    let uh1' := uh1 + ceilDiv (5 * da * D_scale) (S_den + 5 * a)
    let uh2' := uh2 + ceilDiv (10 * da * uh1') (2 * S_den + 5 * a)
    let uh3' := uh3 + ceilDiv (15 * da * uh2') (3 * S_den + 5 * a)
    let uh4' := uh4 + ceilDiv (20 * da * uh3') (4 * S_den + 5 * a)
    let ll3' := ll3 + (12 * da * ll2) / (3 * S_den + 4 * a2)
    let ll2' := ll2 + (8 * da * ll1) / (2 * S_den + 4 * a2)
    let ll1' := ll1 + (4 * da * D_scale) / (S_den + 4 * a2)
    let ul1' := ul1 + ceilDiv (4 * da * D_scale) (S_den + 4 * a)
    let ul2' := ul2 + ceilDiv (8 * da * ul1') (2 * S_den + 4 * a)
    have ha2_pos : 0 < a2 := by dsimp [a2]; omega
    have h0 : J 0 ((5 * (a + da) : ℕ) / (S_den : ℝ)) ≤ (D_scale : ℝ) / (D_scale : ℝ) := by
      rw [J_zero _ (by positivity), div_self (by unfold D_scale; positivity)]
    have h0l : (D_scale : ℝ) / (D_scale : ℝ) ≤ J 0 ((4 * a : ℕ) / (S_den : ℝ)) := by
      rw [J_zero _ (by positivity), div_self (by unfold D_scale; positivity)]
    have h0ul : J 0 ((4 * (a + da) : ℕ) / (S_den : ℝ)) ≤ (D_scale : ℝ) / (D_scale : ℝ) := by
      rw [J_zero _ (by positivity), div_self (by unfold D_scale; positivity)]
    have hu1' : J 1 ((5 * a2 : ℕ) / (S_den : ℝ)) ≤ (uh1' : ℝ) / (D_scale : ℝ) := by
      simpa only [a2, uh1', one_mul] using step_upper_sound 1 5 a da uh1 D_scale le_rfl (by omega) hu1 h0
    have hu2' : J 2 ((5 * a2 : ℕ) / (S_den : ℝ)) ≤ (uh2' : ℝ) / (D_scale : ℝ) := by
      simpa only [a2, uh2', show 2 * 5 = 10 by rfl] using step_upper_sound 2 5 a da uh2 uh1' (by omega) (by omega) hu2 hu1'
    have hu3' : J 3 ((5 * a2 : ℕ) / (S_den : ℝ)) ≤ (uh3' : ℝ) / (D_scale : ℝ) := by
      simpa only [a2, uh3', show 3 * 5 = 15 by rfl] using step_upper_sound 3 5 a da uh3 uh2' (by omega) (by omega) hu3 hu2'
    have hu4' : J 4 ((5 * a2 : ℕ) / (S_den : ℝ)) ≤ (uh4' : ℝ) / (D_scale : ℝ) := by
      simpa only [a2, uh4', show 4 * 5 = 20 by rfl] using step_upper_sound 4 5 a da uh4 uh3' (by omega) (by omega) hu4 hu3'
    have hl3' : (ll3' : ℝ) / (D_scale : ℝ) ≤ J 3 ((4 * a2 : ℕ) / (S_den : ℝ)) := by
      simpa only [a2, ll3', show 3 * 4 = 12 by rfl] using step_lower_sound 3 4 a da ll3 ll2 (by omega) (by omega) hl3 hl2
    have hl2' : (ll2' : ℝ) / (D_scale : ℝ) ≤ J 2 ((4 * a2 : ℕ) / (S_den : ℝ)) := by
      simpa only [a2, ll2', show 2 * 4 = 8 by rfl] using step_lower_sound 2 4 a da ll2 ll1 (by omega) (by omega) hl2 hl1
    have hl1' : (ll1' : ℝ) / (D_scale : ℝ) ≤ J 1 ((4 * a2 : ℕ) / (S_den : ℝ)) := by
      simpa only [a2, ll1', one_mul] using step_lower_sound 1 4 a da ll1 D_scale le_rfl (by omega) hl1 h0l
    have hul1' : J 1 ((4 * a2 : ℕ) / (S_den : ℝ)) ≤ (ul1' : ℝ) / (D_scale : ℝ) := by
      simpa only [a2, ul1', one_mul] using step_upper_sound 1 4 a da ul1 D_scale le_rfl (by omega) hul1 h0ul
    have hul2' : J 2 ((4 * a2 : ℕ) / (S_den : ℝ)) ≤ (ul2' : ℝ) / (D_scale : ℝ) := by
      simpa only [a2, ul2', show 2 * 4 = 8 by rfl] using step_upper_sound 2 4 a da ul2 ul1' (by omega) (by omega) hul2 hul1'
    refine ⟨ha2_pos, hu1', hu2', hu3', hu4', hl1', hl2', hl3', hul1', hul2', ?_, ?_⟩
    · intro s hs1 hs2
      dsimp only at hs2
      by_cases hsa : s ≤ (a : ℝ) / (S_den : ℝ)
      · exact hcov s hs1 hsa
      · push Not at hsa
        have ha2_gt : a + a / 96 > 8000 := by
          have hS : (0 : ℝ) < S_den := by unfold S_den; positivity
          have : (8000 : ℝ) / (S_den : ℝ) < ((a + a / 96 : ℕ) : ℝ) / (S_den : ℝ) := hs1.trans_le hs2
          rw [div_lt_div_iff_of_pos_right hS] at this
          exact_mod_cast this
        simp only [ha2_gt, ↓reduceIte, decide_eq_true_eq] at hok'
        have hlt := interval_pow_lt_of_nat (k := 3) hsa.le hs2 hu4' hl3 hok'
        norm_num at hlt; exact hlt
    · intro hdone
      dsimp only at hdone
      simp only [decide_eq_true_eq] at hdone
      have hel := elast_le_of_nat (k := 3) (n := 4) (pNum := 65) (by omega) (by omega) ha2_pos hul2' hl3' hdone
      simpa only [Nat.cast_ofNat] using hel

private lemma dim4_lt {s : ℝ} (hs : 0 < s) :
    (5 * J 4 (5 * s)) ^ 3 < (4 * J 3 (4 * s)) ^ 4 := by
  have hpkg : ∃ aEnd : ℕ, 0 < aEnd ∧
      (∀ t : ℝ, (8000 : ℝ) / (S_den : ℝ) < t → t ≤ (aEnd : ℝ) / (S_den : ℝ) →
        (5 * J 4 (5 * t)) ^ 3 < (4 * J 3 (4 * t)) ^ 4) ∧
      elast 3 (4 * ((aEnd : ℝ) / (S_den : ℝ))) ≤ 65 / 100 := by
    have hinv := iterPow_preserves inv4_step 10 init4 inv4_init cert4_dec.1
    exact ⟨(iterPow step4 10 init4).a, hinv.1, hinv.2.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2 cert4_dec.2⟩
  obtain ⟨aEnd, ha0, hcov, hel_end⟩ := hpkg
  by_cases hs1 : s ≤ (8000 : ℝ) / (S_den : ℝ)
  · have hsm := small_s_bound 3 hs hs1 (by unfold S_den; norm_num [Nat.factorial])
    norm_num at hsm; exact hsm
  · push Not at hs1
    by_cases hs2 : s ≤ (aEnd : ℝ) / (S_den : ℝ)
    · exact hcov s hs1 hs2
    · push Not at hs2
      have hS : (0 : ℝ) < S_den := by unfold S_den; positivity
      have haR : (0 : ℝ) < (aEnd : ℝ) := by exact_mod_cast ha0
      have hel : elast 3 (4 * s) ≤ 65 / 100 :=
        (elast_antitone 3 (by omega) (show (0 : ℝ) < 4 * ((aEnd : ℝ) / (S_den : ℝ)) by positivity)
          (show (0 : ℝ) < 4 * s by positivity) (by linarith)).trans hel_end
      have hstrict : ((((3 : ℕ) : ℝ) + 2) / (((3 : ℕ) : ℝ) + 1)) ^ 3 / (((3 : ℕ) : ℝ) + 1) |> fun x =>
          x ^ 2 * (2 * π * ((65 / 100 : ℝ) + 1 / 4)) < exp (2 * (65 / 100 : ℝ) / (((3 : ℕ) : ℝ) + 1)) := by
        have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * (65 / 100 : ℝ) / (((3 : ℕ) : ℝ) + 1) by norm_num) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at hexp ⊢
        linarith [Real.pi_lt_d4]
      have hcut := large_s_cutoff (k := 3) (by omega) (pCrit := 65 / 100) (by norm_num) (by norm_num)
        hstrict hs (by rw [show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num]; exact hel)
      norm_num at hcut; exact hcut

-- Dimension 5 certificate
private structure St5 where
  a : ℕ
  uh1 : ℕ
  uh2 : ℕ
  uh3 : ℕ
  uh4 : ℕ
  uh5 : ℕ
  ll1 : ℕ
  ll2 : ℕ
  ll3 : ℕ
  ll4 : ℕ
  ul1 : ℕ
  ul2 : ℕ
  ul3 : ℕ
  ok : Bool
  done : Bool

private def step5 : St5 → St5
  | ⟨a, uh1, uh2, uh3, uh4, uh5, ll1, ll2, ll3, ll4, ul1, ul2, ul3, ok, done⟩ =>
    if !ok || done then ⟨a, uh1, uh2, uh3, uh4, uh5, ll1, ll2, ll3, ll4, ul1, ul2, ul3, ok, done⟩ else
    let da := a / 160
    let a2 := a + da
    let uh1' := uh1 + ceilDiv (6 * da * D_scale) (S_den + 6 * a)
    let uh2' := uh2 + ceilDiv (12 * da * uh1') (2 * S_den + 6 * a)
    let uh3' := uh3 + ceilDiv (18 * da * uh2') (3 * S_den + 6 * a)
    let uh4' := uh4 + ceilDiv (24 * da * uh3') (4 * S_den + 6 * a)
    let uh5' := uh5 + ceilDiv (30 * da * uh4') (5 * S_den + 6 * a)
    let ll4' := ll4 + (20 * da * ll3) / (4 * S_den + 5 * a2)
    let ll3' := ll3 + (15 * da * ll2) / (3 * S_den + 5 * a2)
    let ll2' := ll2 + (10 * da * ll1) / (2 * S_den + 5 * a2)
    let ll1' := ll1 + (5 * da * D_scale) / (S_den + 5 * a2)
    let ul1' := ul1 + ceilDiv (5 * da * D_scale) (S_den + 5 * a)
    let ul2' := ul2 + ceilDiv (10 * da * ul1') (2 * S_den + 5 * a)
    let ul3' := ul3 + ceilDiv (15 * da * ul2') (3 * S_den + 5 * a)
    let ok' := if a2 > 4500 then (6 * uh5') ^ 4 * D_scale < (5 * ll4) ^ 5 else true
    let done' := 5 * a2 * 4 * ul3' * 100 ≤ (4 * S_den + 5 * a2) * ll4' * 120
    ⟨a2, uh1', uh2', uh3', uh4', uh5', ll1', ll2', ll3', ll4', ul1', ul2', ul3', ok', done'⟩

private def init5 : St5 :=
  let a := 1000
  ⟨a,
   ceilDiv (6 * a * D_scale) S_den,
   ceilDiv ((6 * a) ^ 2 * D_scale) (2 * S_den ^ 2),
   ceilDiv ((6 * a) ^ 3 * D_scale) (6 * S_den ^ 3),
   ceilDiv ((6 * a) ^ 4 * D_scale) (24 * S_den ^ 4),
   ceilDiv ((6 * a) ^ 5 * D_scale) (120 * S_den ^ 5),
   (5 * a * D_scale) / (S_den + 5 * a),
   ((5 * a) ^ 2 * D_scale) / (2 * (S_den + 5 * a) ^ 2),
   ((5 * a) ^ 3 * D_scale) / (6 * (S_den + 5 * a) ^ 3),
   ((5 * a) ^ 4 * D_scale) / (24 * (S_den + 5 * a) ^ 4),
   ceilDiv (5 * a * D_scale) S_den,
   ceilDiv ((5 * a) ^ 2 * D_scale) (2 * S_den ^ 2),
   ceilDiv ((5 * a) ^ 3 * D_scale) (6 * S_den ^ 3),
   true, false⟩

private def run5 : St5 := iterPow step5 10 (iterPow step5 9 init5)

set_option maxRecDepth 25000 in
private theorem cert5_dec : run5.ok = true ∧ run5.done = true := by
  decide

private def Inv5 (st : St5) : Prop :=
  st.ok = true →
    0 < st.a ∧
    J 1 ((6 * st.a : ℕ) / (S_den : ℝ)) ≤ (st.uh1 : ℝ) / (D_scale : ℝ) ∧
    J 2 ((6 * st.a : ℕ) / (S_den : ℝ)) ≤ (st.uh2 : ℝ) / (D_scale : ℝ) ∧
    J 3 ((6 * st.a : ℕ) / (S_den : ℝ)) ≤ (st.uh3 : ℝ) / (D_scale : ℝ) ∧
    J 4 ((6 * st.a : ℕ) / (S_den : ℝ)) ≤ (st.uh4 : ℝ) / (D_scale : ℝ) ∧
    J 5 ((6 * st.a : ℕ) / (S_den : ℝ)) ≤ (st.uh5 : ℝ) / (D_scale : ℝ) ∧
    (st.ll1 : ℝ) / (D_scale : ℝ) ≤ J 1 ((5 * st.a : ℕ) / (S_den : ℝ)) ∧
    (st.ll2 : ℝ) / (D_scale : ℝ) ≤ J 2 ((5 * st.a : ℕ) / (S_den : ℝ)) ∧
    (st.ll3 : ℝ) / (D_scale : ℝ) ≤ J 3 ((5 * st.a : ℕ) / (S_den : ℝ)) ∧
    (st.ll4 : ℝ) / (D_scale : ℝ) ≤ J 4 ((5 * st.a : ℕ) / (S_den : ℝ)) ∧
    J 1 ((5 * st.a : ℕ) / (S_den : ℝ)) ≤ (st.ul1 : ℝ) / (D_scale : ℝ) ∧
    J 2 ((5 * st.a : ℕ) / (S_den : ℝ)) ≤ (st.ul2 : ℝ) / (D_scale : ℝ) ∧
    J 3 ((5 * st.a : ℕ) / (S_den : ℝ)) ≤ (st.ul3 : ℝ) / (D_scale : ℝ) ∧
    (∀ s : ℝ, (4500 : ℝ) / (S_den : ℝ) < s → s ≤ (st.a : ℝ) / (S_den : ℝ) →
      (6 * J 5 (6 * s)) ^ 4 < (5 * J 4 (5 * s)) ^ 5) ∧
    (st.done = true → elast 4 (5 * ((st.a : ℝ) / (S_den : ℝ))) ≤ 120 / 100)

private lemma inv5_init : Inv5 init5 := by
  intro _
  refine ⟨by decide,
    by simpa [init5] using init_upper_sound 1 6 1000,
    by simpa [init5, Nat.factorial] using init_upper_sound 2 6 1000,
    by simpa [init5, Nat.factorial] using init_upper_sound 3 6 1000,
    by simpa [init5, Nat.factorial] using init_upper_sound 4 6 1000,
    by simpa [init5, Nat.factorial] using init_upper_sound 5 6 1000,
    by simpa [init5] using init_lower_sound 1 5 1000,
    by simpa [init5, Nat.factorial] using init_lower_sound 2 5 1000,
    by simpa [init5, Nat.factorial] using init_lower_sound 3 5 1000,
    by simpa [init5, Nat.factorial] using init_lower_sound 4 5 1000,
    by simpa [init5] using init_upper_sound 1 5 1000,
    by simpa [init5, Nat.factorial] using init_upper_sound 2 5 1000,
    by simpa [init5, Nat.factorial] using init_upper_sound 3 5 1000, ?_, ?_⟩
  · intro s hs1 hs2
    have hS : (0 : ℝ) < S_den := by unfold S_den; positivity
    have : (4500 : ℝ) / (S_den : ℝ) < (1000 : ℝ) / (S_den : ℝ) := hs1.trans_le hs2
    rw [div_lt_div_iff_of_pos_right hS] at this
    linarith
  · intro h; simp [init5] at h

private lemma inv5_step (st : St5) (h : Inv5 st) : Inv5 (step5 st) := by
  rcases st with ⟨a, uh1, uh2, uh3, uh4, uh5, ll1, ll2, ll3, ll4, ul1, ul2, ul3, ok, done⟩
  intro hok'
  dsimp only [step5] at hok' ⊢
  by_cases hstop : (!ok || done) = true
  · rw [if_pos hstop] at hok' ⊢
    exact h hok'
  · rw [if_neg hstop] at hok' ⊢
    have hok : ok = true := by cases ok <;> simp at hstop ⊢
    obtain ⟨ha0, hu1, hu2, hu3, hu4, hu5, hl1, hl2, hl3, hl4, hul1, hul2, hul3, hcov, _⟩ := h hok
    dsimp only at ha0 hu1 hu2 hu3 hu4 hu5 hl1 hl2 hl3 hl4 hul1 hul2 hul3 hcov hok'
    let da := a / 160
    let a2 := a + da
    let uh1' := uh1 + ceilDiv (6 * da * D_scale) (S_den + 6 * a)
    let uh2' := uh2 + ceilDiv (12 * da * uh1') (2 * S_den + 6 * a)
    let uh3' := uh3 + ceilDiv (18 * da * uh2') (3 * S_den + 6 * a)
    let uh4' := uh4 + ceilDiv (24 * da * uh3') (4 * S_den + 6 * a)
    let uh5' := uh5 + ceilDiv (30 * da * uh4') (5 * S_den + 6 * a)
    let ll4' := ll4 + (20 * da * ll3) / (4 * S_den + 5 * a2)
    let ll3' := ll3 + (15 * da * ll2) / (3 * S_den + 5 * a2)
    let ll2' := ll2 + (10 * da * ll1) / (2 * S_den + 5 * a2)
    let ll1' := ll1 + (5 * da * D_scale) / (S_den + 5 * a2)
    let ul1' := ul1 + ceilDiv (5 * da * D_scale) (S_den + 5 * a)
    let ul2' := ul2 + ceilDiv (10 * da * ul1') (2 * S_den + 5 * a)
    let ul3' := ul3 + ceilDiv (15 * da * ul2') (3 * S_den + 5 * a)
    have ha2_pos : 0 < a2 := by dsimp [a2]; omega
    have h0 : J 0 ((6 * (a + da) : ℕ) / (S_den : ℝ)) ≤ (D_scale : ℝ) / (D_scale : ℝ) := by
      rw [J_zero _ (by positivity), div_self (by unfold D_scale; positivity)]
    have h0l : (D_scale : ℝ) / (D_scale : ℝ) ≤ J 0 ((5 * a : ℕ) / (S_den : ℝ)) := by
      rw [J_zero _ (by positivity), div_self (by unfold D_scale; positivity)]
    have h0ul : J 0 ((5 * (a + da) : ℕ) / (S_den : ℝ)) ≤ (D_scale : ℝ) / (D_scale : ℝ) := by
      rw [J_zero _ (by positivity), div_self (by unfold D_scale; positivity)]
    have hu1' : J 1 ((6 * a2 : ℕ) / (S_den : ℝ)) ≤ (uh1' : ℝ) / (D_scale : ℝ) := by
      simpa only [a2, uh1', one_mul] using step_upper_sound 1 6 a da uh1 D_scale le_rfl (by omega) hu1 h0
    have hu2' : J 2 ((6 * a2 : ℕ) / (S_den : ℝ)) ≤ (uh2' : ℝ) / (D_scale : ℝ) := by
      simpa only [a2, uh2', show 2 * 6 = 12 by rfl] using step_upper_sound 2 6 a da uh2 uh1' (by omega) (by omega) hu2 hu1'
    have hu3' : J 3 ((6 * a2 : ℕ) / (S_den : ℝ)) ≤ (uh3' : ℝ) / (D_scale : ℝ) := by
      simpa only [a2, uh3', show 3 * 6 = 18 by rfl] using step_upper_sound 3 6 a da uh3 uh2' (by omega) (by omega) hu3 hu2'
    have hu4' : J 4 ((6 * a2 : ℕ) / (S_den : ℝ)) ≤ (uh4' : ℝ) / (D_scale : ℝ) := by
      simpa only [a2, uh4', show 4 * 6 = 24 by rfl] using step_upper_sound 4 6 a da uh4 uh3' (by omega) (by omega) hu4 hu3'
    have hu5' : J 5 ((6 * a2 : ℕ) / (S_den : ℝ)) ≤ (uh5' : ℝ) / (D_scale : ℝ) := by
      simpa only [a2, uh5', show 5 * 6 = 30 by rfl] using step_upper_sound 5 6 a da uh5 uh4' (by omega) (by omega) hu5 hu4'
    have hl4' : (ll4' : ℝ) / (D_scale : ℝ) ≤ J 4 ((5 * a2 : ℕ) / (S_den : ℝ)) := by
      simpa only [a2, ll4', show 4 * 5 = 20 by rfl] using step_lower_sound 4 5 a da ll4 ll3 (by omega) (by omega) hl4 hl3
    have hl3' : (ll3' : ℝ) / (D_scale : ℝ) ≤ J 3 ((5 * a2 : ℕ) / (S_den : ℝ)) := by
      simpa only [a2, ll3', show 3 * 5 = 15 by rfl] using step_lower_sound 3 5 a da ll3 ll2 (by omega) (by omega) hl3 hl2
    have hl2' : (ll2' : ℝ) / (D_scale : ℝ) ≤ J 2 ((5 * a2 : ℕ) / (S_den : ℝ)) := by
      simpa only [a2, ll2', show 2 * 5 = 10 by rfl] using step_lower_sound 2 5 a da ll2 ll1 (by omega) (by omega) hl2 hl1
    have hl1' : (ll1' : ℝ) / (D_scale : ℝ) ≤ J 1 ((5 * a2 : ℕ) / (S_den : ℝ)) := by
      simpa only [a2, ll1', one_mul] using step_lower_sound 1 5 a da ll1 D_scale le_rfl (by omega) hl1 h0l
    have hul1' : J 1 ((5 * a2 : ℕ) / (S_den : ℝ)) ≤ (ul1' : ℝ) / (D_scale : ℝ) := by
      simpa only [a2, ul1', one_mul] using step_upper_sound 1 5 a da ul1 D_scale le_rfl (by omega) hul1 h0ul
    have hul2' : J 2 ((5 * a2 : ℕ) / (S_den : ℝ)) ≤ (ul2' : ℝ) / (D_scale : ℝ) := by
      simpa only [a2, ul2', show 2 * 5 = 10 by rfl] using step_upper_sound 2 5 a da ul2 ul1' (by omega) (by omega) hul2 hul1'
    have hul3' : J 3 ((5 * a2 : ℕ) / (S_den : ℝ)) ≤ (ul3' : ℝ) / (D_scale : ℝ) := by
      simpa only [a2, ul3', show 3 * 5 = 15 by rfl] using step_upper_sound 3 5 a da ul3 ul2' (by omega) (by omega) hul3 hul2'
    refine ⟨ha2_pos, hu1', hu2', hu3', hu4', hu5', hl1', hl2', hl3', hl4', hul1', hul2', hul3', ?_, ?_⟩
    · intro s hs1 hs2
      dsimp only at hs2
      by_cases hsa : s ≤ (a : ℝ) / (S_den : ℝ)
      · exact hcov s hs1 hsa
      · push Not at hsa
        have ha2_gt : a + a / 160 > 4500 := by
          have hS : (0 : ℝ) < S_den := by unfold S_den; positivity
          have : (4500 : ℝ) / (S_den : ℝ) < ((a + a / 160 : ℕ) : ℝ) / (S_den : ℝ) := hs1.trans_le hs2
          rw [div_lt_div_iff_of_pos_right hS] at this
          exact_mod_cast this
        simp only [ha2_gt, ↓reduceIte, decide_eq_true_eq] at hok'
        have hlt := interval_pow_lt_of_nat (k := 4) hsa.le hs2 hu5' hl4 hok'
        norm_num at hlt; exact hlt
    · intro hdone
      dsimp only at hdone
      simp only [decide_eq_true_eq] at hdone
      have hel := elast_le_of_nat (k := 4) (n := 5) (pNum := 120) (by omega) (by omega) ha2_pos hul3' hl4' hdone
      simpa only [Nat.cast_ofNat] using hel

private lemma dim5_lt {s : ℝ} (hs : 0 < s) :
    (6 * J 5 (6 * s)) ^ 4 < (5 * J 4 (5 * s)) ^ 5 := by
  have hpkg : ∃ aEnd : ℕ, 0 < aEnd ∧
      (∀ t : ℝ, (4500 : ℝ) / (S_den : ℝ) < t → t ≤ (aEnd : ℝ) / (S_den : ℝ) →
        (6 * J 5 (6 * t)) ^ 4 < (5 * J 4 (5 * t)) ^ 5) ∧
      elast 4 (5 * ((aEnd : ℝ) / (S_den : ℝ))) ≤ 120 / 100 := by
    have hinv := iterPow_preserves inv5_step 10 _ (iterPow_preserves inv5_step 9 init5 inv5_init) cert5_dec.1
    exact ⟨run5.a, hinv.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2 cert5_dec.2⟩
  obtain ⟨aEnd, ha0, hcov, hel_end⟩ := hpkg
  by_cases hs1 : s ≤ (4500 : ℝ) / (S_den : ℝ)
  · have hsm := small_s_bound 4 hs hs1 (by unfold S_den; norm_num [Nat.factorial])
    norm_num at hsm; exact hsm
  · push Not at hs1
    by_cases hs2 : s ≤ (aEnd : ℝ) / (S_den : ℝ)
    · exact hcov s hs1 hs2
    · push Not at hs2
      have hS : (0 : ℝ) < S_den := by unfold S_den; positivity
      have haR : (0 : ℝ) < (aEnd : ℝ) := by exact_mod_cast ha0
      have hel : elast 4 (5 * s) ≤ 120 / 100 :=
        (elast_antitone 4 (by omega) (show (0 : ℝ) < 5 * ((aEnd : ℝ) / (S_den : ℝ)) by positivity)
          (show (0 : ℝ) < 5 * s by positivity) (by linarith)).trans hel_end
      have hstrict : ((((4 : ℕ) : ℝ) + 2) / (((4 : ℕ) : ℝ) + 1)) ^ 4 / (((4 : ℕ) : ℝ) + 1) |> fun x =>
          x ^ 2 * (2 * π * ((120 / 100 : ℝ) + 1 / 4)) < exp (2 * (120 / 100 : ℝ) / (((4 : ℕ) : ℝ) + 1)) := by
        have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * (120 / 100 : ℝ) / (((4 : ℕ) : ℝ) + 1) by norm_num) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at hexp ⊢
        linarith [Real.pi_lt_d4]
      have hcut := large_s_cutoff (k := 4) (by omega) (pCrit := 120 / 100) (by norm_num) (by norm_num)
        hstrict hs (by rw [show ((4 : ℕ) : ℝ) + 1 = 5 by norm_num]; exact hel)
      norm_num at hcut; exact hcut

end

end OMA.Proof_arxiv_2306_09268_R2_H1

open MeasureTheory Real Set OMA.Proof_arxiv_2306_09268_R2_H1 in
theorem OMA.solution : OMA.R_arxiv_2306_09268_R2.H1 := by
  unfold OMA.R_arxiv_2306_09268_R2.H1
  intro r hr
  dsimp only
  set s : ℝ := exp r - 1
  have hs : 0 < s := sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)
  have hC : ∀ k : ℕ, (k.factorial : ℝ) *
      (∫ x in (fun y : Fin k → ℝ =>
          (fun _ => 1 / ((k : ℝ) + 1)) + (1 - exp (-r)) • (y - (fun _ => 1 / ((k : ℝ) + 1)))) ''
        {y | (∀ i, 0 ≤ y i) ∧ (∑ i, y i) ≤ 1},
        (volume {z : Fin k → ℝ | ∀ w : Fin k → ℝ, ((∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ 1) →
          (∑ i, z i * (w - x) i) ≤ 1}).toReal) =
      ((k : ℝ) + 1) * J k (((k : ℝ) + 1) * s) := fun k => C_eq_J hr k
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [hC k]
    exact mul_pos (by positivity) (J_pos k (by positivity))
  · rw [hC 1]
    simp only [Nat.cast_one]
    rw [J_one (((1 : ℝ) + 1) * s) (by positivity)]
    congr 1
    · norm_num
    · congr 1; dsimp [s]; ring
  · intro k hk
    rw [hC (k + 1), hC k]
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 := by push_cast; ring
    rw [hcast]
    constructor
    · intro hlt
      have hpos1 : 0 < ((((k : ℝ) + 1) + 1) * J (k + 1) ((((k : ℝ) + 1) + 1) * s)) ^ k :=
        pow_pos (mul_pos (by positivity) (J_pos (k + 1) (by positivity))) k
      have hpos2 : 0 < (((k : ℝ) + 1) * J k (((k : ℝ) + 1) * s)) ^ (k + 1) :=
        pow_pos (mul_pos (by positivity) (J_pos k (by positivity))) (k + 1)
      have hpow_lt : ((((k : ℝ) + 1) + 1) * J (k + 1) ((((k : ℝ) + 1) + 1) * s)) ^ k <
          (((k : ℝ) + 1) * J k (((k : ℝ) + 1) * s)) ^ (k + 1) := by
        have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hk_cases with rfl | rfl | rfl | rfl
        · norm_num; exact dim2_lt hs
        · norm_num; exact dim3_lt hs
        · norm_num; exact dim4_lt hs
        · norm_num; exact dim5_lt hs
      have hlog := Real.log_lt_log hpos1 hpow_lt
      rw [Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog
      linarith
    · intro _
      exact high_dim_bound hk hs
