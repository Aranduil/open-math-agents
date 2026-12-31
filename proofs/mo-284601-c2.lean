import OMAStatements.S_mo_284601_c2

namespace OMA.Proof_mo_284601_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_284601_c2
open scoped RealInnerProductSpace ComplexConjugate ENNReal

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

lemma charFun_add_measure' (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (t : E) :
    charFun (μ + ν) t = charFun μ t + charFun ν t := by
  simp only [charFun_eq_integral_innerProbChar]
  exact integral_add_measure ((BoundedContinuousFunction.innerProbChar t).integrable μ)
    ((BoundedContinuousFunction.innerProbChar t).integrable ν)

omit [BorelSpace E] in
lemma charFun_smul_measure' (μ : Measure E) (r : ℝ≥0∞) (t : E) :
    charFun (r • μ) t = (r.toReal : ℂ) * charFun μ t := by
  simp only [charFun_apply, integral_smul_measure, Complex.real_smul]

lemma charFun_map_neg' (μ : Measure E) (t : E) :
    charFun (μ.map (fun x => -x)) t = charFun μ (-t) := by
  have h := charFun_map_smul (μ := μ) (-1 : ℝ) t
  simpa using h

omit [BorelSpace E] in
lemma inner_smul_integral (ν : Measure E) (r : ℝ) (w : E) :
    ν[fun x => ⟪r • w, x⟫] = r * ν[fun x => ⟪w, x⟫] := by
  simp only [real_inner_smul_left]
  exact integral_const_mul r _

lemma charFun_gauss (ν : Measure E) [IsGaussian ν] (w : E) :
    charFun ν w = Complex.exp (((∫ x, ⟪w, x⟫ ∂ν : ℝ) : ℂ) * Complex.I -
      ((Var[fun x => ⟪w, x⟫; ν] : ℝ) : ℂ) / 2) := by
  rw [IsGaussian.charFun_eq, integral_complex_ofReal]

lemma re_charFun_gauss (ν : Measure E) [IsGaussian ν] (w : E) :
    (charFun ν w).re = Real.exp (-(Var[fun x => ⟪w, x⟫; ν] / 2)) *
      Real.cos (∫ x, ⟪w, x⟫ ∂ν) := by
  rw [charFun_gauss, Complex.exp_re]
  congr 2
  · simp
  · simp

variable [CompleteSpace E] [SecondCountableTopology E]

/-- A Gaussian measure `ν` with `ν + (-)_* ν = 2 κ`, for a centred Gaussian `κ`, is `κ`. -/
lemma eq_of_add_map_neg {ν κ : Measure E} [IsGaussian ν] [IsGaussian κ]
    (hκ : ∀ w : E, ∫ x, ⟪w, x⟫ ∂κ = 0)
    (h : ν + ν.map (fun x => -x) = (2 : ℝ≥0∞) • κ) : ν = κ := by
  have hκcf : ∀ w, charFun κ w = ((Real.exp (-(Var[fun x => ⟪w, x⟫; κ] / 2)) : ℝ) : ℂ) := by
    intro w
    rw [charFun_gauss, hκ w]
    push_cast
    ring_nf
  have hre : ∀ w, (charFun ν w).re = Real.exp (-(Var[fun x => ⟪w, x⟫; κ] / 2)) := by
    intro w
    have h1 := congrArg (fun m => charFun m w) h
    rw [charFun_add_measure', charFun_map_neg', charFun_neg, charFun_smul_measure',
      Complex.add_conj, hκcf w] at h1
    rw [← Complex.ofReal_mul] at h1
    have h2 := Complex.ofReal_injective h1
    rw [ENNReal.toReal_ofNat] at h2
    linarith
  have hm : ∀ w, ∫ x, ⟪w, x⟫ ∂ν = 0 := by
    intro w
    by_contra hne
    set m := ∫ x, ⟪w, x⟫ ∂ν with hm_def
    have hm' : ∫ x, ⟪(Real.pi / m) • w, x⟫ ∂ν = Real.pi := by
      have := inner_smul_integral ν (Real.pi / m) w
      simp only at this
      rw [this, ← hm_def]
      field_simp
    have h3 := hre ((Real.pi / m) • w)
    rw [re_charFun_gauss, hm', Real.cos_pi] at h3
    have h4 := Real.exp_pos (-(Var[fun x => ⟪(Real.pi / m) • w, x⟫; κ] / 2))
    have h5 := Real.exp_pos (-(Var[fun x => ⟪(Real.pi / m) • w, x⟫; ν] / 2))
    nlinarith
  refine Measure.ext_of_charFun (funext fun w => ?_)
  have h3 := hre w
  rw [re_charFun_gauss, hm w, Real.cos_zero, mul_one] at h3
  rw [hκcf w, charFun_gauss, hm w]
  have h6 : Var[fun x => ⟪w, x⟫; ν] = Var[fun x => ⟪w, x⟫; κ] := by
    have := Real.exp_injective h3
    linarith
  rw [h6]
  push_cast
  ring_nf

end General

end OMA.Proof_mo_284601_c2

namespace OMA.Proof_mo_284601_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_284601_c2
open scoped RealInnerProductSpace ComplexConjugate ENNReal

section Mu

variable {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}

lemma coord_eq_inner (i : Fin d) :
    (fun x : EuclideanSpace ℝ (Fin d) => x i) =
      fun x => ⟪EuclideanSpace.basisFun (Fin d) ℝ i, x⟫ := by
  ext x; simp [PiLp.inner_apply]

lemma mu_center (w : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ⟪w, x⟫ ∂(multivariateGaussian 0 H) = 0 := by
  have h := (innerSL ℝ w).integral_comp_comm
    (IsGaussian.integrable_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H))
  simp only [innerSL_apply_apply, id_eq] at h
  rw [h]
  simp

lemma mu_coord_mean (i : Fin d) :
    ∫ x, x i ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H) = 0 := by
  have := mu_center (H := H) (EuclideanSpace.basisFun (Fin d) ℝ i)
  rw [← this]
  congr 1
  exact coord_eq_inner i

lemma mu_memLp_coord (i : Fin d) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) => x i) 2
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H) := by
  have := IsGaussian.memLp_dual (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H)
    (EuclideanSpace.proj i) 2 (by simp)
  simpa using this

lemma mu_integrable_coord_mul (i j : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => x i * x j)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H) :=
  (mu_memLp_coord i).integrable_mul (mu_memLp_coord j)

lemma mu_coord_mul (hH : H.PosSemidef) (i j : Fin d) :
    ∫ x, x i * x j ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H) = H i j := by
  have h := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin d))) hH i j
  rw [covariance_eq_sub (mu_memLp_coord i) (mu_memLp_coord j), mu_coord_mean, mu_coord_mean]
    at h
  simpa using h

lemma mu_map_neg (hH : H.PosSemidef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).map (fun x => -x) =
      multivariateGaussian 0 H := by
  refine Measure.ext_of_charFun (funext fun w => ?_)
  rw [charFun_map_neg', charFun_multivariateGaussian hH, charFun_multivariateGaussian hH]
  simp [Matrix.mulVec_neg]

lemma mu_smul_center (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ⟪w, x⟫ ∂((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).map
      (fun x => c • x)) = 0 := by
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [inner_smul_right]
  rw [integral_const_mul, mu_center, mul_zero]

instance mu_smul_gaussian (c : ℝ) :
    IsGaussian ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).map
      (fun x => c • x)) := by
  have : (fun x : EuclideanSpace ℝ (Fin d) => c • x) =
      ⇑(c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
    ext x; simp
  rw [this]
  infer_instance

end Mu

section Measures

variable {α : Type*} [MeasurableSpace α]

lemma meas_add_left_cancel {a b b' : Measure α} [IsFiniteMeasure a] (h : a + b = a + b') :
    b = b' := by
  ext s hs
  have := congrArg (fun m : Measure α => m s) h
  simp only [Measure.add_apply] at this
  exact (ENNReal.add_right_inj (measure_ne_top a s)).1 this

end Measures

end OMA.Proof_mo_284601_c2

namespace OMA.Proof_mo_284601_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_284601_c2
open scoped RealInnerProductSpace ComplexConjugate ENNReal

section CoreB

variable {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}


lemma withDensity_map_neg_of {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hneg : μ.map (fun x => -x) = μ) {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity g).map (fun x => -x) = μ.withDensity (fun x => g (-x)) := by
  ext A hA
  rw [Measure.map_apply measurable_neg hA, withDensity_apply _ (measurable_neg hA),
    withDensity_apply _ hA]
  conv_rhs => rw [← hneg]
  rw [setLIntegral_map (f := fun a => g (-a)) hA (hg.comp measurable_neg) measurable_neg]
  simp

lemma fin_withDensity (q : EuclideanSpace ℝ (Fin d) → ℝ) (hq : Measurable q)
    (hb : ∀ x, 0 ≤ q x ∧ q x ≤ 1) :
    IsFiniteMeasure ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).withDensity (fun x =>
        ENNReal.ofReal (q x))) := by
  refine isFiniteMeasure_withDensity_ofReal ?_
  refine (Integrable.of_bound hq.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)).2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hb x]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {c : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ}

omit [IsProbabilityMeasure P] in
lemma split_P (hYm : Measurable Y) (hc : 0 < c) (hYc : ∀ᵐ ω ∂P, |Y ω| = c) :
    P = P.restrict {ω | Y ω = c} + P.restrict {ω | Y ω = -c} := by
  have hdisj : Disjoint {ω | Y ω = c} {ω | Y ω = -c} := by
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    change Y ω = c at h1
    change Y ω = -c at h2
    linarith
  have hmeas : MeasurableSet {ω | Y ω = -c} := hYm (measurableSet_singleton (-c))
  rw [← Measure.restrict_union hdisj hmeas]
  refine (Measure.restrict_eq_self_of_ae_mem ?_).symm
  filter_upwards [hYc] with ω h
  rcases (abs_eq hc.le).1 h with h' | h'
  · exact Or.inl h'
  · exact Or.inr h'

lemma law_plus (hXm : Measurable X) (hp : Measurable p)
    (hp01 : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (hpA : ∀ A, MeasurableSet A → P.real (X ⁻¹' A ∩ {ω | Y ω = c}) = ∫ x in A, p x
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H)) :
    (P.restrict {ω | Y ω = c}).map X = (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        H).withDensity (fun x => ENNReal.ofReal (p x)) := by
  ext A hA
  rw [Measure.map_apply hXm hA, Measure.restrict_apply (hXm hA), withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal, ← hpA A hA, ofReal_measureReal]
  · refine Integrable.of_bound hp.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hp01 x]
  · exact ae_of_all _ fun x => (hp01 x).1

lemma mu_split (hp : Measurable p) (hp01 : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H) = (multivariateGaussian (0 :
        EuclideanSpace ℝ (Fin d)) H).withDensity (fun x => ENNReal.ofReal (p x)) +
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).withDensity (fun x => ENNReal.ofReal
          (1 - p x)) := by
  rw [← withDensity_add_left hp.ennreal_ofReal (fun x => ENNReal.ofReal (1 - p x))]
  have : (fun x => ENNReal.ofReal (p x)) + (fun x => ENNReal.ofReal (1 - p x)) = 1 := by
    funext x
    simp only [Pi.add_apply, Pi.one_apply]
    rw [← ENNReal.ofReal_add (hp01 x).1 (by linarith [(hp01 x).2])]
    simp
  rw [this, withDensity_one]

lemma law_minus (hXm : Measurable X) (hXl : P.map X = (multivariateGaussian (0 : EuclideanSpace ℝ
    (Fin d)) H)) (hYm : Measurable Y) (hc : 0 < c)
    (hYc : ∀ᵐ ω ∂P, |Y ω| = c) (hp : Measurable p) (hp01 : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (hpA : ∀ A, MeasurableSet A → P.real (X ⁻¹' A ∩ {ω | Y ω = c}) = ∫ x in A, p x
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H)) :
    (P.restrict {ω | Y ω = -c}).map X = (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        H).withDensity (fun x => ENNReal.ofReal (1 - p x)) := by
  have h1 : P.map X = (P.restrict {ω | Y ω = c}).map X + (P.restrict {ω | Y ω = -c}).map X := by
    conv_lhs => rw [split_P hYm hc hYc]
    rw [Measure.map_add _ _ hXm]
  rw [hXl, law_plus hXm hp hp01 hpA] at h1
  have h3 := h1.symm.trans (mu_split hp hp01)
  have := fin_withDensity (H := H) p hp hp01
  exact meas_add_left_cancel h3

lemma law_eta (hXm : Measurable X) (hXl : P.map X = (multivariateGaussian (0 : EuclideanSpace ℝ
    (Fin d)) H)) (hYm : Measurable Y) (hc : 0 < c)
    (hYc : ∀ᵐ ω ∂P, |Y ω| = c) (hp : Measurable p) (hp01 : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (hpA : ∀ A, MeasurableSet A → P.real (X ⁻¹' A ∩ {ω | Y ω = c}) = ∫ x in A, p x
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H)) :
    P.map (fun ω => Y ω • X ω) =
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).withDensity (fun x => ENNReal.ofReal
          (p x)) +
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).withDensity (fun x =>
            ENNReal.ofReal (1 - p x))).map (fun x => -x)).map
          (fun x => c • x) := by
  have hη : Measurable (fun ω => Y ω • X ω) := hYm.smul hXm
  have hS1 : MeasurableSet {ω | Y ω = c} := hYm (measurableSet_singleton c)
  have hS2 : MeasurableSet {ω | Y ω = -c} := hYm (measurableSet_singleton (-c))
  conv_lhs => rw [split_P hYm hc hYc]
  rw [Measure.map_add _ _ hη, Measure.map_add _ _ (measurable_const_smul c),
    Measure.map_map (measurable_const_smul c) measurable_neg]
  congr 1
  · rw [← law_plus hXm hp hp01 hpA, Measure.map_map (measurable_const_smul c) hXm]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem hS1] with ω h
    change Y ω = c at h
    simp [h]
  · rw [← law_minus hXm hXl hYm hc hYc hp hp01 hpA, Measure.map_map _ hXm]
    · refine Measure.map_congr ?_
      filter_upwards [ae_restrict_mem hS2] with ω h
      change Y ω = -c at h
      simp [h]
    · exact (measurable_const_smul c).comp measurable_neg

lemma rho_sym (hH : H.PosSemidef) (hp : Measurable p) (hp01 : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).withDensity (fun x => ENNReal.ofReal
        (p x)) +
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).withDensity (fun x =>
            ENNReal.ofReal (1 - p x))).map (fun x => -x)) +
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).withDensity (fun x => ENNReal.ofReal
          (p x)) +
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).withDensity (fun x =>
            ENNReal.ofReal (1 - p x))).map (fun x => -x)).map
          (fun x => -x) = (2 : ℝ≥0∞) • (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H) := by
  have hn := mu_map_neg hH
  have hs := mu_split (H := H) hp hp01
  rw [Measure.map_add _ _ measurable_neg, Measure.map_map measurable_neg measurable_neg]
  have hid : (fun x : EuclideanSpace ℝ (Fin d) => -x) ∘ (fun x => -x) = id := by
    funext x; simp
  rw [hid, Measure.map_id]
  have h2 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).map (fun x => -x) =
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).withDensity (fun x => ENNReal.ofReal
          (p x))).map (fun x => -x) +
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).withDensity (fun x =>
            ENNReal.ofReal (1 - p x))).map (fun x => -x) := by
    conv_lhs => rw [hs]
    rw [Measure.map_add _ _ measurable_neg]
  calc _ = ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).withDensity (fun x =>
      ENNReal.ofReal (p x)) +
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).withDensity (fun x =>
              ENNReal.ofReal (1 - p x))) +
        (((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).withDensity (fun x =>
            ENNReal.ofReal (p x))).map (fun x => -x) +
          ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).withDensity (fun x =>
              ENNReal.ofReal (1 - p x))).map (fun x => -x)) := by abel
    _ = (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H) + (multivariateGaussian (0 :
        EuclideanSpace ℝ (Fin d)) H).map (fun x => -x) := by rw [← hs, ← h2]
    _ = (2 : ℝ≥0∞) • (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H) := by rw [hn, two_smul]

lemma cov_formula (hXm : Measurable X) (hXl : P.map X = (multivariateGaussian (0 : EuclideanSpace ℝ
    (Fin d)) H)) (hYm : Measurable Y) (hc : 0 < c)
    (hYc : ∀ᵐ ω ∂P, |Y ω| = c) (hp : Measurable p) (hp01 : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (hpA : ∀ A, MeasurableSet A → P.real (X ⁻¹' A ∩ {ω | Y ω = c}) = ∫ x in A, p x
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H))
    (i j : Fin d) :
    covariance (fun ω => (Y ω • X ω) i) (fun ω => X ω j) P =
      c * ∫ x, (2 * p x - 1) * (x i * x j) ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H)
          := by
  have hS1 : MeasurableSet {ω | Y ω = c} := hYm (measurableSet_singleton c)
  have hS2 : MeasurableSet {ω | Y ω = -c} := hYm (measurableSet_singleton (-c))
  have hgi : Integrable (fun x : EuclideanSpace ℝ (Fin d) => x i * x j) (multivariateGaussian (0 :
      EuclideanSpace ℝ (Fin d)) H) :=
    mu_integrable_coord_mul i j
  have hgP : Integrable (fun ω => X ω i * X ω j) P := by
    rw [← hXl] at hgi
    exact (integrable_map_measure hgi.1 hXm.aemeasurable).1 hgi
  have hXjP : Integrable (fun ω => X ω j) P := by
    have h := (mu_memLp_coord (H := H) j).integrable one_le_two
    rw [← hXl] at h
    exact (integrable_map_measure h.1 hXm.aemeasurable).1 h
  have hmeanj : ∫ ω, X ω j ∂P = 0 := by
    have h := integral_map (μ := P) hXm.aemeasurable
      (f := fun y : EuclideanSpace ℝ (Fin d) => y j) (Measurable.aestronglyMeasurable (by fun_prop))
    rw [hXl, mu_coord_mean] at h
    exact h.symm
  have hF : Integrable (fun ω => Y ω * (X ω i * X ω j)) P := by
    refine hgP.bdd_mul (c := c) hYm.aestronglyMeasurable ?_
    filter_upwards [hYc] with ω h
    rw [Real.norm_eq_abs, h]
  have hf : Integrable (fun ω => (Y ω • X ω) i) P := by
    have h := (mu_memLp_coord (H := H) i).integrable one_le_two
    rw [← hXl] at h
    have h' := (integrable_map_measure h.1 hXm.aemeasurable).1 h
    refine (h'.bdd_mul (c := c) hYm.aestronglyMeasurable ?_).congr (ae_of_all _ fun ω => ?_)
    · filter_upwards [hYc] with ω h
      rw [Real.norm_eq_abs, h]
    · simp
  unfold covariance
  rw [hmeanj]
  simp only [sub_zero]
  have h1 : ∀ ω, ((Y ω • X ω) i - ∫ ω', (Y ω' • X ω') i ∂P) * X ω j =
      Y ω * (X ω i * X ω j) - (∫ ω', (Y ω' • X ω') i ∂P) * X ω j := by
    intro ω; simp; ring
  simp_rw [h1]
  rw [integral_sub hF (hXjP.const_mul _), integral_const_mul, hmeanj, mul_zero, sub_zero]
  -- split over `Y = c` and `Y = -c`
  have hsplit : ∫ ω, Y ω * (X ω i * X ω j) ∂P =
      ∫ ω, Y ω * (X ω i * X ω j) ∂(P.restrict {ω | Y ω = c}) +
        ∫ ω, Y ω * (X ω i * X ω j) ∂(P.restrict {ω | Y ω = -c}) := by
    conv_lhs => rw [split_P hYm hc hYc]
    exact integral_add_measure hF.restrict hF.restrict
  have hplus : ∫ ω, Y ω * (X ω i * X ω j) ∂(P.restrict {ω | Y ω = c}) =
      c * ∫ x, p x * (x i * x j) ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H) := by
    have e1 : ∫ ω, Y ω * (X ω i * X ω j) ∂(P.restrict {ω | Y ω = c}) =
        ∫ ω, c * (X ω i * X ω j) ∂(P.restrict {ω | Y ω = c}) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hS1] with ω h
      change Y ω = c at h
      rw [h]
    have e2 := integral_map (μ := P.restrict {ω | Y ω = c}) hXm.aemeasurable
      (f := fun y : EuclideanSpace ℝ (Fin d) => y i * y j)
      (Measurable.aestronglyMeasurable (by fun_prop))
    rw [law_plus hXm hp hp01 hpA, integral_withDensity_eq_integral_toReal_smul
      hp.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at e2
    rw [e1, integral_const_mul, ← e2]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [ENNReal.toReal_ofReal (hp01 x).1]
  have hminus : ∫ ω, Y ω * (X ω i * X ω j) ∂(P.restrict {ω | Y ω = -c}) =
      -c * ∫ x, (1 - p x) * (x i * x j) ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H) :=
          by
    have e1 : ∫ ω, Y ω * (X ω i * X ω j) ∂(P.restrict {ω | Y ω = -c}) =
        ∫ ω, -c * (X ω i * X ω j) ∂(P.restrict {ω | Y ω = -c}) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hS2] with ω h
      change Y ω = -c at h
      rw [h]
    have e2 := integral_map (μ := P.restrict {ω | Y ω = -c}) hXm.aemeasurable
      (f := fun y : EuclideanSpace ℝ (Fin d) => y i * y j)
      (Measurable.aestronglyMeasurable (by fun_prop))
    rw [law_minus hXm hXl hYm hc hYc hp hp01 hpA, integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at e2
    rw [e1, integral_const_mul, ← e2]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [ENNReal.toReal_ofReal (by linarith [(hp01 x).2] : (0:ℝ) ≤ 1 - p x)]
  have hpi : Integrable (fun x : EuclideanSpace ℝ (Fin d) => p x * (x i * x j))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H) := by
    refine hgi.bdd_mul (c := 1) hp.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hp01 x]
  rw [hsplit, hplus, hminus]
  have e3 : ∫ x, (2 * p x - 1) * (x i * x j) ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      H) =
      ∫ x, p x * (x i * x j) ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H) - ∫ x, (1 - p
          x) * (x i * x j) ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H) := by
    rw [← integral_sub hpi]
    · congr 1; funext x; ring
    · simp_rw [sub_mul, one_mul]
      exact hgi.sub hpi
  rw [e3]
  ring

end CoreB

end OMA.Proof_mo_284601_c2

namespace OMA.Proof_mo_284601_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_284601_c2
open scoped RealInnerProductSpace ComplexConjugate ENNReal

section CoreB2

variable {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {c : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ}

theorem coreB (hH : H.PosSemidef) (hXm : Measurable X) (hXl : P.map X = (multivariateGaussian (0 :
    EuclideanSpace ℝ (Fin d)) H))
    (hYm : Measurable Y) (hc : 0 < c) (hYc : ∀ᵐ ω ∂P, |Y ω| = c) (hp : Measurable p)
    (hp01 : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (hpA : ∀ A, MeasurableSet A → P.real (X ⁻¹' A ∩ {ω | Y ω = c}) = ∫ x in A, p x
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H)) :
    ((IsGaussian (P.map (fun ω => Y ω • X ω)) ↔ p =ᵐ[(multivariateGaussian (0 : EuclideanSpace ℝ
        (Fin d)) H)] fun x => p (-x)) ∧
      (IsGaussian (P.map (fun ω => Y ω • X ω)) →
        P.map (fun ω => Y ω • X ω) = P.map (fun ω => c • X ω)) ∧
      ((∀ i j, covariance (fun ω => (Y ω • X ω) i) (fun ω => X ω j) P = 0) ↔
        ∀ i j, ∫ x, (2 * p x - 1) * (x i * x j) ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin
            d)) H) = 0)) := by
  have hlaw := law_eta hXm hXl hYm hc hYc hp hp01 hpA
  have hsym := rho_sym hH hp hp01
  have hneg := mu_map_neg hH
  have hqm : Measurable fun x : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (1 - p x) := by
    fun_prop
  have hq_neg := withDensity_map_neg_of hneg hqm
  have hfin := fin_withDensity (H := H) p hp hp01
  have hρ_iff : ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).withDensity (fun x =>
      ENNReal.ofReal (p x)) +
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).withDensity (fun x => ENNReal.ofReal
          (1 - p x))).map (fun x => -x) = (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H)) ↔
      p =ᵐ[(multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H)] fun x => p (-x) := by
    rw [hq_neg]
    constructor
    · intro h
      have h' := meas_add_left_cancel (h.trans (mu_split hp hp01))
      rw [withDensity_eq_iff_of_sigmaFinite (by fun_prop) (by fun_prop)] at h'
      filter_upwards [h'] with x hx
      rw [ENNReal.ofReal_eq_ofReal_iff (by linarith [(hp01 (-x)).2])
        (by linarith [(hp01 x).2])] at hx
      linarith
    · intro h
      have e : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).withDensity (fun x =>
          ENNReal.ofReal (1 - p (-x))) =
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).withDensity (fun x =>
              ENNReal.ofReal (1 - p x)) := by
        refine withDensity_congr_ae ?_
        filter_upwards [h] with x hx
        rw [hx]
      rw [e, ← mu_split hp hp01]
  have hmapc : P.map (fun ω => c • X ω) = (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      H).map (fun x => c • x) := by
    rw [← hXl, Measure.map_map (measurable_const_smul c) hXm]
    rfl
  have hGauss : IsGaussian (P.map (fun ω => Y ω • X ω)) →
      P.map (fun ω => Y ω • X ω) = (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).map (fun
          x => c • x) := by
    intro hG
    refine eq_of_add_map_neg (fun w => mu_smul_center c w) ?_
    rw [hlaw, Measure.map_map measurable_neg (measurable_const_smul c)]
    have hcomm : (fun x : EuclideanSpace ℝ (Fin d) => -x) ∘ (fun x => c • x) =
        (fun x => c • x) ∘ (fun x => -x) := by
      funext x; simp [smul_neg]
    rw [hcomm, ← Measure.map_map (measurable_const_smul c) measurable_neg,
      ← Measure.map_add _ _ (measurable_const_smul c), hsym, Measure.map_smul]
  have hρ_of : P.map (fun ω => Y ω • X ω) = (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      H).map (fun x => c • x) →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).withDensity (fun x => ENNReal.ofReal
          (p x)) +
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H).withDensity (fun x =>
            ENNReal.ofReal (1 - p x))).map (fun x => -x) = (multivariateGaussian (0 :
                EuclideanSpace ℝ (Fin d)) H) := by
    intro h
    rw [hlaw] at h
    have h2 := congrArg (fun m => m.map (fun x => c⁻¹ • x)) h
    rw [Measure.map_map (measurable_const_smul _) (measurable_const_smul _),
      Measure.map_map (measurable_const_smul _) (measurable_const_smul _)] at h2
    have hid : (fun x : EuclideanSpace ℝ (Fin d) => c⁻¹ • x) ∘ (fun x => c • x) = id := by
      funext x; simp [smul_smul, inv_mul_cancel₀ hc.ne']
    rw [hid, Measure.map_id, Measure.map_id] at h2
    exact h2
  refine ⟨⟨fun hG => hρ_iff.1 (hρ_of (hGauss hG)), fun he => ?_⟩,
    fun hG => (hGauss hG).trans hmapc.symm, ?_⟩
  · rw [hlaw, hρ_iff.2 he]
    infer_instance
  · simp only [cov_formula hXm hXl hYm hc hYc hp hp01 hpA]
    constructor
    · intro h i j
      exact (mul_eq_zero.1 (h i j)).resolve_left hc.ne'
    · intro h i j
      rw [h i j, mul_zero]

end CoreB2

end OMA.Proof_mo_284601_c2

namespace OMA.Proof_mo_284601_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_284601_c2
open scoped RealInnerProductSpace ComplexConjugate ENNReal

section CoreA

variable {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}


lemma exists_diag_pos (hH : H.PosSemidef) (hH0 : H ≠ 0) : ∃ j, 0 < H j j := by
  by_contra h
  simp only [not_exists, not_lt] at h
  apply hH0
  refine (hH.trace_eq_zero_iff).1 ?_
  unfold Matrix.trace
  exact Finset.sum_eq_zero fun j _ => le_antisymm (h j) hH.diag_nonneg

lemma fairCoin_zero : fairCoin 0 = Measure.dirac 0 := by
  rw [fairCoin, neg_zero, ← add_smul, ENNReal.add_halves, one_smul]

lemma fairCoin_ae_abs {c : ℝ} (hc0 : 0 ≤ c) : ∀ᵐ y ∂(fairCoin c), |y| = c := by
  have hS : MeasurableSet {y : ℝ | ¬|y| = c} :=
    (measurableSet_eq_fun continuous_abs.measurable measurable_const).compl
  rw [ae_iff, fairCoin, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS]
  simp [abs_of_nonneg hc0]

lemma fairCoin_singleton {c : ℝ} (hc : 0 < c) : fairCoin c {c} = 1 / 2 := by
  have hne : -c ≠ c := by linarith
  rw [fairCoin, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_singleton c),
    Measure.dirac_apply' _ (measurableSet_singleton c)]
  simp [hne]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma covariance_congr_ae {f f' g g' : Ω → ℝ} (hf : f =ᵐ[P] f') (hg : g =ᵐ[P] g') :
    covariance f g P = covariance f' g' P := by
  unfold covariance
  rw [integral_congr_ae hf, integral_congr_ae hg]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with ω h1 h2
  rw [h1, h2]

omit [IsProbabilityMeasure P] in
lemma indep_set (hXm : Measurable X) (hXl : P.map X = (multivariateGaussian (0 : EuclideanSpace ℝ
    (Fin d)) H)) (hind : IndepFun X Y P) (c : ℝ) :
    ∀ A, MeasurableSet A →
      P.real (X ⁻¹' A ∩ {ω | Y ω = c}) = ∫ _x in A, P.real {ω | Y ω = c} ∂(multivariateGaussian (0
          : EuclideanSpace ℝ (Fin d)) H) := by
  intro A hA
  have h := hind.measure_inter_preimage_eq_mul A {c} hA (measurableSet_singleton c)
  rw [setIntegral_const, smul_eq_mul, ← hXl, map_measureReal_apply hXm hA]
  change (P (X ⁻¹' A ∩ Y ⁻¹' {c})).toReal = (P (X ⁻¹' A)).toReal * (P (Y ⁻¹' {c})).toReal
  rw [h, ENNReal.toReal_mul]

lemma law_fairCoin (hYm : Measurable Y) {c : ℝ} (hc : 0 < c) (hYc : ∀ᵐ ω ∂P, |Y ω| = c)
    (hq : P.real {ω | Y ω = c} = 1 / 2) : P.map Y = fairCoin c := by
  have hS1 : MeasurableSet {ω | Y ω = c} := hYm (measurableSet_singleton c)
  have hS2 : MeasurableSet {ω | Y ω = -c} := hYm (measurableSet_singleton (-c))
  have hP1 : P {ω | Y ω = c} = 1 / 2 := by
    rw [← ofReal_measureReal, hq]
    simp
  have hP2 : P {ω | Y ω = -c} = 1 / 2 := by
    have hae : {ω | Y ω = -c} =ᵐ[P] ({ω | Y ω = c}ᶜ : Set Ω) := by
      filter_upwards [hYc] with ω h
      apply propext
      show Y ω = -c ↔ ¬ Y ω = c
      constructor
      · intro h1 h2
        linarith
      · intro h1
        rcases (abs_eq hc.le).1 h with h' | h'
        · exact absurd h' h1
        · exact h'
    rw [measure_congr hae, prob_compl_eq_one_sub hS1, hP1, one_div, ENNReal.one_sub_inv_two]
  conv_lhs => rw [split_P hYm hc hYc]
  rw [Measure.map_add _ _ hYm]
  have e1 : (P.restrict {ω | Y ω = c}).map Y = (P.restrict {ω | Y ω = c}).map (fun _ => c) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem hS1] with ω h
    exact h
  have e2 : (P.restrict {ω | Y ω = -c}).map Y =
      (P.restrict {ω | Y ω = -c}).map (fun _ => -c) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem hS2] with ω h
    exact h
  rw [e1, e2, Measure.map_const, Measure.map_const, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ, hP1, hP2, fairCoin]

lemma sq_const (hH : H.PosSemidef) (hXm : Measurable X) (hXl : P.map X = (multivariateGaussian (0 :
    EuclideanSpace ℝ (Fin d)) H))
    (hYm : Measurable Y) (hind : IndepFun X Y P) (j : Fin d) (hj : 0 < H j j)
    (hG : IsGaussian (P.map (fun ω => Y ω • X ω))) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ᵐ ω ∂P, Y ω ^ 2 = a := by
  set s2 := H j j with hs2
  have hYprob : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hYm.aemeasurable
  have hη : Measurable (fun ω => Y ω • X ω) := hYm.smul hXm
  have hcoord : Measurable (fun x : EuclideanSpace ℝ (Fin d) => x j) := by fun_prop
  have hWm : Measurable (fun ω => Y ω * X ω j) := hYm.mul (hcoord.comp hXm)
  obtain ⟨m, v, hW⟩ : ∃ (m : ℝ) (v : NNReal),
      P.map (fun ω => Y ω * X ω j) = gaussianReal m v := by
    have h := IsGaussian.map_eq_gaussianReal (μ := P.map (fun ω => Y ω • X ω))
      (EuclideanSpace.proj j)
    rw [Measure.map_map (by fun_prop) hη] at h
    refine ⟨_, _, Eq.trans ?_ h⟩
    congr 1
  have hXj : P.map (fun ω => X ω j) = gaussianReal 0 s2.toNNReal := by
    rw [show (fun ω => X ω j) = (fun x : EuclideanSpace ℝ (Fin d) => x j) ∘ X from rfl,
      ← Measure.map_map hcoord hXm, hXl, (measurePreserving_eval_multivariateGaussian hH).map_eq]
    simp [hs2]
  have hjoint : P.map (fun ω => (Y ω, X ω j)) =
      (P.map Y).prod (gaussianReal 0 s2.toNNReal) := by
    have hind' : IndepFun Y (fun ω => X ω j) P := hind.symm.comp measurable_id hcoord
    rw [(indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable
      (show AEMeasurable (fun ω => X ω j) P from (hcoord.comp hXm).aemeasurable)).1 hind', hXj]
  have hcf : ∀ t : ℝ, charFun (P.map (fun ω => Y ω * X ω j)) t =
      ((∫ y, Real.exp (-(s2 * (t * y) ^ 2 / 2)) ∂(P.map Y) : ℝ) : ℂ) := by
    intro t
    rw [charFun_apply_real, integral_map hWm.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    have e1 : ∫ ω, Complex.exp (↑t * ↑(Y ω * X ω j) * Complex.I) ∂P =
        ∫ z, Complex.exp (↑t * ↑(z.1 * z.2) * Complex.I) ∂(P.map (fun ω => (Y ω, X ω j))) := by
      rw [integral_map (show Measurable (fun ω => (Y ω, X ω j)) from
        hYm.prodMk (hcoord.comp hXm)).aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
    rw [e1, hjoint, integral_prod]
    · rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have h := charFun_gaussianReal (μ := 0) (v := s2.toNNReal) (t * y)
      rw [charFun_apply_real] at h
      have e2 : ∫ x, Complex.exp (↑t * ↑(y * x) * Complex.I) ∂(gaussianReal 0 s2.toNNReal) =
          ∫ x, Complex.exp (↑(t * y) * ↑x * Complex.I) ∂(gaussianReal 0 s2.toNNReal) := by
        congr 1
        funext x
        push_cast
        ring_nf
      simp only
      rw [e2, h, Real.coe_toNNReal _ hj.le]
      push_cast
      ring_nf
    · refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
        (ae_of_all _ fun z => ?_)
      rw [Complex.norm_exp]
      simp
  have hE : ∀ t : ℝ, Complex.exp (↑t * ↑m * Complex.I - ↑(v : ℝ) * ↑t ^ 2 / 2) =
      ((∫ y, Real.exp (-(s2 * (t * y) ^ 2 / 2)) ∂(P.map Y) : ℝ) : ℂ) := by
    intro t
    rw [← hcf t, hW, charFun_gaussianReal]
  have hm : m = 0 := by
    by_contra hm0
    set t := Real.pi / (2 * m) with ht
    have htm : t * m = Real.pi / 2 := by
      rw [ht]
      field_simp
    have h := congrArg Complex.im (hE t)
    rw [Complex.exp_im, Complex.ofReal_im] at h
    have hz : (↑t * ↑m * Complex.I - ↑(v : ℝ) * ↑t ^ 2 / 2 : ℂ) =
        ((-((v : ℝ) * t ^ 2 / 2) : ℝ) : ℂ) + ((t * m : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have him : (↑t * ↑m * Complex.I - ↑(v : ℝ) * ↑t ^ 2 / 2 : ℂ).im = Real.pi / 2 := by
      rw [hz, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add,
        htm]
    rw [him, Real.sin_pi_div_two, mul_one] at h
    exact (Real.exp_pos _).ne' h
  subst hm
  have hR : ∀ t : ℝ, ∫ y, Real.exp (-(s2 * (t * y) ^ 2 / 2)) ∂(P.map Y) =
      Real.exp (-((v : ℝ) * t ^ 2 / 2)) := by
    intro t
    have h := hE t
    have h' : Complex.exp (↑t * ↑(0 : ℝ) * Complex.I - ↑(v : ℝ) * ↑t ^ 2 / 2) =
        ((Real.exp (-((v : ℝ) * t ^ 2 / 2)) : ℝ) : ℂ) := by
      push_cast
      ring_nf
    rw [h'] at h
    exact (Complex.ofReal_injective h).symm
  set a := (v : ℝ) / s2 with ha
  have ha0 : 0 ≤ a := div_nonneg v.2 hj.le
  have hI : ∀ k : ℝ, 0 < k → ∫ y, Real.exp (-(k * y ^ 2)) ∂(P.map Y) = Real.exp (-(k * a)) := by
    intro k hk
    have h := hR (Real.sqrt (2 * k / s2))
    have hsq : Real.sqrt (2 * k / s2) ^ 2 = 2 * k / s2 := Real.sq_sqrt (by positivity)
    have e : ∀ y : ℝ, s2 * (Real.sqrt (2 * k / s2) * y) ^ 2 / 2 = k * y ^ 2 := by
      intro y
      rw [mul_pow, hsq]
      field_simp
    simp_rw [e] at h
    rw [h, hsq, ha]
    congr 1
    field_simp
  have hbd : ∀ k : ℝ, 0 ≤ k → Integrable (fun y : ℝ => Real.exp (-(k * y ^ 2))) (P.map Y) := by
    intro k hk
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have := sq_nonneg y
    nlinarith
  have hzero : ∫ y, (Real.exp (-(1 * y ^ 2)) - Real.exp (-(1 * a))) ^ 2 ∂(P.map Y) = 0 := by
    have e : ∀ y : ℝ, (Real.exp (-(1 * y ^ 2)) - Real.exp (-(1 * a))) ^ 2 =
        Real.exp (-(2 * y ^ 2)) - 2 * Real.exp (-(1 * a)) * Real.exp (-(1 * y ^ 2)) +
          Real.exp (-(1 * a)) ^ 2 := by
      intro y
      have : Real.exp (-(2 * y ^ 2)) = Real.exp (-(1 * y ^ 2)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [this]
      ring
    simp_rw [e]
    rw [integral_add (f := fun y => Real.exp (-(2 * y ^ 2)) -
        2 * Real.exp (-(1 * a)) * Real.exp (-(1 * y ^ 2)))
      (g := fun _ => Real.exp (-(1 * a)) ^ 2)
      ((hbd 2 (by norm_num)).sub ((hbd 1 (by norm_num)).const_mul _)) (integrable_const _),
      integral_sub (f := fun y => Real.exp (-(2 * y ^ 2)))
        (g := fun y => 2 * Real.exp (-(1 * a)) * Real.exp (-(1 * y ^ 2)))
        (hbd 2 (by norm_num)) ((hbd 1 (by norm_num)).const_mul _),
      integral_const_mul, integral_const, hI 2 (by norm_num), hI 1 (by norm_num)]
    have : Real.exp (-(2 * a)) = Real.exp (-(1 * a)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [this]
    simp [probReal_univ]
    ring
  have hint2 : Integrable (fun y : ℝ => (Real.exp (-(1 * y ^ 2)) - Real.exp (-(1 * a))) ^ 2)
      (P.map Y) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun y => ?_)
    have h1 := Real.exp_pos (-(1 * y ^ 2))
    have h2 : Real.exp (-(1 * y ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg y])
    have h3 := Real.exp_pos (-(1 * a))
    have h4 : Real.exp (-(1 * a)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hae := (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _) hint2).1 hzero
  have hae2 : ∀ᵐ y ∂(P.map Y), y ^ 2 = a := by
    filter_upwards [hae] with y hy
    simp only [Pi.zero_apply] at hy
    have h1 : Real.exp (-(1 * y ^ 2)) = Real.exp (-(1 * a)) := by
      have := (pow_eq_zero_iff two_ne_zero).1 hy
      linarith
    have := Real.exp_injective h1
    linarith
  exact ⟨a, ha0, ae_of_ae_map hYm.aemeasurable hae2⟩

end CoreA

end OMA.Proof_mo_284601_c2

namespace OMA.Proof_mo_284601_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_284601_c2
open scoped RealInnerProductSpace ComplexConjugate ENNReal

section CoreA2

variable {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}

theorem coreA (hH : H.PosSemidef) (hH0 : H ≠ 0) (hXm : Measurable X) (hXl : P.map X =
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) H))
    (hYm : Measurable Y) (hind : IndepFun X Y P) :
    ((IsGaussian (P.map (fun ω => Y ω • X ω)) ∧
        ∀ i j, covariance (fun ω => (Y ω • X ω) i) (fun ω => X ω j) P = 0) ↔
      ∃ c : ℝ, 0 ≤ c ∧ P.map Y = fairCoin c) := by
  obtain ⟨j, hj⟩ := exists_diag_pos hH hH0
  constructor
  · rintro ⟨hG, hcov⟩
    obtain ⟨a, ha0, hYa⟩ := sq_const hH hXm hXl hYm hind j hj hG
    rcases ha0.lt_or_eq with ha | ha
    · set c := Real.sqrt a with hc_def
      have hc : 0 < c := Real.sqrt_pos.2 ha
      have hYc : ∀ᵐ ω ∂P, |Y ω| = c := by
        filter_upwards [hYa] with ω h
        rw [hc_def, ← h, Real.sqrt_sq_eq_abs]
      have hq01 : 0 ≤ P.real {ω | Y ω = c} ∧ P.real {ω | Y ω = c} ≤ 1 :=
        ⟨measureReal_nonneg, measureReal_le_one⟩
      have hB := coreB (p := fun _ => P.real {ω | Y ω = c}) hH hXm hXl hYm hc hYc
        measurable_const (fun _ => hq01) (indep_set hXm hXl hind c)
      have h3 := hB.2.2.1 hcov j j
      rw [integral_const_mul, mu_coord_mul hH] at h3
      have hq : P.real {ω | Y ω = c} = 1 / 2 := by
        rcases mul_eq_zero.1 h3 with h | h
        · linarith
        · exact absurd h hj.ne'
      exact ⟨c, hc.le, law_fairCoin hYm hc hYc hq⟩
    · refine ⟨0, le_rfl, ?_⟩
      have hY0 : Y =ᵐ[P] fun _ => 0 := by
        filter_upwards [hYa] with ω h
        rw [← ha] at h
        exact (pow_eq_zero_iff two_ne_zero).1 h
      rw [Measure.map_congr hY0, Measure.map_const, measure_univ, one_smul, fairCoin_zero]
  · rintro ⟨c, hc0, hlaw⟩
    rcases hc0.lt_or_eq with hc | hc
    · have hYc : ∀ᵐ ω ∂P, |Y ω| = c := by
        have h := fairCoin_ae_abs hc0
        rw [← hlaw] at h
        exact ae_of_ae_map hYm.aemeasurable h
      have hq : P.real {ω | Y ω = c} = 1 / 2 := by
        have h := map_measureReal_apply hYm (measurableSet_singleton c) (μ := P)
        rw [hlaw] at h
        change P.real (Y ⁻¹' {c}) = 1 / 2
        rw [← h, Measure.real, fairCoin_singleton hc]
        simp
      have hset := indep_set hXm hXl hind c
      rw [hq] at hset
      have hB := coreB (p := fun _ => (1 / 2 : ℝ)) hH hXm hXl hYm hc hYc measurable_const
        (fun _ => by norm_num) hset
      refine ⟨hB.1.2 (Filter.EventuallyEq.rfl), hB.2.2.2 (fun i j => ?_)⟩
      norm_num
    · subst hc
      rw [fairCoin_zero] at hlaw
      have hY0 : ∀ᵐ ω ∂P, Y ω = 0 := by
        have h : ∀ᵐ y ∂(P.map Y), y = 0 := by
          rw [hlaw, ae_dirac_eq]
          exact Filter.eventually_pure.2 rfl
        exact ae_of_ae_map hYm.aemeasurable h
      have hη0 : (fun ω => Y ω • X ω) =ᵐ[P] fun _ => 0 := by
        filter_upwards [hY0] with ω h
        simp [h]
      refine ⟨?_, fun i j => ?_⟩
      · rw [Measure.map_congr hη0, Measure.map_const, measure_univ, one_smul]
        infer_instance
      · have hη0i : (fun ω => (Y ω • X ω) i) =ᵐ[P] fun _ => (0 : ℝ) := by
          filter_upwards [hY0] with ω h
          simp [h]
        rw [covariance_congr_ae hη0i (Filter.EventuallyEq.rfl : (fun ω => X ω j) =ᵐ[P] _)]
        exact covariance_const_left 0

end CoreA2

end OMA.Proof_mo_284601_c2

namespace OMA.Proof_mo_284601_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_284601_c2

instance : IsProbabilityMeasure pairP := by unfold pairP; infer_instance

lemma ae_ne_zero_gaussian : ∀ᵐ x ∂(gaussianReal 0 1), x ≠ 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  refine ae_iff.2 ?_
  simp

lemma ae_fst_ne_zero : ∀ᵐ ω ∂pairP, ω.1 ≠ 0 := by
  have h : ∀ᵐ ω ∂pairP, ω.1 ≠ 0 := by
    have := (Measure.quasiMeasurePreserving_fst (μ := gaussianReal 0 1)
      (ν := gaussianReal 0 1)).ae ae_ne_zero_gaussian
    simpa [pairP] using this
  exact h

lemma measurable_cauchyY : Measurable cauchyY := measurable_snd.div measurable_fst

lemma cauchy_mul_ae : (fun ω => cauchyY ω * ω.1) =ᵐ[pairP] fun ω => ω.2 := by
  filter_upwards [ae_fst_ne_zero] with ω h
  simp [cauchyY, div_mul_cancel₀ _ h]

lemma partC :
    HasLaw (fun ω : ℝ × ℝ => ω.1) (gaussianReal 0 1) pairP ∧
      HasLaw (fun ω => cauchyY ω * ω.1) (gaussianReal 0 1) pairP ∧
      covariance (fun ω => cauchyY ω * ω.1) (fun ω => ω.1) pairP = 0 ∧
      ∀ y : ℝ, pairP (cauchyY ⁻¹' {y}) = 0 := by
  refine ⟨⟨measurable_fst.aemeasurable, ?_⟩, ⟨(measurable_cauchyY.mul measurable_fst).aemeasurable,
    ?_⟩, ?_, ?_⟩
  · simp [pairP]
  · rw [Measure.map_congr cauchy_mul_ae]
    simp [pairP]
  · have h1 : pairP[fun ω => cauchyY ω * ω.1] = pairP[fun ω => ω.2] :=
      integral_congr_ae cauchy_mul_ae
    have h2 : pairP[fun ω => ω.2] = (0:ℝ) := by
      have := integral_fun_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) (fun y : ℝ => y)
      simpa [pairP, integral_id_gaussianReal] using this
    have h3 : pairP[fun ω => ω.1] = (0:ℝ) := by
      have := integral_fun_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) (fun y : ℝ => y)
      simpa [pairP, integral_id_gaussianReal] using this
    unfold covariance
    rw [h1, h2, h3]
    have h4 : ∫ ω, (cauchyY ω * ω.1 - 0) * (ω.1 - 0) ∂pairP = ∫ ω, ω.1 * ω.2 ∂pairP := by
      refine integral_congr_ae ?_
      filter_upwards [cauchy_mul_ae] with ω h
      rw [h]; ring
    rw [h4, pairP, integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x)]
    simp [integral_id_gaussianReal]
  · intro y
    have hm : MeasurableSet (cauchyY ⁻¹' {y}) := measurable_cauchyY (measurableSet_singleton y)
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [pairP, Measure.prod_apply hm]
    have : (fun x => (gaussianReal 0 1) (Prod.mk x ⁻¹' (cauchyY ⁻¹' {y})))
        =ᵐ[gaussianReal 0 1] fun _ => 0 := by
      filter_upwards [ae_ne_zero_gaussian] with x hx
      have hs : Prod.mk x ⁻¹' (cauchyY ⁻¹' {y}) = {y * x} := by
        ext z
        simp [cauchyY, div_eq_iff hx]
      rw [hs]
      exact measure_singleton _
    rw [lintegral_congr_ae this]
    simp

end OMA.Proof_mo_284601_c2

namespace OMA.Proof_mo_284601_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_284601_c2

theorem partB : ∀ (d : ℕ) (H : Matrix (Fin d) (Fin d) ℝ), H.PosSemidef →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (c : ℝ)
        (p : EuclideanSpace ℝ (Fin d) → ℝ),
        HasLaw X (multivariateGaussian 0 H) P → AEMeasurable Y P → 0 < c →
        (∀ᵐ ω ∂P, |Y ω| = c) → Measurable p → (∀ x, 0 ≤ p x ∧ p x ≤ 1) →
        (∀ A, MeasurableSet A →
          P.real (X ⁻¹' A ∩ {ω | Y ω = c}) = ∫ x in A, p x ∂(multivariateGaussian 0 H)) →
        ((IsGaussian (P.map (fun ω => Y ω • X ω)) ↔
            p =ᵐ[multivariateGaussian 0 H] fun x => p (-x)) ∧
          (IsGaussian (P.map (fun ω => Y ω • X ω)) →
            P.map (fun ω => Y ω • X ω) = P.map (fun ω => c • X ω)) ∧
          ((∀ i j, covariance (fun ω => (Y ω • X ω) i) (fun ω => X ω j) P = 0) ↔
            ∀ i j, ∫ x, (2 * p x - 1) * (x i * x j) ∂(multivariateGaussian 0 H) = 0)) := by
  intro d H hH Ω _ P _ X Y c p hX hY hc hYc hp hp01 hpA
  have hXe : X =ᵐ[P] hX.aemeasurable.mk X := hX.aemeasurable.ae_eq_mk
  have hYe : Y =ᵐ[P] hY.mk Y := hY.ae_eq_mk
  have hX'm : Measurable (hX.aemeasurable.mk X) := hX.aemeasurable.measurable_mk
  have hY'm : Measurable (hY.mk Y) := hY.measurable_mk
  have hX'l : P.map (hX.aemeasurable.mk X) = multivariateGaussian 0 H :=
    (Measure.map_congr hXe).symm.trans hX.map_eq
  have hY'c : ∀ᵐ ω ∂P, |hY.mk Y ω| = c := by
    filter_upwards [hYc, hYe] with ω h1 h2
    rw [← h2]
    exact h1
  have hpA' : ∀ A, MeasurableSet A →
      P.real ((hX.aemeasurable.mk X) ⁻¹' A ∩ {ω | hY.mk Y ω = c}) =
        ∫ x in A, p x ∂(multivariateGaussian 0 H) := by
    intro A hA
    rw [← hpA A hA]
    refine measureReal_congr ?_
    filter_upwards [hXe, hYe] with ω h1 h2
    apply propext
    show (hX.aemeasurable.mk X ω ∈ A ∧ hY.mk Y ω = c) ↔ (X ω ∈ A ∧ Y ω = c)
    rw [h1, h2]
  have hB := coreB hH hX'm hX'l hY'm hc hY'c hp hp01 hpA'
  have hη : P.map (fun ω => Y ω • X ω) =
      P.map (fun ω => hY.mk Y ω • hX.aemeasurable.mk X ω) := by
    refine Measure.map_congr ?_
    filter_upwards [hXe, hYe] with ω h1 h2
    rw [h1, h2]
  have hcX : P.map (fun ω => c • X ω) = P.map (fun ω => c • hX.aemeasurable.mk X ω) := by
    refine Measure.map_congr ?_
    filter_upwards [hXe] with ω h1
    rw [h1]
  have hcov : ∀ i j, covariance (fun ω => (Y ω • X ω) i) (fun ω => X ω j) P =
      covariance (fun ω => (hY.mk Y ω • hX.aemeasurable.mk X ω) i)
        (fun ω => hX.aemeasurable.mk X ω j) P := by
    intro i j
    refine covariance_congr_ae ?_ ?_
    · filter_upwards [hXe, hYe] with ω h1 h2
      rw [h1, h2]
    · filter_upwards [hXe] with ω h1
      rw [h1]
  simp only [hη, hcX, hcov]
  exact hB

theorem partA : ∀ (d : ℕ) (H : Matrix (Fin d) (Fin d) ℝ), H.PosSemidef → H ≠ 0 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ),
        HasLaw X (multivariateGaussian 0 H) P → AEMeasurable Y P → IndepFun X Y P →
        ((IsGaussian (P.map (fun ω => Y ω • X ω)) ∧
            ∀ i j, covariance (fun ω => (Y ω • X ω) i) (fun ω => X ω j) P = 0) ↔
          ∃ c : ℝ, 0 ≤ c ∧ P.map Y = fairCoin c) := by
  intro d H hH hH0 Ω _ P _ X Y hX hY hind
  have hXe : X =ᵐ[P] hX.aemeasurable.mk X := hX.aemeasurable.ae_eq_mk
  have hYe : Y =ᵐ[P] hY.mk Y := hY.ae_eq_mk
  have hX'm : Measurable (hX.aemeasurable.mk X) := hX.aemeasurable.measurable_mk
  have hY'm : Measurable (hY.mk Y) := hY.measurable_mk
  have hX'l : P.map (hX.aemeasurable.mk X) = multivariateGaussian 0 H :=
    (Measure.map_congr hXe).symm.trans hX.map_eq
  have hind' : IndepFun (hX.aemeasurable.mk X) (hY.mk Y) P := hind.congr hXe hYe
  have hA := coreA hH hH0 hX'm hX'l hY'm hind'
  have hη : P.map (fun ω => Y ω • X ω) =
      P.map (fun ω => hY.mk Y ω • hX.aemeasurable.mk X ω) := by
    refine Measure.map_congr ?_
    filter_upwards [hXe, hYe] with ω h1 h2
    rw [h1, h2]
  have hcov : ∀ i j, covariance (fun ω => (Y ω • X ω) i) (fun ω => X ω j) P =
      covariance (fun ω => (hY.mk Y ω • hX.aemeasurable.mk X ω) i)
        (fun ω => hX.aemeasurable.mk X ω j) P := by
    intro i j
    refine covariance_congr_ae ?_ ?_
    · filter_upwards [hXe, hYe] with ω h1 h2
      rw [h1, h2]
    · filter_upwards [hXe] with ω h1
      rw [h1]
  have hYmap : P.map Y = P.map (hY.mk Y) := Measure.map_congr hYe
  simp only [hη, hcov, hYmap]
  exact hA

end OMA.Proof_mo_284601_c2

theorem OMA.solution : type_of% @OMA.S_mo_284601_c2.main :=
  ⟨OMA.Proof_mo_284601_c2.partA, OMA.Proof_mo_284601_c2.partB, OMA.Proof_mo_284601_c2.partC⟩
