import OMAStatements.S_mo_459368
import Mathlib

open OMA.S_mo_459368
open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal NNReal

noncomputable section

/-- The positive and zero eigenvalues of the Gram matrix index the observed and null modes. -/
private theorem diagonalize (n m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (r s : ℕ) (e : Fin r ⊕ Fin s ≃ Fin n)
      (Q : Matrix (Fin n) (Fin n) ℝ) (weight : Fin r → ℝ),
      Q.transpose * Q = 1 ∧ (∀ i, 0 < weight i) ∧
      let R := Matrix.of (fun (i : Fin n) (j : Fin r ⊕ Fin s) => (C * Q) i (e j))
      (A * R).transpose * (A * R) = Matrix.diagonal (observedWeights (s := s) weight) := by
  classical
  let B := A * C
  have hp : (B.transpose * B).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B
  let U := hp.isHermitian.eigenvectorUnitary
  let Q : Matrix (Fin n) (Fin n) ℝ := U
  have hQ : Q.transpose * Q = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self U
  let eigenvalues := hp.isHermitian.eigenvalues
  have hdiag : (B * Q).transpose * (B * Q) = diagonal eigenvalues := by
    have h := hp.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    rw [Matrix.transpose_mul, Matrix.mul_assoc]
    simpa only [Q, U, eigenvalues, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.id_comp, Matrix.mul_assoc] using h
  let P := {i : Fin n // 0 < eigenvalues i}
  let Z := {i : Fin n // ¬ 0 < eigenvalues i}
  let ep := (Fintype.equivFin P).symm
  let ez := (Fintype.equivFin Z).symm
  let e := (Equiv.sumCongr ep ez).trans (Equiv.sumCompl (fun i => 0 < eigenvalues i))
  refine ⟨_, _, e, Q, fun i => eigenvalues (ep i), hQ, fun i => (ep i).2, ?_⟩
  let R := Matrix.of (fun (i : Fin n) (j : Fin (Fintype.card P) ⊕ Fin (Fintype.card Z)) =>
    (C * Q) i (e j))
  change (A * R).transpose * (A * R) = _
  have hR : A * R = (B * Q).submatrix id e := by
    change A.submatrix id id * (C * Q).submatrix id e = _
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
    change (A * (C * Q)).submatrix id e = ((A * C) * Q).submatrix id e
    rw [Matrix.mul_assoc]
  rw [hR]
  change ((B * Q).transpose.submatrix e id) * ((B * Q).submatrix id e) = _
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hdiag,
    Matrix.submatrix_diagonal_equiv]
  congr 1
  funext j
  cases j with
  | inl i => rfl
  | inr i => exact le_antisymm (le_of_not_gt (ez i).2) (hp.eigenvalues_nonneg _)

private instance standardProbability (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsProbabilityMeasure (standard ι) := by
  unfold standard
  infer_instance

private theorem integral_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ (by simpa only [Real.norm_eq_abs] using hM))

private theorem weight_nonneg {r : ℕ} (weight : Fin r → ℝ) (a : ℝ)
    (z : Fin r → ℝ) : 0 ≤ angularWeight weight a z := (Real.exp_pos _).le

private theorem weight_le_one {r : ℕ} (weight : Fin r → ℝ) (hw : ∀ i, 0 < weight i)
    {a : ℝ} (ha : 0 ≤ a) (z : Fin r → ℝ) : angularWeight weight a z ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
    (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw i).le)

private theorem weight_pos {r : ℕ} (weight : Fin r → ℝ) (hw : ∀ i, 0 < weight i)
    (a : ℝ) (ha : 0 ≤ a) : 0 < ∫ z, angularWeight weight a z ∂(standard (Fin r)) := by
  have hpos : ∀ z, 0 < angularWeight weight a z := fun _ => Real.exp_pos _
  have hm : Measurable (angularWeight weight a) := by
    unfold angularWeight direction energy
    fun_prop
  have hi := integral_bounded (μ := standard (Fin r)) hm (M := 1) (fun z => by
    rw [abs_of_pos (hpos z)]
    exact weight_le_one weight hw ha z)
  rw [integral_pos_iff_support_of_nonneg (fun z => (hpos z).le) hi]
  have hs : Function.support (angularWeight weight a) = univ :=
    Set.eq_univ_of_forall fun z => (hpos z).ne'
  simp [hs]

private theorem energy_gram {m r s : ℕ}
    (B : Matrix (Fin m) (Fin r ⊕ Fin s) ℝ) (weight : Fin r → ℝ)
    (hB : B.transpose * B = diagonal (observedWeights (s := s) weight))
    (z : Fin r ⊕ Fin s → ℝ) :
    energy (B.mulVec z) = ∑ i, weight i * (z (Sum.inl i)) ^ 2 := by
  calc
    energy (B.mulVec z) = B.mulVec z ⬝ᵥ B.mulVec z := by simp [energy, dotProduct, pow_two]
    _ = z ⬝ᵥ (B.transpose * B).mulVec z := by
      rw [← mulVec_mulVec, dotProduct_transpose_mulVec]
    _ = _ := by
      simp_rw [hB, dotProduct, mulVec_diagonal, Fintype.sum_sum_type]
      simp only [observedWeights, Sum.elim_inl, Sum.elim_inr, zero_mul,
        mul_zero, Finset.sum_const_zero, add_zero]
      apply Finset.sum_congr rfl
      intro i _
      ring

private def gaussianConstant (r : ℕ) : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ r

private theorem gaussianConstant_pos (r : ℕ) : 0 < gaussianConstant r := by
  unfold gaussianConstant
  positivity

private theorem standard_density (r : ℕ) :
    standard (Fin r) = volume.withDensity
      (fun x => ENNReal.ofReal (gaussianConstant r * Real.exp (-energy x / 2))) := by
  classical
  have hp (x : Fin r → ℝ) :
      ∏ i, gaussianPDFReal 0 1 (x i) = gaussianConstant r * Real.exp (-energy x / 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, div_eq_mul_inv,
      gaussianConstant, Finset.prod_mul_distrib, Finset.prod_const,
      ← Real.exp_sum, energy, ← Finset.sum_mul, ← Finset.sum_neg_distrib]
    simp
  unfold standard
  apply Measure.pi_eq
  intro t ht
  rw [withDensity_apply _ (MeasurableSet.univ_pi ht), volume_pi, Measure.restrict_pi_pi]
  simp_rw [← hp, gaussianReal_of_var_ne_zero _ (one_ne_zero : (1 : ℝ≥0) ≠ 0),
    withDensity_apply _ (ht _), gaussianPDF]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (fun i => (integrable_gaussianPDFReal 0 1).integrableOn))
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (x i)),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  · congr 1
    funext i
    exact ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).integrableOn
      (ae_of_all _ (gaussianPDFReal_nonneg 0 1))
  · intro i _
    exact integral_nonneg (gaussianPDFReal_nonneg 0 1)

private theorem map_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) {d : Y → ℝ≥0∞} (hd : Measurable d) :
    (μ.withDensity (d ∘ f)).map f = (μ.map f).withDensity d := by
  ext t ht
  rw [Measure.map_apply hf ht, withDensity_apply _ (hf ht), withDensity_apply _ ht,
    setLIntegral_map ht hd hf]
  rfl

private abbrev E (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev Sphere (r : ℕ) := Metric.sphere (0 : E r) 1
private abbrev Radius := Ioi (0 : ℝ)
private abbrev sphereMeasure (r : ℕ) : Measure (Sphere r) :=
  (volume : Measure (E r)).toSphere
private abbrev radialMeasure (r : ℕ) : Measure Radius :=
  Measure.volumeIoiPow (Module.finrank ℝ (E r) - 1)
private abbrev polarVolume (r : ℕ) : Measure (Sphere r × Radius) :=
  (sphereMeasure r).prod (radialMeasure r)

private def polarPoint {r : ℕ} (p : Sphere r × Radius) : E r := p.2.val • p.1.val

private theorem polarPoint_preserves {r : ℕ} (hr : 0 < r) :
    MeasurePreserving (@polarPoint r) (polarVolume r) volume := by
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let e := (homeomorphUnitSphereProd (E r)).toMeasurableEquiv
  have he : MeasurePreserving e.symm (polarVolume r)
      ((volume : Measure (E r)).comap Subtype.val) :=
    (Measure.measurePreserving_homeomorphUnitSphereProd
      (volume : Measure (E r))).symm
  have hc : MeasurePreserving (Subtype.val : ({0}ᶜ : Set (E r)) → E r)
      ((volume : Measure (E r)).comap Subtype.val) volume := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [map_comap_subtype_coe (measurableSet_singleton _).compl, Measure.restrict_eq_self_of_ae_mem]
    exact compl_mem_ae_iff.mpr (measure_singleton _)
  have h := hc.comp he
  convert h using 1
  funext p
  exact (homeomorphUnitSphereProd_symm_apply_coe (E r) p).symm

private def reconstruct {r : ℕ} (weight : Fin r → ℝ) (p : Sphere r × Radius) (i : Fin r) :
    ℝ := p.2.val * p.1.val.ofLp i / Real.sqrt (weight i)

private theorem measurable_reconstruct {r : ℕ} (weight : Fin r → ℝ) :
    Measurable (reconstruct weight) := by
  unfold reconstruct
  fun_prop

private theorem sphere_energy {r : ℕ} (u : Sphere r) : energy u.val.ofLp = 1 := by
  have hu : dist u.val 0 = 1 := u.property
  rw [dist_zero_right] at hu
  unfold energy
  rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow]

private theorem sphere_direction {r : ℕ} (u : Sphere r) (i : Fin r) :
    direction u.val.ofLp i = u.val.ofLp i := by
  simp [direction, sphere_energy]

private theorem energy_reconstruct {r : ℕ} (weight : Fin r → ℝ) (hw : ∀ i, 0 < weight i)
    (p : Sphere r × Radius) :
    (∑ i, weight i * reconstruct weight p i ^ 2) = p.2.val ^ 2 := by
  calc
    _ = ∑ i, p.2.val ^ 2 * p.1.val.ofLp i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [reconstruct, div_pow, Real.sq_sqrt (hw i).le]
      field_simp [(hw i).ne']
    _ = _ := by rw [← Finset.mul_sum, ← energy, sphere_energy, mul_one]

private theorem angular_eq_exp {r : ℕ} (weight : Fin r → ℝ) (hw : ∀ i, 0 < weight i)
    (p : Sphere r × Radius) :
    angularWeight weight (p.2.val ^ 2) p.1.val.ofLp =
      Real.exp (-energy (reconstruct weight p) / 2) := by
  unfold angularWeight energy
  simp only [sphere_direction, reconstruct, div_pow]
  congr 1
  have h (i : Fin r) : Real.sqrt (weight i) ^ 2 = weight i := Real.sq_sqrt (hw i).le
  simp_rw [h, mul_pow, mul_div_assoc, ← Finset.mul_sum]
  ring

/-- Rescaling by the positive square roots makes the observed energy the squared radius.
The Jacobian of the rescaling is constant, and the Gaussian density becomes the angular weight. -/
private theorem polar_density {r : ℕ} (hr : 0 < r)
    (weight : Fin r → ℝ) (hw : ∀ i, 0 < weight i) :
    ∃ c : ℝ, 0 < c ∧
      ((polarVolume r).withDensity (fun p =>
        ENNReal.ofReal (c * angularWeight weight (p.2.val ^ 2) p.1.val.ofLp))).map
          (reconstruct weight) = standard (Fin r) := by
  let L : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) :=
    LinearEquiv.piCongrRight fun i =>
      LinearEquiv.smulOfNeZero ℝ ℝ (Real.sqrt (weight i))⁻¹
        (inv_ne_zero (Real.sqrt_pos.2 (hw i)).ne')
  have hdet := L.isUnit_det'.ne_zero
  let d := |(LinearMap.det (L : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ)))⁻¹|
  have hd : 0 < d := abs_pos.2 (inv_ne_zero hdet)
  have heq : reconstruct weight =
      (L : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ)) ∘ WithLp.ofLp ∘ polarPoint := by
    funext p i
    change _ = (Real.sqrt (weight i))⁻¹ * (p.2.val * p.1.val.ofLp i)
    simp [reconstruct, div_eq_mul_inv, mul_comm]
  have hmap : (polarVolume r).map (reconstruct weight) = ENNReal.ofReal d • volume := by
    rw [heq, ← Measure.map_map L.toLinearMap.continuous_on_pi.measurable
      ((PiLp.volume_preserving_ofLp (Fin r)).comp (polarPoint_preserves hr)).measurable,
      ((PiLp.volume_preserving_ofLp (Fin r)).comp (polarPoint_preserves hr)).map_eq,
      Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet]
  let c := gaussianConstant r / d
  refine ⟨c, div_pos (gaussianConstant_pos _) hd, ?_⟩
  let pdf := fun x : Fin r → ℝ => ENNReal.ofReal (c * Real.exp (-energy x / 2))
  have hpdf : Measurable pdf := by unfold pdf energy; fun_prop
  have hdensity : (fun p => ENNReal.ofReal
      (c * angularWeight weight (p.2.val ^ 2) p.1.val.ofLp)) = pdf ∘ reconstruct weight := by
    funext p
    rw [angular_eq_exp weight hw]
    rfl
  rw [hdensity, map_density _ (measurable_reconstruct weight) hpdf, hmap,
    withDensity_smul_measure, ← withDensity_smul _ hpdf, standard_density]
  congr 1
  funext x
  change ENNReal.ofReal d * ENNReal.ofReal (c * Real.exp (-energy x / 2)) = _
  rw [← ENNReal.ofReal_mul hd.le]
  congr 1
  dsimp [c]
  field_simp [hd.ne']

private theorem polar_integral {r : ℕ} {weight : Fin r → ℝ} {c : ℝ} (hc : 0 < c)
    (hmap : ((polarVolume r).withDensity (fun p =>
        ENNReal.ofReal (c * angularWeight weight (p.2.val ^ 2) p.1.val.ofLp))).map
          (reconstruct weight) = standard (Fin r))
    {F : (Fin r → ℝ) → ℝ} (hF : Measurable F) :
    (∫ x, F x ∂(standard (Fin r))) =
      ∫ p, (c * angularWeight weight (p.2.val ^ 2) p.1.val.ofLp) * F (reconstruct weight p)
        ∂(polarVolume r) := by
  let d := fun p : Sphere r × Radius => c * angularWeight weight (p.2.val ^ 2) p.1.val.ofLp
  have hm : Measurable d := by unfold d angularWeight direction energy; fun_prop
  have hnonneg (p) : 0 ≤ d p := mul_nonneg hc.le (Real.exp_pos _).le
  rw [← hmap, integral_map (measurable_reconstruct weight).aemeasurable
    hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (f := fun p => ENNReal.ofReal (d p))
      (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hnonneg _), smul_eq_mul]
  rfl

private theorem polar_fubini {r : ℕ} {weight : Fin r → ℝ} {c : ℝ} (hc : 0 < c)
    (hmap : ((polarVolume r).withDensity (fun p =>
        ENNReal.ofReal (c * angularWeight weight (p.2.val ^ 2) p.1.val.ofLp))).map
          (reconstruct weight) = standard (Fin r))
    {F : (Fin r → ℝ) → ℝ} (hF : Measurable F) (hiF : Integrable F (standard (Fin r))) :
    (∫ x, F x ∂(standard (Fin r))) =
      ∫ t : Radius, c * (∫ u : Sphere r, angularWeight weight (t.val ^ 2) u.val.ofLp *
        F (reconstruct weight (u, t)) ∂(sphereMeasure r)) ∂(radialMeasure r) := by
  let d := fun p : Sphere r × Radius => c * angularWeight weight (p.2.val ^ 2) p.1.val.ofLp
  have hm : Measurable d := by unfold d angularWeight direction energy; fun_prop
  have hnonneg (p) : 0 ≤ d p := mul_nonneg hc.le (Real.exp_pos _).le
  have hi : Integrable F (((polarVolume r).withDensity (ENNReal.ofReal ∘ d)).map
      (reconstruct weight)) := hmap.symm ▸ hiF
  have hi' := hi.comp_measurable (measurable_reconstruct weight)
  have hi'' := (integrable_withDensity_iff_integrable_smul'
    (μ := polarVolume r) (g := F ∘ reconstruct weight) (f := ENNReal.ofReal ∘ d)
    (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hi'
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (hnonneg _), smul_eq_mul] at hi''
  rw [polar_integral hc hmap hF, integral_prod_symm _ hi'']
  apply integral_congr_ae (ae_of_all _ fun t => ?_)
  change (∫ u : Sphere r, (c * angularWeight weight (t.val ^ 2) u.val.ofLp) *
      F (reconstruct weight (u, t)) ∂(sphereMeasure r)) = _
  simp_rw [mul_assoc, integral_const_mul]

private theorem direction_unit_reconstruct {r : ℕ} (p : Sphere r × Radius) :
    direction (reconstruct (fun _ => 1) p) = p.1.val.ofLp := by
  have ht : energy (reconstruct (fun _ => 1) p) = p.2.val ^ 2 := by
    simpa only [one_mul, energy] using
      energy_reconstruct (fun _ => 1) (fun _ => zero_lt_one) p
  funext i
  rw [direction, ht, Real.sqrt_sq p.2.property.le]
  simp [reconstruct, mul_comm (p.2.val), (show 0 < p.2.val from p.2.property).ne']

private theorem angular_unit {r : ℕ} (p : Sphere r × Radius) :
    angularWeight (fun _ => 1) (p.2.val ^ 2) p.1.val.ofLp =
      Real.exp (-(p.2.val ^ 2) / 2) := by
  rw [angular_eq_exp _ (fun _ => zero_lt_one)]
  have ht : energy (reconstruct (fun _ => 1) p) = p.2.val ^ 2 := by
    simpa only [energy, one_mul] using
      energy_reconstruct (fun _ => 1) (fun _ => zero_lt_one) p
  rw [ht]

/-- The direction of a standard Gaussian has surface measure up to a constant factor. -/
private theorem spherical_direction {r : ℕ} (hr : 0 < r) :
    ∃ D : ℝ, D ≠ 0 ∧ ∀ f : (Fin r → ℝ) → ℝ, Measurable f →
      (∫ z, f (direction z) ∂(standard (Fin r))) =
        D * ∫ u : Sphere r, f u.val.ofLp ∂(sphereMeasure r) := by
  obtain ⟨c, hc, hmap⟩ := polar_density hr (fun _ => 1) (fun _ => zero_lt_one)
  let d := fun t : Radius => c * Real.exp (-(t.val ^ 2) / 2)
  let D := ∫ t, d t ∂(radialMeasure r)
  have h (f : (Fin r → ℝ) → ℝ) (hf : Measurable f) :
      (∫ z, f (direction z) ∂(standard (Fin r))) =
        D * ∫ u : Sphere r, f u.val.ofLp ∂(sphereMeasure r) := by
    have hm : Measurable (fun z => f (direction z)) := by
      unfold direction energy
      fun_prop
    rw [polar_integral hc hmap hm]
    calc
      _ = ∫ p : Sphere r × Radius, f p.1.val.ofLp * d p.2 ∂(polarVolume r) := by
        apply integral_congr_ae (ae_of_all _ fun p => ?_)
        rw [direction_unit_reconstruct, angular_unit, mul_comm]
      _ = _ := (integral_prod_mul (μ := sphereMeasure r) (ν := radialMeasure r)
        (fun u : Sphere r => f u.val.ofLp) d).trans (mul_comm _ _)
  refine ⟨D, ?_, h⟩
  intro hD
  have h1 := h (fun _ => 1) measurable_const
  rw [hD, zero_mul] at h1
  simp at h1

private def coordinates {r : ℕ} (weight : Fin r → ℝ) (a : ℝ) (u : Fin r → ℝ)
    (i : Fin r) : ℝ := Real.sqrt a * u i / Real.sqrt (weight i)

private def meanAt {r : ℕ} (weight : Fin r → ℝ) (H : (Fin r → ℝ) → ℝ) (a : ℝ) : ℝ :=
  (∫ z, angularWeight weight a z * H (coordinates weight a (direction z))
    ∂(standard (Fin r))) / (∫ z, angularWeight weight a z ∂(standard (Fin r)))

private theorem measurable_meanAt {r : ℕ} (weight : Fin r → ℝ)
    {H : (Fin r → ℝ) → ℝ} (hH : Measurable H) : Measurable (meanAt weight H) := by
  unfold meanAt
  have hnum : Measurable (fun p : ℝ × (Fin r → ℝ) =>
      angularWeight weight p.1 p.2 * H (coordinates weight p.1 (direction p.2))) := by
    unfold angularWeight coordinates direction energy
    fun_prop
  have hden : Measurable (fun p : ℝ × (Fin r → ℝ) => angularWeight weight p.1 p.2) := by
    unfold angularWeight direction energy
    fun_prop
  exact (hnum.stronglyMeasurable.integral_prod_right' (ν := standard (Fin r))).measurable.div
    (hden.stronglyMeasurable.integral_prod_right' (ν := standard (Fin r))).measurable

private theorem meanAt_bound {r : ℕ} (weight : Fin r → ℝ) (hw : ∀ i, 0 < weight i)
    {H : (Fin r → ℝ) → ℝ} (hH : Measurable H) {M : ℝ} (hM : ∀ x, |H x| ≤ M)
    {a : ℝ} (ha : 0 ≤ a) : |meanAt weight H a| ≤ M := by
  let W := angularWeight weight a
  let F := fun z => H (coordinates weight a (direction z))
  have hW : Measurable W := by unfold W angularWeight direction energy; fun_prop
  have hF : Measurable F := by unfold F coordinates direction energy; fun_prop
  have hpos : 0 < ∫ z, W z ∂(standard (Fin r)) := weight_pos weight hw a ha
  have hW1 (z) : |W z| ≤ 1 :=
    (abs_of_nonneg (weight_nonneg weight a z)).symm ▸ weight_le_one weight hw ha z
  have hi₁ := integral_bounded (μ := standard (Fin r)) (hW.mul hF).abs
    (M := M) (fun z => by
      change |(|W z * F z|)| ≤ M
      rw [abs_abs, abs_mul]
      exact (mul_le_mul (hW1 z) (hM _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hi₂ := (integral_bounded (μ := standard (Fin r)) hW hW1).mul_const M
  unfold meanAt
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc
    _ ≤ ∫ z, |W z * F z| ∂(standard (Fin r)) := abs_integral_le_integral_abs
    _ ≤ ∫ z, W z * M ∂(standard (Fin r)) := integral_mono hi₁ hi₂ fun z => by
      rw [abs_mul, abs_of_nonneg (weight_nonneg weight a z)]
      exact mul_le_mul_of_nonneg_left (hM _) (weight_nonneg weight a z)
    _ = _ := by rw [integral_mul_const, mul_comm]

private theorem direction_idempotent {r : ℕ} (z : Fin r → ℝ) :
    direction (direction z) = direction z := by
  by_cases hz : energy z = 0
  · have h : direction z = 0 := by funext i; simp [direction, hz]
    rw [h]
    funext i
    simp [direction]
  · have hp : 0 ≤ energy z := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h : energy (direction z) = 1 := by
      unfold energy direction
      simp only [div_pow, Real.sq_sqrt hp, ← Finset.sum_div]
      exact div_self hz
    funext i
    change direction z i / Real.sqrt (energy (direction z)) = direction z i
    rw [h, Real.sqrt_one, div_one]

private theorem weighted_conditioning {r : ℕ} (hr : 0 < r)
    (weight : Fin r → ℝ) (hw : ∀ i, 0 < weight i)
    (g : ℝ → ℝ) (H : (Fin r → ℝ) → ℝ) (hg : Measurable g) (hH : Measurable H)
    (hgB : BoundedTest g) (hHB : BoundedTest H) :
    let power := fun x : Fin r → ℝ => ∑ i, weight i * x i ^ 2
    (∫ x, g (power x) * H x ∂(standard (Fin r))) =
      ∫ x, g (power x) * meanAt weight H (power x) ∂(standard (Fin r)) := by
  intro power
  obtain ⟨G, hG⟩ := hgB
  obtain ⟨M, hM⟩ := hHB
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0)
  have hp0 (x) : 0 ≤ power x :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
  have hp : Measurable power := by unfold power; fun_prop
  have hf₁ : Measurable (fun x => g (power x) * H x) := (hg.comp hp).mul hH
  have hf₂ : Measurable (fun x => g (power x) * meanAt weight H (power x)) :=
    (hg.comp hp).mul ((measurable_meanAt weight hH).comp hp)
  have hi₁ := integral_bounded (μ := standard (Fin r)) hf₁ (M := G * M) (fun x => by
    rw [abs_mul]
    exact mul_le_mul (hG _) (hM _) (abs_nonneg _) hG0)
  have hi₂ := integral_bounded (μ := standard (Fin r)) hf₂ (M := G * M) (fun x => by
    rw [abs_mul]
    exact mul_le_mul (hG _) (meanAt_bound weight hw hH hM (hp0 x)) (abs_nonneg _) hG0)
  obtain ⟨c, hc, hmap⟩ := polar_density hr weight hw
  obtain ⟨D, hD0, hD⟩ := spherical_direction hr
  have hF₁ := polar_fubini hc hmap hf₁ hi₁
  have hF₂ := polar_fubini hc hmap hf₂ hi₂
  rw [hF₁, hF₂]
  apply integral_congr_ae (ae_of_all _ fun t => ?_)
  let a := t.val ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  let W := angularWeight weight a
  let V := fun u => W u * H (coordinates weight a u)
  have hW : Measurable W := by unfold W angularWeight direction energy; fun_prop
  have hV : Measurable V := by unfold V coordinates; fun_prop
  have hden := hD W hW
  have hnum := hD V hV
  have hWdir (z) : W (direction z) = W z := by
    unfold W angularWeight
    rw [direction_idempotent]
  simp only [hWdir, V] at hden hnum
  -- The surface measure normalization cancels in the ratio.
  have hrel :
      (∫ u : Sphere r, W u.val.ofLp * H (coordinates weight a u.val.ofLp) ∂(sphereMeasure r)) =
        (∫ u : Sphere r, W u.val.ofLp ∂(sphereMeasure r)) * meanAt weight H a := by
    have hm : meanAt weight H a * (∫ z, W z ∂(standard (Fin r))) =
        ∫ z, W z * H (coordinates weight a (direction z)) ∂(standard (Fin r)) := by
      unfold meanAt
      exact div_mul_cancel₀ _ (weight_pos weight hw a ha).ne'
    rw [hden, hnum] at hm
    apply mul_left_cancel₀ hD0
    linear_combination -hm
  have hpow (u : Sphere r) : power (reconstruct weight (u, t)) = a :=
    energy_reconstruct weight hw (u, t)
  have hrec (u : Sphere r) : reconstruct weight (u, t) = coordinates weight a u.val.ofLp := by
    funext i
    simp only [coordinates, reconstruct, a, Real.sqrt_sq (show 0 ≤ t.val from t.property.le)]
  simp only [hpow]
  simp only [hrec]
  change c * (∫ u : Sphere r, W u.val.ofLp * (g a * H (coordinates weight a u.val.ofLp))
      ∂(sphereMeasure r)) =
    c * (∫ u : Sphere r, W u.val.ofLp * (g a * meanAt weight H a) ∂(sphereMeasure r))
  have hgather (u : Sphere r) :
      W u.val.ofLp * (g a * H (coordinates weight a u.val.ofLp)) =
        g a * (W u.val.ofLp * H (coordinates weight a u.val.ofLp)) := by ring
  simp_rw [hgather, integral_const_mul, integral_mul_const, hrel]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_459368.main := by
  refine ⟨diagonalize, ?_⟩
  intro n m r s A R weight hr hw hgram
  refine ⟨weight_pos weight hw, ?_⟩
  intro power g h hg hgB hh hhB
  let μ := standard (Fin r)
  let ν := standard (Fin s)
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin r ⊕ Fin s => ℝ)).symm
  have he : MeasurePreserving e (μ.prod ν) (standard (Fin r ⊕ Fin s)) :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ => gaussianReal 0 1)
  let join := fun p : (Fin r → ℝ) × (Fin s → ℝ) => Sum.elim p.1 p.2
  have hjoin : Measurable join := he.measurable
  let P := fun x : Fin r → ℝ => ∑ i, weight i * x i ^ 2
  have hP : Measurable P := by unfold P; fun_prop
  have hp (p) : power (e p) = P p.1 := energy_gram (A * R) weight hgram (e p)
  let test := fun p => h (R.mulVec (join p))
  have hR : Measurable (fun z => R.mulVec z) := by
    change Measurable R.mulVecLin
    exact R.mulVecLin.continuous_on_pi.measurable
  have ht : Measurable test := hh.measurable.comp (hR.comp hjoin)
  let H := fun x => ∫ w, test (x, w) ∂ν
  have hH : Measurable H := (ht.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  obtain ⟨G, hG⟩ := hgB
  obtain ⟨M, hM⟩ := hhB
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0)
  have hHB (x) : |H x| ≤ M := by
    have hbound := norm_integral_le_of_norm_le_const
      (μ := ν) (f := fun w => test (x, w)) (C := M) (ae_of_all _ fun w => by
        simpa only [Real.norm_eq_abs] using hM (R.mulVec (join (x, w))))
    simpa [H, Real.norm_eq_abs, ν] using hbound
  have hi : Integrable (fun p => g (P p.1) * test p) (μ.prod ν) :=
    integral_bounded ((hg.measurable.comp (hP.comp measurable_fst)).mul ht) (M := G * M)
      (fun p => by
        rw [abs_mul]
        exact mul_le_mul (hG _) (hM _) (abs_nonneg _) hG0)
  have hmean (a) : conditionalAverage R weight a h = meanAt weight H a := rfl
  calc
    _ = ∫ p, g (P p.1) * test p ∂(μ.prod ν) := by
      rw [← he.integral_comp']
      apply integral_congr_ae (ae_of_all _ fun p => ?_)
      rw [hp]
      rfl
    _ = ∫ x, g (P x) * H x ∂μ := by
      rw [integral_prod _ hi]
      simp_rw [integral_const_mul]
      rfl
    _ = ∫ x, g (P x) * meanAt weight H (P x) ∂μ :=
      weighted_conditioning hr weight hw g H hg.measurable hH ⟨G, hG⟩ ⟨M, hHB⟩
    _ = _ := by
      symm
      rw [← he.integral_comp']
      calc
        _ = ∫ p : (Fin r → ℝ) × (Fin s → ℝ),
            g (P p.1) * meanAt weight H (P p.1) ∂(μ.prod ν) := by
          apply integral_congr_ae (ae_of_all _ fun p => ?_)
          rw [hp, hmean]
        _ = _ := by
          simpa [measureReal_def, ν] using
            (integral_fun_fst (μ := μ) (ν := ν) (fun x => g (P x) * meanAt weight H (P x)))
