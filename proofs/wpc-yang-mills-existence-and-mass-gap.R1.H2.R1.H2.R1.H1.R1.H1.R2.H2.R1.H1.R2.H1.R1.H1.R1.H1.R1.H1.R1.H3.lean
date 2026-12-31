import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H3: hypothesis H3 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1
-- Credit: @vince-gonzalez

/-!
# The momentum support of vacuum expectation values

1. A matrix element of the translations is an integral of plane waves over measures on the forward
   cone. Integrated against a test whose Fourier transform vanishes near the cone it is zero
   (`mat_zero`). Multiplying the test by a polynomial does not change this (`poly_test`).
2. By covariance a word with all its tests translated is a sum of translated states with
   polynomial coefficients (`word_shift`). The factors in front are moved to the other side
   (`tail_shift`). If there are none, the vacuum on the left leaves only the momentum zero.
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric SchwartzMap
open scoped Topology ContDiff

noncomputable section

namespace OMA.YMSupport

section Vev
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

lemma move_left (hT : T.Axioms) (l : L.carrier) (f : YangMills.TestFunction) (φ ψ : T.fields.domain) :
    inner ℂ φ.1 (T.fields.field l f ψ).1 =
      inner ℂ (T.fields.field (T.adjointLabel l) (conjugateTest f) φ).1 ψ.1 := by
  rw [← inner_conj_symm, hT.w1.adjoint l f ψ φ, inner_conj_symm]

/-- A matrix element of a product of fields is a tempered distribution in each test. -/
lemma slot_clm (hT : T.Axioms) (n : ℕ) : ∀ (l : Fin n → L.carrier) (φ : T.fields.domain)
    (f : Fin n → YangMills.TestFunction) (i : Fin n), ∃ u : YangMills.TestFunction →L[ℂ] ℂ, ∀ x,
      inner ℂ φ.1 (T.fields.vector (List.ofFn fun j => (l j, Function.update f i x j))).1 = u x := by
  induction n with
  | zero => exact fun _ _ _ i => i.elim0
  | succ n ih =>
    intro l φ f i
    refine Fin.cases ?_ (fun i => ?_) i
    · let ψ := T.fields.vector (List.ofFn fun j : Fin n => (l j.succ, f j.succ))
      refine ⟨⟨{ toFun := fun x => inner ℂ φ.1 (T.fields.field (l 0) x ψ).1
                 map_add' := fun x y => by
                  rw [map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_right]
                 map_smul' := fun c x => by
                  rw [map_smul, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right]
                  rfl },
        continuous_const.inner (hT.w1.domain.tempered (l 0) ψ)⟩, fun x => ?_⟩
      rw [List.ofFn_succ]
      simp only [Function.update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
        Function.update_of_ne]
      rfl
    · obtain ⟨u, hu⟩ := ih (fun j => l j.succ)
        (T.fields.field (T.adjointLabel (l 0)) (conjugateTest (f 0)) φ) (fun j => f j.succ) i
      refine ⟨u, fun x => ?_⟩
      rw [← hu x, List.ofFn_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm]
      have h1 : (fun j : Fin n => (l j.succ, Function.update f i.succ x j.succ)) =
          fun j => (l j.succ, Function.update (fun j => f j.succ) i x j) := by
        funext j
        congr 1
        by_cases h : j = i
        · subst h; simp
        · rw [Function.update_of_ne h, Function.update_of_ne fun h' => h (Fin.succ_injective _ h')]
      rw [h1]
      exact move_left T hT _ _ _ _

/-- The vacuum expectation value as a multilinear form in the tests. -/
def form (hT : T.Axioms) {n : ℕ} (l : Fin n → L.carrier) :
    MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ where
  toFun f := T.fields.vacuumExpectation l f
  map_update_add' {inst} f i x y := by
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin n)
    obtain ⟨u, hu⟩ := slot_clm T hT n l T.fields.vacuum f i
    unfold FieldSystem.vacuumExpectation
    rw [hu, hu, hu, map_add]
  map_update_smul' {inst} f i c x := by
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin n)
    obtain ⟨u, hu⟩ := slot_clm T hT n l T.fields.vacuum f i
    unfold FieldSystem.vacuumExpectation
    rw [hu, hu, map_smul]

end Vev

section Support
open scoped FourierTransform RealInnerProductSpace

/-- Evaluation of a complex polynomial at a point of spacetime. -/
abbrev ev (a : Spacetime) (c : MvPolynomial Axis ℂ) : ℂ := MvPolynomial.eval (fun i => (a i : ℂ)) c

abbrev sh (x : Spacetime) : YangMills.TestFunction →L[ℂ] YangMills.TestFunction :=
  SchwartzMap.compSubConstCLM ℂ x

lemma plane_fourier (h : YangMills.TestFunction) (p : Spacetime) :
    ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 𝓕 h ((-(2 * Real.pi)⁻¹) • p) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 3
  rw [inner_smul_right, real_inner_comm]
  push_cast
  field_simp

/-- Multiplication by a polynomial keeps the zeros of the Fourier transform on an open set. -/
lemma poly_test (h : YangMills.TestFunction) {U : Set Spacetime} (hU : IsOpen U)
    (h0 : ∀ w ∈ U, 𝓕 h w = 0) (c : MvPolynomial Axis ℂ) :
    ∃ k : YangMills.TestFunction, (∀ a, k a = h a * ev a c) ∧ ∀ w ∈ U, 𝓕 k w = 0 := by
  induction c using MvPolynomial.induction_on with
  | C z =>
    refine ⟨z • h, fun a => ?_, fun w hw => ?_⟩
    · simp [ev, mul_comm]
    · rw [FourierTransform.fourier_smul, SchwartzMap.smul_apply, h0 w hw, smul_zero]
  | add p q hp hq =>
    obtain ⟨k, hk, hk0⟩ := hp
    obtain ⟨m, hm, hm0⟩ := hq
    refine ⟨k + m, fun a => ?_, fun w hw => ?_⟩
    · rw [SchwartzMap.add_apply, hk, hm]
      simp only [ev, map_add]
      ring
    · rw [FourierTransform.fourier_add, SchwartzMap.add_apply, hk0 w hw, hm0 w hw, add_zero]
  | mul_X p i hp =>
    obtain ⟨k, hk, hk0⟩ := hp
    let m : Spacetime := EuclideanSpace.single i 1
    have ht : (fun a : Spacetime => inner ℝ a m).HasTemperateGrowth :=
      ((innerSL ℝ).flip m).hasTemperateGrowth
    refine ⟨SchwartzMap.smulLeftCLM ℂ (fun a : Spacetime => inner ℝ a m) k, fun a => ?_, fun w hw => ?_⟩
    · rw [SchwartzMap.smulLeftCLM_apply_apply ht, hk]
      have : inner ℝ a m = a i := by simp [m, EuclideanSpace.inner_single_right]
      rw [this, Complex.real_smul]
      simp only [ev, map_mul, MvPolynomial.eval_X]
      ring
    · have h1 := congrArg (fun F : YangMills.TestFunction => F w) (SchwartzMap.lineDerivOp_fourier_eq k m)
      have h2 : (LineDeriv.lineDerivOp m (𝓕 k)) w = 0 := by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        have h3 : (⇑(𝓕 k : YangMills.TestFunction)) =ᶠ[𝓝 w] fun _ => (0 : ℂ) := by
          filter_upwards [hU.mem_nhds hw] with y hy using hk0 y hy
        rw [h3.fderiv_eq]
        simp
      rw [h2, FourierTransform.fourier_smul, SchwartzMap.smul_apply, smul_eq_mul] at h1
      have h4 : (-(2 * Real.pi * Complex.I) : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero]
      exact (mul_eq_zero.1 h1.symm).resolve_left h4

variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

lemma diag_cone (hT : T.Axioms) (χ : H.carrier) :
    ∀ᵐ p ∂(T.energyMomentum.diagonal χ), p ∈ forwardCone := by
  have hc : MeasurableSet forwardCone := by
    refine (isClosed_le ?_ ?_).measurableSet
    · unfold spatial; fun_prop
    · unfold time; fun_prop
  have h1 := T.energyMomentum.diagonalIdentity hc.compl χ
  rw [hT.w0.positiveEnergy] at h1
  simp only [ContinuousLinearMap.zero_apply, inner_zero_right] at h1
  have h2 : (T.energyMomentum.diagonal χ).real forwardConeᶜ = 0 := by exact_mod_cast h1
  rw [ae_iff]
  exact (measureReal_eq_zero_iff).1 h2

lemma mat_int (k : YangMills.TestFunction) (φ ψ : H.carrier) :
    Integrable fun a => k a * inner ℂ φ (T.translations.operator a ψ) := by
  refine (k.integrable.norm.mul_const (‖φ‖ * ‖ψ‖)).mono'
    (k.continuous.mul (continuous_const.inner (T.translations.stronglyContinuous ψ))).aestronglyMeasurable
    (Eventually.of_forall fun a => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
  rw [T.translations.unitary]

lemma diag_zero (hT : T.Axioms) {k : YangMills.TestFunction}
    (hk : ∀ p ∈ forwardCone, ∫ a, k a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0)
    (χ : H.carrier) : ∫ a, k a * inner ℂ χ (T.translations.operator a χ) = 0 := by
  have h1 : ∀ a, k a * inner ℂ χ (T.translations.operator a χ) =
      ∫ p, k a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) ∂(T.energyMomentum.diagonal χ) := by
    intro a
    rw [← hT.w0.spectralRepresentation, charFun_apply, integral_const_mul]
  simp_rw [h1]
  rw [integral_integral_swap]
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [diag_cone T hT χ] with p hp using hk p hp
  · refine (k.integrable.norm.mul_prod (integrable_const (1 : ℝ))).mono' ?_
      (Eventually.of_forall fun q => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have := k.continuous
      fun_prop
    · simp only [Function.uncurry, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]

lemma mat_zero (hT : T.Axioms) {k : YangMills.TestFunction}
    (hk : ∀ p ∈ forwardCone, ∫ a, k a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0)
    (φ ψ : H.carrier) : ∫ a, k a * inner ℂ φ (T.translations.operator a ψ) = 0 := by
  let q : H.carrier → Spacetime → ℂ := fun χ a => k a * inner ℂ χ (T.translations.operator a χ)
  have h1 : ∀ a, k a * inner ℂ φ (T.translations.operator a ψ) =
      (1 / 4 : ℂ) * (q (φ + ψ) a - q (φ - ψ) a - Complex.I * q (φ + Complex.I • ψ) a +
        Complex.I * q (φ - Complex.I • ψ) a) := by
    intro a
    simp only [q, map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hi : ∀ χ, Integrable (q χ) := fun χ => mat_int T k χ χ
  have hz : ∀ χ, ∫ a, q χ a = 0 := fun χ => diag_zero T hT hk χ
  have e1 : Integrable fun a => q (φ + ψ) a - q (φ - ψ) a := (hi _).sub (hi _)
  have e2 : Integrable fun a => q (φ + ψ) a - q (φ - ψ) a - Complex.I * q (φ + Complex.I • ψ) a :=
    e1.sub ((hi _).const_mul _)
  simp_rw [h1]
  rw [integral_const_mul, integral_add e2 ((hi _).const_mul _),
    integral_sub e1 ((hi _).const_mul _), integral_sub (hi _) (hi _),
    integral_const_mul, integral_const_mul, hz, hz, hz, hz]
  simp

end Support

section Words
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

lemma zero_cone : (0 : Spacetime) ∈ forwardCone := by
  have h : spatial (0 : Spacetime) = 0 := by
    ext i
    simp [spatial]
  change ‖spatial 0‖ ≤ time 0
  rw [h, norm_zero]
  simp [time]

/-- Translations act on every label by polynomials. -/
def PolyLabels : Prop :=
  ∀ l : L.carrier, ∃ (m : ℕ) (c : Fin m → MvPolynomial Axis ℂ) (e : Fin m → L.carrier), ∀ a : Spacetime,
    T.poincare.onLabels (T.poincare.pureTranslation a) l = ∑ j, ev a (c j) • e j

lemma ev_neg (a : Spacetime) (c : MvPolynomial Axis ℂ) :
    ev a (MvPolynomial.bind₁ (fun i => -MvPolynomial.X i) c) = ev (-a) c := by
  induction c using MvPolynomial.induction_on with
  | C z => simp [ev]
  | add p q hp hq => simp only [ev, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp => simp only [ev, map_mul] at hp ⊢; rw [hp]; simp

/-- Translation of a state of the domain. -/
def mv (hT : T.Axioms) (a : Spacetime) (ψ : T.fields.domain) : T.fields.domain :=
  ⟨T.translations.operator a ψ.1, by
    rw [← T.translationCompatibility]; exact hT.w2.domainInvariant _ ψ.2⟩

lemma tests_sh (a : Spacetime) (f : YangMills.TestFunction) :
    T.poincare.onTests (T.poincare.pureTranslation a) f = sh a f := by
  ext y
  rw [T.poincare.pullback, (T.poincare.translationCoordinates a).1,
    (T.poincare.translationCoordinates a).2]
  simp

lemma labels_back (hT : T.Axioms) (a : Spacetime) (l : L.carrier) :
    T.poincare.onLabels (T.poincare.pureTranslation a)
      (T.poincare.onLabels (T.poincare.pureTranslation (-a)) l) = l := by
  rw [← hT.w2.labelComposition, ← T.poincare.translationAdd, add_neg_cancel,
    T.poincare.translationZero, hT.w2.labelIdentity]

/-- A translated field on a translated state. -/
lemma field_mv (hT : T.Axioms) (a : Spacetime) (l : L.carrier) (f : YangMills.TestFunction)
    (ψ : T.fields.domain) :
    T.fields.field l (sh a f) (mv T hT a ψ) =
      mv T hT a (T.fields.field (T.poincare.onLabels (T.poincare.pureTranslation (-a)) l) f ψ) := by
  apply Subtype.ext
  have h := hT.w2.fieldCovariance (T.poincare.pureTranslation a)
    (T.poincare.onLabels (T.poincare.pureTranslation (-a)) l) f ψ
  rw [labels_back T hT, tests_sh] at h
  have e : mv T hT a ψ = ⟨T.poincare.onStates (T.poincare.pureTranslation a) ψ.1,
      hT.w2.domainInvariant _ ψ.2⟩ := by
    apply Subtype.ext
    exact (congrArg (fun A : H.Operator => A ψ.1) (T.translationCompatibility a)).symm
  rw [e, ← h]
  change _ = T.translations.operator a _
  rw [T.translationCompatibility]

lemma mv_sum (hT : T.Axioms) (a : Spacetime) {ι : Type} [Fintype ι] (c : ι → ℂ)
    (ψ : ι → T.fields.domain) : mv T hT a (∑ j, c j • ψ j) = ∑ j, c j • mv T hT a (ψ j) := by
  apply Subtype.ext
  change T.translations.operator a _ = _
  push_cast
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl

/-- A translated word is a polynomial combination of translated states. -/
lemma word_shift (hT : T.Axioms) (hP : PolyLabels T) (w : List (L.carrier × YangMills.TestFunction)) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → MvPolynomial Axis ℂ) (ψ : ι → T.fields.domain),
      ∀ a, T.fields.vector (w.map fun b => (b.1, sh a b.2)) = ∑ j, ev a (c j) • mv T hT a (ψ j) := by
  induction w with
  | nil =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => T.fields.vacuum, fun a => ?_⟩
    simp only [Finset.univ_unique, Finset.sum_singleton, ev, map_one, one_smul]
    apply Subtype.ext
    change T.fields.vacuum.1 = T.translations.operator a T.fields.vacuum.1
    rw [← T.translationCompatibility, hT.w2.vacuumInvariant]
  | cons b w ih =>
    obtain ⟨ι, hι, c, ψ, h⟩ := ih
    obtain ⟨m, d, e, he⟩ := hP b.1
    refine ⟨ι × Fin m, inferInstance,
      fun p => c p.1 * MvPolynomial.bind₁ (fun i => -MvPolynomial.X i) (d p.2),
      fun p => T.fields.field (e p.2) b.2 (ψ p.1), fun a => ?_⟩
    change T.fields.field b.1 (sh a b.2) (T.fields.vector (w.map fun b => (b.1, sh a b.2))) = _
    rw [h a, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, field_mv, he (-a), map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
    have h1 : ∀ i, (T.fields.field (ev (-a) (d i) • e i)) b.2 (ψ j) =
        ev (-a) (d i) • T.fields.field (e i) b.2 (ψ j) := fun i => by
      rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    simp_rw [h1]
    rw [mv_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := ev_neg a (d i)
    simp only [ev, map_mul] at h2 ⊢
    rw [h2, mul_smul]

/-- The last factors translated together. -/
lemma tail_shift (hT : T.Axioms) (hP : PolyLabels T) (n : ℕ) : ∀ (l : Fin n → L.carrier)
    (f : Fin n → YangMills.TestFunction) (k : Fin n) (φ : T.fields.domain),
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → MvPolynomial Axis ℂ) (ψ : ι → T.fields.domain)
      (φ' : T.fields.domain), (k.val = 0 → φ' = φ) ∧ ∀ a,
      inner ℂ φ.1 (T.fields.vector (List.ofFn fun i => (l i, if k ≤ i then sh a (f i) else f i))).1 =
        ∑ j, ev a (c j) * inner ℂ φ'.1 (T.translations.operator a (ψ j).1) := by
  induction n with
  | zero => exact fun _ _ k => k.elim0
  | succ n ih =>
    intro l f k φ
    refine Fin.cases ?_ (fun k => ?_) k
    · obtain ⟨ι, hι, c, ψ, h⟩ := word_shift T hT hP (List.ofFn fun i => (l i, f i))
      refine ⟨ι, hι, c, ψ, φ, fun _ => rfl, fun a => ?_⟩
      have h1 : (List.ofFn fun i => (l i, if (0 : Fin (n + 1)) ≤ i then sh a (f i) else f i)) =
          (List.ofFn fun i => (l i, f i)).map fun b => (b.1, sh a b.2) := by
        rw [List.map_ofFn]
        congr 1
      rw [h1, h a]
      push_cast
      rw [inner_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right]; rfl
    · obtain ⟨ι, hι, c, ψ, φ', _, h⟩ := ih (fun i => l i.succ) (fun i => f i.succ) k
        (T.fields.field (T.adjointLabel (l 0)) (conjugateTest (f 0)) φ)
      refine ⟨ι, hι, c, ψ, φ', fun h0 => absurd h0 (by simp), fun a => ?_⟩
      rw [← h a, List.ofFn_succ]
      have h1 : ¬ (k.succ ≤ (0 : Fin (n + 1))) := by simp [Fin.succ_ne_zero]
      simp only [h1, if_false, Fin.succ_le_succ_iff]
      exact move_left T hT _ _ _ _

/-- **Positive energy as a support condition on the vacuum expectation values.** -/
theorem vev_support (hT : T.Axioms) (hP : PolyLabels T) {n : ℕ} (l : Fin n → L.carrier) (k : Fin n)
    (h : YangMills.TestFunction) {U : Set Spacetime} (hU : IsOpen U)
    (hUc : ∀ p ∈ forwardCone, (k.val = 0 → p = 0) → p ∈ U)
    (h0 : ∀ p ∈ U, ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0)
    (f : Fin n → YangMills.TestFunction) :
    ∫ a, h a * T.fields.vacuumExpectation l (fun i => if k ≤ i then sh a (f i) else f i) = 0 := by
  obtain ⟨ι, hι, c, ψ, φ', hφ, hs⟩ := tail_shift T hT hP n l f k T.fields.vacuum
  have hr : (-(2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by simp [Real.pi_ne_zero]
  let U' : Set Spacetime := (fun w => (-(2 * Real.pi)⁻¹ : ℝ)⁻¹ • w) ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (continuous_const_smul _)
  have h1 : ∀ w ∈ U', FourierTransform.fourier h w = 0 := by
    intro w hw
    have h2 := h0 _ hw
    rw [plane_fourier, smul_smul, mul_inv_cancel₀ hr, one_smul] at h2
    exact h2
  choose q hq hq0 using fun j => poly_test h hU' h1 (c j)
  have hq1 : ∀ j, ∀ p ∈ U, ∫ a, q j a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0 := by
    intro j p hp
    rw [plane_fourier]
    refine hq0 j _ ?_
    change (-(2 * Real.pi)⁻¹ : ℝ)⁻¹ • _ ∈ U
    rwa [smul_smul, inv_mul_cancel₀ hr, one_smul]
  have h3 : ∀ a, h a * T.fields.vacuumExpectation l (fun i => if k ≤ i then sh a (f i) else f i) =
      ∑ j, q j a * inner ℂ φ'.1 (T.translations.operator a (ψ j).1) := by
    intro a
    unfold FieldSystem.vacuumExpectation
    rw [hs a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hq]; ring
  simp_rw [h3]
  rw [integral_finsetSum _ fun j _ => mat_int T (q j) _ _]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hk : k.val = 0
  · have h4 : ∀ a, inner ℂ φ'.1 (T.translations.operator a (ψ j).1) =
        inner ℂ T.fields.vacuum.1 (ψ j).1 := by
      intro a
      have h5 : T.translations.operator a T.fields.vacuum.1 = T.fields.vacuum.1 := by
        rw [← T.translationCompatibility, hT.w2.vacuumInvariant]
      rw [hφ hk]
      conv_lhs => rw [← h5]
      exact (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (T.translations.operator a)).1
        (T.translations.unitary a) _ _
    simp_rw [h4]
    rw [integral_mul_const]
    have h6 := hq1 j 0 (hUc 0 zero_cone fun _ => rfl)
    simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h6
    rw [h6, zero_mul]
  · exact mat_zero T hT (fun p hp => hq1 j p (hUc p hp fun h => absurd h hk)) _ _

end Words

end OMA.YMSupport

end

open OMA.YMSupport in
theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro H L T hT hP n l
  exact ⟨form T hT l, fun _ => rfl, fun k h U hU hUc h0 f => vev_support T hT hP l k h hU hUc h0 f⟩
