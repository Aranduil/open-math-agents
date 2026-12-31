import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H2: hypothesis H2 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1
-- Credit: @vince-gonzalez

/-!
# The charge of a conserved current does not depend on the window

Take two admissible windows for the same product of fields.

1. Replace each space window by one large window. The change vanishes near everything that can
   causally influence the product, so by locality it does not contribute (`comm_far`).
2. The two time profiles have the same integral, so their difference is the derivative of a
   compactly supported function `G`. By conservation the change of the charge is minus the flux
   of the current through the side of the window. The large window is one on the causal region
   for all times between the two profiles, so the flux is spacelike to the product and does not
   contribute (`comm_div`, `window_indep`).

So the charges along the sequence of windows are all equal to the charge of any given window, and
the limit is that charge.
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric
open scoped Topology Real InnerProductSpace
open ProbabilityTheory
open scoped ContDiff

noncomputable section

namespace OMA.YMWindow

/-- The boost in the plane of the first space axis and time. -/
def boostMatrix (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![b, 0, 0, a; 0, 1, 0, 0; 0, 0, 1, 0; a, 0, 0, b]

def boostMap (a b : ℝ) : Spacetime →L[ℝ] Spacetime :=
  LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 (boostMatrix a b))

lemma boost_apply (a b : ℝ) (x : Spacetime) (i : Axis) :
    boostMap a b x i = (boostMatrix a b).mulVec x.ofLp i := rfl

lemma boost0 (a b : ℝ) (x : Spacetime) : boostMap a b x 0 = b * x 0 + a * x 3 := by
  rw [boost_apply]; simp [boostMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
lemma boost1 (a b : ℝ) (x : Spacetime) : boostMap a b x 1 = x 1 := by
  rw [boost_apply]; simp [boostMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
lemma boost2 (a b : ℝ) (x : Spacetime) : boostMap a b x 2 = x 2 := by
  rw [boost_apply]; simp [boostMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
lemma boost3 (a b : ℝ) (x : Spacetime) : boostMap a b x 3 = a * x 0 + b * x 3 := by
  rw [boost_apply]; simp [boostMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma boost_inv {a b : ℝ} (h : b ^ 2 - a ^ 2 = 1) (x : Spacetime) :
    boostMap a b (boostMap (-a) b x) = x := by
  ext i
  fin_cases i
  · change boostMap a b (boostMap (-a) b x) 0 = x 0
    rw [boost0, boost0, boost3]
    linear_combination (x 0) * h
  · change boostMap a b (boostMap (-a) b x) 1 = x 1
    rw [boost1, boost1]
  · change boostMap a b (boostMap (-a) b x) 2 = x 2
    rw [boost2, boost2]
  · change boostMap a b (boostMap (-a) b x) 3 = x 3
    rw [boost3, boost0, boost3]
    linear_combination (x 3) * h

lemma boost_det {a b : ℝ} (h : b ^ 2 - a ^ 2 = 1) :
    LinearMap.det (boostMap a b).toLinearMap = 1 := by
  have h1 : LinearMap.det (boostMap a b).toLinearMap = (boostMatrix a b).det := by
    change LinearMap.det (Matrix.toLpLin 2 2 (boostMatrix a b)) = _
    rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  rw [h1]
  simp [boostMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  linear_combination h

lemma spatial_sq (x : Spacetime) : ‖spatial x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

lemma boost_square {a b : ℝ} (h : b ^ 2 - a ^ 2 = 1) (x : Spacetime) :
    minkowskiSquare (boostMap a b x) = minkowskiSquare x := by
  unfold minkowskiSquare
  rw [spatial_sq, spatial_sq, boost0, boost1, boost2]
  change boostMap a b x 3 ^ 2 - _ = x 3 ^ 2 - _
  rw [boost3]
  linear_combination (x 3 ^ 2 - x 0 ^ 2) * h

lemma cone_iff (x : Spacetime) : x ∈ forwardCone ↔ 0 ≤ x 3 ∧ 0 ≤ minkowskiSquare x := by
  change ‖spatial x‖ ≤ x 3 ↔ _ ∧ 0 ≤ x 3 ^ 2 - ‖spatial x‖ ^ 2
  constructor
  · intro h
    have := norm_nonneg (spatial x)
    exact ⟨this.trans h, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    exact le_of_sq_le_sq (by linarith) h1

lemma cone_axis {x : Spacetime} (h : x ∈ forwardCone) : |x 0| ≤ x 3 := by
  have h1 : ‖spatial x‖ ≤ x 3 := h
  refine le_trans ?_ h1
  refine abs_le_of_sq_le_sq (by rw [spatial_sq]; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)])
    (norm_nonneg _)

lemma boost_cone {a b : ℝ} (hb : 0 < b) (h : b ^ 2 - a ^ 2 = 1) {x : Spacetime}
    (hx : x ∈ forwardCone) : boostMap a b x ∈ forwardCone := by
  rw [cone_iff, boost_square h, boost3]
  refine ⟨?_, ((cone_iff x).1 hx).2⟩
  have h1 := cone_axis hx
  have h2 : |a| ≤ b := abs_le_of_sq_le_sq (by linarith) hb.le
  have h3 : |a * x 0| ≤ b * x 3 := by
    rw [abs_mul]
    exact mul_le_mul h2 h1 (abs_nonneg _) hb.le
  linarith [(abs_le.1 h3).1]

def boostUnit {a b : ℝ} (h : b ^ 2 - a ^ 2 = 1) : (Spacetime →L[ℝ] Spacetime)ˣ where
  val := boostMap a b
  inv := boostMap (-a) b
  val_inv := by
    ext1 x
    exact boost_inv h x
  inv_val := by
    ext1 x
    have := boost_inv (a := -a) (b := b) (by linarith [neg_sq a]) x
    rwa [neg_neg] at this

def boost {a b : ℝ} (hb : 0 < b) (h : b ^ 2 - a ^ 2 = 1) : ProperLorentz :=
  ⟨boostUnit h, boost_det h, boost_square h, fun x => ⟨fun hx => by
    have h' : b ^ 2 - (-a) ^ 2 = 1 := by linarith [neg_sq a]
    have h1 := boost_cone hb h' hx
    have h2 : boostMap (-a) b (boostMap a b x) = x := by
      have := boost_inv h' x
      rwa [neg_neg] at this
    change boostMap (-a) b (boostMap a b x) ∈ forwardCone at h1
    rwa [h2] at h1, fun hx => boost_cone hb h hx⟩⟩

/-- Translations are moved through a symmetry by its inverse linear part. -/
lemma translate_conj {H : HilbertSpace} {L : FieldLabels} (A : PoincareAction H L)
    (g : A.Symmetry) (x y : Spacetime) (hxy : (A.coordinates g).1.val.val y = x) :
    A.pureTranslation x * g = g * A.pureTranslation y := by
  apply A.coordinates.injective
  apply Prod.ext
  · apply Subtype.ext
    rw [(A.productCoordinates _ _).1, (A.productCoordinates _ _).1,
      (A.translationCoordinates x).1, (A.translationCoordinates y).1, one_mul, mul_one]
  · rw [(A.productCoordinates _ _).2, (A.productCoordinates _ _).2,
      (A.translationCoordinates x).1, (A.translationCoordinates x).2,
      (A.translationCoordinates y).2, hxy]
    change (A.coordinates g).2 + x = _
    exact add_comm _ _

lemma inner_of_norm {H : HilbertSpace} (U : H.Operator) (hU : ∀ v, ‖U v‖ = ‖v‖)
    (v w : H.carrier) : inner ℂ (U v) (U w) = inner ℂ v w :=
  LinearIsometry.inner_map_map (⟨U.toLinearMap, hU⟩ : H.carrier →ₗᵢ[ℂ] H.carrier) v w

/-- Decay along the first axis, for all fields, gives decay along every boosted axis. -/
lemma boosted_decay {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)
    (hT : T.Axioms) {c : ℝ}
    (hdec : ∀ (l : L.carrier) (f : YangMills.TestFunction),
      HasCompactSupport (f : Spacetime → ℂ) →
      let u := (T.fields.field l f T.fields.vacuum).1
      ∃ A : ℝ, ∀ R : ℝ,
        ‖inner ℂ u (T.translations.operator (EuclideanSpace.single (0 : Axis) R) u) -
          inner ℂ u T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 u‖ ≤
            A * Real.exp (-(c * |R|)))
    (l : L.carrier) (f : YangMills.TestFunction) (hf : HasCompactSupport (f : Spacetime → ℂ))
    {a b : ℝ} (hb : 0 < b) (h : b ^ 2 - a ^ 2 = 1) :
    let u := (T.fields.field l f T.fields.vacuum).1
    ∃ A : ℝ, ∀ R : ℝ,
      ‖inner ℂ u (T.translations.operator
          (boostMap (-a) b (EuclideanSpace.single (0 : Axis) R)) u) -
        inner ℂ u T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 u‖ ≤
          A * Real.exp (-(c * |R|)) := by
  intro u
  let g : T.poincare.Symmetry := T.poincare.coordinates.symm (boost hb h, 0)
  have hg : T.poincare.coordinates g = (boost hb h, 0) := T.poincare.coordinates.apply_symm_apply _
  let U := T.poincare.onStates g
  let f' := T.poincare.onTests g f
  have hf' : HasCompactSupport (f' : Spacetime → ℂ) := by
    have he : (f' : Spacetime → ℂ) = (f : Spacetime → ℂ) ∘ boostMap (-a) b := by
      ext x
      change T.poincare.onTests g f x = _
      rw [T.poincare.pullback, hg]
      simp only [sub_zero]
      rfl
    rw [he]
    refine hf.comp_isClosedEmbedding (g := boostMap (-a) b) ?_
    exact (ContinuousLinearEquiv.unitsEquiv ℝ Spacetime (boostUnit h)⁻¹).toHomeomorph.isClosedEmbedding
  obtain ⟨A, hA⟩ := hdec (T.poincare.onLabels g l) f' hf'
  have hvac : U T.fields.vacuum.1 = T.fields.vacuum.1 := hT.w2.vacuumInvariant g
  have hu : (T.fields.field (T.poincare.onLabels g l) f' T.fields.vacuum).1 = U u := by
    have h1 := hT.w2.fieldCovariance g l f T.fields.vacuum
    have h2 : (⟨T.poincare.onStates g T.fields.vacuum.1,
        hT.w2.domainInvariant g T.fields.vacuum.2⟩ : T.fields.domain) = T.fields.vacuum :=
      Subtype.ext hvac
    rw [h2] at h1
    exact h1.symm
  have hU := inner_of_norm U (T.poincare.unitary g)
  refine ⟨A, fun R => ?_⟩
  have h1 := hA R
  simp only [hu] at h1
  let y := boostMap (-a) b (EuclideanSpace.single (0 : Axis) R)
  have hy : (T.poincare.coordinates g).1.val.val y = EuclideanSpace.single (0 : Axis) R := by
    rw [hg]
    exact boost_inv h _
  have hcomm : T.translations.operator (EuclideanSpace.single (0 : Axis) R) (U u) =
      U (T.translations.operator y u) := by
    rw [← T.translationCompatibility, ← T.translationCompatibility]
    have := congrArg T.poincare.onStates (translate_conj T.poincare g _ y hy)
    rw [T.poincare.composition, T.poincare.composition] at this
    exact DFunLike.congr_fun this u
  have hv1 : inner ℂ (U u) T.fields.vacuum.1 = inner ℂ u T.fields.vacuum.1 := by
    rw [← hU u, hvac]
  have hv2 : inner ℂ T.fields.vacuum.1 (U u) = inner ℂ T.fields.vacuum.1 u := by
    rw [← hU _ u, hvac]
  rw [hcomm, hU, hv1, hv2] at h1
  exact h1

/-- The vacuum has all its energy-momentum at the origin. -/
lemma vacuum_diagonal {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)
    (hT : T.Axioms) :
    T.energyMomentum.diagonal T.fields.vacuum.1 = Measure.dirac 0 := by
  apply Measure.ext_of_charFun
  ext x
  rw [hT.w0.spectralRepresentation, charFun_dirac, ← T.translationCompatibility,
    hT.w2.vacuumInvariant, inner_self_eq_norm_sq_to_K, hT.w1.domain.normalizedVacuum]
  simp

lemma projection_zero {H : HilbertSpace} (P : EnergyMomentumMeasure H) {S : Set Spacetime}
    (hS : MeasurableSet S) {u : H.carrier} (h : P.diagonal u S = 0) : P.projection S u = 0 := by
  have h1 := P.diagonalIdentity hS u
  rw [Measure.real, h] at h1
  have h2 : inner ℂ (P.projection S u) (P.projection S u) = (0 : ℂ) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, P.selfAdjoint hS]
    have h3 := DFunLike.congr_fun (P.intersection hS hS) u
    rw [Set.inter_self] at h3
    change P.projection S (P.projection S u) = P.projection S u at h3
    rw [h3, ← h1]
    simp
  exact inner_self_eq_zero.1 h2

/-- The point at time `t` on the time axis. -/
abbrev tpt (t : ℝ) : Spacetime := EuclideanSpace.single (3 : Axis) t
/-- The point at distance `R` on the first space axis. -/
abbrev spt (R : ℝ) : Spacetime := EuclideanSpace.single (0 : Axis) R

lemma inner_tpt (p : Spacetime) (t : ℝ) : inner ℝ p (tpt t) = t * p 3 := by
  simp [tpt, EuclideanSpace.inner_single_right]
lemma inner_spt (p : Spacetime) (t : ℝ) : inner ℝ p (spt t) = t * p 0 := by
  simp [spt, EuclideanSpace.inner_single_right]

section
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

lemma ae_cone (hT : T.Axioms) (v : H.carrier) :
    ∀ᵐ p ∂(T.energyMomentum.diagonal v), p ∈ forwardCone := by
  have hconeMeas : MeasurableSet forwardCone := by
    have : (forwardCone : Set Spacetime) = {x | ‖spatial x‖ ≤ time x} := rfl
    rw [this]
    refine measurableSet_le ?_ ?_
    · refine Measurable.norm ?_
      unfold spatial
      fun_prop
    · unfold time
      fun_prop
  have h1 := T.energyMomentum.diagonalIdentity hconeMeas.compl v
  rw [hT.w0.positiveEnergy] at h1
  have h2 : (T.energyMomentum.diagonal v).real forwardConeᶜ = 0 := by
    have : ((T.energyMomentum.diagonal v).real forwardConeᶜ : ℂ) = 0 := by
      rw [h1]
      simp
    exact_mod_cast this
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 h2)] with p hp
  exact not_not.1 hp

lemma cone_zero {p : Spacetime} (hp : p ∈ forwardCone) (h : p 3 ≤ 0) : p = 0 := by
  have h1 : ‖spatial p‖ ≤ p 3 := hp
  have h2 : ‖spatial p‖ = 0 := le_antisymm (h1.trans h) (norm_nonneg _)
  have h3 : p 3 = 0 := le_antisymm h ((norm_nonneg _).trans h1)
  have h4 := spatial_sq p
  rw [h2] at h4
  ext i
  fin_cases i
  · change p 0 = 0
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  · change p 1 = 0
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  · change p 2 = 0
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  · exact h3

lemma diag_univ (hT : T.Axioms) (v : H.carrier) :
    (((T.energyMomentum.diagonal v).real univ : ℝ) : ℂ) = inner ℂ v v := by
  rw [T.energyMomentum.diagonalIdentity MeasurableSet.univ, T.energyMomentum.univ]
  rfl

lemma diag_univ' (hT : T.Axioms) (v : H.carrier) :
    (T.energyMomentum.diagonal v).real univ = ‖v‖ ^ 2 := by
  have h := congrArg Complex.re (diag_univ T hT v)
  rw [Complex.ofReal_re] at h
  rw [h]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) v

/-- A phase that is almost surely one is an invariance. -/
lemma invariant_of_phase (hT : T.Axioms) {v : H.carrier} {x : Spacetime}
    (h : ∀ᵐ p ∂(T.energyMomentum.diagonal v), inner ℝ p x = 0) :
    T.translations.operator x v = v := by
  have h1 : inner ℂ v (T.translations.operator x v) = inner ℂ v v := by
    rw [← hT.w0.spectralRepresentation, charFun_apply, ← diag_univ T hT]
    rw [integral_congr_ae (g := fun _ => (1 : ℂ))]
    · simp
    · filter_upwards [h] with p hp
      rw [hp]
      simp
  have h2 : inner ℂ (T.translations.operator x v) v = inner ℂ v v := by
    rw [← inner_conj_symm, h1, inner_conj_symm]
  have h3 := inner_of_norm _ (T.translations.unitary x) v v
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_sub_right,
    inner_sub_right, h1, h2, h3]
  ring

lemma vac_unit (hT : T.Axioms) :
    inner ℂ T.fields.vacuum.1 T.fields.vacuum.1 = (1 : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, hT.w1.domain.normalizedVacuum]
  simp

lemma vac_trans (hT : T.Axioms) (x : Spacetime) :
    T.translations.operator x T.fields.vacuum.1 = T.fields.vacuum.1 := by
  rw [← T.translationCompatibility]
  exact hT.w2.vacuumInvariant _

lemma vec_eq_vac (hT : T.Axioms) {v : H.carrier}
    (h : ∀ᵐ p ∂(T.energyMomentum.diagonal v), p = 0) (h0 : inner ℂ T.fields.vacuum.1 v = 0) :
    v = 0 := by
  obtain ⟨s, hs⟩ := hT.w0.uniqueVacuum v fun x => invariant_of_phase T hT (by
    filter_upwards [h] with p hp
    rw [hp, inner_zero_left])
  rw [← hs, inner_smul_right, vac_unit T hT, mul_one] at h0
  rw [← hs, h0, zero_smul]

/-- The part of `v` with spectrum in `S` has its spectral measure on `S`. -/
lemma ae_projection {S : Set Spacetime} (hS : MeasurableSet S) (v : H.carrier) :
    ∀ᵐ p ∂(T.energyMomentum.diagonal (T.energyMomentum.projection S v)), p ∈ S := by
  have h1 := T.energyMomentum.diagonalIdentity hS.compl (T.energyMomentum.projection S v)
  have h3 := DFunLike.congr_fun (T.energyMomentum.intersection hS.compl hS) v
  change T.energyMomentum.projection Sᶜ (T.energyMomentum.projection S v) = _ at h3
  rw [h3, Set.compl_inter_self, T.energyMomentum.empty] at h1
  have h2 : (T.energyMomentum.diagonal (T.energyMomentum.projection S v)).real Sᶜ = 0 := by
    have : ((T.energyMomentum.diagonal (T.energyMomentum.projection S v)).real Sᶜ : ℂ) = 0 := by
      rw [h1]
      simp
    exact_mod_cast this
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 h2)] with p hp
  exact not_not.1 hp

lemma projection_symm {S : Set Spacetime} (hS : MeasurableSet S) (v w : H.carrier) :
    inner ℂ v (T.energyMomentum.projection S w) = inner ℂ (T.energyMomentum.projection S v) w := by
  conv_lhs => rw [← T.energyMomentum.selfAdjoint hS]
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

lemma projection_vac (hT : T.Axioms) {S : Set Spacetime} (hS : MeasurableSet S)
    (h0 : (0 : Spacetime) ∈ S) :
    T.energyMomentum.projection S T.fields.vacuum.1 = T.fields.vacuum.1 := by
  have hc : T.energyMomentum.projection Sᶜ T.fields.vacuum.1 = 0 := by
    refine projection_zero _ hS.compl ?_
    rw [vacuum_diagonal T hT, Measure.dirac_apply' _ hS.compl]
    simp [h0]
  have h1 := T.energyMomentum.countablyAdditive (fun i => if i = 0 then S else if i = 1 then Sᶜ else ∅)
    (fun i => by
      split_ifs
      · exact hS
      · exact hS.compl
      · exact MeasurableSet.empty)
    (by
      intro i j hij
      simp only [Function.onFun]
      split_ifs <;> first
        | (simp; done)
        | exact disjoint_compl_right
        | exact disjoint_compl_left
        | omega)
    T.fields.vacuum.1
  have h2 : (⋃ i : ℕ, if i = 0 then S else if i = 1 then Sᶜ else ∅) = univ := by
    rw [eq_univ_iff_forall]
    intro x
    by_cases hx : x ∈ S
    · exact mem_iUnion.2 ⟨0, by simpa using hx⟩
    · exact mem_iUnion.2 ⟨1, by simpa using hx⟩
  rw [h2, T.energyMomentum.univ] at h1
  have h3 := hasSum_single (f := fun i : ℕ => T.energyMomentum.projection
    (if i = 0 then S else if i = 1 then Sᶜ else ∅) T.fields.vacuum.1) 0 (by
      intro i hi
      by_cases h1 : i = 1
      · simp [h1, hc]
      · simp [hi, h1, T.energyMomentum.empty])
  have h4 := h1.unique h3
  simpa using h4.symm

/-- With a gap and no vacuum part, all the energy is at least `b`. -/
lemma ae_gap (hT : T.Axioms) {b : ℝ} {v : H.carrier}
    (hgap : T.energyMomentum.projection {p | 0 < time p ∧ time p < b} v = 0)
    (h0 : inner ℂ T.fields.vacuum.1 v = 0) :
    ∀ᵐ p ∂(T.energyMomentum.diagonal v), b ≤ p 3 := by
  have hmt : Measurable (time : Spacetime → ℝ) := by
    unfold time
    fun_prop
  have hS : MeasurableSet {p : Spacetime | 0 < time p ∧ time p < b} :=
    (measurableSet_lt measurable_const hmt).inter (measurableSet_lt hmt measurable_const)
  have hz : T.energyMomentum.projection {0} v = 0 := by
    refine vec_eq_vac T hT (ae_projection T (measurableSet_singleton 0) v) ?_
    rw [projection_symm T (measurableSet_singleton 0), projection_vac T hT
      (measurableSet_singleton 0) rfl, h0]
  have hnull : ∀ {S : Set Spacetime}, MeasurableSet S → T.energyMomentum.projection S v = 0 →
      ∀ᵐ p ∂(T.energyMomentum.diagonal v), p ∉ S := by
    intro S hS h
    have h1 := T.energyMomentum.diagonalIdentity hS v
    rw [h, inner_zero_right] at h1
    exact measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 (by exact_mod_cast h1))
  filter_upwards [hnull hS hgap, hnull (measurableSet_singleton 0) hz, ae_cone T hT v]
    with p h1 h2 h3
  by_contra hb
  refine h1 ⟨?_, not_le.1 hb⟩
  by_contra h4
  exact h2 (cone_zero h3 (not_lt.1 h4))

lemma single_cont (i : Axis) : Continuous fun t : ℝ => (EuclideanSpace.single i t : Spacetime) := by
  have : (fun t : ℝ => (EuclideanSpace.single i t : Spacetime)) =
      fun t => t • (EuclideanSpace.single i (1 : ℝ) : Spacetime) := by
    ext t j
    simp [Pi.single_apply]
  rw [this]
  fun_prop

lemma cont_time (v : H.carrier) : Continuous fun t : ℝ => T.translations.operator (tpt t) v :=
  (T.translations.stronglyContinuous v).comp (single_cont 3)

lemma inner_shift (hT : T.Axioms) (v : H.carrier) (s t : ℝ) :
    inner ℂ (T.translations.operator (tpt s) v) (T.translations.operator (tpt t) v) =
      ∫ p, Complex.exp (((t * p 3 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-s * p 3 : ℝ) : ℂ) * Complex.I) ∂(T.energyMomentum.diagonal v) := by
  have h1 : T.translations.operator (tpt t) v =
      T.translations.operator (tpt s) (T.translations.operator (tpt (t - s)) v) := by
    have := DFunLike.congr_fun (T.translations.add (tpt s) (tpt (t - s))) v
    rw [ContinuousLinearMap.comp_apply] at this
    rw [this]
    congr 2
    ext j
    simp [tpt, Pi.single_apply]
    split_ifs <;> simp
  rw [h1, inner_of_norm _ (T.translations.unitary _), ← hT.w0.spectralRepresentation,
    charFun_apply]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [inner_tpt]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma gauss_phase (v : NNReal) (q : ℝ) :
    ∫ t : ℝ, Complex.exp (((t * q : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 v) =
      Real.exp (-(v * q ^ 2 / 2)) := by
  have h := charFun_gaussianReal (μ := 0) (v := v) q
  rw [charFun_apply_real] at h
  have e : ∀ t : ℝ, ((t * q : ℝ) : ℂ) = (q : ℂ) * t := fun t => by
    push_cast
    ring
  simp_rw [e]
  rw [h, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- Gaussian time averages of a vector with a gap are small. -/
lemma smear_norm (hT : T.Axioms) {b : ℝ} (hb : 0 < b) {ζ : H.carrier}
    (hgap : ∀ᵐ p ∂(T.energyMomentum.diagonal ζ), b ≤ p 3) (v : NNReal) :
    ‖∫ t, T.translations.operator (tpt t) ζ ∂(gaussianReal 0 v)‖ ≤
      Real.exp (-(v * b ^ 2 / 2)) * ‖ζ‖ := by
  let γ := gaussianReal 0 v
  let μ := T.energyMomentum.diagonal ζ
  let V := ∫ t, T.translations.operator (tpt t) ζ ∂γ
  have hint : Integrable (fun t => T.translations.operator (tpt t) ζ) γ :=
    Integrable.of_bound (cont_time T ζ).aestronglyMeasurable ‖ζ‖
      (Eventually.of_forall fun t => (T.translations.unitary _ _).le)
  have hp3 : Measurable fun p : Spacetime => p 3 := by fun_prop
  have hn : ∀ q : ℝ, ‖Complex.exp ((q : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have h1 : ∀ s, inner ℂ (T.translations.operator (tpt s) ζ) V =
      ∫ p, ((Real.exp (-(v * (p 3) ^ 2 / 2)) : ℝ) : ℂ) *
        Complex.exp (((-s * p 3 : ℝ) : ℂ) * Complex.I) ∂μ := by
    intro s
    rw [← integral_inner hint]
    simp_rw [inner_shift T hT ζ s]
    rw [integral_integral_swap]
    · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only
      rw [integral_mul_const, gauss_phase]
    · refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun x => ?_)
      · refine Measurable.aestronglyMeasurable ?_
        simp only [Function.uncurry_def]
        have : Measurable fun x : ℝ × Spacetime => x.2 3 := hp3.comp measurable_snd
        fun_prop
      · simp only [Function.uncurry_def, norm_mul, hn, mul_one, le_refl]
  have h2 : inner ℂ V V = ∫ p, ((Real.exp (-(v * (p 3) ^ 2)) : ℝ) : ℂ) ∂μ := by
    have h3 : inner ℂ V V = ∫ s, inner ℂ (T.translations.operator (tpt s) ζ) V ∂γ := by
      rw [← inner_conj_symm]
      change (starRingEnd ℂ) (inner ℂ V (∫ t, T.translations.operator (tpt t) ζ ∂γ)) = _
      rw [← integral_inner hint, ← integral_conj]
      simp_rw [inner_conj_symm]
    rw [h3]
    simp_rw [h1]
    rw [integral_integral_swap]
    · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only
      rw [integral_const_mul]
      have := gauss_phase v (-(p 3))
      have h5 : ∀ s : ℝ, ((-s * p 3 : ℝ) : ℂ) = ((s * -(p 3) : ℝ) : ℂ) := fun s => by
        push_cast
        ring
      simp_rw [h5]
      rw [this, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    · refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun x => ?_)
      · refine Measurable.aestronglyMeasurable ?_
        simp only [Function.uncurry_def]
        have : Measurable fun x : ℝ × Spacetime => x.2 3 := hp3.comp measurable_snd
        fun_prop
      · simp only [Function.uncurry_def, norm_mul, hn, mul_one]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        have : 0 ≤ (v : ℝ) * (x.2 3) ^ 2 := by positivity
        linarith
  have h4 : ‖V‖ ^ 2 ≤ Real.exp (-(v * b ^ 2)) * ‖ζ‖ ^ 2 := by
    rw [integral_complex_ofReal] at h2
    have h5 : ‖V‖ ^ 2 = ∫ p, Real.exp (-(v * (p 3) ^ 2)) ∂μ := by
      have h6 := congrArg Complex.re h2
      rw [Complex.ofReal_re] at h6
      rw [← h6]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) V).symm
    rw [h5]
    calc _ ≤ ∫ _, Real.exp (-(v * b ^ 2)) ∂μ := by
          refine integral_mono_ae ?_ (integrable_const _) ?_
          · refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p => ?_)
            rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
            have : 0 ≤ (v : ℝ) * (p 3) ^ 2 := by positivity
            linarith
          · filter_upwards [hgap] with p hp
            apply Real.exp_le_exp.2
            have : (v : ℝ) * b ^ 2 ≤ v * (p 3) ^ 2 := by gcongr
            linarith
      _ = _ := by
          rw [integral_const, diag_univ' T hT, smul_eq_mul]
          ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← Real.exp_nat_mul]
  have e : ((2 : ℕ) : ℝ) * -(v * b ^ 2 / 2) = -(v * b ^ 2) := by
    push_cast
    ring
  rw [e]
  exact h4

lemma gauss_tail {b ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ) :
    (gaussianReal 0 (Real.toNNReal (ρ / b))).real {t | ρ < |t|} ≤
      2 * Real.exp (-(b * ρ / 2)) := by
  let v := Real.toNNReal (ρ / b)
  have hv : (v : ℝ) = ρ / b := Real.coe_toNNReal _ (by positivity)
  have hm : ∀ q : ℝ, mgf id (gaussianReal 0 v) q = Real.exp (v * q ^ 2 / 2) := fun q => by
    rw [mgf_id_gaussianReal]
    simp
  have h1 := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := id) ρ hb.le
    (integrable_exp_mul_gaussianReal b)
  have h2 := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := id) (-ρ)
    (neg_nonpos.2 hb.le) (integrable_exp_mul_gaussianReal (-b))
  rw [hm, ← Real.exp_add, hv] at h1 h2
  have e1 : -b * ρ + ρ / b * b ^ 2 / 2 = -(b * ρ / 2) := by field_simp; ring
  have e2 : - -b * -ρ + ρ / b * (-b) ^ 2 / 2 = -(b * ρ / 2) := by field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  calc _ ≤ (gaussianReal 0 v).real ({t | ρ ≤ id t} ∪ {t | id t ≤ -ρ}) := by
        refine measureReal_mono ?_
        intro t ht
        rcases lt_abs.1 (show ρ < |t| from ht) with h | h
        · exact Or.inl h.le
        · exact Or.inr (by change t ≤ -ρ; linarith)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-- Subtract the vacuum part. -/
def conn (v : H.carrier) : H.carrier := v - inner ℂ T.fields.vacuum.1 v • T.fields.vacuum.1

lemma conn_vac (hT : T.Axioms) (v : H.carrier) :
    inner ℂ T.fields.vacuum.1 (conn T v) = 0 := by
  rw [conn, inner_sub_right, inner_smul_right, vac_unit T hT]
  ring

lemma conn_norm (hT : T.Axioms) (v : H.carrier) : ‖conn T v‖ ≤ 2 * ‖v‖ := by
  have h1 : ‖inner ℂ T.fields.vacuum.1 v‖ ≤ ‖v‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) T.fields.vacuum.1 v
    rwa [hT.w1.domain.normalizedVacuum, one_mul] at this
  calc _ ≤ ‖v‖ + ‖inner ℂ T.fields.vacuum.1 v • T.fields.vacuum.1‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_smul, hT.w1.domain.normalizedVacuum]
      linarith

lemma conn_gap (hT : T.Axioms) {b : ℝ} {v : H.carrier}
    (hgap : T.energyMomentum.projection {p | 0 < time p ∧ time p < b} v = 0) :
    ∀ᵐ p ∂(T.energyMomentum.diagonal (conn T v)), b ≤ p 3 := by
  have hmt : Measurable (time : Spacetime → ℝ) := by
    unfold time
    fun_prop
  have hS : MeasurableSet {p : Spacetime | 0 < time p ∧ time p < b} :=
    (measurableSet_lt measurable_const hmt).inter (measurableSet_lt hmt measurable_const)
  refine ae_gap T hT ?_ (conn_vac T hT v)
  have hΩ : T.energyMomentum.projection {p | 0 < time p ∧ time p < b} T.fields.vacuum.1 = 0 := by
    refine projection_zero _ hS ?_
    rw [vacuum_diagonal T hT, Measure.dirac_apply' _ hS]
    have : (0 : Spacetime) ∉ {p : Spacetime | 0 < time p ∧ time p < b} :=
      fun h => lt_irrefl (0 : ℝ) h.1
    simp [this]
  rw [conn, map_sub, map_smul, hgap, hΩ]
  simp

/-- A number seen as a commutator over a long time, with both sides gapped, is small. -/
theorem gaussian_cluster (hT : T.Axioms) {b ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ)
    {ξ ζ a₁ a₂ : H.carrier} {D : ℂ}
    (hξ : T.energyMomentum.projection {p | 0 < time p ∧ time p < b} ξ = 0)
    (hζ : T.energyMomentum.projection {p | 0 < time p ∧ time p < b} ζ = 0)
    (hvac : inner ℂ ξ T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 a₁ =
      inner ℂ a₂ T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 ζ)
    (hD : ∀ t : ℝ, |t| ≤ ρ → inner ℂ (T.translations.operator (tpt t) ξ) a₁ -
      inner ℂ a₂ (T.translations.operator (tpt t) ζ) = D) :
    ‖D‖ ≤ 10 * (‖ξ‖ * ‖a₁‖ + ‖a₂‖ * ‖ζ‖) * Real.exp (-(b * ρ / 2)) := by
  let v := Real.toNNReal (ρ / b)
  have hv : (v : ℝ) = ρ / b := Real.coe_toNNReal _ (by positivity)
  let γ := gaussianReal 0 v
  let Ω := T.fields.vacuum.1
  let K := 2 * (‖ξ‖ * ‖a₁‖ + ‖a₂‖ * ‖ζ‖)
  have hK : 0 ≤ K := by positivity
  let j : ℝ → ℂ := fun t => inner ℂ (T.translations.operator (tpt t) (conn T ξ)) a₁ -
    inner ℂ a₂ (T.translations.operator (tpt t) (conn T ζ))
  have hj : ∀ t, |t| ≤ ρ → j t = D := by
    intro t ht
    rw [← hD t ht]
    simp only [j, conn, map_sub, map_smul, vac_trans T hT, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_conj_symm]
    rw [hvac]
    ring
  have hjb : ∀ t, ‖j t‖ ≤ K := by
    intro t
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (T.translations.operator (tpt t) (conn T ξ)) a₁
    have h2 := norm_inner_le_norm (𝕜 := ℂ) a₂ (T.translations.operator (tpt t) (conn T ζ))
    rw [T.translations.unitary] at h1 h2
    have h3 := mul_le_mul_of_nonneg_right (conn_norm T hT ξ) (norm_nonneg a₁)
    have h4 := mul_le_mul_of_nonneg_left (conn_norm T hT ζ) (norm_nonneg a₂)
    refine (norm_sub_le _ _).trans ?_
    simp only [K]
    linarith
  have hDK : ‖D‖ ≤ K := by
    rw [← hj 0 (by simpa using hρ.le)]
    exact hjb 0
  have hint : ∀ w : H.carrier, Integrable (fun t => T.translations.operator (tpt t) w) γ :=
    fun w => Integrable.of_bound (cont_time T w).aestronglyMeasurable ‖w‖
      (Eventually.of_forall fun t => (T.translations.unitary _ _).le)
  have hji : Integrable j γ := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) K (Eventually.of_forall hjb)
    exact ((cont_time T _).inner continuous_const).sub (continuous_const.inner (cont_time T _))
  have he : (v : ℝ) * b ^ 2 / 2 = b * ρ / 2 := by rw [hv]; field_simp
  have hmean : ‖∫ t, j t ∂γ‖ ≤ K * Real.exp (-(b * ρ / 2)) := by
    have h1 : ∫ t, j t ∂γ = inner ℂ (∫ t, T.translations.operator (tpt t) (conn T ξ) ∂γ) a₁ -
        inner ℂ a₂ (∫ t, T.translations.operator (tpt t) (conn T ζ) ∂γ) := by
      rw [integral_sub ((hint _).inner_const a₁) ((hint _).const_inner a₂),
        integral_inner (hint _)]
      congr 1
      rw [← inner_conj_symm, ← integral_inner (hint _), ← integral_conj]
      simp_rw [inner_conj_symm]
    rw [h1]
    have h2 := smear_norm T hT hb (conn_gap T hT hξ) v
    have h3 := smear_norm T hT hb (conn_gap T hT hζ) v
    rw [he] at h2 h3
    have h2' := h2.trans (mul_le_mul_of_nonneg_left (conn_norm T hT ξ) (Real.exp_nonneg _))
    have h3' := h3.trans (mul_le_mul_of_nonneg_left (conn_norm T hT ζ) (Real.exp_nonneg _))
    have h4 := (norm_inner_le_norm (𝕜 := ℂ)
      (∫ t, T.translations.operator (tpt t) (conn T ξ) ∂γ) a₁).trans
      (mul_le_mul_of_nonneg_right h2' (norm_nonneg _))
    have h5 := (norm_inner_le_norm (𝕜 := ℂ) a₂
      (∫ t, T.translations.operator (tpt t) (conn T ζ) ∂γ)).trans
      (mul_le_mul_of_nonneg_left h3' (norm_nonneg _))
    refine (norm_sub_le _ _).trans ((add_le_add h4 h5).trans (le_of_eq ?_))
    simp only [K]
    ring
  have hrest : ‖∫ t, (D - j t) ∂γ‖ ≤ 2 * K * (2 * Real.exp (-(b * ρ / 2))) := by
    have hm : MeasurableSet {t : ℝ | ρ < |t|} := measurableSet_lt measurable_const (by fun_prop)
    calc _ ≤ ∫ t, ({t : ℝ | ρ < |t|}.indicator (fun _ => 2 * K) t) ∂γ := by
          refine norm_integral_le_of_norm_le ((integrable_const _).indicator hm)
            (Eventually.of_forall fun t => ?_)
          by_cases ht : ρ < |t|
          · rw [indicator_of_mem (show t ∈ {t : ℝ | ρ < |t|} from ht)]
            refine (norm_sub_le _ _).trans ?_
            linarith [hjb t]
          · rw [indicator_of_notMem (show t ∉ {t : ℝ | ρ < |t|} from ht), hj t (not_lt.1 ht)]
            simp
      _ = 2 * K * γ.real {t : ℝ | ρ < |t|} := by
          rw [integral_indicator_const _ hm, smul_eq_mul]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (gauss_tail hb hρ) (by positivity)
  have hsplit : D = ∫ t, j t ∂γ + ∫ t, (D - j t) ∂γ := by
    rw [integral_sub (integrable_const _) hji]
    simp
  calc ‖D‖ = ‖∫ t, j t ∂γ + ∫ t, (D - j t) ∂γ‖ := by rw [← hsplit]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hmean hrest)
    _ = _ := by simp only [K]; ring

lemma boost_cont : Continuous fun q : ℝ × ℝ => boostMap q.1 q.2 := by
  have hm : Continuous fun q : ℝ × ℝ => boostMatrix q.1 q.2 := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [boostMatrix] <;> fun_prop
  let ℓ : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] (Spacetime →L[ℝ] Spacetime) :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ (Matrix.toLpLin 2 2).toLinearMap
  have hℓ : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  exact hℓ.comp hm

lemma boost_id : boostMap 0 1 = ContinuousLinearMap.id ℝ Spacetime := by
  ext x i
  fin_cases i
  · change boostMap 0 1 x 0 = x 0
    rw [boost0]; ring
  · change boostMap 0 1 x 1 = x 1
    rw [boost1]
  · change boostMap 0 1 x 2 = x 2
    rw [boost2]
  · change boostMap 0 1 x 3 = x 3
    rw [boost3]; ring

/-- A vector fixed by all translations along the first axis is fixed in time as well. -/
lemma mautner (hT : T.Axioms) {v : H.carrier}
    (h : ∀ R : ℝ, T.translations.operator (spt R) v = v) (s : ℝ) :
    inner ℂ v (T.translations.operator (tpt s) v) = inner ℂ v v := by
  let a : ℕ → ℝ := fun n => s / ((n : ℝ) + 1)
  let β : ℕ → ℝ := fun n => √(1 + a n ^ 2)
  have hβ : ∀ n, 0 < β n := fun n => Real.sqrt_pos.2 (by positivity)
  have hβ2 : ∀ n, β n ^ 2 - a n ^ 2 = 1 := fun n => by
    simp only [β]
    rw [Real.sq_sqrt (by positivity)]
    ring
  let g : ℕ → T.poincare.Symmetry := fun n =>
    T.poincare.coordinates.symm (boost (hβ n) (hβ2 n), 0)
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [a, div_eq_mul_inv] using hinv.const_mul s
  have hβl : Tendsto β atTop (𝓝 1) := by
    have : Tendsto (fun n => √(1 + a n ^ 2)) atTop (𝓝 √(1 + 0 ^ 2)) :=
      ((ha.pow 2).const_add 1).sqrt
    simpa using this
  have hmap : ∀ {a' β' : ℕ → ℝ}, Tendsto a' atTop (𝓝 0) → Tendsto β' atTop (𝓝 1) →
      Tendsto (fun n => boostMap (a' n) (β' n)) atTop
        (𝓝 (ContinuousLinearMap.id ℝ Spacetime)) := by
    intro a' β' h1 h2
    have h3 := (boost_cont.tendsto ((0 : ℝ), (1 : ℝ))).comp (h1.prodMk_nhds h2)
    rw [← boost_id]
    exact h3
  have hg : Tendsto g atTop (𝓝 1) := by
    have h1 : (1 : T.poincare.Symmetry) = T.poincare.coordinates.symm
        (T.poincare.coordinates 1) := (T.poincare.coordinates.symm_apply_apply 1).symm
    rw [h1]
    refine (T.poincare.coordinates.symm.continuous.tendsto _).comp ?_
    have h2 : T.poincare.coordinates 1 =
        ((T.poincare.coordinates 1).1, (T.poincare.coordinates 1).2) := rfl
    rw [h2, T.poincare.identityCoordinates.2]
    refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
    rw [tendsto_subtype_rng, T.poincare.identityCoordinates.1, Units.isEmbedding_embedProduct.tendsto_nhds_iff]
    refine Tendsto.prodMk_nhds ?_ ?_
    · exact hmap ha hβl
    · refine (MulOpposite.continuous_op.tendsto _).comp ?_
      have h3 : Tendsto (fun n => -a n) atTop (𝓝 0) := by simpa using ha.neg
      exact hmap h3 hβl
  have hU : Tendsto (fun n => T.poincare.onStates (g n) v) atTop (𝓝 v) := by
    have := (T.poincare.stronglyContinuous v).tendsto 1
    rw [T.poincare.identity] at this
    exact this.comp hg
  let N : ℕ → ℝ := fun n => (n : ℝ) + 1
  let y : ℕ → Spacetime := fun n => boostMap (a n) (β n) (spt (N n)) - spt (N n)
  have hy : Tendsto y atTop (𝓝 (tpt s)) := by
    have he : ∀ n, y n = spt (N n * (β n - 1)) + tpt s := by
      intro n
      have hN : N n * a n = s := by
        simp only [N, a]
        field_simp
      ext i
      fin_cases i
      · change boostMap (a n) (β n) (spt (N n)) 0 - spt (N n) 0 = _
        rw [boost0]
        simp [spt, tpt]
        ring
      · change boostMap (a n) (β n) (spt (N n)) 1 - spt (N n) 1 = _
        rw [boost1]
        simp [spt, tpt]
      · change boostMap (a n) (β n) (spt (N n)) 2 - spt (N n) 2 = _
        rw [boost2]
        simp [spt, tpt]
      · change boostMap (a n) (β n) (spt (N n)) 3 - spt (N n) 3 = _
        rw [boost3]
        simp [spt, tpt]
        linarith
    have h0 : Tendsto (fun n => N n * (β n - 1)) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun n : ℕ => s ^ 2 * ((n : ℝ) + 1)⁻¹) (fun n => ?_) (fun n => ?_)
        (by simpa using hinv.const_mul (s ^ 2))
      · refine mul_nonneg (by positivity) (sub_nonneg.2 (Real.one_le_sqrt.2 ?_))
        linarith [sq_nonneg (a n)]
      · have h1 : β n - 1 ≤ a n ^ 2 := by
          have h2 : β n ≤ 1 + a n ^ 2 := by
            refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
            nlinarith [sq_nonneg (a n)]
          linarith
        have h3 : N n * a n ^ 2 = s ^ 2 * ((n : ℝ) + 1)⁻¹ := by
          simp only [N, a]
          field_simp
        rw [← h3]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    simp_rw [funext he]
    have := ((single_cont 0).tendsto 0).comp h0
    have h1 : (EuclideanSpace.single (0 : Axis) (0 : ℝ) : Spacetime) = 0 := by simp
    rw [h1] at this
    simpa using this.add_const (tpt s)
  have hkey : ∀ n, inner ℂ v (T.poincare.onStates (g n) v) =
      inner ℂ v (T.translations.operator (y n) (T.poincare.onStates (g n) v)) := by
    intro n
    have hgn : T.poincare.coordinates (g n) = (boost (hβ n) (hβ2 n), 0) :=
      T.poincare.coordinates.apply_symm_apply _
    have hc := congrArg T.poincare.onStates (translate_conj T.poincare (g n)
      (boostMap (a n) (β n) (spt (N n))) (spt (N n)) (by rw [hgn]; rfl))
    rw [T.poincare.composition, T.poincare.composition, T.translationCompatibility,
      T.translationCompatibility] at hc
    have hc' := DFunLike.congr_fun hc v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h] at hc'
    have h1 : T.translations.operator (boostMap (a n) (β n) (spt (N n)))
        (T.poincare.onStates (g n) v) = T.translations.operator (spt (N n))
          (T.translations.operator (y n) (T.poincare.onStates (g n) v)) := by
      have := DFunLike.congr_fun (T.translations.add (spt (N n)) (y n))
        (T.poincare.onStates (g n) v)
      rw [ContinuousLinearMap.comp_apply] at this
      rw [this]
      simp [y]
    calc _ = inner ℂ v (T.translations.operator (boostMap (a n) (β n) (spt (N n)))
          (T.poincare.onStates (g n) v)) := by rw [hc']
      _ = inner ℂ (T.translations.operator (spt (N n)) v) (T.translations.operator (spt (N n))
          (T.translations.operator (y n) (T.poincare.onStates (g n) v))) := by rw [h1, h]
      _ = _ := inner_of_norm _ (T.translations.unitary _) _ _
  have hl1 : Tendsto (fun n => inner ℂ v (T.poincare.onStates (g n) v)) atTop
      (𝓝 (inner ℂ v v)) := tendsto_const_nhds.inner hU
  have hl2 : Tendsto (fun n => inner ℂ v (T.translations.operator (y n)
      (T.poincare.onStates (g n) v))) atTop
      (𝓝 (inner ℂ v (T.translations.operator (tpt s) v))) := by
    refine tendsto_const_nhds.inner ?_
    have h1 : Tendsto (fun n => T.translations.operator (y n) v) atTop
        (𝓝 (T.translations.operator (tpt s) v)) :=
      ((T.translations.stronglyContinuous v).tendsto _).comp hy
    have h2 : Tendsto (fun n => T.translations.operator (y n)
        (T.poincare.onStates (g n) v - v)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [T.translations.unitary]
      rw [← tendsto_zero_iff_norm_tendsto_zero]
      simpa using hU.sub_const v
    simpa using h2.add h1
  simp_rw [hkey] at hl1
  exact tendsto_nhds_unique hl2 hl1

/-- The large-distance limit of a two-point function is its vacuum part. -/
theorem limit_is_vacuum (hT : T.Axioms) (u : H.carrier) {l : ℂ}
    (hl : Tendsto (fun R : ℝ => inner ℂ u (T.translations.operator (spt R) u)) atTop (𝓝 l)) :
    l = inner ℂ u T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 u := by
  let w := conn T u
  let μ := T.energyMomentum.diagonal w
  have hS : MeasurableSet {p : Spacetime | p 0 = 0} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  let v := T.energyMomentum.projection {p : Spacetime | p 0 = 0} w
  have hae : ∀ᵐ p ∂(T.energyMomentum.diagonal v), p 0 = 0 := ae_projection T hS w
  have hinv : ∀ R : ℝ, T.translations.operator (spt R) v = v := fun R =>
    invariant_of_phase T hT (by
      filter_upwards [hae] with p hp
      rw [inner_spt, hp, mul_zero])
  have hv0 : v = 0 := by
    let e3 : Spacetime → ℝ := fun p => p 3
    have he3 : Measurable e3 := by
      simp only [e3]
      fun_prop
    have hmap : (T.energyMomentum.diagonal v).map e3 =
        (T.energyMomentum.diagonal v).map (fun _ => (0 : ℝ)) := by
      apply Measure.ext_of_charFun
      ext s
      rw [charFun_apply_real, charFun_apply_real, integral_map he3.aemeasurable (by fun_prop),
        integral_map (by fun_prop) (by fun_prop)]
      have h1 := mautner T hT hinv s
      rw [← hT.w0.spectralRepresentation, charFun_apply, ← diag_univ T hT] at h1
      simp_rw [inner_tpt] at h1
      simpa [e3] using h1
    refine vec_eq_vac T hT ?_ ?_
    · have h2 : ∀ᵐ p ∂(T.energyMomentum.diagonal v), p 3 = 0 := by
        have h3 : ∀ᵐ q : ℝ ∂((T.energyMomentum.diagonal v).map e3), q = 0 := by
          rw [hmap]
          exact (ae_map_iff (p := fun q : ℝ => q = 0) (by fun_prop)
            (measurableSet_singleton 0)).2 (by simp)
        exact (ae_map_iff (p := fun q : ℝ => q = 0) he3.aemeasurable
          (measurableSet_singleton 0)).1 h3
      filter_upwards [h2, ae_cone T hT v] with p h3 h4
      exact cone_zero h4 h3.le
    · rw [projection_symm T hS, projection_vac T hT hS (by simp)]
      exact conn_vac T hT u
  have hne : ∀ᵐ p ∂μ, p 0 ≠ 0 := by
    have h1 := T.energyMomentum.diagonalIdentity hS w
    rw [show T.energyMomentum.projection {p : Spacetime | p 0 = 0} w = 0 from hv0,
      inner_zero_right] at h1
    exact measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 (by exact_mod_cast h1))
  have hchar : ∀ R, inner ℂ w (T.translations.operator (spt R) w) =
      inner ℂ u (T.translations.operator (spt R) u) -
        inner ℂ u T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 u := by
    intro R
    have h1 : inner ℂ T.fields.vacuum.1 (T.translations.operator (spt R) u) =
        inner ℂ T.fields.vacuum.1 u := by
      have := inner_of_norm _ (T.translations.unitary (spt R)) T.fields.vacuum.1 u
      rwa [vac_trans T hT] at this
    simp only [w, conn, map_sub, map_smul, vac_trans T hT, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, h1, vac_unit T hT, inner_conj_symm]
    ring
  have hl' : Tendsto (fun R : ℝ => inner ℂ w (T.translations.operator (spt R) w)) atTop
      (𝓝 (l - inner ℂ u T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 u)) := by
    simp_rw [hchar]
    exact hl.sub_const _
  let F : ℝ → ℂ := fun R => inner ℂ w (T.translations.operator (spt R) w)
  have hFc : Continuous F := continuous_const.inner
    ((T.translations.stronglyContinuous w).comp (single_cont 0))
  have hF : ∀ R, F R = ∫ p, Complex.exp (((R * p 0 : ℝ) : ℂ) * Complex.I) ∂μ := by
    intro R
    simp only [F]
    rw [← hT.w0.spectralRepresentation, charFun_apply]
    simp_rw [inner_spt]
    rfl
  have hFb : ∀ R, ‖F R‖ ≤ ‖w‖ * ‖w‖ := fun R => by
    have := norm_inner_le_norm (𝕜 := ℂ) w (T.translations.operator (spt R) w)
    rwa [T.translations.unitary] at this
  have hA : Tendsto (fun n : ℕ => ∫ t in (0 : ℝ)..1, F (((n : ℝ) + 1) * t)) atTop
      (𝓝 (∫ _ in (0 : ℝ)..1, (l - inner ℂ u T.fields.vacuum.1 *
        inner ℂ T.fields.vacuum.1 u))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => ‖w‖ * ‖w‖) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun n => (hFc.comp (by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun t _ => hFb _
    · refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      exact hl'.comp ((tendsto_atTop_add_const_right _ (1 : ℝ)
        tendsto_natCast_atTop_atTop).atTop_mul_const ht.1)
  have hswap : ∀ n : ℕ, ∫ t in (0 : ℝ)..1, F (((n : ℝ) + 1) * t) =
      ∫ p, (∫ t in (0 : ℝ)..1, Complex.exp (((((n : ℝ) + 1) * t * p 0 : ℝ) : ℂ) *
        Complex.I)) ∂μ := by
    intro n
    simp_rw [hF, intervalIntegral.integral_of_le zero_le_one]
    rw [integral_integral_swap]
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun x => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      simp only [Function.uncurry_def]
      have : Measurable fun x : ℝ × Spacetime => x.2 0 :=
        (show Measurable fun p : Spacetime => p 0 by fun_prop).comp measurable_snd
      fun_prop
    · simp only [Function.uncurry_def]
      rw [Complex.norm_exp_ofReal_mul_I]
  have hB : Tendsto (fun n : ℕ => ∫ t in (0 : ℝ)..1, F (((n : ℝ) + 1) * t)) atTop (𝓝 0) := by
    simp_rw [hswap]
    have h0 : (0 : ℂ) = ∫ _, (0 : ℂ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
      (integrable_const _) (fun n => ?_) ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
      simp only [Function.uncurry_def]
      fun_prop
    · refine Eventually.of_forall fun p => ?_
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t _ => ?_).trans
        (by simp)
      rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hne] with p hp
      have hinvn : Tendsto (fun n : ℕ => 2 * |p 0|⁻¹ * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        have : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa using this.const_mul (2 * |p 0|⁻¹)
      refine squeeze_zero_norm (fun n => ?_) hinvn
      have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      let c : ℂ := ((((n : ℝ) + 1) * p 0 : ℝ) : ℂ) * Complex.I
      have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast mul_ne_zero hN.ne' hp) Complex.I_ne_zero
      have h1 : ∀ t : ℝ, Complex.exp (((((n : ℝ) + 1) * t * p 0 : ℝ) : ℂ) * Complex.I) =
          Complex.exp (c * t) := fun t => by
        congr 1
        simp only [c]
        push_cast
        ring
      simp_rw [h1]
      rw [integral_exp_mul_complex hc, norm_div]
      have h2 : ‖c‖ = ((n : ℝ) + 1) * |p 0| := by
        simp only [c, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
          abs_of_pos hN]
      have h3 : ‖Complex.exp (c * (1 : ℝ)) - Complex.exp (c * (0 : ℝ))‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [← h1, ← h1, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
        norm_num
      rw [h2]
      have hp' : 0 < |p 0| := abs_pos.2 hp
      calc _ ≤ 2 / (((n : ℝ) + 1) * |p 0|) := by gcongr
        _ = _ := by field_simp
  have := tendsto_nhds_unique hA hB
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at this
  exact sub_eq_zero.1 this
end

/-- Translation of a test function. -/
abbrev sh (x : Spacetime) : YangMills.TestFunction →L[ℂ] YangMills.TestFunction :=
  SchwartzMap.compSubConstCLM ℂ x

lemma sh_apply (x : Spacetime) (f : YangMills.TestFunction) (y : Spacetime) :
    sh x f y = f (y - x) := rfl

lemma conj_apply (f : YangMills.TestFunction) (y : Spacetime) :
    conjugateTest f y = (starRingEnd ℂ) (f y) := rfl

lemma conj_sh (x : Spacetime) (f : YangMills.TestFunction) :
    conjugateTest (sh x f) = sh x (conjugateTest f) := by
  ext y
  rfl

lemma conj_tsupport (f : YangMills.TestFunction) :
    tsupport (conjugateTest f : Spacetime → ℂ) = tsupport (f : Spacetime → ℂ) := by
  unfold tsupport
  congr 1
  ext y
  simp [Function.mem_support, conj_apply]

lemma sh_tsupport {x : Spacetime} {f : YangMills.TestFunction} {y : Spacetime}
    (h : y ∈ tsupport (sh x f : Spacetime → ℂ)) : y - x ∈ tsupport (f : Spacetime → ℂ) := by
  have h1 : (sh x f : Spacetime → ℂ) = (f : Spacetime → ℂ) ∘ fun y => y - x := rfl
  rw [h1] at h
  exact tsupport_comp_subset_preimage (f : Spacetime → ℂ) (f := fun y => y - x) (by fun_prop) h

section
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

lemma trans_field (hT : T.Axioms)
    (htriv : ∀ x l, T.poincare.onLabels (T.poincare.pureTranslation x) l = l)
    (x : Spacetime) (l : L.carrier) (f : YangMills.TestFunction) (ψ φ : T.fields.domain)
    (h : T.translations.operator x ψ.1 = φ.1) :
    T.translations.operator x (T.fields.field l f ψ).1 = (T.fields.field l (sh x f) φ).1 := by
  have h1 := hT.w2.fieldCovariance (T.poincare.pureTranslation x) l f ψ
  have h2 : T.poincare.onTests (T.poincare.pureTranslation x) f = sh x f := by
    ext y
    rw [T.poincare.pullback, (T.poincare.translationCoordinates x).1,
      (T.poincare.translationCoordinates x).2]
    simp [sh_apply]
  have h3 : (⟨T.poincare.onStates (T.poincare.pureTranslation x) ψ.1,
      hT.w2.domainInvariant (T.poincare.pureTranslation x) ψ.2⟩ : T.fields.domain) = φ := by
    apply Subtype.ext
    change T.poincare.onStates (T.poincare.pureTranslation x) ψ.1 = φ.1
    rw [T.translationCompatibility, h]
  rw [h3, h2, htriv, T.translationCompatibility] at h1
  exact h1

lemma trans_one (hT : T.Axioms)
    (htriv : ∀ x l, T.poincare.onLabels (T.poincare.pureTranslation x) l = l)
    (x : Spacetime) (l : L.carrier) (f : YangMills.TestFunction) :
    T.translations.operator x (T.fields.field l f T.fields.vacuum).1 =
      (T.fields.field l (sh x f) T.fields.vacuum).1 :=
  trans_field T hT htriv x l f _ _ (vac_trans T hT x)

lemma flip_adj (hT : T.Axioms) (l : L.carrier) (f : YangMills.TestFunction)
    (a b : T.fields.domain) :
    inner ℂ a.1 (T.fields.field l f b).1 =
      inner ℂ (T.fields.field (T.adjointLabel l) (conjugateTest f) a).1 b.1 := by
  rw [← inner_conj_symm, hT.w1.adjoint, inner_conj_symm]

/-- Two spacelike fields on the vacuum are controlled by one-point data. -/
lemma two_norm (hT : T.Axioms) (p q : L.carrier) {F K : YangMills.TestFunction}
    (h : FieldSystem.SpacelikeSeparated F K) :
    ‖(T.fields.field p F (T.fields.field q K T.fields.vacuum)).1‖ ^ 2 ≤
      ‖(T.fields.field (T.adjointLabel q) (conjugateTest K)
        (T.fields.field q K T.fields.vacuum)).1‖ *
      ‖(T.fields.field (T.adjointLabel p) (conjugateTest F)
        (T.fields.field p F T.fields.vacuum)).1‖ := by
  have h' : FieldSystem.SpacelikeSeparated (conjugateTest F) K := by
    intro x hx y hy
    rw [conj_tsupport] at hx
    exact h x hx y hy
  have h1 : inner ℂ (T.fields.field p F (T.fields.field q K T.fields.vacuum)).1
      (T.fields.field p F (T.fields.field q K T.fields.vacuum)).1 =
      inner ℂ (T.fields.field (T.adjointLabel q) (conjugateTest K)
        (T.fields.field q K T.fields.vacuum)).1
      (T.fields.field (T.adjointLabel p) (conjugateTest F)
        (T.fields.field p F T.fields.vacuum)).1 := by
    rw [hT.w1.adjoint, hT.w3.locality p q F K h, hT.w3.locality (T.adjointLabel p) q _ K h',
      flip_adj T hT]
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (T.fields.field (T.adjointLabel q) (conjugateTest K)
        (T.fields.field q K T.fields.vacuum)).1
      (T.fields.field (T.adjointLabel p) (conjugateTest F)
        (T.fields.field p F T.fields.vacuum)).1
  rw [← h1, inner_self_eq_norm_sq_to_K] at h2
  simpa using h2
end

/-! ### The windows -/

/-- One tile of a smooth partition of unity on the line. -/
def tile (s : ℝ) : ℝ := Real.smoothTransition (s + 1) - Real.smoothTransition s

lemma tile_smooth : ContDiff ℝ ∞ tile := by
  unfold tile
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).sub Real.smoothTransition.contDiff

lemma tile_zero {s : ℝ} (h : 1 < |s|) : tile s = 0 := by
  unfold tile
  rcases lt_abs.1 h with h | h
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le h.le, sub_self]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

lemma tile_sum (n : ℕ) (s : ℝ) : ∑ k ∈ Finset.Icc (-(n : ℤ)) n, tile (s - k) =
    Real.smoothTransition (s + n + 1) - Real.smoothTransition (s - n) := by
  induction n with
  | zero => simp [tile]
  | succ n ih =>
    have h1 : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n : ℤ) + 1)) (insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) n)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    rw [h1, Finset.sum_insert, Finset.sum_insert, ih]
    · unfold tile
      push_cast
      have e1 : s - (-1 + -(n : ℝ)) = s + n + 1 := by ring
      have e2 : s - -((n : ℝ) + 1) = s + n + 1 := by ring
      have e3 : s - ((n : ℝ) + 1) + 1 = s - n := by ring
      have e4 : s + ((n : ℝ) + 1) + 1 = s + n + 1 + 1 := by ring
      simp only [e1, e2, e3, e4]
      ring
    · simp only [Finset.mem_Icc]
      omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]
      omega

/-- The unit bump in time. -/
def bump0 : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
def g0 : ℝ → ℝ := bump0.normed volume

lemma g0_smooth : ContDiff ℝ ∞ g0 := bump0.contDiff_normed
lemma g0_int : ∫ s, g0 s = 1 := bump0.integral_normed
lemma g0_supp : HasCompactSupport g0 := bump0.hasCompactSupport_normed
lemma g0_tsupport {s : ℝ} (h : s ∈ tsupport g0) : |s| ≤ 1 := by
  have h1 : tsupport g0 = closedBall 0 1 := bump0.tsupport_normed_eq
  rw [h1] at h
  simpa using h
lemma g0_zero {s : ℝ} (h : 1 < |s|) : g0 s = 0 := by
  by_contra hne
  exact absurd (g0_tsupport (subset_tsupport _ hne)) (not_le.2 h)

lemma coord_le (x : Spacetime) (i : Axis) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

def tileFun (x : Spacetime) : ℂ := ((g0 (x 3) * ∏ i : Fin 3, tile (x i.castSucc) : ℝ) : ℂ)

lemma tileFun_smooth : ContDiff ℝ ∞ tileFun := by
  unfold tileFun
  refine Complex.ofRealCLM.contDiff.comp (ContDiff.mul (g0_smooth.comp (by fun_prop)) ?_)
  exact contDiff_prod fun i _ => tile_smooth.comp (by fun_prop)

lemma tileFun_supp : HasCompactSupport tileFun := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Spacetime) 2) fun x hx => ?_
  have h3 : |x 3| ≤ 1 := by
    by_contra h
    exact hx (by simp [tileFun, g0_zero (not_le.1 h)])
  have hi : ∀ i : Fin 3, |x i.castSucc| ≤ 1 := by
    intro i
    by_contra h
    refine hx ?_
    unfold tileFun
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (tile_zero (not_le.1 h))]
    simp
  rw [mem_closedBall_zero_iff]
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  have h0 := (sq_le_one_iff_abs_le_one _).2 (hi 0)
  have h1 := (sq_le_one_iff_abs_le_one _).2 (hi 1)
  have h2 := (sq_le_one_iff_abs_le_one _).2 (hi 2)
  have h3' := (sq_le_one_iff_abs_le_one _).2 h3
  change x 0 ^ 2 ≤ 1 at h0
  change x 1 ^ 2 ≤ 1 at h1
  change x 2 ^ 2 ≤ 1 at h2
  linarith

def tileTest : YangMills.TestFunction := tileFun_supp.toSchwartzMap tileFun_smooth

def lat (j : Fin 3 → ℤ) : Spacetime :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => (j i : ℝ)) 0)

lemma lat_space (j : Fin 3 → ℤ) (i : Fin 3) : lat j i.castSucc = j i := by
  simp [lat]
lemma lat_time (j : Fin 3 → ℤ) : lat j 3 = 0 := by
  change (Fin.snoc (α := fun _ => ℝ) (fun i => (j i : ℝ)) 0 : Fin 4 → ℝ) (Fin.last 3) = 0
  exact Fin.snoc_last (α := fun _ => ℝ) _ _

def cube (n : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

def win (n : ℕ) : YangMills.TestFunction := ∑ j ∈ cube n, sh (lat j) tileTest

def chi (n : ℕ) (y : Space) : ℝ :=
  ∏ i : Fin 3, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, tile (y i - k)

lemma win_apply (n : ℕ) (x : Spacetime) :
    win n x = ((g0 (time x) * chi n (spatial x) : ℝ) : ℂ) := by
  have h1 : win n x = ∑ j ∈ cube n, tileFun (x - lat j) := by
    unfold win
    rw [SchwartzMap.sum_apply]
    rfl
  rw [h1, chi, Finset.prod_univ_sum, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold tileFun
  have h2 : (x - lat j) 3 = time x := by
    change x 3 - lat j 3 = x 3
    rw [lat_time, sub_zero]
  have h3 : ∀ i : Fin 3, (x - lat j) i.castSucc = spatial x i - j i := fun i => by
    change x i.castSucc - lat j i.castSucc = _
    rw [lat_space]
    rfl
  simp only [h2, h3]

lemma chi_smooth (n : ℕ) : ContDiff ℝ ∞ (chi n) := by
  unfold chi
  exact contDiff_prod fun i _ => ContDiff.sum fun k _ => tile_smooth.comp (by fun_prop)

lemma chi_one {n : ℕ} {y : Space} (h : ∀ i, |y i| ≤ n) : chi n y = 1 := by
  unfold chi
  refine Finset.prod_eq_one fun i _ => ?_
  have := abs_le.1 (h i)
  rw [tile_sum, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

lemma chi_zero {n : ℕ} {y : Space} {i : Fin 3} (h : (n : ℝ) + 1 < |y i|) : chi n y = 0 := by
  unfold chi
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [tile_sum]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases lt_abs.1 h with h | h
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

lemma chi_supp (n : ℕ) : HasCompactSupport (chi n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Space) (2 * ((n : ℝ) + 1))) fun y hy => ?_
  have hi : ∀ i : Fin 3, |y i| ≤ (n : ℝ) + 1 := fun i => by
    by_contra h
    exact hy (chi_zero (not_le.1 h))
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [mem_closedBall_zero_iff]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (hi 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hi 1) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (hi 2) 2
  nlinarith

lemma win_norm {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L) (hT : T.Axioms)
    (htriv : ∀ x l, T.poincare.onLabels (T.poincare.pureTranslation x) l = l)
    (l : L.carrier) (n : ℕ) :
    ‖(T.fields.field l (win n) T.fields.vacuum).1‖ ≤
      (2 * (n : ℝ) + 1) ^ 3 * ‖(T.fields.field l tileTest T.fields.vacuum).1‖ := by
  have h1 : (T.fields.field l (win n) T.fields.vacuum).1 =
      ∑ j ∈ cube n, T.translations.operator (lat j)
        (T.fields.field l tileTest T.fields.vacuum).1 := by
    simp_rw [trans_one T hT htriv]
    unfold win
    rw [map_sum, LinearMap.sum_apply, Submodule.coe_sum]
  rw [h1]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [T.translations.unitary]
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg _)
  unfold cube
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [this]
  push_cast
  simp

lemma win_norm_conj {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)
    (hT : T.Axioms)
    (htriv : ∀ x l, T.poincare.onLabels (T.poincare.pureTranslation x) l = l)
    (l : L.carrier) (n : ℕ) :
    ‖(T.fields.field l (conjugateTest (win n)) T.fields.vacuum).1‖ ≤
      (2 * (n : ℝ) + 1) ^ 3 * ‖(T.fields.field l tileTest T.fields.vacuum).1‖ := by
  have : conjugateTest (win n) = win n := by
    ext x
    rw [conj_apply, win_apply, Complex.conj_ofReal]
  rw [this]
  exact win_norm T hT htriv l n

/-- Points whose first space coordinates are far apart are spacelike. -/
lemma spacelike_of_coord {x y : Spacetime} (h : |x 3 - y 3| < |x 0 - y 0|) :
    x - y ∈ spacelike := by
  change minkowskiSquare (x - y) < 0
  unfold minkowskiSquare
  rw [spatial_sq]
  change (x 3 - y 3) ^ 2 - ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2) < 0
  have := sq_lt_sq.2 h
  nlinarith [sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]

lemma win_tsupport {n : ℕ} {t : ℝ} {x : Spacetime}
    (h : x ∈ tsupport (sh (tpt t) (win n) : Spacetime → ℂ)) :
    |x 3 - t| ≤ 1 ∧ |x 0| ≤ (n : ℝ) + 1 := by
  have hc : IsClosed {x : Spacetime | |x 3 - t| ≤ 1 ∧ |x 0| ≤ (n : ℝ) + 1} :=
    (isClosed_le (f := fun x : Spacetime => |x 3 - t|) (by fun_prop) continuous_const).inter
      (isClosed_le (f := fun x : Spacetime => |x 0|) (by fun_prop) continuous_const)
  refine closure_minimal (fun y hy => ?_) hc h
  have hy' : win n (y - tpt t) ≠ 0 := hy
  rw [win_apply] at hy'
  have e1 : time (y - tpt t) = y 3 - t := by
    change y 3 - tpt t 3 = _
    simp [tpt]
  have e2 : spatial (y - tpt t) 0 = y 0 := by
    change y 0 - tpt t 0 = _
    simp [tpt]
  constructor
  · by_contra hh
    exact hy' (by rw [e1, g0_zero (not_le.1 hh)]; simp)
  · by_contra hh
    exact hy' (by rw [chi_zero (i := 0) (by rw [e2]; exact not_le.1 hh)]; simp)

section
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

/-- Apply a word of smeared fields to a state. -/
def app (w : List (L.carrier × YangMills.TestFunction)) (ψ : T.fields.domain) :
    T.fields.domain := w.foldr (fun a φ => T.fields.field a.1 a.2 φ) ψ

/-- Move every point of a word along the first axis; labels are kept. -/
def shw (r : ℝ) (w : List (L.carrier × YangMills.TestFunction)) :
    List (L.carrier × YangMills.TestFunction) := w.map fun a => (a.1, sh (spt r) a.2)

def Cs (w : List (L.carrier × YangMills.TestFunction)) : Prop :=
  ∀ a ∈ w, HasCompactSupport (a.2 : Spacetime → ℂ)

lemma sh_cs {f : YangMills.TestFunction} (hf : HasCompactSupport (f : Spacetime → ℂ))
    (x : Spacetime) : HasCompactSupport (sh x f : Spacetime → ℂ) :=
  hf.comp_homeomorph (Homeomorph.subRight x)

lemma sh_sh (x y : Spacetime) (f : YangMills.TestFunction) : sh x (sh y f) = sh (x + y) f := by
  ext z
  simp only [sh_apply]
  congr 1
  abel

lemma sh_zero (f : YangMills.TestFunction) : sh 0 f = f := by
  ext z
  simp [sh_apply]

lemma shw_cs {w : List (L.carrier × YangMills.TestFunction)} (hw : Cs w) (r : ℝ) :
    Cs (shw r w) := by
  intro a ha
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
  exact sh_cs (hw c hc) _

lemma shw_shw (r s : ℝ) (w : List (L.carrier × YangMills.TestFunction)) :
    shw r (shw s w) = shw (r + s) w := by
  unfold shw
  rw [List.map_map]
  refine List.map_congr_left fun a _ => ?_
  have e : (spt r + spt s : Spacetime) = spt (r + s) := by
    ext i
    simp only [spt, PiLp.add_apply, PiLp.single_apply]
    split_ifs <;> simp
  simp only [Function.comp_apply, sh_sh, e]

lemma shw_zero (w : List (L.carrier × YangMills.TestFunction)) : shw 0 w = w := by
  unfold shw
  have : (spt 0 : Spacetime) = 0 := by simp [spt]
  simp [this, sh_zero]

lemma word_bound {w : List (L.carrier × YangMills.TestFunction)} (hw : Cs w) :
    ∃ r : ℝ, ∀ a ∈ w, ∀ z ∈ tsupport (a.2 : Spacetime → ℂ), ‖z‖ ≤ r := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons a w ih =>
    obtain ⟨r, hr⟩ := ih fun c hc => hw c (List.mem_cons_of_mem _ hc)
    obtain ⟨r', hr'⟩ := (hw a List.mem_cons_self).isCompact.isBounded.subset_closedBall 0
    refine ⟨max r r', fun c hc z hz => ?_⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact (mem_closedBall_zero_iff.1 (hr' hz)).trans (le_max_right _ _)
    · exact (hr c hc z hz).trans (le_max_left _ _)

lemma app_adj (hT : T.Axioms) (w : List (L.carrier × YangMills.TestFunction))
    (B : T.fields.domain) :
    ∃ B' : T.fields.domain, ∀ ψ, inner ℂ (app T w ψ).1 B.1 = inner ℂ ψ.1 B'.1 := by
  induction w generalizing B with
  | nil => exact ⟨B, fun ψ => rfl⟩
  | cons a w ih =>
    obtain ⟨B', hB'⟩ := ih (T.fields.field (T.adjointLabel a.1) (conjugateTest a.2) B)
    refine ⟨B', fun ψ => ?_⟩
    rw [← hB']
    exact hT.w1.adjoint a.1 a.2 (app T w ψ) B

/-- The Ward identity for vacuum expectation values: inside every product of fields the
commutator with the smeared charge moves the points of the factor `w`, and keeps its labels. -/
def WardCharge (θ : L.carrier) : Prop :=
  ∀ (u w : List (L.carrier × YangMills.TestFunction)) (h : YangMills.TestFunction)
    (g : ℝ → ℝ) (χ : Space → ℝ), Cs u → Cs w →
    (∀ x, h x = ((g (time x) * χ (spatial x) : ℝ) : ℂ)) →
    ContDiff ℝ ∞ g → HasCompactSupport g → ContDiff ℝ ∞ χ → HasCompactSupport χ →
    ∫ s, g s = 1 →
    (∀ s ∈ tsupport g, ∀ a ∈ w, ∀ z ∈ tsupport (a.2 : Spacetime → ℂ), ∀ y : Space,
      ‖y - spatial z‖ < |s - time z| + 1 → χ y = 1) →
    HasDerivAt (fun r : ℝ =>
        inner ℂ T.fields.vacuum.1 (app T u (app T (shw r w) T.fields.vacuum)).1)
      (inner ℂ T.fields.vacuum.1 (app T u (T.fields.field θ h (app T w T.fields.vacuum))).1 -
        inner ℂ T.fields.vacuum.1 (app T u (app T w (T.fields.field θ h T.fields.vacuum))).1) 0

lemma ward_at {θ : L.carrier} (hc : WardCharge T θ)
    {u w : List (L.carrier × YangMills.TestFunction)} {r ρ t : ℝ} (hu : Cs u) (hw : Cs w)
    (hr : ∀ a ∈ w, ∀ z ∈ tsupport (a.2 : Spacetime → ℂ), ‖z‖ ≤ r) {n : ℕ}
    (hn : ρ + 2 * r + 2 ≤ n) (ht : |t| ≤ ρ) :
    HasDerivAt (fun s : ℝ =>
        inner ℂ T.fields.vacuum.1 (app T u (app T (shw s w) T.fields.vacuum)).1)
      (inner ℂ T.fields.vacuum.1
          (app T u (T.fields.field θ (sh (tpt t) (win n)) (app T w T.fields.vacuum))).1 -
        inner ℂ T.fields.vacuum.1
          (app T u (app T w (T.fields.field θ (sh (tpt t) (win n)) T.fields.vacuum))).1) 0 := by
  refine hc u w _ (fun s => g0 (s - t)) (chi n) hu hw ?_ (g0_smooth.comp (by fun_prop)) ?_
    (chi_smooth n) (chi_supp n) ?_ ?_
  · intro x
    rw [sh_apply, win_apply]
    have e1 : time (x - tpt t) = time x - t := by
      change x 3 - tpt t 3 = x 3 - t
      simp [tpt]
    have e2 : spatial (x - tpt t) = spatial x := by
      ext i
      change x i.castSucc - tpt t i.castSucc = x i.castSucc
      have : i.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last i).ne
      simp [tpt, this]
    rw [e1, e2]
  · exact g0_supp.comp_homeomorph (Homeomorph.subRight t)
  · rw [integral_sub_right_eq_self g0 t, g0_int]
  · intro s hs a ha z hz y hy
    have hs' : |s - t| ≤ 1 := g0_tsupport
      (tsupport_comp_subset_preimage g0 (f := fun s => s - t) (by fun_prop) hs)
    have h1 := hr a ha z hz
    have h2 : ‖spatial z‖ ≤ ‖z‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [spatial_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (z 3)]
    have h3 : |time z| ≤ r := (coord_le z 3).trans h1
    refine chi_one fun i => ?_
    have h4 : |y i| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y i
    have h5 : ‖y‖ ≤ ‖y - spatial z‖ + ‖spatial z‖ := by
      simpa using norm_add_le (y - spatial z) (spatial z)
    have h6 : |s - time z| ≤ 1 + ρ + r := by
      have e : s - time z = (s - t) + (t - time z) := by ring
      rw [e]
      have := abs_add_le (s - t) (t - time z)
      have := abs_sub t (time z)
      linarith
    linarith

lemma app_append (w v : List (L.carrier × YangMills.TestFunction)) (ψ : T.fields.domain) :
    app T (w ++ v) ψ = app T w (app T v ψ) := List.foldr_append

end

section
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

/-- The vacuum expectation value of the commutator of a smeared field with the factor `w`. -/
def comm (u w : List (L.carrier × YangMills.TestFunction)) (l : L.carrier)
    (f : YangMills.TestFunction) : ℂ :=
  inner ℂ T.fields.vacuum.1 (app T u (T.fields.field l f (app T w T.fields.vacuum))).1 -
    inner ℂ T.fields.vacuum.1 (app T u (app T w (T.fields.field l f T.fields.vacuum))).1

lemma app_sub (w : List (L.carrier × YangMills.TestFunction)) (a b : T.fields.domain) :
    app T w (a - b) = app T w a - app T w b := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change T.fields.field c.1 c.2 (app T w (a - b)) = _
    rw [ih, map_sub]
    rfl

lemma comm_sub (u w : List (L.carrier × YangMills.TestFunction)) (l : L.carrier)
    (f g : YangMills.TestFunction) : comm T u w l (f - g) = comm T u w l f - comm T u w l g := by
  unfold comm
  simp only [map_sub, LinearMap.sub_apply, app_sub, Submodule.coe_sub, inner_sub_right]
  ring

/-- A field smeared at spacelike distance from every factor commutes with the product. -/
lemma comm_far (hT : T.Axioms) (u w : List (L.carrier × YangMills.TestFunction)) (l : L.carrier)
    (f : YangMills.TestFunction)
    (h : ∀ a ∈ w, FieldSystem.SpacelikeSeparated f a.2) : comm T u w l f = 0 := by
  have h1 : ∀ ψ : T.fields.domain, app T w (T.fields.field l f ψ) =
      T.fields.field l f (app T w ψ) := by
    intro ψ
    induction w with
    | nil => rfl
    | cons c w ih =>
      change T.fields.field c.1 c.2 (app T w _) = _
      rw [ih fun a ha => h a (List.mem_cons_of_mem _ ha)]
      exact (hT.w3.locality _ _ _ _ (h c List.mem_cons_self) _).symm
  unfold comm
  rw [h1, sub_self]

/-- Local conservation of a current inside vacuum expectation values. -/
def Conserved (J : Axis → L.carrier) : Prop :=
  ∀ (u w : List (L.carrier × YangMills.TestFunction)) (K : YangMills.TestFunction)
    (k : Axis → YangMills.TestFunction), Cs (u ++ w) → HasCompactSupport (K : Spacetime → ℂ) →
    (∀ a x, k a x = fderiv ℝ (K : Spacetime → ℂ) x (EuclideanSpace.single a 1)) →
    ∑ a, inner ℂ T.fields.vacuum.1
      (app T u (T.fields.field (J a) (k a) (app T w T.fields.vacuum))).1 = 0

lemma comm_div {J : Axis → L.carrier} (hJ : Conserved T J)
    {u w : List (L.carrier × YangMills.TestFunction)} (huw : Cs (u ++ w))
    {K : YangMills.TestFunction} {k : Axis → YangMills.TestFunction}
    (hK : HasCompactSupport (K : Spacetime → ℂ))
    (hk : ∀ a x, k a x = fderiv ℝ (K : Spacetime → ℂ) x (EuclideanSpace.single a 1)) :
    ∑ a, comm T u w (J a) (k a) = 0 := by
  have h1 := hJ u w K k huw hK hk
  have h2 := hJ (u ++ w) [] K k (by simpa using huw) hK hk
  simp only [app_append] at h2
  unfold comm
  rw [Finset.sum_sub_distrib, h1]
  exact (sub_eq_zero.2 h2.symm)

end

lemma prod_supp {g : ℝ → ℝ} {χ : Space → ℝ} (hg' : HasCompactSupport g)
    (hχ' : HasCompactSupport χ) :
    HasCompactSupport fun x : Spacetime => ((g (time x) * χ (spatial x) : ℝ) : ℂ) := by
  obtain ⟨r, hr⟩ := hg'.isCompact.isBounded.subset_closedBall 0
  obtain ⟨s, hs⟩ := hχ'.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Spacetime) (|r| + |s|)) fun x hx => ?_
  have hx' : g (time x) * χ (spatial x) ≠ 0 := by
    intro h
    exact hx (by simp only [h, Complex.ofReal_zero])
  have h1 := mem_closedBall_zero_iff.1 (hr (subset_tsupport _ (left_ne_zero_of_mul hx')))
  have h2 := mem_closedBall_zero_iff.1 (hs (subset_tsupport _ (right_ne_zero_of_mul hx')))
  rw [mem_closedBall_zero_iff]
  refine le_of_sq_le_sq ?_ (by positivity)
  have e : ‖x‖ ^ 2 = ‖spatial x‖ ^ 2 + (time x) ^ 2 := by
    rw [spatial_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  have h3 : (time x) ^ 2 ≤ |r| ^ 2 :=
    sq_le_sq.2 (by rw [abs_abs]; exact h1.trans (le_abs_self r))
  have h4 : ‖spatial x‖ ^ 2 ≤ |s| ^ 2 := by
    gcongr
    exact h2.trans (le_abs_self s)
  rw [e]
  nlinarith [abs_nonneg r, abs_nonneg s, mul_nonneg (abs_nonneg r) (abs_nonneg s)]

/-- A smooth compactly supported product window. -/
def prodTest (g : ℝ → ℝ) (χ : Space → ℝ) (hg : ContDiff ℝ ∞ g) (hg' : HasCompactSupport g)
    (hχ : ContDiff ℝ ∞ χ) (hχ' : HasCompactSupport χ) : YangMills.TestFunction :=
  HasCompactSupport.toSchwartzMap
    (f := fun x : Spacetime => ((g (time x) * χ (spatial x) : ℝ) : ℂ)) (prod_supp hg' hχ') (by
      have ht : ContDiff ℝ ∞ (time : Spacetime → ℝ) := by unfold time; fun_prop
      have hs : ContDiff ℝ ∞ (spatial : Spacetime → Space) := by unfold spatial; fun_prop
      exact Complex.ofRealCLM.contDiff.comp ((hg.comp ht).mul (hχ.comp hs)))

lemma prodTest_apply {g : ℝ → ℝ} {χ : Space → ℝ} (hg hg' hχ hχ') (x : Spacetime) :
    prodTest g χ hg hg' hχ hχ' x = ((g (time x) * χ (spatial x) : ℝ) : ℂ) := rfl

/-- A function which vanishes near the causal region of `w` is spacelike to `w`. -/
lemma far_of_zero {f a : YangMills.TestFunction}
    (h : ∀ x : Spacetime, ∀ z ∈ tsupport (a : Spacetime → ℂ),
      ‖spatial x - spatial z‖ < |time x - time z| + 1 → f x = 0) :
    FieldSystem.SpacelikeSeparated f a := by
  intro x hx z hz
  change time (x - z) ^ 2 - ‖spatial (x - z)‖ ^ 2 < 0
  have e1 : time (x - z) = time x - time z := rfl
  have e2 : spatial (x - z) = spatial x - spatial z := rfl
  rw [e1, e2]
  by_contra hc
  have h1 : ‖spatial x - spatial z‖ < |time x - time z| + 1 := by
    have : ‖spatial x - spatial z‖ ^ 2 ≤ |time x - time z| ^ 2 := by
      rw [sq_abs]; linarith [not_lt.1 hc]
    have := le_of_sq_le_sq this (abs_nonneg _)
    linarith
  have ht : Continuous (time : Spacetime → ℝ) := by unfold time; fun_prop
  have hs : Continuous (spatial : Spacetime → Space) := by unfold spatial; fun_prop
  have ho : IsOpen {y : Spacetime | ‖spatial y - spatial z‖ < |time y - time z| + 1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact (notMem_tsupport_iff_eventuallyEq.2
    (Filter.eventually_of_mem (ho.mem_nhds h1) fun y hy => h y z hz hy)) hx

section
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

/-- A window which is one on everything that can causally influence `w`. -/
def Window (w : List (L.carrier × YangMills.TestFunction)) (g : ℝ → ℝ) (χ : Space → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
  ∫ s, g s = 1 ∧
  ∀ s ∈ tsupport g, ∀ a ∈ w, ∀ z ∈ tsupport (a.2 : Spacetime → ℂ), ∀ y : Space,
    ‖y - spatial z‖ < |s - time z| + 1 → χ y = 1

/-- The charge of a conserved current does not depend on the window. -/
theorem window_indep (hT : T.Axioms) {J : Axis → L.carrier} (hJ : Conserved T J)
    {u w : List (L.carrier × YangMills.TestFunction)} (huw : Cs (u ++ w))
    {g g' : ℝ → ℝ} {χ χ' : Space → ℝ} (hw : Window w g χ) (hw' : Window w g' χ')
    {h h' : YangMills.TestFunction}
    (hh : ∀ x, h x = ((g (time x) * χ (spatial x) : ℝ) : ℂ))
    (hh' : ∀ x, h' x = ((g' (time x) * χ' (spatial x) : ℝ) : ℂ)) :
    comm T u w (J 3) h = comm T u w (J 3) h' := by
  obtain ⟨r1, hr1⟩ := word_bound (w := w) fun a ha => huw a (List.mem_append_right _ ha)
  obtain ⟨S1, hS1⟩ := hw.2.1.isCompact.isBounded.subset_closedBall 0
  obtain ⟨S2, hS2⟩ := hw'.2.1.isCompact.isBounded.subset_closedBall 0
  let S := max (max S1 S2) 0
  have hg0 : ∀ s, g s ≠ 0 → |s| ≤ S := fun s hs =>
    (mem_closedBall_zero_iff.1 (hS1 (subset_tsupport _ hs))).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hg0' : ∀ s, g' s ≠ 0 → |s| ≤ S := fun s hs =>
    (mem_closedBall_zero_iff.1 (hS2 (subset_tsupport _ hs))).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨n, hn⟩ := exists_nat_ge (S + 2 * r1 + 1)
  -- the large window is one on the causal region for all times up to `S`
  have hbig : ∀ s : ℝ, |s| ≤ S → ∀ a ∈ w, ∀ z ∈ tsupport (a.2 : Spacetime → ℂ), ∀ y : Space,
      ‖y - spatial z‖ < |s - time z| + 1 → chi n y = 1 := by
    intro s hs a ha z hz y hy
    have h1 := hr1 a ha z hz
    have h2 : ‖spatial z‖ ≤ ‖z‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [spatial_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (z 3)]
    have h3 : |time z| ≤ r1 := (coord_le z 3).trans h1
    refine chi_one fun i => ?_
    have h4 : |y i| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y i
    have h5 : ‖y‖ ≤ ‖y - spatial z‖ + ‖spatial z‖ := by
      simpa using norm_add_le (y - spatial z) (spatial z)
    have h6 : |s - time z| ≤ S + r1 := (abs_sub _ _).trans (add_le_add hs h3)
    linarith
  let p := prodTest g (chi n) hw.1 hw.2.1 (chi_smooth n) (chi_supp n)
  let p' := prodTest g' (chi n) hw'.1 hw'.2.1 (chi_smooth n) (chi_supp n)
  -- change of the space window
  have hspace : ∀ {g : ℝ → ℝ} {χ : Space → ℝ} (hw : Window w g χ)
      (_ : ∀ s, g s ≠ 0 → |s| ≤ S) {h : YangMills.TestFunction}
      (_ : ∀ x, h x = ((g (time x) * χ (spatial x) : ℝ) : ℂ)),
      comm T u w (J 3) h =
        comm T u w (J 3) (prodTest g (chi n) hw.1 hw.2.1 (chi_smooth n) (chi_supp n)) := by
    intro g χ hw hgS h hh
    rw [← sub_eq_zero, ← comm_sub]
    refine comm_far T hT u w _ _ fun a ha => far_of_zero fun x z hz hx => ?_
    rw [SchwartzMap.sub_apply, hh, prodTest_apply]
    by_cases hgx : g (time x) = 0
    · simp [hgx]
    · rw [hw.2.2.2.2.2 _ (subset_tsupport _ hgx) a ha z hz _ hx,
        hbig _ (hgS _ hgx) a ha z hz _ hx, sub_self]
  rw [hspace hw hg0 hh, hspace hw' hg0' hh', ← sub_eq_zero, ← comm_sub]
  -- change of the time window
  let q : ℝ → ℝ := fun s => g s - g' s
  have hq : ContDiff ℝ ∞ q := hw.1.sub hw'.1
  have hqi : ∀ a b : ℝ, IntervalIntegrable q volume a b := fun a b =>
    hq.continuous.intervalIntegrable _ _
  have hq0 : ∀ s, S < |s| → q s = 0 := by
    intro s hs
    have h1 : g s = 0 := by_contra fun h => absurd (hg0 s h) (not_le.2 hs)
    have h2 : g' s = 0 := by_contra fun h => absurd (hg0' s h) (not_le.2 hs)
    simp only [q, h1, h2, sub_self]
  let G : ℝ → ℝ := fun t => ∫ s in (-(S + 1))..t, q s
  have hG : ∀ t, HasDerivAt G (q t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hqi _ _)
      hq.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hq.continuous.continuousAt
  have hGd : deriv G = q := funext fun t => (hG t).deriv
  have hGs : ContDiff ℝ ∞ G := by
    refine contDiff_infty_iff_deriv.2 ⟨fun t => (hG t).differentiableAt, ?_⟩
    rw [hGd]
    exact hq
  have hS0 : 0 ≤ S := le_max_right _ _
  have htot : ∫ s, q s = 0 := by
    simp only [q]
    rw [integral_sub (hw.1.continuous.integrable_of_hasCompactSupport hw.2.1)
      (hw'.1.continuous.integrable_of_hasCompactSupport hw'.2.1), hw.2.2.2.2.1, hw'.2.2.2.2.1,
      sub_self]
  have hG0 : ∀ t, S + 1 < |t| → G t = 0 := by
    intro t ht
    rcases lt_abs.1 ht with ht | ht
    · have h1 : G t = ∫ s, q s := by
        refine intervalIntegral.integral_eq_integral_of_support_subset fun s hs => ?_
        have : |s| ≤ S := not_lt.1 fun h => hs (hq0 s h)
        have := abs_le.1 this
        exact ⟨by linarith, by linarith⟩
      rw [h1, htot]
    · refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_).trans (by simp)
      refine hq0 s (lt_abs.2 (Or.inr ?_))
      rw [uIcc_of_ge (by linarith)] at hs
      linarith [hs.2]
  have hGc : HasCompactSupport G := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (S + 1))
      fun t ht => ?_
    rw [mem_closedBall_zero_iff]
    exact not_lt.1 fun h => ht (hG0 t h)
  have hGS : ∀ t, G t ≠ 0 → |t| ≤ S := by
    intro t ht
    by_contra hc
    have hc := not_le.1 hc
    refine ht ?_
    rcases lt_abs.1 hc with hc | hc
    · have h1 : G t = ∫ s, q s := by
        refine intervalIntegral.integral_eq_integral_of_support_subset fun s hs => ?_
        have : |s| ≤ S := not_lt.1 fun h => hs (hq0 s h)
        have := abs_le.1 this
        exact ⟨by linarith, by linarith⟩
      rw [h1, htot]
    · refine (intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
        (Eventually.of_forall fun s hs => ?_)).trans (by simp)
      refine hq0 s (lt_abs.2 (Or.inr ?_))
      rcases le_total (-(S + 1)) t with h | h
      · rw [uIoc_of_le h] at hs
        linarith [hs.2]
      · rw [uIoc_of_ge h] at hs
        linarith [hs.2]
  let K := prodTest G (chi n) hGs hGc (chi_smooth n) (chi_supp n)
  have hKc : HasCompactSupport (K : Spacetime → ℂ) := prod_supp hGc (chi_supp n)
  let k : Axis → YangMills.TestFunction := fun a => LineDeriv.lineDerivOp
    (EuclideanSpace.single a 1 : Spacetime) K
  have hk : ∀ a x, k a x = fderiv ℝ (K : Spacetime → ℂ) x (EuclideanSpace.single a 1) := by
    intro a x
    exact SchwartzMap.lineDerivOp_apply_eq_fderiv _ K x
  have hline : ∀ (x v : Spacetime), fderiv ℝ (K : Spacetime → ℂ) x v =
      deriv (fun r : ℝ => K (x + r • v)) 0 := by
    intro x v
    exact (K.differentiableAt.lineDeriv_eq_fderiv (v := v)).symm
  have hsum := comm_div T hJ huw hKc hk
  rw [Fin.sum_univ_castSucc] at hsum
  have hside : ∀ i : Fin 3, comm T u w (J i.castSucc) (k i.castSucc) = 0 := by
    intro i
    refine comm_far T hT u w _ _ fun a ha => far_of_zero fun x z hz hx => ?_
    have hs : Continuous (spatial : Spacetime → Space) := by unfold spatial; fun_prop
    have ht : ∀ r : ℝ, time (x + r • (EuclideanSpace.single i.castSucc 1 : Spacetime)) =
        time x := by
      intro r
      change x 3 + r * (EuclideanSpace.single i.castSucc 1 : Spacetime) 3 = x 3
      have : (3 : Fin 4) ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
      simp [this]
    rw [hk, hline]
    have hev : (fun r : ℝ => K (x + r • (EuclideanSpace.single i.castSucc 1 : Spacetime)))
        =ᶠ[𝓝 0] fun _ => ((G (time x) : ℝ) : ℂ) := by
      by_cases hGx : G (time x) = 0
      · refine Eventually.of_forall fun r => ?_
        simp only [K, prodTest_apply, ht, hGx, zero_mul]
      · have ho : ∀ᶠ r : ℝ in 𝓝 0, ‖spatial (x + r • (EuclideanSpace.single i.castSucc 1 :
            Spacetime)) - spatial z‖ < |time x - time z| + 1 := by
          have hc : Continuous fun r : ℝ => ‖spatial (x + r • (EuclideanSpace.single i.castSucc 1 :
              Spacetime)) - spatial z‖ :=
            ((hs.comp (by fun_prop)).sub continuous_const).norm
          refine hc.continuousAt.eventually_lt continuousAt_const ?_
          simpa using hx
        filter_upwards [ho] with r hr
        simp only [K, prodTest_apply, ht]
        rw [hbig _ (hGS _ hGx) a ha z hz _ hr, mul_one]
    rw [hev.deriv_eq, deriv_const]
  simp only [hside, Finset.sum_const_zero, zero_add] at hsum
  rw [← hsum]
  change comm T u w (J 3) (p - p') = comm T u w (J 3) (k 3)
  congr 1
  ext x
  have ht : ∀ r : ℝ, time (x + r • (EuclideanSpace.single 3 1 : Spacetime)) = time x + r := by
    intro r
    change x 3 + r * (EuclideanSpace.single 3 1 : Spacetime) 3 = x 3 + r
    simp
  have hs : ∀ r : ℝ, spatial (x + r • (EuclideanSpace.single 3 1 : Spacetime)) = spatial x := by
    intro r
    ext i
    change x i.castSucc + r * (EuclideanSpace.single 3 1 : Spacetime) i.castSucc = x i.castSucc
    have : i.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last i).ne
    simp [this]
  rw [hk, hline]
  have h1 : HasDerivAt (fun r : ℝ => K (x + r • (EuclideanSpace.single 3 1 : Spacetime)))
      ((q (time x) * chi n (spatial x) : ℝ) : ℂ) 0 := by
    have h2 : HasDerivAt (fun r : ℝ => G (time x + r) * chi n (spatial x))
        (q (time x) * chi n (spatial x)) 0 := by
      have h3 := (hG (time x + 0)).comp_const_add (time x) 0
      rw [add_zero] at h3
      exact h3.mul_const _
    refine h2.ofReal_comp.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    simp only [K, prodTest_apply, ht, hs]
  rw [h1.deriv, SchwartzMap.sub_apply]
  simp only [p, p', prodTest_apply, q]
  push_cast
  ring

end

end OMA.YMWindow

end

open OMA.YMWindow in
theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1.H2 := by
  intro H L T hT l F W I K D A hcons hone u w h g χ huw hA
  obtain ⟨h₀, g₀, χ₀, d, hA₀, ht, hd⟩ := hone u w huw
  have hJ : Conserved T l := by
    intro u w p k huw hp hk
    have e : ∀ a, k a = LineDeriv.lineDerivOp (EuclideanSpace.single a 1 : Spacetime) p := by
      intro a
      ext x
      rw [hk]
      exact (SchwartzMap.lineDerivOp_apply_eq_fderiv _ p x).symm
    simp only [e]
    exact hcons u w huw p hp
  have e : ∀ n, comm T u w (l 3) (h₀ n) = comm T u w (l 3) h := fun n =>
    window_indep T hT hJ huw (hA₀ n).2 hA.2 (hA₀ n).1 hA.1
  exact hd.congr_deriv (tendsto_nhds_unique ht ((tendsto_congr e).2 tendsto_const_nhds))
