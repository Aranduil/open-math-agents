import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H2: hypothesis H2 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2
-- Credit: @vince-gonzalez

/-!
# A gapped local momentum density gives one rate of spatial decay

1. The charge of `θ` moves the points of products of fields. Its two contributions at the vacuum
   can be averaged over a Gaussian in time, and the two gaps make the average as small as we like
   as the window grows, since temperedness bounds the charge vectors polynomially in the window
   (`win_growth`). A charge moved in time is again a charge (`ward_move`), so the label of `θ`
   may move. So moving all points preserves inner products (`expect_stationary`,
   `word_invariant`).
2. Compare with the translation operators, which may also act on labels. By boosts, the action on
   labels is isometric on the plane of time and the first axis. The labels are covered by
   countably many finite-dimensional sectors, so orbits span finite-dimensional spaces, and a
   nontrivial character would have uncountably many boosted copies with independent eigenvectors.
   So the action is trivial on the vacuum (`rigid`, `labels_fixed`).
3. Now `θ` generates the translation operators on one-field vectors. For two distant fields the
   commutator is constant over a time proportional to the distance, and the Gaussian average
   makes it exponentially small (`gaussian_cluster`, `change_small`).
4. The two-point function converges exponentially fast to its vacuum part, since a vector fixed
   by all translations along one space axis is a multiple of the vacuum (`mautner`,
   `limit_is_vacuum`, `spatial_decay`).

The rate is `b / 32` for a gap `b`, the same for every field.
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric
open scoped Topology Real InnerProductSpace
open ProbabilityTheory
open scoped ContDiff

noncomputable section

namespace OMA.YMWardDecay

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

end

/-- Seminorms of translated test functions grow at most polynomially. -/
lemma sh_seminorm (f : YangMills.TestFunction) (i : ℕ × ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x : Spacetime,
    schwartzSeminormFamily ℂ Spacetime ℂ i (sh x f) ≤ D * (1 + ‖x‖) ^ i.1 := by
  let D := 2 ^ i.1 * ((Finset.Iic i).sup fun m => SchwartzMap.seminorm ℂ m.1 m.2) f
  have hD : 0 ≤ D := mul_nonneg (by positivity) (apply_nonneg _ _)
  refine ⟨D, hD, fun x => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ i.1 i.2 _ (by positivity) fun y => ?_
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := i) le_rfl le_rfl f (y - x)
  have h2 : iteratedFDeriv ℝ i.2 (sh x f : Spacetime → ℂ) y =
      iteratedFDeriv ℝ i.2 (f : Spacetime → ℂ) (y - x) :=
    iteratedFDeriv_comp_sub i.2 x y
  rw [h2]
  have h3 : ‖y‖ ≤ (1 + ‖y - x‖) * (1 + ‖x‖) := by
    have := norm_add_le (y - x) x
    rw [sub_add_cancel] at this
    nlinarith [norm_nonneg (y - x), norm_nonneg x]
  calc ‖y‖ ^ i.1 * ‖iteratedFDeriv ℝ i.2 (f : Spacetime → ℂ) (y - x)‖
      ≤ ((1 + ‖y - x‖) * (1 + ‖x‖)) ^ i.1 *
        ‖iteratedFDeriv ℝ i.2 (f : Spacetime → ℂ) (y - x)‖ := by gcongr
    _ = ((1 + ‖y - x‖) ^ i.1 * ‖iteratedFDeriv ℝ i.2 (f : Spacetime → ℂ) (y - x)‖) *
        (1 + ‖x‖) ^ i.1 := by rw [mul_pow]; ring
    _ ≤ D * (1 + ‖x‖) ^ i.1 := by gcongr

lemma sh_sup (f : YangMills.TestFunction) (s : Finset (ℕ × ℕ)) : ∃ (D : ℝ) (K : ℕ), 0 ≤ D ∧
    ∀ x : Spacetime, (s.sup (schwartzSeminormFamily ℂ Spacetime ℂ)) (sh x f) ≤
      D * (1 + ‖x‖) ^ K := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, fun x => by simp⟩
  | insert i s _ ih =>
    obtain ⟨D, K, hD, h⟩ := ih
    obtain ⟨D', hD', h'⟩ := sh_seminorm f i
    refine ⟨D + D', K + i.1, by positivity, fun x => ?_⟩
    have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    rw [Finset.sup_insert, Seminorm.sup_apply]
    have a1 : (1 + ‖x‖) ^ K ≤ (1 + ‖x‖) ^ (K + i.1) := pow_le_pow_right₀ h1 (by omega)
    have a2 : (1 + ‖x‖) ^ i.1 ≤ (1 + ‖x‖) ^ (K + i.1) := pow_le_pow_right₀ h1 (by omega)
    have a3 : 0 ≤ (1 + ‖x‖) ^ (K + i.1) := by positivity
    refine max_le ((h' x).trans ?_) ((h x).trans ?_)
    · calc D' * (1 + ‖x‖) ^ i.1 ≤ D' * (1 + ‖x‖) ^ (K + i.1) := by gcongr
        _ ≤ _ := by nlinarith
    · calc D * (1 + ‖x‖) ^ K ≤ D * (1 + ‖x‖) ^ (K + i.1) := by gcongr
        _ ≤ _ := by nlinarith

section
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

/-- Temperedness alone bounds the charge vector polynomially in the size of the window. -/
lemma win_growth (hT : T.Axioms) (l : L.carrier) : ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ n : ℕ,
    ‖(T.fields.field l (win n) T.fields.vacuum).1‖ ≤ C * (2 * (n : ℝ) + 1) ^ K := by
  let A : YangMills.TestFunction →ₗ[ℂ] H.carrier :=
    { toFun := fun f => (T.fields.field l f T.fields.vacuum).1
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp }
  let q : Seminorm ℂ YangMills.TestFunction := (normSeminorm ℂ H.carrier).comp A
  have hq : Continuous q := by
    change Continuous fun f => ‖(T.fields.field l f T.fields.vacuum).1‖
    exact (hT.w1.domain.tempered l T.fields.vacuum).norm
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ Spacetime ℂ) q hq
  obtain ⟨D, K, hD, hK⟩ := sh_sup tileTest s
  refine ⟨C * D, 3 + K, by positivity, fun n => ?_⟩
  have hlat : ∀ j ∈ cube n, ‖lat j‖ ≤ 2 * n := by
    intro j hj
    have hj' : ∀ i, |(j i : ℝ)| ≤ n := by
      intro i
      have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hj i)
      rw [abs_le]
      constructor
      · exact_mod_cast this.1
      · exact_mod_cast this.2
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    have e0 : lat j 0 = j 0 := lat_space j 0
    have e1 : lat j 1 = j 1 := lat_space j 1
    have e2 : lat j 2 = j 2 := lat_space j 2
    rw [e0, e1, e2, lat_time]
    have h0 := sq_le_sq' (abs_le.1 (hj' 0)).1 (abs_le.1 (hj' 0)).2
    have h1 := sq_le_sq' (abs_le.1 (hj' 1)).1 (abs_le.1 (hj' 1)).2
    have h2 := sq_le_sq' (abs_le.1 (hj' 2)).1 (abs_le.1 (hj' 2)).2
    nlinarith [sq_nonneg (n : ℝ)]
  have h1 : ∀ j ∈ cube n, q (sh (lat j) tileTest) ≤ C * (D * (2 * (n : ℝ) + 1) ^ K) := by
    intro j hj
    have h2 := hC (sh (lat j) tileTest)
    have h3 := hK (lat j)
    have h4 : (1 + ‖lat j‖) ^ K ≤ (2 * (n : ℝ) + 1) ^ K := by
      have := hlat j hj
      exact pow_le_pow_left₀ (by positivity) (by linarith) K
    refine h2.trans ?_
    change (C : ℝ) * _ ≤ _
    gcongr
    exact h3.trans (by gcongr)
  have h2 : q (win n) ≤ ∑ j ∈ cube n, q (sh (lat j) tileTest) := by
    unfold win
    exact Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) _ _
  change q (win n) ≤ _
  refine h2.trans ((Finset.sum_le_sum h1).trans (le_of_eq ?_))
  rw [Finset.sum_const, nsmul_eq_mul]
  unfold cube
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [this, pow_add]
  push_cast
  ring

lemma win_growth2 (hT : T.Axioms) (l m : L.carrier) : ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ 1 ≤ K ∧
    ∀ n : ℕ, ‖(T.fields.field l (win n) T.fields.vacuum).1‖ ≤ C * (2 * (n : ℝ) + 1) ^ K ∧
      ‖(T.fields.field m (win n) T.fields.vacuum).1‖ ≤ C * (2 * (n : ℝ) + 1) ^ K := by
  obtain ⟨C, K, hC, h⟩ := win_growth T hT l
  obtain ⟨C', K', hC', h'⟩ := win_growth T hT m
  refine ⟨C + C', K + K' + 1, by positivity, by omega, fun n => ?_⟩
  have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have a1 : (2 * (n : ℝ) + 1) ^ K ≤ (2 * (n : ℝ) + 1) ^ (K + K' + 1) :=
    pow_le_pow_right₀ h1 (by omega)
  have a2 : (2 * (n : ℝ) + 1) ^ K' ≤ (2 * (n : ℝ) + 1) ^ (K + K' + 1) :=
    pow_le_pow_right₀ h1 (by omega)
  have a3 : 0 ≤ (2 * (n : ℝ) + 1) ^ (K + K' + 1) := by positivity
  exact ⟨(h n).trans (by nlinarith [mul_le_mul_of_nonneg_left a1 hC, mul_nonneg hC' a3]),
    (h' n).trans (by nlinarith [mul_le_mul_of_nonneg_left a2 hC', mul_nonneg hC a3])⟩

/-- The label of a density moved by a time translation. -/
def lt (θ : L.carrier) (t : ℝ) : L.carrier :=
  T.poincare.onLabels (T.poincare.pureTranslation (tpt t)) θ

lemma cov_field (hT : T.Axioms) (x : Spacetime) (l : L.carrier) (f : YangMills.TestFunction)
    (ψ φ : T.fields.domain) (h : T.translations.operator x ψ.1 = φ.1) :
    T.translations.operator x (T.fields.field l f ψ).1 =
      (T.fields.field (T.poincare.onLabels (T.poincare.pureTranslation x) l) (sh x f) φ).1 := by
  have h1 := hT.w2.fieldCovariance (T.poincare.pureTranslation x) l f ψ
  have h3 : (⟨T.poincare.onStates (T.poincare.pureTranslation x) ψ.1,
      hT.w2.domainInvariant (T.poincare.pureTranslation x) ψ.2⟩ : T.fields.domain) = φ := by
    apply Subtype.ext
    change T.poincare.onStates (T.poincare.pureTranslation x) ψ.1 = φ.1
    rw [T.translationCompatibility, h]
  have h2 : T.poincare.onTests (T.poincare.pureTranslation x) f = sh x f := by
    ext y
    rw [T.poincare.pullback, (T.poincare.translationCoordinates x).1,
      (T.poincare.translationCoordinates x).2]
    simp [sh_apply]
  rw [h3, h2, T.translationCompatibility] at h1
  exact h1

/-- Translate a word, labels included. -/
def mv (x : Spacetime) (w : List (L.carrier × YangMills.TestFunction)) :
    List (L.carrier × YangMills.TestFunction) :=
  w.map fun a => (T.poincare.onLabels (T.poincare.pureTranslation x) a.1, sh x a.2)

lemma cov_app (hT : T.Axioms) (x : Spacetime) (w : List (L.carrier × YangMills.TestFunction))
    (ψ φ : T.fields.domain) (h : T.translations.operator x ψ.1 = φ.1) :
    T.translations.operator x (app T w ψ).1 = (app T (mv T x w) φ).1 := by
  induction w with
  | nil => exact h
  | cons a w ih => exact cov_field T hT x a.1 a.2 _ _ ih

lemma mv_mv (hT : T.Axioms) (x : Spacetime) (r : ℝ)
    (w : List (L.carrier × YangMills.TestFunction)) :
    mv T x (shw r (mv T (-x) w)) = shw r w := by
  unfold mv shw
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply]
  refine Prod.ext ?_ ?_
  · change T.poincare.onLabels _ (T.poincare.onLabels _ a.1) = a.1
    rw [← hT.w2.labelComposition, ← T.poincare.translationAdd, add_neg_cancel,
      T.poincare.translationZero, hT.w2.labelIdentity]
  · change sh x (sh (spt r) (sh (-x) a.2)) = sh (spt r) a.2
    rw [sh_sh, sh_sh]
    congr 1
    abel

/-- A charge moved by a time translation is again a charge. -/
lemma ward_move (hT : T.Axioms) {θ : L.carrier} (hc : WardCharge T θ) (t : ℝ) :
    WardCharge T (lt T θ t) := by
  intro u w h g χ hu hw hh hg hg' hχ hχ' hint hwin
  let x := tpt t
  have e1 : ∀ y : Spacetime, time (y - -x) = time y + t := by
    intro y
    change y 3 - (-x) 3 = y 3 + t
    simp [x, tpt]
  have e2 : ∀ y : Spacetime, spatial (y - -x) = spatial y := by
    intro y
    ext i
    change y i.castSucc - (-x) i.castSucc = y i.castSucc
    have : i.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last i).ne
    simp [x, tpt, this]
  have hcs : ∀ {w : List (L.carrier × YangMills.TestFunction)}, Cs w → Cs (mv T (-x) w) := by
    intro w hw a ha
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 ha
    exact sh_cs (hw c hc') _
  have h1 := hc (mv T (-x) u) (mv T (-x) w) (sh (-x) h) (fun s => g (s + t)) χ (hcs hu) (hcs hw) (by
      intro y
      rw [sh_apply, hh, e1, e2]) (hg.comp (by fun_prop))
    (hg'.comp_homeomorph (Homeomorph.addRight t)) hχ hχ'
    (by rw [integral_add_right_eq_self g t, hint]) (by
      intro s hs a ha z hz y hy
      obtain ⟨c, hc', rfl⟩ := List.mem_map.1 ha
      have hs' : s + t ∈ tsupport g :=
        tsupport_comp_subset_preimage g (f := fun s => s + t) (by fun_prop) hs
      refine hwin (s + t) hs' c hc' (z - -x) (sh_tsupport hz) y ?_
      rw [e1, e2]
      have : s + t - (time z + t) = s - time z := by ring
      rwa [this])
  have hΩ : T.translations.operator x T.fields.vacuum.1 = T.fields.vacuum.1 := vac_trans T hT x
  have hmm : ∀ v : List (L.carrier × YangMills.TestFunction), mv T x (mv T (-x) v) = v := by
    intro v
    have := mv_mv T hT x 0 v
    rwa [shw_zero, shw_zero] at this
  have hsh : sh x (sh (-x) h) = h := by rw [sh_sh, add_neg_cancel, sh_zero]
  have hin : ∀ a b : T.fields.domain, T.translations.operator x a.1 = b.1 →
      inner ℂ T.fields.vacuum.1 (app T (mv T (-x) u) a).1 =
        inner ℂ T.fields.vacuum.1 (app T u b).1 := by
    intro a b hab
    have e := cov_app T hT x (mv T (-x) u) a b hab
    rw [hmm] at e
    rw [← e]
    conv_rhs => rw [← hΩ]
    exact (inner_of_norm _ (T.translations.unitary _) _ _).symm
  have h4 := h1.congr_deriv (g' := inner ℂ T.fields.vacuum.1
      (app T u (T.fields.field (lt T θ t) h (app T w T.fields.vacuum))).1 -
    inner ℂ T.fields.vacuum.1
      (app T u (app T w (T.fields.field (lt T θ t) h T.fields.vacuum))).1) (by
    congr 1
    · refine hin _ _ ?_
      rw [cov_field T hT x θ _ _ _ (cov_app T hT x _ _ _ hΩ), hmm, hsh]
      rfl
    · refine hin _ _ ?_
      rw [cov_app T hT x _ _ _ (cov_field T hT x θ _ _ _ hΩ), hmm, hsh]
      rfl)
  refine h4.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  refine (hin _ _ ?_).symm
  have := cov_app T hT x (shw r (mv T (-x) w)) _ _ hΩ
  rwa [mv_mv T hT] at this

/-- Moving the adjoint charge vector in time. -/
lemma adj_move (hT : T.Axioms) (θ : L.carrier) (h : YangMills.TestFunction) (t : ℝ)
    (Y : T.fields.domain) :
    inner ℂ (T.translations.operator (tpt t)
        (T.fields.field (T.adjointLabel θ) (conjugateTest h) T.fields.vacuum).1) Y.1 =
      inner ℂ T.fields.vacuum.1 (T.fields.field (lt T θ t) (sh (tpt t) h) Y).1 := by
  let Z : T.fields.domain := ⟨T.translations.operator (-tpt t) Y.1, by
    rw [← T.translationCompatibility]
    exact hT.w2.domainInvariant _ Y.2⟩
  have hZ : T.translations.operator (tpt t) Z.1 = Y.1 := by
    have := DFunLike.congr_fun (T.translations.add (tpt t) (-tpt t)) Y.1
    rw [ContinuousLinearMap.comp_apply, add_neg_cancel, T.translations.identity] at this
    exact this
  have e : (T.fields.field (lt T θ t) (sh (tpt t) h) Y).1 =
      T.translations.operator (tpt t) (T.fields.field θ h Z).1 :=
    (cov_field T hT (tpt t) θ h Z Y hZ).symm
  rw [e, ← hZ, inner_of_norm _ (T.translations.unitary _)]
  conv_rhs => rw [← vac_trans T hT (tpt t)]
  rw [inner_of_norm _ (T.translations.unitary _)]
  exact (flip_adj T hT θ h T.fields.vacuum Z).symm

/-- The adjoint word. -/
def adw (w : List (L.carrier × YangMills.TestFunction)) :
    List (L.carrier × YangMills.TestFunction) :=
  (w.map fun a => (T.adjointLabel a.1, conjugateTest a.2)).reverse

lemma app_append (w v : List (L.carrier × YangMills.TestFunction)) (ψ : T.fields.domain) :
    app T (w ++ v) ψ = app T w (app T v ψ) := List.foldr_append

lemma adw_inner (hT : T.Axioms) (w : List (L.carrier × YangMills.TestFunction))
    (ψ B : T.fields.domain) :
    inner ℂ (app T w ψ).1 B.1 = inner ℂ ψ.1 (app T (adw T w) B).1 := by
  induction w generalizing B with
  | nil => rfl
  | cons a w ih =>
    have h1 : adw T (a :: w) = adw T w ++ [(T.adjointLabel a.1, conjugateTest a.2)] := by
      simp [adw]
    rw [h1, app_append, ← ih]
    exact hT.w1.adjoint a.1 a.2 (app T w ψ) B

lemma adw_cs {w : List (L.carrier × YangMills.TestFunction)} (hw : Cs w) : Cs (adw T w) := by
  intro a ha
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
  change HasCompactSupport (conjugateTest c.2 : Spacetime → ℂ)
  unfold HasCompactSupport
  rw [conj_tsupport]
  exact hw c hc

lemma adw_shw (r : ℝ) (w : List (L.carrier × YangMills.TestFunction)) :
    adw T (shw r w) = shw r (adw T w) := by
  unfold adw shw
  rw [List.map_reverse, List.map_map, List.map_map]
  congr 1

lemma pow_exp_limit (K : ℕ) (m : ℕ) {b : ℝ} (hb : 0 < b) (C : ℝ) :
    Tendsto (fun k : ℕ => C * ((2 * ((k : ℝ) + (m : ℕ)) + 1) ^ K *
      Real.exp (-(b / 2 * k)))) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero K).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (show 0 < b / 2 by positivity))
  have h2 := h1.const_mul (((2 * (m : ℝ) + 3) / (b / 2)) ^ K)
  rw [mul_zero] at h2
  have h3 : Tendsto (fun k : ℕ => (2 * ((k : ℝ) + (m : ℕ)) + 1) ^ K *
      Real.exp (-(b / 2 * k))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ h2
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [Function.comp_apply]
    rw [← mul_assoc, ← mul_pow]
    gcongr
    have : (2 * (m : ℝ) + 3) / (b / 2) * (b / 2 * k) = (2 * m + 3) * k := by field_simp
    rw [this]
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  simpa using h3.const_mul C

/-- A gapped charge has no expectation of commutators in the vacuum. -/
theorem expect_stationary (hT : T.Axioms) {θ : L.carrier} (hc : WardCharge T θ) {b : ℝ}
    (hb : 0 < b)
    (hgap : ∀ f : YangMills.TestFunction,
      T.energyMomentum.projection {p | 0 < time p ∧ time p < b}
        (T.fields.field θ f T.fields.vacuum).1 = 0)
    (hgap' : ∀ f : YangMills.TestFunction,
      T.energyMomentum.projection {p | 0 < time p ∧ time p < b}
        (T.fields.field (T.adjointLabel θ) f T.fields.vacuum).1 = 0)
    {X : List (L.carrier × YangMills.TestFunction)} (hX : Cs X) {d : ℂ}
    (hv : HasDerivAt (fun s : ℝ =>
      inner ℂ T.fields.vacuum.1 (app T (shw s X) T.fields.vacuum).1) d 0) :
    d = 0 := by
  obtain ⟨r1, hr1⟩ := word_bound hX
  let r := max r1 0
  have hr0 : 0 ≤ r := le_max_right _ _
  have hr : ∀ a ∈ X, ∀ z ∈ tsupport (a.2 : Spacetime → ℂ), ‖z‖ ≤ r := fun a ha z hz =>
    (hr1 a ha z hz).trans (le_max_left _ _)
  let Ω := T.fields.vacuum
  let a₁ := app T X Ω
  let a₂ := app T (adw T X) Ω
  obtain ⟨C, K, hC, -, hgrow⟩ := win_growth2 T hT θ (T.adjointLabel θ)
  have ha₂ : ∀ ψ : T.fields.domain, inner ℂ Ω.1 (app T X ψ).1 = inner ℂ a₂.1 ψ.1 := by
    intro ψ
    rw [← inner_conj_symm, adw_inner T hT, inner_conj_symm]
  have hest : ∀ k : ℕ, 1 ≤ k → ‖d‖ ≤ (10 * (C * ‖a₁.1‖ + ‖a₂.1‖ * C)) *
      ((2 * ((k : ℝ) + (⌈2 * r + 2⌉₊ : ℕ)) + 1) ^ K * Real.exp (-(b / 2 * k))) := by
    intro k hk
    let n := k + ⌈2 * r + 2⌉₊
    have hn : (k : ℝ) + 2 * r + 2 ≤ n := by
      have := Nat.le_ceil (2 * r + 2)
      simp only [n]
      push_cast
      linarith
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    let ζ := T.fields.field θ (win n) Ω
    let ξ := T.fields.field (T.adjointLabel θ) (conjugateTest (win n)) Ω
    have hreal : conjugateTest (win n) = win n := by
      ext x
      rw [conj_apply, win_apply, Complex.conj_ofReal]
    have hζ : ‖ζ.1‖ ≤ C * (2 * (n : ℝ) + 1) ^ K := (hgrow n).1
    have hξ : ‖ξ.1‖ ≤ C * (2 * (n : ℝ) + 1) ^ K := by
      simp only [ξ, hreal]
      exact (hgrow n).2
    have hmain := gaussian_cluster T hT hb hk0 (ξ := ξ.1) (ζ := ζ.1) (a₁ := a₁.1)
      (a₂ := a₂.1) (D := d) (hgap' _) (hgap _) (by
        have h1 : inner ℂ ξ.1 Ω.1 = inner ℂ Ω.1 ζ.1 := (flip_adj T hT θ (win n) Ω Ω).symm
        have h3 : inner ℂ a₂.1 Ω.1 = inner ℂ Ω.1 a₁.1 := (ha₂ Ω).symm
        rw [h1, h3]
        exact mul_comm _ _) (by
        intro t ht
        have e1 : d = inner ℂ Ω.1 (T.fields.field (lt T θ t) (sh (tpt t) (win n)) a₁).1 -
            inner ℂ Ω.1 (app T X (T.fields.field (lt T θ t) (sh (tpt t) (win n)) Ω)).1 :=
          hv.unique (ward_at T (ward_move T hT hc t) (u := []) (by simp [Cs]) hX hr hn ht)
        have e3 : T.translations.operator (tpt t) ζ.1 =
            (T.fields.field (lt T θ t) (sh (tpt t) (win n)) Ω).1 :=
          cov_field T hT _ θ _ Ω Ω (vac_trans T hT _)
        rw [e1, e3, ha₂]
        congr 1
        exact adj_move T hT θ (win n) t a₁)
    refine hmain.trans ?_
    have hncast : (n : ℝ) = (k : ℝ) + (⌈2 * r + 2⌉₊ : ℕ) := by simp only [n]; push_cast; ring
    rw [← hncast]
    have h1 : ‖ξ.1‖ * ‖a₁.1‖ ≤ C * (2 * (n : ℝ) + 1) ^ K * ‖a₁.1‖ := by gcongr
    have h2 : ‖a₂.1‖ * ‖ζ.1‖ ≤ ‖a₂.1‖ * (C * (2 * (n : ℝ) + 1) ^ K) := by gcongr
    have he : -(b * (k : ℝ) / 2) = -(b / 2 * k) := by ring
    rw [he]
    calc _ ≤ 10 * (C * (2 * (n : ℝ) + 1) ^ K * ‖a₁.1‖ + ‖a₂.1‖ * (C * (2 * (n : ℝ) + 1) ^ K)) *
          Real.exp (-(b / 2 * k)) := by gcongr
      _ = _ := by ring
  have h0 : ‖d‖ ≤ 0 := ge_of_tendsto (pow_exp_limit K _ hb _) (by
    filter_upwards [eventually_ge_atTop 1] with k hk using hest k hk)
  exact norm_le_zero_iff.1 h0

lemma word_deriv {θ : L.carrier} (hc : WardCharge T θ)
    {u w : List (L.carrier × YangMills.TestFunction)} (hu : Cs u) (hw : Cs w) (R : ℝ) : ∃ v,
      HasDerivAt (fun s : ℝ => inner ℂ T.fields.vacuum.1
        (app T u (app T (shw s (shw R w)) T.fields.vacuum)).1) v 0 ∧
      HasDerivAt (fun s : ℝ => inner ℂ T.fields.vacuum.1
        (app T u (app T (shw s w) T.fields.vacuum)).1) v R := by
  obtain ⟨r, hr⟩ := word_bound (shw_cs hw R)
  obtain ⟨n, hn⟩ := exists_nat_ge (0 + 2 * r + 2)
  have h1 := ward_at T hc (t := 0) hu (shw_cs hw R) hr hn (by simp)
  refine ⟨_, h1, ?_⟩
  have h2 := HasDerivAt.comp_sub_const R R
    (f := fun s : ℝ => inner ℂ T.fields.vacuum.1
      (app T u (app T (shw s (shw R w)) T.fields.vacuum)).1) (by rwa [sub_self])
  simpa only [shw_shw, sub_add_cancel] using h2

/-- With a gapped charge, moving all points and keeping all labels preserves inner products. -/
theorem word_invariant (hT : T.Axioms) {θ : L.carrier} (hc : WardCharge T θ) {b : ℝ}
    (hb : 0 < b)
    (hgap : ∀ f : YangMills.TestFunction,
      T.energyMomentum.projection {p | 0 < time p ∧ time p < b}
        (T.fields.field θ f T.fields.vacuum).1 = 0)
    (hgap' : ∀ f : YangMills.TestFunction,
      T.energyMomentum.projection {p | 0 < time p ∧ time p < b}
        (T.fields.field (T.adjointLabel θ) f T.fields.vacuum).1 = 0)
    {wA wB : List (L.carrier × YangMills.TestFunction)} (hA : Cs wA) (hB : Cs wB) (R : ℝ) :
    inner ℂ (app T (shw R wA) T.fields.vacuum).1 (app T (shw R wB) T.fields.vacuum).1 =
      inner ℂ (app T wA T.fields.vacuum).1 (app T wB T.fields.vacuum).1 := by
  let X := adw T wA ++ wB
  have hX : Cs X := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact adw_cs T hA a h
    · exact hB a h
  have he : ∀ s : ℝ, inner ℂ (app T (shw s wA) T.fields.vacuum).1
      (app T (shw s wB) T.fields.vacuum).1 =
      inner ℂ T.fields.vacuum.1 (app T (shw s X) T.fields.vacuum).1 := by
    intro s
    have : shw s X = shw s (adw T wA) ++ shw s wB := List.map_append
    rw [this, app_append, ← adw_shw, adw_inner T hT]
  have hG : ∀ s : ℝ, HasDerivAt (fun s : ℝ =>
      inner ℂ T.fields.vacuum.1 (app T (shw s X) T.fields.vacuum).1) 0 s := by
    intro s
    obtain ⟨v, hv0, hv⟩ := word_deriv T hc (u := []) (by simp [Cs]) hX s
    have h2 := expect_stationary T hT hc hb hgap hgap' (shw_cs hX s) hv0
    rw [h2] at hv
    exact hv
  have h1 := is_const_of_deriv_eq_zero (fun s => (hG s).differentiableAt)
    (fun s => (hG s).deriv) R 0
  have h2 := he 0
  simp only [shw_zero] at h1 h2
  exact (he R).trans (h1.trans h2.symm)

/-- A word of fields moved along the axis depends continuously on the displacement. -/
lemma word_cont (hT : T.Axioms) {θ : L.carrier} (hc : WardCharge T θ)
    {w : List (L.carrier × YangMills.TestFunction)} (hw : Cs w)
    (hnorm : ∀ R : ℝ, ‖(app T (shw R w) T.fields.vacuum).1‖ = ‖(app T w T.fields.vacuum).1‖) :
    Continuous fun R : ℝ => (app T (shw R w) T.fields.vacuum).1 := by
  refine continuous_iff_continuousAt.2 fun R => ?_
  let F : ℝ → H.carrier := fun R => (app T (shw R w) T.fields.vacuum).1
  obtain ⟨v, -, hv⟩ := word_deriv T hc (adw_cs T (shw_cs hw R)) hw R
  have h1 : ContinuousAt (fun s => inner ℂ (F R) (F s)) R := by
    refine hv.continuousAt.congr (Eventually.of_forall fun s => ?_)
    exact (adw_inner T hT (shw R w) T.fields.vacuum _).symm
  have h2 : Tendsto (fun s => ‖F R - F s‖ ^ 2) (𝓝 R) (𝓝 0) := by
    have h3 : Tendsto (fun s => ‖F R‖ ^ 2 - 2 * (inner ℂ (F R) (F s)).re + ‖F R‖ ^ 2) (𝓝 R)
        (𝓝 (‖F R‖ ^ 2 - 2 * (inner ℂ (F R) (F R)).re + ‖F R‖ ^ 2)) :=
      ((tendsto_const_nhds.sub ((Complex.continuous_re.continuousAt.comp h1).const_mul 2)).add
        tendsto_const_nhds)
    have h4 : (inner ℂ (F R) (F R)).re = ‖F R‖ ^ 2 := by
      have := norm_sq_eq_re_inner (𝕜 := ℂ) (F R)
      exact this.symm
    rw [h4] at h3
    have h5 : ‖F R‖ ^ 2 - 2 * ‖F R‖ ^ 2 + ‖F R‖ ^ 2 = 0 := by ring
    rw [h5] at h3
    refine h3.congr fun s => ?_
    rw [norm_sub_sq (𝕜 := ℂ)]
    have : ‖F s‖ = ‖F R‖ := (hnorm s).trans (hnorm R).symm
    rw [this]
    rfl
  have h6 : Tendsto (fun s => ‖F R - F s‖) (𝓝 R) (𝓝 0) := by
    have := h2.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  refine tendsto_iff_norm_sub_tendsto_zero.2 (h6.congr fun s => ?_)
  exact norm_sub_rev _ _
end

section Rigid
variable {M ι K : Type*} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- The orbit of a vector under a continuous action spans a finite-dimensional space, when the
whole space is a countable union of finite-dimensional ones. -/
lemma orbit_finite (V : ℕ → Submodule ℂ M) (hV : ∀ n, FiniteDimensional ℂ (V n))
    (hc : ∀ m, ∃ n, m ∈ V n) (J : M →ₗ[ℂ] (ι → K)) (hJ : Function.Injective J)
    (u : ℝ × ℝ → Module.End ℂ M) (h0 : u 0 = 1) (ha : ∀ x y, u (x + y) = u x * u y)
    (hcont : ∀ m, Continuous fun x => J (u x m)) (m : M) :
    ∃ E : Submodule ℂ M, FiniteDimensional ℂ E ∧ m ∈ E ∧ ∀ y, ∀ e ∈ E, u y e ∈ E := by
  have hclosed : ∀ n, IsClosed {x : ℝ × ℝ | u x m ∈ V n} := by
    intro n
    have := hV n
    have h1 : IsClosed (((V n).map J : Submodule ℂ (ι → K)) : Set (ι → K)) :=
      Submodule.closed_of_finiteDimensional _
    have h2 := h1.preimage (hcont m)
    convert h2 using 1
    ext x
    simp only [mem_setOf_eq, mem_preimage, SetLike.mem_coe, Submodule.mem_map]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨y, hy, hyx⟩ => hJ hyx ▸ hy⟩
  obtain ⟨n, x0, hx0⟩ := nonempty_interior_of_iUnion_of_closed hclosed (by
    ext x
    simpa using hc (u x m))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x0 hx0
  let m' := u x0 m
  have hm' : ∀ y ∈ ball (0 : ℝ × ℝ) ε, u y m' ∈ V n := by
    intro y hy
    have h1 : y + x0 ∈ ball x0 ε := by simpa [mem_ball, dist_eq_norm] using hy
    have h2 := interior_subset (hball h1)
    change u (y + x0) m ∈ V n at h2
    rwa [ha] at h2
  let E : ℝ → Submodule ℂ M := fun δ => Submodule.span ℂ ((fun y => u y m') '' ball 0 δ)
  have hEV : ∀ δ ≤ ε, E δ ≤ V n := by
    intro δ hδ
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hm' y (ball_subset_ball hδ hy)
  have hfd : ∀ δ ≤ ε, FiniteDimensional ℂ (E δ) := by
    intro δ hδ
    have := hV n
    exact Submodule.finiteDimensional_of_le (hEV δ hδ)
  have hex : ∃ d, ∃ δ, 0 < δ ∧ δ ≤ ε ∧ Module.finrank ℂ (E δ) = d := ⟨_, ε, hε, le_rfl, rfl⟩
  classical
  obtain ⟨δ, hδ0, hδε, hδ⟩ := Nat.find_spec hex
  have hmono : E (δ / 2) ≤ E δ := Submodule.span_mono
    (image_mono (ball_subset_ball (by linarith)))
  have hhalf : E (δ / 2) = E δ := by
    have := hfd δ hδε
    refine Submodule.eq_of_le_of_finrank_le hmono ?_
    rw [hδ]
    exact Nat.find_min' hex ⟨δ / 2, by linarith, by linarith, rfl⟩
  have hsmall : ∀ y ∈ ball (0 : ℝ × ℝ) (δ / 2), ∀ e ∈ E δ, u y e ∈ E δ := by
    intro y hy e he
    rw [← hhalf] at he
    have h1 : E (δ / 2) ≤ (E δ).comap (u y) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      refine Submodule.subset_span ⟨y + z, ?_, ?_⟩
      · rw [mem_ball_zero_iff] at hy hz ⊢
        exact (norm_add_le _ _).trans_lt (by linarith)
      · change u (y + z) m' = u y (u z m')
        rw [ha]
        rfl
    exact h1 he
  have hnat : ∀ (k : ℕ) (y : ℝ × ℝ), u (k • y) = u y ^ k := by
    intro k y
    induction k with
    | zero => simp [h0]
    | succ k ih => rw [succ_nsmul, ha, ih, pow_succ]
  have hall : ∀ y, ∀ e ∈ E δ, u y e ∈ E δ := by
    intro y e he
    obtain ⟨k, hk⟩ := exists_nat_gt (‖y‖ / (δ / 2))
    have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
    let z := (k : ℝ)⁻¹ • y
    have hz : z ∈ ball (0 : ℝ × ℝ) (δ / 2) := by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hk0.le, inv_mul_lt_iff₀ hk0]
      rwa [div_lt_iff₀ (by positivity)] at hk
    have hy : y = k • z := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hk0.ne', one_smul]
    rw [hy, hnat]
    clear_value z
    clear hy hk hk0
    induction k with
    | zero => simpa using he
    | succ k ih =>
      rw [pow_succ']
      exact hsmall z hz _ ih
  refine ⟨E δ, hfd δ hδε, ?_, hall⟩
  have h1 : m' ∈ E δ := Submodule.subset_span ⟨0, mem_ball_self hδ0, by simp [h0]⟩
  have h2 := hall (-x0) m' h1
  have h3 : u (-x0) m' = m := by
    change (u (-x0) * u x0) m = m
    rw [← ha, neg_add_cancel, h0]
    rfl
  rwa [h3] at h2

/-- Boosts move a nontrivial character to uncountably many others, so there is none. -/
lemma char_trivial (V : ℕ → Submodule ℂ M) (hV : ∀ n, FiniteDimensional ℂ (V n))
    (hc : ∀ m, ∃ n, m ∈ V n)
    (u : ℝ × ℝ → Module.End ℂ M) (h0 : u 0 = 1) (ha : ∀ x y, u (x + y) = u x * u y)
    (s : Ioi (0 : ℝ) → Module.End ℂ M) (hs : ∀ a m, s a m = 0 → m = 0)
    (hsu : ∀ (a : Ioi (0 : ℝ)) (x : ℝ × ℝ) m,
      s a (u x m) = u (a.1 * x.1, a.1⁻¹ * x.2) (s a m))
    {m : M} (hm : m ≠ 0) {χ : ℝ × ℝ → ℂ} (hχ : ∀ x, u x m = χ x • m) (x : ℝ × ℝ) :
    χ x = 1 := by
  by_contra hx
  have hχa : ∀ y z, χ (y + z) = χ y * χ z := by
    intro y z
    have h1 : χ (y + z) • m = (χ y * χ z) • m := by
      rw [← hχ, ha]
      change u y (u z m) = _
      rw [hχ, map_smul, hχ, smul_smul, mul_comm]
    exact smul_left_injective ℂ hm h1
  have hχ0 : ∀ y, χ y ≠ 0 := by
    intro y hy
    have h1 : χ (y + -y) = 1 := by
      have h2 : χ (0 : ℝ × ℝ) • m = (1 : ℂ) • m := by rw [← hχ, h0, one_smul]; rfl
      rw [add_neg_cancel]
      exact smul_left_injective ℂ hm h2
    rw [hχa, hy, zero_mul] at h1
    exact zero_ne_one h1
  let X : Ioi (0 : ℝ) → (ℝ × ℝ → ℂ) := fun a y => χ (a.1⁻¹ * y.1, a.1 * y.2)
  have hX : ∀ a y, u y (s a m) = X a y • s a m := by
    intro a y
    have ha0 : a.1 ≠ 0 := (show (0 : ℝ) < a.1 from a.2).ne'
    have h1 := hsu a (a.1⁻¹ * y.1, a.1 * y.2) m
    rw [hχ, map_smul] at h1
    simp only [mul_inv_cancel_left₀ ha0, inv_mul_cancel_left₀ ha0] at h1
    exact h1.symm
  have hinj : Function.Injective X := by
    intro a c hac
    by_contra hne
    have ha0 : 0 < a.1 := a.2
    have hc0 : 0 < c.1 := c.2
    have h1 : a.1 - c.1 ≠ 0 := sub_ne_zero.2 fun h => hne (Subtype.ext h)
    have h2 : a.1⁻¹ - c.1⁻¹ ≠ 0 := sub_ne_zero.2 fun h => hne (Subtype.ext (inv_injective h))
    have h3 := congrFun hac (x.1 / (a.1⁻¹ - c.1⁻¹), x.2 / (a.1 - c.1))
    simp only [X] at h3
    have h4 : ((a.1⁻¹ * (x.1 / (a.1⁻¹ - c.1⁻¹)), a.1 * (x.2 / (a.1 - c.1))) : ℝ × ℝ) =
        x + (c.1⁻¹ * (x.1 / (a.1⁻¹ - c.1⁻¹)), c.1 * (x.2 / (a.1 - c.1))) := by
      refine Prod.ext ?_ ?_
      · change _ = x.1 + _
        have : a.1⁻¹ * (x.1 / (a.1⁻¹ - c.1⁻¹)) - c.1⁻¹ * (x.1 / (a.1⁻¹ - c.1⁻¹)) = x.1 := by
          rw [← sub_mul, mul_div_cancel₀ _ h2]
        linarith
      · change _ = x.2 + _
        have : a.1 * (x.2 / (a.1 - c.1)) - c.1 * (x.2 / (a.1 - c.1)) = x.2 := by
          rw [← sub_mul, mul_div_cancel₀ _ h1]
        linarith
    rw [h4, hχa] at h3
    exact hx (mul_right_cancel₀ (hχ0 _) (by rw [h3, one_mul]))
  have hcomm : ∀ y z, Commute (u y) (u z) := by
    intro y z
    change u y * u z = u z * u y
    rw [← ha, ← ha, add_comm]
  have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo u
    (fun y z μ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm z y) μ)
  have hli : LinearIndependent ℂ fun a => s a m := by
    refine (hind.comp hinj).linearIndependent _ (fun a => ?_) (fun a h => hm (hs a m h))
    simp only [Function.comp_apply, Submodule.mem_iInf]
    intro y
    exact Module.End.mem_maxGenEigenspace _ _ _ |>.2 ⟨1, by simp [hX]⟩
  have hfin : ∀ n, {a | s a m ∈ V n}.Finite := by
    intro n
    have := hV n
    let w : {a | s a m ∈ V n} → V n := fun a => ⟨s a.1 m, a.2⟩
    have hw : LinearIndependent ℂ w := by
      refine LinearIndependent.of_comp (V n).subtype ?_
      exact hli.comp _ Subtype.val_injective
    exact Set.finite_coe_iff.1 hw.finite
  have hcount : (univ : Set (Ioi (0 : ℝ))).Countable := by
    have h1 : (univ : Set (Ioi (0 : ℝ))) = ⋃ n, {a | s a m ∈ V n} := by
      ext a
      simpa using hc (s a m)
    rw [h1]
    exact countable_iUnion fun n => (hfin n).countable
  have h2 : (Ioi (0 : ℝ)).Countable := countable_coe_iff.1 (countable_univ_iff.1 hcount)
  have h3 := h2.measure_zero volume
  rw [Real.volume_Ioi] at h3
  exact ENNReal.top_ne_zero h3

/-- A common eigenvector inside a nonzero finite-dimensional invariant space. -/
lemma common_eigen (u : ℝ × ℝ → Module.End ℂ M) (hcomm : ∀ y z, Commute (u y) (u z)) :
    ∀ (d : ℕ) (E : Submodule ℂ M), FiniteDimensional ℂ E → Module.finrank ℂ E = d → E ≠ ⊥ →
      (∀ y, ∀ e ∈ E, u y e ∈ E) → ∃ m ∈ E, m ≠ 0 ∧ ∃ χ : ℝ × ℝ → ℂ, ∀ y, u y m = χ y • m := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro E hE hd hne hinv
  by_cases h : ∀ y, ∃ c : ℂ, ∀ e ∈ E, u y e = c • e
  · choose χ hχ using h
    obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨m, hm, hm0, χ, fun y => hχ y m hm⟩
  · push Not at h
    obtain ⟨y, hy⟩ := h
    have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.2 hne
    let A : Module.End ℂ E := (u y).restrict (hinv y)
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue A
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    let E' : Submodule ℂ M := E ⊓ (u y).eigenspace c
    have hle : E' ≤ E := inf_le_left
    have hlt : E' < E := by
      refine lt_of_le_of_ne hle fun h => ?_
      obtain ⟨e, he, hne'⟩ := hy c
      rw [← h] at he
      exact hne' (Module.End.mem_eigenspace_iff.1 he.2)
    have hE' : FiniteDimensional ℂ E' := Submodule.finiteDimensional_of_le hle
    obtain ⟨m, hm, h1⟩ := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt hlt) E' hE' rfl (by
        refine Submodule.ne_bot_iff _ |>.2 ⟨v.1, ⟨v.2, ?_⟩, fun h => hv.2 (Subtype.ext h)⟩
        refine Module.End.mem_eigenspace_iff.2 ?_
        exact congrArg Subtype.val hv.apply_eq_smul) (by
        intro z e he
        refine ⟨hinv z e he.1, ?_⟩
        refine Module.End.mem_eigenspace_iff.2 ?_
        have h2 := Module.End.mem_eigenspace_iff.1 he.2
        change (u y * u z) e = _
        rw [(hcomm y z).eq]
        change u z (u y e) = _
        rw [h2, map_smul])
    exact ⟨m, hle hm, h1⟩

/-- Rigidity: an isometric action of the plane, compatible with boosts, on a space with
countably many finite-dimensional sectors is trivial. -/
theorem rigid (V : ℕ → Submodule ℂ M) (hV : ∀ n, FiniteDimensional ℂ (V n))
    (hc : ∀ m, ∃ n, m ∈ V n) (J : M →ₗ[ℂ] (ι → K)) (hJ : Function.Injective J)
    (u : ℝ × ℝ → Module.End ℂ M) (h0 : u 0 = 1) (ha : ∀ x y, u (x + y) = u x * u y)
    (hiso : ∀ x m i, ‖J (u x m) i‖ = ‖J m i‖)
    (hcont : ∀ m, Continuous fun x => J (u x m))
    (s : Ioi (0 : ℝ) → Module.End ℂ M) (hs : ∀ a m, s a m = 0 → m = 0)
    (hsu : ∀ (a : Ioi (0 : ℝ)) (x : ℝ × ℝ) m,
      s a (u x m) = u (a.1 * x.1, a.1⁻¹ * x.2) (s a m)) (x : ℝ × ℝ) (m : M) :
    u x m = m := by
  obtain ⟨E, hE, hmE, hinv⟩ := orbit_finite V hV hc J hJ u h0 ha hcont m
  have hcomm : ∀ y z, Commute (u y) (u z) := by
    intro y z
    change u y * u z = u z * u y
    rw [← ha, ← ha, add_comm]
  let A : Module.End ℂ E := (u x).restrict (hinv x)
  have hAv : ∀ e : E, (A e).1 = u x e.1 := fun e => rfl
  have heig : ∀ c, A.HasEigenvalue c → c = 1 := by
    intro c hc'
    obtain ⟨v, hv⟩ := hc'.exists_hasEigenvector
    let E' : Submodule ℂ M := E ⊓ (u x).eigenspace c
    have hE' : FiniteDimensional ℂ E' := Submodule.finiteDimensional_of_le inf_le_left
    obtain ⟨w, hw, hw0, χ, hχ⟩ := common_eigen u hcomm _ E' hE' rfl (by
        refine Submodule.ne_bot_iff _ |>.2 ⟨v.1, ⟨v.2, ?_⟩, fun h => hv.2 (Subtype.ext h)⟩
        refine Module.End.mem_eigenspace_iff.2 ?_
        exact congrArg Subtype.val hv.apply_eq_smul) (by
        intro z e he
        refine ⟨hinv z e he.1, ?_⟩
        refine Module.End.mem_eigenspace_iff.2 ?_
        have h2 := Module.End.mem_eigenspace_iff.1 he.2
        change (u x * u z) e = _
        rw [(hcomm x z).eq]
        change u z (u x e) = _
        rw [h2, map_smul])
    have h1 := char_trivial V hV hc u h0 ha s hs hsu hw0 hχ x
    have h2 := Module.End.mem_eigenspace_iff.1 hw.2
    rw [hχ, h1] at h2
    exact (smul_left_injective ℂ hw0 h2).symm
  have hstep : ∀ e : E, (A - 1) ((A - 1) e) = 0 → (A - 1) e = 0 := by
    intro e he
    let q := (A - 1) e
    have hq : A q = q := by
      have : A q - q = 0 := he
      exact sub_eq_zero.1 this
    have hAe : A e = e + q := by simp [q]
    have hpow : ∀ k : ℕ, (A ^ k) e = e + (k : ℂ) • q := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        change A ((A ^ k) e) = _
        rw [ih, map_add, map_smul, hq, hAe]
        push_cast
        module
    have hpown : ∀ (k : ℕ) i, ‖J ((A ^ k) e).1 i‖ = ‖J e.1 i‖ := by
      intro k i
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        change ‖J (u x ((A ^ k) e).1) i‖ = _
        rw [hiso, ih]
    have hq0 : J q.1 = 0 := by
      funext i
      change J q.1 i = 0
      by_contra hne
      have hpos : 0 < ‖J q.1 i‖ := norm_pos_iff.2 hne
      obtain ⟨k, hk⟩ := exists_nat_gt (2 * ‖J e.1 i‖ / ‖J q.1 i‖)
      rw [div_lt_iff₀ hpos] at hk
      have h1 : (k : ℂ) • J q.1 i = J ((A ^ k) e).1 i - J e.1 i := by
        rw [hpow]
        simp
      have h2 := norm_sub_le (J ((A ^ k) e).1 i) (J e.1 i)
      rw [← h1, norm_smul, hpown, Complex.norm_natCast] at h2
      linarith
    exact Subtype.ext (hJ (by rw [hq0]; simp))
  have hker : ∀ (k : ℕ) (e : E), ((A - 1) ^ k) e = 0 → k ≠ 0 → (A - 1) e = 0 := by
    intro k
    induction k with
    | zero => intro e _ h; exact absurd rfl h
    | succ k ih =>
      intro e he _
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using he
      · refine hstep e (ih _ ?_ hk.ne')
        rw [pow_succ] at he
        exact he
  have htop : A.maxGenEigenspace 1 = ⊤ := by
    have h1 := Module.End.iSup_maxGenEigenspace_eq_top A
    refine top_le_iff.1 (h1 ▸ iSup_le fun c => ?_)
    by_cases hcc : c = 1
    · rw [hcc]
    · have h2 : A.maxGenEigenspace c = ⊥ := by
        by_contra hne
        refine hcc (heig c ?_)
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hv
        exact Module.End.hasEigenvalue_of_hasGenEigenvalue (k := k) (fun h => hv0 (by
          have : v ∈ A.genEigenspace c k := Module.End.mem_genEigenspace_nat.2 hk
          rw [h] at this
          exact this))
      rw [h2]
      exact bot_le
  have hmem : (⟨m, hmE⟩ : E) ∈ A.maxGenEigenspace 1 := htop ▸ Submodule.mem_top
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hmem
  rw [one_smul] at hk
  have h1 := hker (k + 1) ⟨m, hmE⟩ (by rw [pow_succ']; change (A - 1) _ = 0; rw [hk, map_zero])
    k.succ_ne_zero
  have h2 : A ⟨m, hmE⟩ = ⟨m, hmE⟩ := sub_eq_zero.1 h1
  exact congrArg Subtype.val h2
end Rigid

section
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

/-- The boost with parameters `a`, `b`, as a symmetry of the theory. -/
def bst {a b : ℝ} (hb : 0 < b) (h : b ^ 2 - a ^ 2 = 1) : T.poincare.Symmetry :=
  T.poincare.coordinates.symm (boost hb h, 0)

lemma bst_coord {a b : ℝ} (hb : 0 < b) (h : b ^ 2 - a ^ 2 = 1) :
    T.poincare.coordinates (bst T hb h) = (boost hb h, 0) :=
  T.poincare.coordinates.apply_symm_apply _

lemma bst_tests {a b : ℝ} (hb : 0 < b) (h : b ^ 2 - a ^ 2 = 1) (f : YangMills.TestFunction)
    (x : Spacetime) : T.poincare.onTests (bst T hb h) f x = f (boostMap (-a) b x) := by
  rw [T.poincare.pullback, bst_coord]
  simp only [sub_zero]
  rfl

lemma bst_cs {a b : ℝ} (hb : 0 < b) (h : b ^ 2 - a ^ 2 = 1) {f : YangMills.TestFunction}
    (hf : HasCompactSupport (f : Spacetime → ℂ)) :
    HasCompactSupport (T.poincare.onTests (bst T hb h) f : Spacetime → ℂ) := by
  have he : (T.poincare.onTests (bst T hb h) f : Spacetime → ℂ) =
      (f : Spacetime → ℂ) ∘ boostMap (-a) b := funext (bst_tests T hb h f)
  rw [he]
  refine hf.comp_isClosedEmbedding (g := boostMap (-a) b) ?_
  exact (ContinuousLinearEquiv.unitsEquiv ℝ Spacetime
    (boostUnit h)⁻¹).toHomeomorph.isClosedEmbedding

/-- Covariance of one-field vectors. -/
lemma cov_one (hT : T.Axioms) (g : T.poincare.Symmetry) (l : L.carrier)
    (f : YangMills.TestFunction) :
    T.poincare.onStates g (T.fields.field l f T.fields.vacuum).1 =
      (T.fields.field (T.poincare.onLabels g l) (T.poincare.onTests g f)
        T.fields.vacuum).1 := by
  have h1 := hT.w2.fieldCovariance g l f T.fields.vacuum
  have h2 : (⟨T.poincare.onStates g T.fields.vacuum.1,
      hT.w2.domainInvariant g T.fields.vacuum.2⟩ : T.fields.domain) = T.fields.vacuum :=
    Subtype.ext (hT.w2.vacuumInvariant g)
  rwa [h2] at h1

lemma tests_trans (x : Spacetime) (f : YangMills.TestFunction) :
    T.poincare.onTests (T.poincare.pureTranslation x) f = sh x f := by
  ext y
  rw [T.poincare.pullback, (T.poincare.translationCoordinates x).1,
    (T.poincare.translationCoordinates x).2]
  simp [sh_apply]

lemma bst_sh {a b : ℝ} (hb : 0 < b) (h : b ^ 2 - a ^ 2 = 1) (f : YangMills.TestFunction)
    (y : Spacetime) : T.poincare.onTests (bst T hb h) (sh y f) =
      sh (boostMap a b y) (T.poincare.onTests (bst T hb h) f) := by
  ext x
  rw [bst_tests, sh_apply, sh_apply, bst_tests, (boostMap (-a) b).map_sub]
  have h' : b ^ 2 - (-a) ^ 2 = 1 := by linarith [neg_sq a]
  have := boost_inv h' y
  rw [neg_neg] at this
  rw [this]

/-- The plane spanned by time and the first axis, in lightlike coordinates. -/
def pnt (x : ℝ × ℝ) : Spacetime := spt (x.1 - x.2) + tpt (x.1 + x.2)

lemma pnt0 (x : ℝ × ℝ) : pnt x 0 = x.1 - x.2 := by simp [pnt, spt, tpt]
lemma pnt1 (x : ℝ × ℝ) : pnt x 1 = 0 := by simp [pnt, spt, tpt]
lemma pnt2 (x : ℝ × ℝ) : pnt x 2 = 0 := by simp [pnt, spt, tpt]
lemma pnt3 (x : ℝ × ℝ) : pnt x 3 = x.1 + x.2 := by simp [pnt, spt, tpt]

lemma ext4 {x y : Spacetime} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2)
    (h3 : x 3 = y 3) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

lemma pnt_add (x y : ℝ × ℝ) : pnt (x + y) = pnt x + pnt y := by
  apply ext4
  · rw [PiLp.add_apply, pnt0, pnt0, pnt0, Prod.fst_add, Prod.snd_add]; ring
  · rw [PiLp.add_apply, pnt1, pnt1, pnt1, add_zero]
  · rw [PiLp.add_apply, pnt2, pnt2, pnt2, add_zero]
  · rw [PiLp.add_apply, pnt3, pnt3, pnt3, Prod.fst_add, Prod.snd_add]; ring

lemma pnt_cont : Continuous pnt := by
  unfold pnt
  exact ((single_cont 0).comp (by fun_prop)).add ((single_cont 3).comp (by fun_prop))

/-- Boosts scale the two lightlike coordinates. -/
lemma boost_pnt {c : ℝ} (hc : c ≠ 0) (x : ℝ × ℝ) :
    boostMap ((c - c⁻¹) / 2) ((c + c⁻¹) / 2) (pnt x) = pnt (c * x.1, c⁻¹ * x.2) := by
  apply ext4
  · rw [boost0, pnt0, pnt3, pnt0]; ring
  · rw [boost1, pnt1, pnt1]
  · rw [boost2, pnt2, pnt2]
  · rw [boost3, pnt0, pnt3, pnt3]; ring

/-- Norm invariance and continuity along the first axis pass to every boosted axis. -/
lemma boosted_axis (hT : T.Axioms)
    (hinv : ∀ (l : L.carrier) (f : YangMills.TestFunction) (R : ℝ),
      HasCompactSupport (f : Spacetime → ℂ) →
      ‖(T.fields.field l (sh (spt R) f) T.fields.vacuum).1‖ =
        ‖(T.fields.field l f T.fields.vacuum).1‖)
    (hcont : ∀ (l : L.carrier) (f : YangMills.TestFunction),
      HasCompactSupport (f : Spacetime → ℂ) →
      Continuous fun R : ℝ => (T.fields.field l (sh (spt R) f) T.fields.vacuum).1)
    {a b : ℝ} (hb : 0 < b) (h : b ^ 2 - a ^ 2 = 1) (l : L.carrier)
    (f : YangMills.TestFunction) (hf : HasCompactSupport (f : Spacetime → ℂ)) :
    (∀ R : ℝ, ‖(T.fields.field l (sh (boostMap (-a) b (spt R)) f) T.fields.vacuum).1‖ =
      ‖(T.fields.field l f T.fields.vacuum).1‖) ∧
    Continuous fun R : ℝ =>
      (T.fields.field l (sh (boostMap (-a) b (spt R)) f) T.fields.vacuum).1 := by
  have h1 : ∀ R : ℝ, T.poincare.onStates (bst T hb h)
      (T.fields.field l (sh (boostMap (-a) b (spt R)) f) T.fields.vacuum).1 =
      (T.fields.field (T.poincare.onLabels (bst T hb h) l)
        (sh (spt R) (T.poincare.onTests (bst T hb h) f)) T.fields.vacuum).1 := by
    intro R
    rw [cov_one T hT, bst_sh, boost_inv h]
  constructor
  · intro R
    rw [← T.poincare.unitary (bst T hb h), h1, hinv _ _ _ (bst_cs T hb h hf),
      ← cov_one T hT, T.poincare.unitary]
  · have hU : Isometry (T.poincare.onStates (bst T hb h)) :=
      AddMonoidHomClass.isometry_of_norm _ (T.poincare.unitary _)
    rw [← hU.comp_continuous_iff]
    have := hcont (T.poincare.onLabels (bst T hb h) l) _ (bst_cs T hb h hf)
    refine this.congr fun R => ?_
    exact (h1 R).symm

/-- Norm invariance and continuity on the whole plane. -/
lemma plane_inv (hT : T.Axioms)
    (hinv : ∀ (l : L.carrier) (f : YangMills.TestFunction) (R : ℝ),
      HasCompactSupport (f : Spacetime → ℂ) →
      ‖(T.fields.field l (sh (spt R) f) T.fields.vacuum).1‖ =
        ‖(T.fields.field l f T.fields.vacuum).1‖)
    (hcont : ∀ (l : L.carrier) (f : YangMills.TestFunction),
      HasCompactSupport (f : Spacetime → ℂ) →
      Continuous fun R : ℝ => (T.fields.field l (sh (spt R) f) T.fields.vacuum).1)
    (l : L.carrier) (f : YangMills.TestFunction)
    (hf : HasCompactSupport (f : Spacetime → ℂ)) :
    (∀ x, ‖(T.fields.field l (sh (pnt x) f) T.fields.vacuum).1‖ =
      ‖(T.fields.field l f T.fields.vacuum).1‖) ∧
    Continuous fun x => (T.fields.field l (sh (pnt x) f) T.fields.vacuum).1 := by
  have hb : (0 : ℝ) < 5 / 4 := by norm_num
  have h1 : (5 / 4 : ℝ) ^ 2 - (3 / 4) ^ 2 = 1 := by norm_num
  have h2 : (5 / 4 : ℝ) ^ 2 - (-(3 / 4)) ^ 2 = 1 := by norm_num
  have H1 := boosted_axis T hT hinv hcont hb h1
  have H2 := boosted_axis T hT hinv hcont hb h2
  let P : ℝ → Spacetime := fun R => boostMap (-(3 / 4)) (5 / 4) (spt R)
  let Q : ℝ → Spacetime := fun R => boostMap (-(-(3 / 4))) (5 / 4) (spt R)
  let α : ℝ × ℝ → ℝ := fun x => (2 / 5) * (x.1 - x.2) - (2 / 3) * (x.1 + x.2)
  let β : ℝ × ℝ → ℝ := fun x => (2 / 5) * (x.1 - x.2) + (2 / 3) * (x.1 + x.2)
  have hdec : ∀ x, pnt x = P (α x) + Q (β x) := by
    intro x
    have s0 : ∀ R : ℝ, spt R 0 = R := fun R => by simp [spt]
    have s1 : ∀ R : ℝ, spt R 1 = 0 := fun R => by simp [spt]
    have s2 : ∀ R : ℝ, spt R 2 = 0 := fun R => by simp [spt]
    have s3 : ∀ R : ℝ, spt R 3 = 0 := fun R => by simp [spt]
    apply ext4
    · rw [PiLp.add_apply, boost0, boost0, s0, s0, s3, s3, pnt0]; simp only [α, β]; ring
    · rw [PiLp.add_apply, boost1, boost1, s1, s1, pnt1, add_zero]
    · rw [PiLp.add_apply, boost2, boost2, s2, s2, pnt2, add_zero]
    · rw [PiLp.add_apply, boost3, boost3, s0, s0, s3, s3, pnt3]; simp only [α, β]; ring
  have hsum : ∀ x, sh (pnt x) f = sh (P (α x)) (sh (Q (β x)) f) := by
    intro x
    rw [hdec, sh_sh]
  constructor
  · intro x
    rw [hsum]
    exact ((H1 l _ (sh_cs hf _)).1 _).trans ((H2 l f hf).1 _)
  · rw [continuous_iff_continuousAt]
    intro x0
    have hα : Continuous α := by fun_prop
    have hβ : Continuous β := by fun_prop
    have c1 := ((H2 l f hf).2.comp hβ).tendsto x0
    have c2 := ((H1 l _ (sh_cs hf (Q (β x0)))).2.comp hα).tendsto x0
    have d1 := tendsto_iff_norm_sub_tendsto_zero.1 c1
    have d2 := tendsto_iff_norm_sub_tendsto_zero.1 c2
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have d3 := d1.add d2
    rw [add_zero] at d3
    refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) d3
    simp only [Function.comp_apply]
    have e1 : (T.fields.field l (sh (P (α x)) (sh (Q (β x)) f - sh (Q (β x0)) f))
        T.fields.vacuum).1 = (T.fields.field l (sh (pnt x) f) T.fields.vacuum).1 -
        (T.fields.field l (sh (P (α x)) (sh (Q (β x0)) f)) T.fields.vacuum).1 := by
      rw [hsum, map_sub, map_sub, LinearMap.sub_apply, Submodule.coe_sub]
    have e2 : (T.fields.field l (sh (Q (β x)) f - sh (Q (β x0)) f) T.fields.vacuum).1 =
        (T.fields.field l (sh (Q (β x)) f) T.fields.vacuum).1 -
        (T.fields.field l (sh (Q (β x0)) f) T.fields.vacuum).1 := by
      rw [map_sub, LinearMap.sub_apply, Submodule.coe_sub]
    have hcs : HasCompactSupport (sh (Q (β x)) f - sh (Q (β x0)) f :
        YangMills.TestFunction) := by
      have := (sh_cs hf (Q (β x))).sub (sh_cs hf (Q (β x0)))
      exact this
    have e3 := (H1 l _ hcs).1 (α x)
    change ‖(T.fields.field l (sh (P (α x)) (sh (Q (β x)) f - sh (Q (β x0)) f))
        T.fields.vacuum).1‖ = _ at e3
    rw [e1, e2] at e3
    have e4 : (T.fields.field l (sh (pnt x0) f) T.fields.vacuum).1 =
        (T.fields.field l (sh (P (α x0)) (sh (Q (β x0)) f)) T.fields.vacuum).1 := by rw [hsum]
    rw [e4]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (T.fields.field l (sh (P (α x)) (sh (Q (β x0)) f)) T.fields.vacuum).1 _).trans ?_
    rw [e3]

/-- If moving points along the first axis preserves norms of one-field vectors, and there are
countably many finite-dimensional sectors of labels, then translations along the first axis do
not change labels, as far as the vacuum can see. -/
theorem labels_fixed (hT : T.Axioms) (V : ℕ → Submodule ℂ L.carrier)
    (hV : ∀ n, FiniteDimensional ℂ (V n)) (hcov : ∀ l, ∃ n, l ∈ V n)
    (hinv : ∀ (l : L.carrier) (f : YangMills.TestFunction) (R : ℝ),
      HasCompactSupport (f : Spacetime → ℂ) →
      ‖(T.fields.field l (sh (spt R) f) T.fields.vacuum).1‖ =
        ‖(T.fields.field l f T.fields.vacuum).1‖)
    (hcont : ∀ (l : L.carrier) (f : YangMills.TestFunction),
      HasCompactSupport (f : Spacetime → ℂ) →
      Continuous fun R : ℝ => (T.fields.field l (sh (spt R) f) T.fields.vacuum).1)
    (R : ℝ) (l : L.carrier) (f : YangMills.TestFunction)
    (hf : HasCompactSupport (f : Spacetime → ℂ)) :
    T.translations.operator (spt R) (T.fields.field l f T.fields.vacuum).1 =
      (T.fields.field l (sh (spt R) f) T.fields.vacuum).1 := by
  let ι := {f : YangMills.TestFunction // HasCompactSupport (f : Spacetime → ℂ)}
  let Φ : L.carrier →ₗ[ℂ] (ι → H.carrier) :=
    { toFun := fun l f => (T.fields.field l f.1 T.fields.vacuum).1
      map_add' := fun l m => by
        funext f
        simp
      map_smul' := fun c l => by
        funext f
        simp }
  have hΦ : ∀ l (f : ι), Φ l f = (T.fields.field l f.1 T.fields.vacuum).1 := fun _ _ => rfl
  let N := LinearMap.ker Φ
  let M := L.carrier ⧸ N
  let J : M →ₗ[ℂ] (ι → H.carrier) := N.liftQ Φ le_rfl
  have hJ : Function.Injective J := LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' N Φ rfl)
  have hJm : ∀ l, J (N.mkQ l) = Φ l := fun l => rfl
  let S : ℝ × ℝ → Module.End ℂ L.carrier := fun x =>
    (T.poincare.onLabels (T.poincare.pureTranslation (pnt x))).toLinearMap
  have hS : ∀ x l (f : ι), Φ (S x l) f = T.translations.operator (pnt x)
      (T.fields.field l (sh (pnt (-x)) f.1) T.fields.vacuum).1 := by
    intro x l f
    rw [← T.translationCompatibility, cov_one T hT, tests_trans, sh_sh, ← pnt_add,
      add_neg_cancel]
    have : pnt 0 = 0 := by apply ext4 <;> simp [pnt0, pnt1, pnt2, pnt3]
    rw [this, sh_zero]
    rfl
  have hSn : ∀ x l f, ‖Φ (S x l) f‖ = ‖Φ l f‖ := by
    intro x l f
    rw [hS, T.translations.unitary, (plane_inv T hT hinv hcont l f.1 f.2).1]
    rfl
  have hSN : ∀ x, N ≤ N.comap (S x) := by
    intro x l hl
    change Φ (S x l) = 0
    funext f
    have h1 := hSn x l f
    rw [show Φ l = 0 from hl] at h1
    exact norm_eq_zero.1 (by rw [h1]; simp)
  let u : ℝ × ℝ → Module.End ℂ M := fun x => N.mapQ N (S x) (hSN x)
  have hu : ∀ x l, u x (N.mkQ l) = N.mkQ (S x l) := fun x l => rfl
  have hc1 : ∀ c : Ioi (0 : ℝ), 0 < (c.1 + c.1⁻¹) / 2 := fun c => by
    have : (0 : ℝ) < c.1 := c.2
    positivity
  have hc2 : ∀ c : Ioi (0 : ℝ), ((c.1 + c.1⁻¹) / 2) ^ 2 - ((c.1 - c.1⁻¹) / 2) ^ 2 = 1 := by
    intro c
    have : c.1 ≠ 0 := (show (0 : ℝ) < c.1 from c.2).ne'
    field_simp
    ring
  let B : Ioi (0 : ℝ) → Module.End ℂ L.carrier := fun c =>
    (T.poincare.onLabels (bst T (hc1 c) (hc2 c))).toLinearMap
  have hB : ∀ c l (f : YangMills.TestFunction), T.poincare.onStates (bst T (hc1 c) (hc2 c))
      (T.fields.field l f T.fields.vacuum).1 = (T.fields.field (B c l)
        (T.poincare.onTests (bst T (hc1 c) (hc2 c)) f) T.fields.vacuum).1 :=
    fun c l f => cov_one T hT _ l f
  have hBN : ∀ c l, Φ (B c l) = 0 ↔ Φ l = 0 := by
    intro c l
    constructor
    · intro h
      funext f
      have h1 := hB c l f.1
      have h2 := congrFun h ⟨_, bst_cs T (hc1 c) (hc2 c) f.2⟩
      rw [hΦ] at h2
      rw [h2] at h1
      exact norm_eq_zero.1 (by
        rw [hΦ, ← T.poincare.unitary (bst T (hc1 c) (hc2 c)), h1]
        simp)
    · intro h
      funext f
      have h' : ((c.1 + c.1⁻¹) / 2) ^ 2 - (-((c.1 - c.1⁻¹) / 2)) ^ 2 = 1 := by
        rw [neg_sq]
        exact hc2 c
      let k := T.poincare.onTests (bst T (hc1 c) h') f.1
      have hk : T.poincare.onTests (bst T (hc1 c) (hc2 c)) k = f.1 := by
        ext x
        rw [bst_tests, bst_tests, neg_neg, boost_inv (hc2 c)]
      have h1 := hB c l k
      rw [hk] at h1
      have h2 := congrFun h ⟨k, bst_cs T (hc1 c) h' f.2⟩
      rw [hΦ] at h2
      rw [hΦ, ← h1, h2]
      simp
  let s : Ioi (0 : ℝ) → Module.End ℂ M := fun c => N.mapQ N (B c) fun l hl => (hBN c l).2 hl
  have hs : ∀ c l, s c (N.mkQ l) = N.mkQ (B c l) := fun c l => rfl
  have key := rigid (fun n => (V n).map N.mkQ)
    (fun n => by have := hV n; infer_instance) (fun m => by
      obtain ⟨l, rfl⟩ := N.mkQ_surjective m
      obtain ⟨n, hn⟩ := hcov l
      exact ⟨n, l, hn, rfl⟩) J hJ u (by
      apply LinearMap.ext
      intro m
      obtain ⟨l, rfl⟩ := N.mkQ_surjective m
      rw [hu]
      have h1 : pnt 0 = 0 := by apply ext4 <;> simp [pnt0, pnt1, pnt2, pnt3]
      have h2 : S 0 l = l := by
        change T.poincare.onLabels (T.poincare.pureTranslation (pnt 0)) l = l
        rw [h1, T.poincare.translationZero, hT.w2.labelIdentity]
      rw [h2]
      rfl) (by
      intro x y
      apply LinearMap.ext
      intro m
      obtain ⟨l, rfl⟩ := N.mkQ_surjective m
      change N.mkQ (S (x + y) l) = N.mkQ (S x (S y l))
      congr 1
      change T.poincare.onLabels (T.poincare.pureTranslation (pnt (x + y))) l = _
      rw [pnt_add, T.poincare.translationAdd, hT.w2.labelComposition]
      rfl) (by
      intro x m f
      obtain ⟨l, rfl⟩ := N.mkQ_surjective m
      rw [hu, hJm, hJm]
      exact hSn x l f) (by
      intro m
      obtain ⟨l, rfl⟩ := N.mkQ_surjective m
      simp only [hu, hJm]
      refine continuous_pi fun f => ?_
      simp only [hS]
      have h1 : Continuous fun x : ℝ × ℝ =>
          (T.fields.field l (sh (pnt (-x)) f.1) T.fields.vacuum).1 :=
        (plane_inv T hT hinv hcont l f.1 f.2).2.comp continuous_neg
      rw [continuous_iff_continuousAt]
      intro x0
      have d1 := tendsto_iff_norm_sub_tendsto_zero.1 (h1.tendsto x0)
      have d2 := tendsto_iff_norm_sub_tendsto_zero.1
        (((T.translations.stronglyContinuous (T.fields.field l (sh (pnt (-x0)) f.1)
          T.fields.vacuum).1).comp pnt_cont).tendsto x0)
      refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      have d3 := d1.add d2
      rw [add_zero] at d3
      refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) d3
      simp only [Function.comp_apply]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (T.translations.operator (pnt x)
        (T.fields.field l (sh (pnt (-x0)) f.1) T.fields.vacuum).1) _).trans ?_
      rw [← map_sub, T.translations.unitary]) s (by
      intro c m hm
      obtain ⟨l, rfl⟩ := N.mkQ_surjective m
      rw [hs] at hm
      have h1 : B c l ∈ N := (Submodule.Quotient.mk_eq_zero N).1 hm
      exact (Submodule.Quotient.mk_eq_zero N).2 ((hBN c l).1 h1)) (by
      intro c x m
      obtain ⟨l, rfl⟩ := N.mkQ_surjective m
      rw [hu, hs, hs, hu]
      congr 1
      have hc0 : c.1 ≠ 0 := (show (0 : ℝ) < c.1 from c.2).ne'
      have h1 := translate_conj T.poincare (bst T (hc1 c) (hc2 c))
        (pnt (c.1 * x.1, c.1⁻¹ * x.2)) (pnt x) (by
          rw [bst_coord]
          exact boost_pnt hc0 x)
      change T.poincare.onLabels _ (T.poincare.onLabels _ l) =
        T.poincare.onLabels _ (T.poincare.onLabels _ l)
      rw [← hT.w2.labelComposition, ← hT.w2.labelComposition, h1])
  have hp : pnt (R / 2, -(R / 2)) = spt R := by
    apply ext4
    · rw [pnt0]; simp [spt]
    · rw [pnt1]; simp [spt]
    · rw [pnt2]; simp [spt]
    · rw [pnt3]; simp [spt]
  have h1 := key (R / 2, -(R / 2)) (N.mkQ l)
  rw [hu] at h1
  have h2 := congrArg J h1
  rw [hJm, hJm] at h2
  have h3 := congrFun h2 ⟨sh (spt R) f, sh_cs hf _⟩
  rw [← T.translationCompatibility, cov_one T hT, tests_trans, ← hp]
  rw [← hp] at h3
  exact h3
end

section
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

/-- The local momentum charge along the first axis: smeared over a window which is one on
everything that can influence the field, the density `θ` generates translations. -/
def LocalCharge {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)
    (θ : L.carrier) : Prop :=
  ∀ (m : L.carrier) (e : YangMills.TestFunction) (l : L.carrier) (f h : YangMills.TestFunction)
    (g : ℝ → ℝ) (χ : Space → ℝ), HasCompactSupport (e : Spacetime → ℂ) →
    HasCompactSupport (f : Spacetime → ℂ) →
    (∀ x, h x = ((g (time x) * χ (spatial x) : ℝ) : ℂ)) →
    ContDiff ℝ ∞ g → HasCompactSupport g → ContDiff ℝ ∞ χ → HasCompactSupport χ →
    ∫ s, g s = 1 →
    (∀ s ∈ tsupport g, ∀ z ∈ tsupport (f : Spacetime → ℂ), ∀ y : Space,
      ‖y - spatial z‖ < |s - time z| + 1 → χ y = 1) →
    HasDerivAt (fun r : ℝ => inner ℂ (T.fields.field m e T.fields.vacuum).1
        (T.translations.operator (EuclideanSpace.single (0 : Axis) r)
          (T.fields.field l f T.fields.vacuum).1))
      (inner ℂ (T.fields.field m e T.fields.vacuum).1
        ((T.fields.field θ h (T.fields.field l f T.fields.vacuum)).1 -
          (T.fields.field l f (T.fields.field θ h T.fields.vacuum)).1)) 0

lemma charge_at {θ : L.carrier} (hc : LocalCharge T θ) {l : L.carrier} {f : YangMills.TestFunction} {r ρ t : ℝ}
    {m : L.carrier} {e : YangMills.TestFunction} (he : HasCompactSupport (e : Spacetime → ℂ))
    (hf : HasCompactSupport (f : Spacetime → ℂ))
    (hr : ∀ z ∈ tsupport (f : Spacetime → ℂ), ‖z‖ ≤ r) {n : ℕ} (hn : ρ + 2 * r + 2 ≤ n)
    (ht : |t| ≤ ρ) :
    HasDerivAt (fun s : ℝ => inner ℂ (T.fields.field m e T.fields.vacuum).1
        (T.translations.operator (spt s) (T.fields.field l f T.fields.vacuum).1))
      (inner ℂ (T.fields.field m e T.fields.vacuum).1
        ((T.fields.field θ (sh (tpt t) (win n)) (T.fields.field l f T.fields.vacuum)).1 -
          (T.fields.field l f (T.fields.field θ (sh (tpt t) (win n)) T.fields.vacuum)).1)) 0 := by
  refine hc m e l f _ (fun s => g0 (s - t)) (chi n) he hf ?_ (g0_smooth.comp (by fun_prop)) ?_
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
  · intro s hs z hz y hy
    have hs' : |s - t| ≤ 1 := g0_tsupport
      (tsupport_comp_subset_preimage g0 (f := fun s => s - t) (by fun_prop) hs)
    have h1 := hr z hz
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

/-- The key estimate: the two-point function changes by exponentially little at distance `R`. -/
theorem change_small (hT : T.Axioms)
    (hone : ∀ (R : ℝ) (l : L.carrier) (f : YangMills.TestFunction),
      HasCompactSupport (f : Spacetime → ℂ) →
      T.translations.operator (spt R) (T.fields.field l f T.fields.vacuum).1 =
        (T.fields.field l (sh (spt R) f) T.fields.vacuum).1)
    (htw : ∀ (R : ℝ) (p q : L.carrier) (F K : YangMills.TestFunction),
      HasCompactSupport (F : Spacetime → ℂ) → HasCompactSupport (K : Spacetime → ℂ) →
      ‖(T.fields.field p (sh (spt R) F)
          (T.fields.field q (sh (spt R) K) T.fields.vacuum)).1‖ =
        ‖(T.fields.field p F (T.fields.field q K T.fields.vacuum)).1‖)
    {θ : L.carrier} (hc : ∀ t, LocalCharge T (lt T θ t)) {C : ℝ} {K : ℕ} (hC : 0 ≤ C)
    (hK : 1 ≤ K) (hgrow : ∀ n : ℕ,
      ‖(T.fields.field θ (win n) T.fields.vacuum).1‖ ≤ C * (2 * (n : ℝ) + 1) ^ K ∧
      ‖(T.fields.field (T.adjointLabel θ) (win n) T.fields.vacuum).1‖ ≤
        C * (2 * (n : ℝ) + 1) ^ K) {b : ℝ} (hb : 0 < b)
    (hgap : ∀ f : YangMills.TestFunction,
      T.energyMomentum.projection {p | 0 < time p ∧ time p < b}
        (T.fields.field θ f T.fields.vacuum).1 = 0)
    (hgap' : ∀ f : YangMills.TestFunction,
      T.energyMomentum.projection {p | 0 < time p ∧ time p < b}
        (T.fields.field (T.adjointLabel θ) f T.fields.vacuum).1 = 0)
    (l : L.carrier) (f : YangMills.TestFunction) {r : ℝ} (hr1 : 1 ≤ r)
    (hf : HasCompactSupport (f : Spacetime → ℂ))
    (hr : ∀ z ∈ tsupport (f : Spacetime → ℂ), ‖z‖ ≤ r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : ℝ) (n : ℕ) (d : ℂ),
      HasDerivAt (fun s : ℝ => inner ℂ (T.fields.field l (sh (spt (-R)) f) T.fields.vacuum).1
        (T.translations.operator (spt s) (T.fields.field l f T.fields.vacuum).1)) d 0 →
      16 * (r + 2) ≤ R → R / 8 + 2 * r + 2 ≤ n →
      (n : ℝ) ≤ R / 8 + 2 * r + 3 →
      ‖d‖ ≤
        B * (2 * (n : ℝ) + 1) ^ K * Real.exp (-(b * R / 16)) := by
  let l' := T.adjointLabel l
  let Ω := T.fields.vacuum
  let N₁ := ‖(T.fields.field (T.adjointLabel l') (conjugateTest (conjugateTest f))
    (T.fields.field l' (conjugateTest f) Ω)).1‖
  let N₂ := ‖(T.fields.field l' (conjugateTest f) (T.fields.field l f Ω)).1‖
  let A := N₁ * N₂ + 1
  have hN : 0 ≤ N₁ * N₂ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hroot : ∀ q : ℝ, 0 ≤ q → q ^ 2 ≤ N₁ * N₂ → q ≤ A := by
    intro q hq h
    simp only [A]
    nlinarith [sq_nonneg (q - 1)]
  refine ⟨10 * (C * A + A * C), by positivity, fun R n d hw hR hn hn' => ?_⟩
  let ρ := R / 8
  have hρ : 2 * r + 4 ≤ ρ := by simp only [ρ]; linarith
  have hρ0 : 0 < ρ := by linarith
  let fR := sh (spt (-R)) f
  have hfR : ∀ z ∈ tsupport (fR : Spacetime → ℂ), |z 0 + R| ≤ r ∧ |z 3| ≤ r := by
    intro z hz
    have h1 := hr _ (sh_tsupport hz)
    have h2 := (coord_le _ 0).trans h1
    have h3 := (coord_le _ 3).trans h1
    have e1 : (z - spt (-R)) 0 = z 0 + R := by
      change z 0 - spt (-R) 0 = _
      simp [spt]
    have e2 : (z - spt (-R)) 3 = z 3 := by
      change z 3 - spt (-R) 3 = _
      simp [spt]
    rw [e1] at h2
    rw [e2] at h3
    exact ⟨h2, h3⟩
  have hsep1 : FieldSystem.SpacelikeSeparated (conjugateTest fR) f := by
    intro x hx y hy
    rw [conj_tsupport] at hx
    obtain ⟨h1, h2⟩ := hfR x hx
    have h3 := (coord_le y 0).trans (hr y hy)
    have h4 := (coord_le y 3).trans (hr y hy)
    apply spacelike_of_coord
    have h5 : |x 3 - y 3| ≤ 2 * r := (abs_sub _ _).trans (by linarith)
    refine h5.trans_lt (lt_abs.2 (Or.inr ?_))
    have := (abs_le.1 h1).2
    have := (abs_le.1 h3).1
    simp only [ρ] at hρ
    linarith
  have hsep1' : FieldSystem.SpacelikeSeparated (conjugateTest f) fR := by
    intro x hx y hy
    rw [conj_tsupport] at hx
    obtain ⟨h1, h2⟩ := hfR y hy
    have h3 := (coord_le x 0).trans (hr x hx)
    have h4 := (coord_le x 3).trans (hr x hx)
    apply spacelike_of_coord
    have h5 : |x 3 - y 3| ≤ 2 * r := (abs_sub _ _).trans (by linarith)
    refine h5.trans_lt (lt_abs.2 (Or.inl ?_))
    have := (abs_le.1 h1).2
    have := (abs_le.1 h3).1
    simp only [ρ] at hρ
    linarith
  have hsep2 : ∀ t : ℝ, |t| ≤ ρ →
      FieldSystem.SpacelikeSeparated (conjugateTest fR) (sh (tpt t) (win n)) := by
    intro t ht x hx y hy
    rw [conj_tsupport] at hx
    obtain ⟨h1, h2⟩ := hfR x hx
    obtain ⟨h3, h4⟩ := win_tsupport hy
    apply spacelike_of_coord
    have h5 : |x 3 - y 3| ≤ r + (1 + ρ) := by
      refine (abs_sub _ _).trans (add_le_add h2 ?_)
      have e : y 3 = (y 3 - t) + t := by ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add h3 ht)
    refine h5.trans_lt (lt_abs.2 (Or.inr ?_))
    have := (abs_le.1 h1).2
    have := (abs_le.1 h4).1
    simp only [ρ] at hρ ⊢
    linarith
  let a₁ := T.fields.field l' (conjugateTest fR) (T.fields.field l f Ω)
  let a₂ := T.fields.field l' (conjugateTest f) (T.fields.field l fR Ω)
  let ξ := T.fields.field (T.adjointLabel θ) (conjugateTest (win n)) Ω
  let ζ := T.fields.field θ (win n) Ω
  have hcf : ∀ k : YangMills.TestFunction, HasCompactSupport (k : Spacetime → ℂ) →
      HasCompactSupport (conjugateTest k : Spacetime → ℂ) := by
    intro k hk
    unfold HasCompactSupport
    rw [conj_tsupport]
    exact hk
  have ha₁ : ‖a₁.1‖ ≤ A := by
    refine hroot _ (norm_nonneg _) ((two_norm T hT l' l hsep1).trans (le_of_eq ?_))
    rw [mul_comm]
    congr 1
    simp only [fR, conj_sh]
    exact htw _ _ _ _ _ (by first | exact hf | exact hcf _ hf | exact hcf _ (hcf _ hf))
      (by first | exact hf | exact hcf _ hf | exact hcf _ (hcf _ hf))
  have ha₂ : ‖a₂.1‖ ≤ A := by
    refine hroot _ (norm_nonneg _) ((two_norm T hT l' l hsep1').trans (le_of_eq ?_))
    rw [mul_comm]
    congr 1
    simp only [fR, conj_sh]
    exact htw _ _ _ _ _ (by first | exact hf | exact hcf _ hf | exact hcf _ (hcf _ hf))
      (by first | exact hf | exact hcf _ hf | exact hcf _ (hcf _ hf))
  have hmain := gaussian_cluster T hT hb hρ0 (ξ := ξ.1) (ζ := ζ.1) (a₁ := a₁.1) (a₂ := a₂.1)
    (D := d) (hgap' _) (hgap _) (by
      have h1 : inner ℂ ξ.1 Ω.1 = inner ℂ Ω.1 ζ.1 := (flip_adj T hT θ (win n) Ω Ω).symm
      have h2 : inner ℂ Ω.1 a₁.1 = inner ℂ (T.fields.field l fR Ω).1 (T.fields.field l f Ω).1 :=
        (hT.w1.adjoint l fR Ω (T.fields.field l f Ω)).symm
      have h3 : inner ℂ a₂.1 Ω.1 = inner ℂ (T.fields.field l fR Ω).1 (T.fields.field l f Ω).1 :=
        (flip_adj T hT l f (T.fields.field l fR Ω) Ω).symm
      rw [h1, h2, h3]
      ring) (by
      intro t ht
      have hw' := hw.unique (charge_at T (hc t) (l := l) (m := l) (e := fR) (sh_cs hf _) hf hr hn ht)
      rw [hw', inner_sub_right]
      have e2 : T.translations.operator (tpt t) ζ.1 =
          (T.fields.field (lt T θ t) (sh (tpt t) (win n)) Ω).1 :=
        cov_field T hT _ θ _ Ω Ω (vac_trans T hT _)
      rw [e2]
      congr 1
      · rw [hT.w1.adjoint l fR, hT.w3.locality _ _ _ _ (hsep2 t ht)]
        exact adj_move T hT θ (win n) t a₁
      · exact (flip_adj T hT l f (T.fields.field l fR Ω) _).symm)
  refine hmain.trans ?_
  have hξ : ‖ξ.1‖ ≤ C * (2 * (n : ℝ) + 1) ^ K := by
    have : conjugateTest (win n) = win n := by
      ext x
      rw [conj_apply, win_apply, Complex.conj_ofReal]
    simp only [ξ, this]
    exact (hgrow n).2
  have hζ : ‖ζ.1‖ ≤ C * (2 * (n : ℝ) + 1) ^ K := (hgrow n).1
  have hA : 0 ≤ A := by simp only [A]; linarith
  have he : -(b * ρ / 2) = -(b * R / 16) := by simp only [ρ]; ring
  rw [he]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  have h1 : ‖ξ.1‖ * ‖a₁.1‖ ≤ C * (2 * (n : ℝ) + 1) ^ K * A :=
    mul_le_mul hξ ha₁ (norm_nonneg _) (by positivity)
  have h2 : ‖a₂.1‖ * ‖ζ.1‖ ≤ A * (C * (2 * (n : ℝ) + 1) ^ K) :=
    mul_le_mul ha₂ hζ (norm_nonneg _) hA
  calc _ ≤ 10 * (C * (2 * (n : ℝ) + 1) ^ K * A + A * (C * (2 * (n : ℝ) + 1) ^ K)) := by
        linarith
    _ = _ := by ring

/-- One gap for the charge density gives one spatial decay rate for all fields. -/
theorem spatial_decay (hT : T.Axioms)
    (hone : ∀ (R : ℝ) (l : L.carrier) (f : YangMills.TestFunction),
      HasCompactSupport (f : Spacetime → ℂ) →
      T.translations.operator (spt R) (T.fields.field l f T.fields.vacuum).1 =
        (T.fields.field l (sh (spt R) f) T.fields.vacuum).1)
    (htw : ∀ (R : ℝ) (p q : L.carrier) (F K : YangMills.TestFunction),
      HasCompactSupport (F : Spacetime → ℂ) → HasCompactSupport (K : Spacetime → ℂ) →
      ‖(T.fields.field p (sh (spt R) F)
          (T.fields.field q (sh (spt R) K) T.fields.vacuum)).1‖ =
        ‖(T.fields.field p F (T.fields.field q K T.fields.vacuum)).1‖)
    {θ : L.carrier} (hc : ∀ t, LocalCharge T (lt T θ t)) {C : ℝ} {K : ℕ} (hC : 0 ≤ C)
    (hK : 1 ≤ K) (hgrow : ∀ n : ℕ,
      ‖(T.fields.field θ (win n) T.fields.vacuum).1‖ ≤ C * (2 * (n : ℝ) + 1) ^ K ∧
      ‖(T.fields.field (T.adjointLabel θ) (win n) T.fields.vacuum).1‖ ≤
        C * (2 * (n : ℝ) + 1) ^ K) {b : ℝ} (hb : 0 < b)
    (hgap : ∀ f : YangMills.TestFunction,
      T.energyMomentum.projection {p | 0 < time p ∧ time p < b}
        (T.fields.field θ f T.fields.vacuum).1 = 0)
    (hgap' : ∀ f : YangMills.TestFunction,
      T.energyMomentum.projection {p | 0 < time p ∧ time p < b}
        (T.fields.field (T.adjointLabel θ) f T.fields.vacuum).1 = 0)
    (l : L.carrier) (f : YangMills.TestFunction)
    (hf : HasCompactSupport (f : Spacetime → ℂ)) :
    let u := (T.fields.field l f T.fields.vacuum).1
    ∃ A : ℝ, ∀ R : ℝ,
      ‖inner ℂ u (T.translations.operator (EuclideanSpace.single (0 : Axis) R) u) -
        inner ℂ u T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 u‖ ≤
          A * Real.exp (-(b / 32 * |R|)) := by
  intro u
  obtain ⟨r0, hr0⟩ := hf.isCompact.isBounded.subset_closedBall (0 : Spacetime)
  let r := max r0 1
  have hr1 : 1 ≤ r := le_max_right _ _
  have hr : ∀ z ∈ tsupport (f : Spacetime → ℂ), ‖z‖ ≤ r := fun z hz =>
    (mem_closedBall_zero_iff.1 (hr0 hz)).trans (le_max_left _ _)
  obtain ⟨n0, hn0⟩ := exists_nat_ge (0 + 2 * r + 2)
  obtain ⟨B, hB, hsmall⟩ := change_small T hT hone htw hc hC hK hgrow hb hgap hgap' l f hr1 hf hr
  let G : ℝ → ℂ := fun R => inner ℂ u (T.translations.operator (spt R) u)
  have hadd : ∀ (x y : ℝ) (v : H.carrier), T.translations.operator (spt x)
      (T.translations.operator (spt y) v) = T.translations.operator (spt (x + y)) v := by
    intro x y v
    have := DFunLike.congr_fun (T.translations.add (spt x) (spt y)) v
    rw [ContinuousLinearMap.comp_apply] at this
    rw [this]
    congr 2
    ext i
    simp only [spt, PiLp.add_apply, PiLp.single_apply]
    split_ifs <;> simp
  have hpair : ∀ R s : ℝ, inner ℂ (T.fields.field l (sh (spt (-R)) f) T.fields.vacuum).1
      (T.translations.operator (spt s) u) = G (s + R) := by
    intro R s
    rw [← hone _ l f hf, ← inner_of_norm _ (T.translations.unitary (spt R)), hadd, hadd,
      add_neg_cancel, add_comm R s]
    have : (spt 0 : Spacetime) = 0 := by simp [spt]
    rw [this, T.translations.identity]
    rfl
  have hder : ∀ R, ∃ d, HasDerivAt (fun s : ℝ =>
      inner ℂ (T.fields.field l (sh (spt (-R)) f) T.fields.vacuum).1
        (T.translations.operator (spt s) u)) d 0 ∧ HasDerivAt G d R := by
    intro R
    have h1 := charge_at T (hc 0) (t := 0) (l := l) (m := l) (sh_cs hf (spt (-R))) hf hr hn0 (by simp)
    refine ⟨_, h1, ?_⟩
    have h3 : HasDerivAt (fun s : ℝ => G (s + R)) _ 0 :=
      h1.congr_of_eventuallyEq (Eventually.of_forall fun s => (hpair R s).symm)
    have h2 := HasDerivAt.comp_sub_const R R (f := fun s : ℝ => G (s + R)) (by rwa [sub_self])
    simpa only [sub_add_cancel] using h2
  choose G' hG0 hG using hder
  let c := b / 32
  have hc0 : 0 < c := by positivity
  let R0 := 16 * (r + 2)
  have hR0 : 0 ≤ R0 := by simp only [R0]; linarith
  let B' := B * ((32 * K / b) ^ K * Real.exp (b / 32 * (4 * r + 7)))
  have hB' : 0 ≤ B' := by positivity
  have hdec : ∀ R, R0 ≤ R → ‖G' R‖ ≤ B' * Real.exp (-(c * R)) := by
    intro R hR
    have hRp : 0 ≤ R := hR0.trans hR
    let n := ⌈R / 8 + 2 * r + 2⌉₊
    have h1 : R / 8 + 2 * r + 2 ≤ n := Nat.le_ceil _
    have h2 : (n : ℝ) ≤ R / 8 + 2 * r + 3 := by
      have := Nat.ceil_lt_add_one (show 0 ≤ R / 8 + 2 * r + 2 by positivity)
      simp only [n]
      linarith
    refine (hsmall R n _ (hG0 R) hR h1 h2).trans ?_
    let q := 2 * (n : ℝ) + 1
    have hq : 0 ≤ q := by positivity
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    have h3 : q ≤ 32 * K / b * Real.exp (b / (32 * K) * q) := by
      have := Real.add_one_le_exp (b / (32 * K) * q)
      calc q = 32 * K / b * (b / (32 * K) * q) := by field_simp
        _ ≤ _ := by gcongr; linarith
    have h4 : q ^ K ≤ (32 * K / b) ^ K * Real.exp (b / 32 * q) := by
      calc q ^ K ≤ (32 * K / b * Real.exp (b / (32 * K) * q)) ^ K := by gcongr
        _ = _ := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          field_simp
    have h5 : b / 32 * q + -(b * R / 16) ≤ b / 32 * (4 * r + 7) + -(c * R) := by
      have h6 : q ≤ R / 4 + (4 * r + 7) := by simp only [q]; linarith
      have h7 : b / 32 * q ≤ b / 32 * (R / 4 + (4 * r + 7)) := by gcongr
      have h8 : 0 ≤ b * R := by positivity
      simp only [c]
      nlinarith
    calc B * q ^ K * Real.exp (-(b * R / 16))
        ≤ B * ((32 * K / b) ^ K * Real.exp (b / 32 * q)) * Real.exp (-(b * R / 16)) := by gcongr
      _ = B * (32 * K / b) ^ K * Real.exp (b / 32 * q + -(b * R / 16)) := by
          rw [Real.exp_add]; ring
      _ ≤ B * (32 * K / b) ^ K * Real.exp (b / 32 * (4 * r + 7) + -(c * R)) := by gcongr
      _ = _ := by
          rw [Real.exp_add]; ring
  have hdiff : ∀ R S, R0 ≤ R → R ≤ S → ‖G S - G R‖ ≤ B' / c * Real.exp (-(c * R)) := by
    intro R S hR hRS
    have h2 : ∀ x : ℝ, HasDerivAt
        (fun x => B' / c * Real.exp (-(c * R)) - B' / c * Real.exp (-(c * x)))
        (B' * Real.exp (-(c * x))) x := by
      intro x
      have := ((((hasDerivAt_id x).const_mul c).neg.exp).const_mul (B' / c)).const_sub
        (B' / c * Real.exp (-(c * R)))
      refine this.congr_deriv ?_
      change -(B' / c * (Real.exp (-(c * x)) * -(c * 1))) = _
      field_simp
    have h3 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun x => G x - G R) (f' := G') (a := R) (b := S)
      (B := fun x => B' / c * Real.exp (-(c * R)) - B' / c * Real.exp (-(c * x)))
      (fun x _ => ((hG x).sub_const _).continuousAt.continuousWithinAt)
      (fun x _ => ((hG x).sub_const _).hasDerivWithinAt)
      (by simp) h2
      (fun x hx => hdec x (hR.trans hx.1)) (right_mem_Icc.2 hRS)
    refine h3.trans ?_
    have : 0 ≤ B' / c * Real.exp (-(c * S)) := by positivity
    linarith
  have hexp : Tendsto (fun R : ℝ => B' / c * Real.exp (-(c * R))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => c * R) atTop atTop := tendsto_id.const_mul_atTop hc0
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (B' / c)
  have hcauchy : ∃ ℓ, Tendsto G atTop (𝓝 ℓ) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨R, hR1, hR2⟩ := ((hexp.eventually (gt_mem_nhds hε)).and
      (eventually_ge_atTop R0)).exists
    exact ⟨R, fun S hS => by
      rw [dist_eq_norm]
      exact (hdiff R S hR2 hS).trans_lt hR1⟩
  obtain ⟨ℓ, hℓ⟩ := hcauchy
  have hval := limit_is_vacuum T hT u hℓ
  let v0 := inner ℂ u T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 u
  have hfar : ∀ R, R0 ≤ R → ‖G R - v0‖ ≤ B' / c * Real.exp (-(c * R)) := by
    intro R hR
    have h1 : Tendsto (fun S => ‖G S - G R‖) atTop (𝓝 ‖v0 - G R‖) := by
      rw [hval] at hℓ
      exact (hℓ.sub_const _).norm
    rw [norm_sub_rev]
    refine le_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop R] with S hS
    exact hdiff R S hR hS
  have hbd : ∀ R, ‖G R - v0‖ ≤ ‖u‖ * ‖u‖ + ‖v0‖ := by
    intro R
    have := norm_inner_le_norm (𝕜 := ℂ) u (T.translations.operator (spt R) u)
    rw [T.translations.unitary] at this
    exact (norm_sub_le _ _).trans (add_le_add this le_rfl)
  let A := B' / c + (‖u‖ * ‖u‖ + ‖v0‖) * Real.exp (c * R0)
  have hpos : ∀ R, 0 ≤ R → ‖G R - v0‖ ≤ A * Real.exp (-(c * R)) := by
    intro R hR
    have hK : 0 ≤ ‖u‖ * ‖u‖ + ‖v0‖ := by positivity
    rcases le_total R0 R with h | h
    · refine (hfar R h).trans ?_
      gcongr
      simp only [A]
      have : 0 ≤ (‖u‖ * ‖u‖ + ‖v0‖) * Real.exp (c * R0) := by positivity
      linarith
    · have h1 : 1 ≤ Real.exp (c * R0) * Real.exp (-(c * R)) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        have := mul_le_mul_of_nonneg_left h hc0.le
        linarith
      calc _ ≤ (‖u‖ * ‖u‖ + ‖v0‖) * 1 := by rw [mul_one]; exact hbd R
        _ ≤ (‖u‖ * ‖u‖ + ‖v0‖) * (Real.exp (c * R0) * Real.exp (-(c * R))) := by gcongr
        _ ≤ _ := by
          simp only [A]
          have : 0 ≤ B' / c * Real.exp (-(c * R)) := by positivity
          linarith
  refine ⟨A, fun R => ?_⟩
  change ‖G R - v0‖ ≤ A * Real.exp (-(c * |R|))
  rcases le_total 0 R with h | h
  · rw [abs_of_nonneg h]
    exact hpos R h
  · rw [abs_of_nonpos h]
    have h1 : G R - v0 = (starRingEnd ℂ) (G (-R) - v0) := by
      have h2 : G R = (starRingEnd ℂ) (G (-R)) := by
        simp only [G]
        rw [inner_conj_symm, ← inner_of_norm _ (T.translations.unitary (spt R))
          (T.translations.operator (spt (-R)) u) u]
        congr 1
        have := DFunLike.congr_fun (T.translations.add (spt R) (spt (-R))) u
        rw [ContinuousLinearMap.comp_apply] at this
        rw [this]
        have e : spt R + spt (-R) = 0 := by
          ext i
          simp only [spt, PiLp.add_apply, PiLp.single_apply, PiLp.zero_apply]
          split_ifs <;> simp
        rw [e, T.translations.identity]
        rfl
      rw [map_sub, ← h2]
      simp only [v0, map_mul, inner_conj_symm]
      ring
    rw [h1, RCLike.norm_conj]
    exact hpos (-R) (by linarith)
end

/-- A gap may be made smaller. -/
lemma gap_mono {H : HilbertSpace} (E : EnergyMomentumMeasure H) {b c : ℝ} (hbc : b ≤ c)
    {v : H.carrier} (hv : E.projection {p | 0 < time p ∧ time p < c} v = 0) :
    E.projection {p | 0 < time p ∧ time p < b} v = 0 := by
  have hm : ∀ c : ℝ, MeasurableSet {p : Spacetime | 0 < time p ∧ time p < c} := by
    intro c
    have ht : Continuous (time : Spacetime → ℝ) := by unfold time; fun_prop
    exact ((isOpen_lt continuous_const ht).inter (isOpen_lt ht continuous_const)).measurableSet
  have h1 : {p : Spacetime | 0 < time p ∧ time p < b} =
      {p | 0 < time p ∧ time p < b} ∩ {p | 0 < time p ∧ time p < c} := by
    ext p
    simp only [mem_setOf_eq, mem_inter_iff]
    exact ⟨fun h => ⟨h, h.1, h.2.trans_le hbc⟩, fun h => h.1⟩
  rw [h1, ← E.intersection (hm b) (hm c), ContinuousLinearMap.comp_apply, hv, map_zero]

section
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

/-- A gapped charge density gives one rate of spatial decay for all fields. -/
theorem ward_decay (hT : T.Axioms) (V : ℕ → Submodule ℂ L.carrier)
    (hV : ∀ n, FiniteDimensional ℂ (V n)) (hcov : ∀ l, ∃ n, l ∈ V n) {θ : L.carrier}
    (hc : WardCharge T θ) {b : ℝ} (hb : 0 < b)
    (hgap : ∀ f : YangMills.TestFunction,
      T.energyMomentum.projection {p | 0 < time p ∧ time p < b}
        (T.fields.field θ f T.fields.vacuum).1 = 0)
    (hgap' : ∀ f : YangMills.TestFunction,
      T.energyMomentum.projection {p | 0 < time p ∧ time p < b}
        (T.fields.field (T.adjointLabel θ) f T.fields.vacuum).1 = 0)
    (l : L.carrier) (f : YangMills.TestFunction)
    (hf : HasCompactSupport (f : Spacetime → ℂ)) :
    let u := (T.fields.field l f T.fields.vacuum).1
    ∃ A : ℝ, ∀ R : ℝ,
      ‖inner ℂ u (T.translations.operator (EuclideanSpace.single (0 : Axis) R) u) -
        inner ℂ u T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 u‖ ≤
          A * Real.exp (-(b / 32 * |R|)) := by
  have hnorm : ∀ {w : List (L.carrier × YangMills.TestFunction)}, Cs w → ∀ R : ℝ,
      ‖(app T (shw R w) T.fields.vacuum).1‖ = ‖(app T w T.fields.vacuum).1‖ := by
    intro w hw R
    have h1 := word_invariant T hT hc hb hgap hgap' hw hw R
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖(app T (shw R w) T.fields.vacuum).1‖ ^ 2 =
        ‖(app T w T.fields.vacuum).1‖ ^ 2 := by exact_mod_cast h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  have hc1 : ∀ (l : L.carrier) {f : YangMills.TestFunction},
      HasCompactSupport (f : Spacetime → ℂ) → Cs [(l, f)] := by
    intro l f hf a ha
    rw [List.mem_singleton.1 ha]
    exact hf
  have hone := labels_fixed T hT V hV hcov (fun l f R hf => hnorm (hc1 l hf) R)
    (fun l f hf => word_cont T hT hc (hc1 l hf) (hnorm (hc1 l hf)))
  have hloc : ∀ t, LocalCharge T (lt T θ t) := by
    intro t m e l f h g χ he hf hh hg hg' hχ hχ' hint hwin
    have h1 := ward_move T hT hc t (adw T [(m, e)]) [(l, f)] h g χ (adw_cs T (hc1 m he))
      (hc1 l hf) hh hg hg' hχ hχ' hint (by
      intro s hs a ha z hz y hy
      rw [List.mem_singleton.1 ha] at hz
      exact hwin s hs z hz y hy)
    simp only [← adw_inner T hT] at h1
    rw [← inner_sub_right] at h1
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    exact congrArg _ (hone r l f hf)
  obtain ⟨C, K, hC, hK, hgrow⟩ := win_growth2 T hT θ (T.adjointLabel θ)
  refine spatial_decay T hT hone (fun R p q F K hF hK => ?_) hloc hC hK hgrow hb hgap hgap' l f hf
  refine hnorm (w := [(p, F), (q, K)]) (fun a ha => ?_) R
  rcases List.mem_cons.1 ha with rfl | ha
  · exact hF
  · rw [List.mem_singleton.1 ha]
    exact hK
end

end OMA.YMWardDecay

end

open OMA.YMWardDecay in
theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2.H2 := by
  intro H L T hT hV hward
  obtain ⟨V, hV, hcov⟩ := hV
  obtain ⟨θ, ⟨k, hk⟩, ⟨k', hk'⟩, hc⟩ := hward
  let b := min (1 / ((k : ℝ) + 1)) (1 / ((k' : ℝ) + 1))
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  exact ⟨b / 32, by positivity, fun l f hf => ward_decay T hT V hV hcov
    (fun u w h g χ hu hw => hc u w h g χ fun a ha => (List.mem_append.1 ha).elim (hu a) (hw a)) hb
    (fun f => gap_mono _ (min_le_left _ _) (hk f))
    (fun f => gap_mono _ (min_le_right _ _) (hk' f)) l f hf⟩
