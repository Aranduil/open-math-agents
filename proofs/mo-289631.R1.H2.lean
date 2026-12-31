import OMAReductions.R_mo_289631_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Weak Peter-Weyl adapted from Nearly-spanning-Lovasz (Apache License 2.0; full license at end),
-- combined with von Neumann local exponential trapping and Gleason 1950 Tietze-Haar-Frobenius
-- local cross-section construction.

/- CompactPositiveEigen -/
/-!
# Two small facts about compact operators

The pinned Mathlib has no spectral theorem for compact operators (in particular neither the
Fredholm alternative `IsCompactOperator.hasEigenvalue_iff_mem_spectrum` nor a real-scalar
spectral-radius/norm identity is available), so the two facts needed for weak Peter–Weyl are proved
directly here.

* `Lovasz.CompactOp.exists_pos_eigenvalue_of_compact_positive`: a compact symmetric operator on a
  real Hilbert space whose quadratic form is nonnegative and somewhere positive has a positive
  eigenvalue (proved with a maximizing sequence for the quadratic form on the unit sphere).
* `Lovasz.CompactOp.finiteDimensional_eigenspace_of_compact_ne_zero`: the eigenspace of a compact
  operator at a nonzero eigenvalue is finite-dimensional.
-/

noncomputable section

open scoped InnerProductSpace Pointwise
open Filter Topology Metric

namespace Lovasz.CompactOp

section Eigenspace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

omit [CompleteSpace 𝕜] in
/-- The eigenspace `{v | T v = c • v}` of a continuous linear map is closed. -/
lemma isClosed_eigenspace (T : E →L[𝕜] E) (c : 𝕜) :
    IsClosed ((Module.End.eigenspace (T : E →ₗ[𝕜] E) c : Submodule 𝕜 E) : Set E) := by
  have : ((Module.End.eigenspace (T : E →ₗ[𝕜] E) c : Submodule 𝕜 E) : Set E) =
      {v | T v = c • v} := by
    ext v; simp
  rw [this]
  exact isClosed_eq T.continuous (continuous_const_smul c)

/-- **A nonzero eigenspace of a compact operator is finite-dimensional.** -/
theorem finiteDimensional_eigenspace_of_compact_ne_zero (T : E →L[𝕜] E)
    (hT : IsCompactOperator T) {c : 𝕜} (hc : c ≠ 0) :
    FiniteDimensional 𝕜 (Module.End.eigenspace (T : E →ₗ[𝕜] E) c) := by
  set V := Module.End.eigenspace (T : E →ₗ[𝕜] E) c
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact (1 : ℝ)
  have hKc : IsCompact (closedBall (0 : E) 1 ∩ (c⁻¹ • K)) :=
    (hK.smul c⁻¹).inter_left isClosed_closedBall
  have hemb : Topology.IsClosedEmbedding (Subtype.val : V → E) :=
    (isClosed_eigenspace T c).isClosedEmbedding_subtypeVal
  have hball : closedBall (0 : V) 1 = Subtype.val ⁻¹' (closedBall (0 : E) 1 ∩ (c⁻¹ • K)) := by
    ext ⟨v, hv⟩
    simp only [mem_closedBall, dist_zero_right, Set.mem_preimage, Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨by simpa using h, ?_⟩
      have hTv : T v = c • v := Module.End.mem_eigenspace_iff.1 hv
      refine ⟨T v, hTK ⟨v, by simpa using h, rfl⟩, ?_⟩
      simp [hTv, smul_smul, inv_mul_cancel₀ hc]
    · rintro ⟨h, -⟩
      simpa using h
  have : IsCompact (closedBall (0 : V) 1) := by
    rw [hball]; exact hemb.isCompact_preimage hKc
  exact FiniteDimensional.of_isCompact_closedBall₀ 𝕜 one_pos this

end Eigenspace

section Positive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy–Schwarz for the nonnegative symmetric form `(x, y) ↦ ⟪T x, y⟫`. -/
lemma inner_sq_le_of_nonneg (T : E →L[ℝ] E) (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) (x y : E) :
    ⟪T x, y⟫_ℝ ^ 2 ≤ ⟪T x, x⟫_ℝ * ⟪T y, y⟫_ℝ := by
  have key : ∀ t : ℝ, 0 ≤ ⟪T y, y⟫_ℝ * (t * t) + 2 * ⟪T x, y⟫_ℝ * t + ⟪T x, x⟫_ℝ := by
    intro t
    have h := hpos (x + t • y)
    have hyx : ⟪T y, x⟫_ℝ = ⟪T x, y⟫_ℝ := by
      rw [hsym, real_inner_comm]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real] at h
    rw [hyx] at h
    nlinarith [h]
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith [this]

/-- **A positive compact operator with a positive quadratic value has a positive eigenvalue.**

Let `T` be a compact symmetric operator on a real Hilbert space with `⟪T x, x⟫ ≥ 0` for all `x`
and `⟪T x₀, x₀⟫ > 0` for some `x₀`.  Then `T v = c • v` for some `c > 0` and `v ≠ 0`. -/
theorem exists_pos_eigenvalue_of_compact_positive (T : E →L[ℝ] E) (hT : IsCompactOperator T)
    (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ)
    (hx₀ : ∃ x, 0 < ⟪T x, x⟫_ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ v : E, v ≠ 0 ∧ T v = c • v := by
  set q : E → ℝ := fun x => ⟪T x, x⟫_ℝ with hq
  set S : Set ℝ := q '' sphere (0 : E) 1 with hS
  have hqbound : ∀ x, q x ≤ ‖T‖ * ‖x‖ ^ 2 := by
    intro x
    calc q x ≤ ‖T x‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ ‖T‖ * ‖x‖ * ‖x‖ := by gcongr; exact T.le_opNorm x
      _ = ‖T‖ * ‖x‖ ^ 2 := by ring
  have hbdd : BddAbove S := ⟨‖T‖, by
    rintro _ ⟨x, hx, rfl⟩
    have := hqbound x
    rw [mem_sphere_zero_iff_norm] at hx
    simpa [hx] using this⟩
  have hqscale : ∀ (x : E) (t : ℝ), q (t • x) = t ^ 2 * q x := by
    intro x t
    simp only [hq, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  -- normalizing
  have hnorm : ∀ x : E, x ≠ 0 → (‖x‖⁻¹ • x) ∈ sphere (0 : E) 1 := by
    intro x hx
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  obtain ⟨x₀, hx₀⟩ := hx₀
  have hx₀ne : x₀ ≠ 0 := by rintro rfl; simp at hx₀
  set c := sSup S with hc
  have hSne : S.Nonempty := ⟨_, ‖x₀‖⁻¹ • x₀, hnorm x₀ hx₀ne, rfl⟩
  have hcpos : 0 < c := by
    have h1 : q (‖x₀‖⁻¹ • x₀) ≤ c := le_csSup hbdd ⟨_, hnorm x₀ hx₀ne, rfl⟩
    have h2 : 0 < q (‖x₀‖⁻¹ • x₀) := by
      rw [hqscale]
      exact mul_pos (by positivity) hx₀
    linarith
  have hqle : ∀ x : E, q x ≤ c * ‖x‖ ^ 2 := by
    intro x
    by_cases hx : x = 0
    · simp [hq, hx]
    have h1 : q (‖x‖⁻¹ • x) ≤ c := le_csSup hbdd ⟨_, hnorm x hx, rfl⟩
    rw [hqscale] at h1
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [inv_pow] at h1
    have := (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ‖x‖ ^ 2)).1 h1
    linarith
  -- `‖T x‖² ≤ c * q x`
  have hTx : ∀ x : E, ‖T x‖ ^ 2 ≤ c * q x := by
    intro x
    have hcs := inner_sq_le_of_nonneg T hsym hpos x (T x)
    rw [real_inner_self_eq_norm_sq] at hcs
    have h2 := hqle (T x)
    have hq0 := hpos x
    by_cases h0 : ‖T x‖ = 0
    · rw [h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg hcpos.le hq0
    have hpos' : 0 < ‖T x‖ ^ 2 := by positivity
    have : (‖T x‖ ^ 2) ^ 2 ≤ q x * (c * ‖T x‖ ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_left h2 hq0)
    nlinarith
  -- the defect estimate on the unit sphere
  have hdefect : ∀ x : E, ‖x‖ = 1 → ‖T x - c • x‖ ^ 2 ≤ c * (c - q x) := by
    intro x hx
    rw [← real_inner_self_eq_norm_sq]
    have hsx : ⟪x, T x⟫_ℝ = q x := by rw [real_inner_comm]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hx, hsx]
    have := hTx x
    simp only [hq] at this ⊢
    nlinarith
  -- a maximizing sequence
  have hseq : ∀ n : ℕ, ∃ x : E, ‖x‖ = 1 ∧ c - 1 / ((n : ℝ) + 1) < q x := by
    intro n
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hSne
      (show c - 1 / ((n : ℝ) + 1) < c by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
    exact ⟨x, by simpa using hx, hlt⟩
  choose x hxn hxq using hseq
  have hdef0 : Tendsto (fun n => T (x n) - c • x n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun n => ‖T (x n) - c • x n‖ ^ 2) atTop (𝓝 0) := by
      have hbnd : Tendsto (fun n : ℕ => c * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul c
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) hbnd
      have h1 := hdefect (x n) (hxn n)
      have h2 : q (x n) ≤ c := le_csSup hbdd ⟨x n, by simpa using hxn n, rfl⟩
      have h3 := hxq n
      calc ‖T (x n) - c • x n‖ ^ 2 ≤ c * (c - q (x n)) := h1
        _ ≤ c * (1 / ((n : ℝ) + 1)) := by gcongr; linarith
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
  -- compactness
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact (1 : ℝ)
  obtain ⟨y, -, φ, hφ, hy⟩ := hK.tendsto_subseq (x := fun n => T (x n))
    (fun n => hTK ⟨x n, by simp [hxn n], rfl⟩)
  set v : E := c⁻¹ • y with hv
  have hxv : Tendsto (fun n => x (φ n)) atTop (𝓝 v) := by
    have h1 : Tendsto (fun n => T (x (φ n)) - (T (x (φ n)) - c • x (φ n))) atTop (𝓝 (y - 0)) :=
      hy.sub (hdef0.comp hφ.tendsto_atTop)
    have h2 : Tendsto (fun n => c⁻¹ • (T (x (φ n)) - (T (x (φ n)) - c • x (φ n)))) atTop
        (𝓝 (c⁻¹ • (y - 0))) := h1.const_smul c⁻¹
    simpa [smul_smul, inv_mul_cancel₀ hcpos.ne', hv] using h2
  have hTv : T v = c • v := by
    have h1 : Tendsto (fun n => T (x (φ n))) atTop (𝓝 (T v)) :=
      (T.continuous.tendsto v).comp hxv
    have h2 : T v = y := tendsto_nhds_unique h1 hy
    rw [h2, hv, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  have hvnorm : ‖v‖ = 1 := by
    have h1 : Tendsto (fun n => ‖x (φ n)‖) atTop (𝓝 ‖v‖) := hxv.norm
    have h2 : Tendsto (fun n => ‖x (φ n)‖) atTop (𝓝 1) := by simp [hxn]
    exact tendsto_nhds_unique h1 h2
  exact ⟨c, hcpos, v, fun h => by rw [h] at hvnorm; simp at hvnorm, hTv⟩

end Positive

end Lovasz.CompactOp
end

/- CompactCovariance -/
/-!
# Covariance operators of an orbit, and detection of a single group element

Let `H` be a compact group with a Haar probability measure `μ`, acting on a real
Hilbert space `E` by linear isometries `π : H →* (E ≃ₗᵢ[ℝ] E)`, assumed only *strongly* continuous
(`h ↦ π h x` continuous for every `x`).

For a vector `v` the covariance operator `covariance μ π v = ∫ h, R (π h v) dμ` averages the
rank-one operators `R w = ⟪w, ·⟫ • w` along the orbit of `v`.  It is compact, symmetric,
nonnegative, positive at `v` (if `v ≠ 0`) and commutes with every `π k`.

The main result is `Lovasz.Covariance.exists_finiteDimensional_invariant_moved`: if `π g ≠ 1`,
there is a finite-dimensional `H`-invariant subspace on which `π g` acts nontrivially.
-/

noncomputable section

open scoped InnerProductSpace
open MeasureTheory Filter Topology Metric

namespace Lovasz.Covariance

section RankOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rank-one operator `x ↦ ⟪w, x⟫ • w`. -/
noncomputable def rankOne (w : E) : E →L[ℝ] E := (innerSL ℝ w).smulRight w

@[simp] lemma rankOne_apply (w x : E) : rankOne w x = ⟪w, x⟫_ℝ • w := by
  simp [rankOne]

lemma continuous_rankOne : Continuous (rankOne : E → E →L[ℝ] E) := by
  unfold rankOne; fun_prop

/-- `‖R a - R b‖ ≤ (‖a‖ + ‖b‖) ‖a - b‖`. -/
lemma rankOne_norm_sub_le (a b : E) : ‖rankOne a - rankOne b‖ ≤ (‖a‖ + ‖b‖) * ‖a - b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have e : (rankOne a - rankOne b) x = ⟪a - b, x⟫_ℝ • a + ⟪b, x⟫_ℝ • (a - b) := by
    simp only [ContinuousLinearMap.sub_apply, rankOne_apply, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [e]
  calc ‖⟪a - b, x⟫_ℝ • a + ⟪b, x⟫_ℝ • (a - b)‖
      ≤ ‖⟪a - b, x⟫_ℝ • a‖ + ‖⟪b, x⟫_ℝ • (a - b)‖ := norm_add_le _ _
    _ ≤ (‖a - b‖ * ‖x‖) * ‖a‖ + (‖b‖ * ‖x‖) * ‖a - b‖ := by
        rw [norm_smul, norm_smul]
        gcongr
        · exact abs_real_inner_le_norm _ _
        · exact abs_real_inner_le_norm _ _
    _ = (‖a‖ + ‖b‖) * ‖a - b‖ * ‖x‖ := by ring

/-- Rank-one operators are compact. -/
lemma isCompactOperator_rankOne (w : E) : IsCompactOperator (rankOne w) := by
  refine (isCompactOperator_iff_image_closedBall_subset_compact
    (rankOne w : E →ₗ[ℝ] E) one_pos).2 ?_
  refine ⟨(fun t : ℝ => t • w) '' Set.Icc (-‖w‖) ‖w‖,
    isCompact_Icc.image (continuous_id.smul continuous_const), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall_zero_iff] at hx
  refine ⟨⟪w, x⟫_ℝ, ?_, by simp⟩
  have h1 := abs_real_inner_le_norm w x
  have h2 : ‖w‖ * ‖x‖ ≤ ‖w‖ := by nlinarith [norm_nonneg w]
  exact abs_le.1 (h1.trans h2)

end RankOne

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H]
  (μ : Measure H) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (π : H →* (E ≃ₗᵢ[ℝ] E))

/-- The covariance operator `∫ h, R (π h v) dμ(h)` of the orbit of `v`. -/
noncomputable def covariance (v : E) : E →L[ℝ] E := ∫ h, rankOne (π h v) ∂μ

variable {π}

section Continuity

variable (hπ : ∀ x : E, Continuous fun h => π h x)
include hπ

omit [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H]
  [BorelSpace H] [CompleteSpace E] in
lemma continuous_rankOne_orbit (v : E) : Continuous fun h => rankOne (π h v) :=
  continuous_rankOne.comp (hπ v)

omit [IsTopologicalGroup H] [IsProbabilityMeasure μ]
  [CompleteSpace E] in
lemma integrable_rankOne_orbit (v : E) : Integrable (fun h => rankOne (π h v)) μ :=
  (continuous_rankOne_orbit hπ v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [IsTopologicalGroup H] [IsProbabilityMeasure μ] [CompleteSpace E] in
lemma covariance_apply (v x : E) :
    covariance μ π v x = ∫ h, ⟪π h v, x⟫_ℝ • π h v ∂μ := by
  rw [covariance, ContinuousLinearMap.integral_apply (integrable_rankOne_orbit μ hπ v)]
  simp

omit [IsTopologicalGroup H] [IsProbabilityMeasure μ] [CompleteSpace E] in
lemma integrable_orbit_smul (v x : E) :
    Integrable (fun h => ⟪π h v, x⟫_ℝ • π h v) μ := by
  have := (integrable_rankOne_orbit μ hπ v).apply_continuousLinearMap x
  simpa using this

omit [IsTopologicalGroup H] [IsProbabilityMeasure μ] in
lemma covariance_inner (v x y : E) :
    ⟪covariance μ π v x, y⟫_ℝ = ∫ h, ⟪π h v, x⟫_ℝ * ⟪π h v, y⟫_ℝ ∂μ := by
  rw [real_inner_comm, covariance_apply μ hπ, ← integral_inner (integrable_orbit_smul μ hπ v x)]
  congr 1
  ext h
  rw [inner_smul_right, real_inner_comm (π h v) y]

omit [IsTopologicalGroup H] [IsProbabilityMeasure μ] in
lemma covariance_isSymmetric (v x y : E) :
    ⟪covariance μ π v x, y⟫_ℝ = ⟪x, covariance μ π v y⟫_ℝ := by
  rw [covariance_inner μ hπ, real_inner_comm, covariance_inner μ hπ]
  congr 1; ext h; ring

omit [IsTopologicalGroup H] [IsProbabilityMeasure μ] in
lemma covariance_nonneg (v x : E) : 0 ≤ ⟪covariance μ π v x, x⟫_ℝ := by
  rw [covariance_inner μ hπ]
  exact integral_nonneg fun h => mul_self_nonneg _

omit [IsTopologicalGroup H] [IsProbabilityMeasure μ] in
lemma covariance_pos_on_self {v : E} (hv : v ≠ 0) : 0 < ⟪covariance μ π v v, v⟫_ℝ := by
  rw [covariance_inner μ hπ]
  have hc : Continuous fun h => ⟪π h v, v⟫_ℝ * ⟪π h v, v⟫_ℝ := by
    have := Continuous.inner (𝕜 := ℝ) (hπ v) (continuous_const (y := v))
    exact this.mul this
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
    (HasCompactSupport.of_compactSpace _) (fun h => mul_self_nonneg _) ?_
  simp only [map_one, LinearIsometryEquiv.coe_one, id_eq, real_inner_self_eq_norm_sq]
  positivity

omit [IsProbabilityMeasure μ] in
lemma covariance_commutes (v x : E) (k : H) :
    π k (covariance μ π v x) = covariance μ π v (π k x) := by
  rw [covariance_apply μ hπ, covariance_apply μ hπ]
  have h1 : π k (∫ h, ⟪π h v, x⟫_ℝ • π h v ∂μ) = ∫ h, π k (⟪π h v, x⟫_ℝ • π h v) ∂μ :=
    ((π k).toLinearIsometry.integral_comp_comm _).symm
  rw [h1, ← integral_mul_left_eq_self (fun h => ⟪π h v, π k x⟫_ℝ • π h v) k]
  congr 1
  ext h
  simp only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, map_smul,
    LinearIsometryEquiv.inner_map_map]

omit [IsTopologicalGroup H] in
lemma covariance_isCompact (v : E) : IsCompactOperator (covariance μ π v) := by
  have hconv : Convex ℝ {T : E →L[ℝ] E | IsCompactOperator T} := by
    intro S hS T hT a b _ _ _
    exact (hS.smul a).add (hT.smul b)
  exact hconv.integral_mem isClosed_setOf_isCompactOperator
    (Filter.Eventually.of_forall fun h => isCompactOperator_rankOne _)
    (integrable_rankOne_orbit μ hπ v)

include μ in
/-- **Single-element detection.**  If `π g` moves some vector, there is a finite-dimensional
subspace, invariant under every `π h`, on which `π g` acts nontrivially. -/
theorem exists_finiteDimensional_invariant_moved {g : H} {x : E} (hx : π g x ≠ x) :
    ∃ V : Submodule ℝ E, FiniteDimensional ℝ V ∧ (∀ h : H, ∀ y ∈ V, π h y ∈ V) ∧
      ∃ w ∈ V, π g w ≠ w := by
  set U := π g with hU
  -- the fixed space of `U` and its orthogonal complement
  set F : Submodule ℝ E :=
    Module.End.eigenspace ((U.toContinuousLinearEquiv : E →L[ℝ] E) : E →ₗ[ℝ] E) 1 with hF
  have hmemF : ∀ y, y ∈ F ↔ U y = y := by
    intro y; simp [hF]
  set M : Submodule ℝ E := Fᗮ with hM
  set v : E := U x - x with hv
  have hv0 : v ≠ 0 := sub_ne_zero.2 hx
  have hvM : v ∈ M := by
    rw [hM, Submodule.mem_orthogonal]
    intro f hf
    have hUf : U f = f := (hmemF f).1 hf
    have : ⟪f, U x⟫_ℝ = ⟪f, x⟫_ℝ := by
      conv_lhs => rw [← hUf]
      exact U.inner_map_map f x
    rw [hv, inner_sub_right, this, sub_self]
  set C := covariance μ π v with hC
  -- `C` preserves `F`, hence (being symmetric) preserves `M`
  have hCF : ∀ f ∈ F, C f ∈ F := by
    intro f hf
    rw [hmemF] at hf ⊢
    rw [hC, hU, covariance_commutes μ hπ, ← hU, hf]
  have hCM : ∀ y ∈ M, C y ∈ M := by
    intro y hy
    rw [hM, Submodule.mem_orthogonal] at hy ⊢
    intro f hf
    rw [← covariance_isSymmetric μ hπ]
    exact hy _ (hCF f hf)
  -- the restriction of `C` to `M`
  set CM : M →L[ℝ] M := (C.comp M.subtypeL).codRestrict M (fun y => hCM y y.2) with hCMdef
  have hCMapply : ∀ y : M, (CM y : E) = C y := fun y => rfl
  have hCMc : IsCompactOperator CM := by
    have h1 : IsCompactOperator (C.comp M.subtypeL) :=
      (covariance_isCompact μ hπ v).comp_clm M.subtypeL
    exact h1.codRestrict (fun y => hCM y y.2) (Submodule.isClosed_orthogonal F)
  obtain ⟨c, hc, w, hw0, hw⟩ := Lovasz.CompactOp.exists_pos_eigenvalue_of_compact_positive CM
    hCMc
    (fun a b => by
      simp only [Submodule.coe_inner, hCMapply]
      exact covariance_isSymmetric μ hπ v a b)
    (fun a => by
      simp only [Submodule.coe_inner, hCMapply]
      exact covariance_nonneg μ hπ v a)
    ⟨⟨v, hvM⟩, by
      simp only [Submodule.coe_inner, hCMapply]
      exact covariance_pos_on_self μ hπ hv0⟩
  have hCw : C w = c • (w : E) := by
    have := congrArg Subtype.val hw
    simpa [hCMapply] using this
  refine ⟨Module.End.eigenspace (C : E →ₗ[ℝ] E) c,
    Lovasz.CompactOp.finiteDimensional_eigenspace_of_compact_ne_zero C
      (covariance_isCompact μ hπ v) hc.ne', ?_, w, ?_, ?_⟩
  · intro h y hy
    rw [Module.End.mem_eigenspace_iff] at hy ⊢
    change C (π h y) = c • π h y
    change C y = c • y at hy
    rw [hC, ← covariance_commutes μ hπ, ← hC, hy, map_smul]
  · rw [Module.End.mem_eigenspace_iff]; exact hCw
  · intro hUw
    have hwF : (w : E) ∈ F := (hmemF w).2 hUw
    have hwM : (w : E) ∈ M := w.2
    have : ⟪(w : E), (w : E)⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).1 hwM _ hwF
    rw [inner_self_eq_zero] at this
    exact hw0 (Subtype.ext this)

end Continuity

end Lovasz.Covariance
end

/- WeakPeterWeyl -/
/-!
# Weak Peter–Weyl for compact groups, and compact NSS quotients

* `Lovasz.PeterWeyl.leftReg`: the left regular representation of a compact group on `L²(H, μ)`,
  `(leftReg μ g f)(x) = f (g⁻¹ x)`, by linear isometries.  Its strong continuity is Mathlib's
  continuity of the `Hᵈᵐᵃ`-action on `Lp`.
* `Lovasz.PeterWeyl.leftReg_moves`: the regular representation is faithful.
* `Lovasz.PeterWeyl.exists_invariant_subspace_fixer_subset`: for an open `O ∋ 1` there is a
  finite-dimensional invariant subspace of `L²(H, μ)` whose pointwise fixer lies in `O`
  (covariance operators + single-element detection + compactness of `Oᶜ`).
* `Lovasz.PeterWeyl.weak_peter_weyl`: every compact Hausdorff group has, for each open `O ∋ 1`,
  a continuous orthogonal finite-dimensional representation whose kernel lies in `O`.
* `Lovasz.PeterWeyl.exists_normal_nss_quotient`: there is a closed normal `N ⊆ O` such that `H ⧸ N`
  has no small subgroups, together with the concrete 'subgroups near `N` lie in `N`' form used
  in `NSSAssembly.lean`.
-/

noncomputable section

open scoped ENNReal Pointwise Topology
open MeasureTheory DomMulAct Filter

namespace Lovasz.PeterWeyl

/-! ### Restricting an isometric action to an invariant subspace -/

section Restrict

variable {H : Type*} [Group H] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (π : H →* (E ≃ₗᵢ[ℝ] E)) (V : Submodule ℝ E) (hV : ∀ h : H, ∀ y ∈ V, π h y ∈ V)

/-- The restriction of `π h` to an invariant subspace, as a continuous linear map. -/
noncomputable def restrictCLM (h : H) : V →L[ℝ] V :=
  (((π h).toContinuousLinearEquiv : E →L[ℝ] E).comp V.subtypeL).codRestrict V
    (fun y => hV h y y.2)

@[simp] lemma coe_restrictCLM_apply (h : H) (y : V) :
    ((restrictCLM π V hV h y : V) : E) = π h y := rfl

/-- The restricted representation `H →* (V →L[ℝ] V)ˣ`. -/
noncomputable def restrictRep : H →* (V →L[ℝ] V)ˣ where
  toFun h :=
    { val := restrictCLM π V hV h
      inv := restrictCLM π V hV h⁻¹
      val_inv := by
        ext y
        change π h (π h⁻¹ y) = y
        rw [show π h (π h⁻¹ y) = (π h * π h⁻¹) y from rfl, ← map_mul, mul_inv_cancel, map_one]
        rfl
      inv_val := by
        ext y
        change π h⁻¹ (π h y) = y
        rw [show π h⁻¹ (π h y) = (π h⁻¹ * π h) y from rfl, ← map_mul, inv_mul_cancel, map_one]
        rfl }
  map_one' := by
    ext y
    change π 1 y = y
    rw [map_one]; rfl
  map_mul' g h := by
    ext y
    change π (g * h) y = π g (π h y)
    rw [map_mul]; rfl

lemma restrictRep_apply (h : H) (y : V) :
    (((restrictRep π V hV h : V →L[ℝ] V) y : V) : E) = π h y := rfl

lemma norm_restrictRep_apply (h : H) (y : V) :
    ‖(restrictRep π V hV h : V →L[ℝ] V) y‖ = ‖y‖ := by
  rw [← Submodule.norm_coe, restrictRep_apply, LinearIsometryEquiv.norm_map, Submodule.norm_coe]

lemma restrictRep_eq_one_iff (h : H) :
    restrictRep π V hV h = 1 ↔ ∀ y ∈ V, π h y = y := by
  constructor
  · intro hh y hy
    have := congrArg (fun u : (V →L[ℝ] V)ˣ => (((u : V →L[ℝ] V) ⟨y, hy⟩ : V) : E)) hh
    simpa [restrictRep_apply] using this
  · intro hh
    ext y
    simp [restrictRep_apply, hh y y.2]

lemma continuous_restrictRep [TopologicalSpace H] [IsTopologicalGroup H] [FiniteDimensional ℝ V]
    (hπ : ∀ x : E, Continuous fun h => π h x) : Continuous (restrictRep π V hV) := by
  have hval : ∀ f : H → H, Continuous f →
      Continuous fun h => (restrictCLM π V hV (f h) : V →L[ℝ] V) := by
    intro f hf
    rw [continuous_clm_apply]
    intro y
    exact ((hπ y).comp hf).subtype_mk _
  rw [Units.continuous_iff]
  exact ⟨hval id continuous_id, hval (·⁻¹) continuous_inv⟩

end Restrict

/-! ### The left regular representation -/

section Regular

local instance fact_two_ne_top : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [T2Space H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]

/-- The left regular representation of `H` on `L²(H, μ)`: `(leftReg μ g f)(x) = f (g⁻¹ x)`. -/
noncomputable def leftReg : H →* (Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ) where
  toFun g :=
    { DistribMulAction.toLinearEquiv ℝ (Lp ℝ 2 μ) (mk g⁻¹) with
      norm_map' := norm_smul_Lp _ }
  map_one' := by
    ext1 f
    simp
  map_mul' g h := by
    ext1 f
    simp
    letI : SemigroupAction Hᵈᵐᵃ (Lp ℝ 2 μ) :=
      (inferInstance : MulAction Hᵈᵐᵃ (Lp ℝ 2 μ)).toSemigroupAction
    exact mul_smul ((mk g)⁻¹) ((mk h)⁻¹) f

omit [CompactSpace H] [T2Space H] in
lemma leftReg_apply (g : H) (f : Lp ℝ 2 μ) : leftReg μ g f = mk g⁻¹ • f := rfl

/-- Strong continuity of the left regular representation. -/
lemma continuous_leftReg (f : Lp ℝ 2 μ) : Continuous fun g => leftReg μ g f := by
  simp only [leftReg_apply]
  exact (continuous_mk.comp continuous_inv).smul continuous_const

/-- The left regular representation is faithful. -/
lemma leftReg_moves [IsFiniteMeasure μ] {g : H} (hg : g ≠ 1) : ∃ f, leftReg μ g f ≠ f := by
  obtain ⟨u, hu, hu1, hug⟩ := CompletelyRegularSpace.completely_regular (1 : H) {g⁻¹}
    isClosed_singleton (by simpa [eq_comm] using hg)
  set F : C(H, ℝ) := ⟨fun x => (u x : ℝ), continuous_subtype_val.comp hu⟩ with hF
  set G : C(H, ℝ) := F.comp ⟨fun x => g⁻¹ * x, continuous_const.mul continuous_id⟩ with hG
  refine ⟨ContinuousMap.toLp 2 μ ℝ F, fun heq => ?_⟩
  have htrans : leftReg μ g (ContinuousMap.toLp 2 μ ℝ F) = ContinuousMap.toLp 2 μ ℝ G := by
    apply Lp.ext
    rw [leftReg_apply]
    refine (smul_Lp_ae_eq _ _).trans ?_
    refine EventuallyEq.trans ?_ (ContinuousMap.coeFn_toLp μ G).symm
    have := (measurePreserving_smul g⁻¹ μ).quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ F)
    simpa [Function.comp_def, hG] using this
  rw [htrans] at heq
  have hGF : G = F := ContinuousMap.toLp_injective μ heq
  have := congrArg (fun k : C(H, ℝ) => k 1) hGF
  simp only [hG, hF, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_one] at this
  rw [hug (Set.mem_singleton _), hu1] at this
  simp at this

/-- **Finite-dimensional invariant subspace with small fixer.**  For an open `O ∋ 1` there is a
finite-dimensional subspace of `L²(H, μ)`, invariant under the left regular representation,
such that every `h` fixing it pointwise lies in `O`. -/
theorem exists_invariant_subspace_fixer_subset [IsProbabilityMeasure μ] {O : Set H}
    (hO : IsOpen O) (h1 : (1 : H) ∈ O) :
    ∃ V : Submodule ℝ (Lp ℝ 2 μ), FiniteDimensional ℝ V ∧
      (∀ h : H, ∀ y ∈ V, leftReg μ h y ∈ V) ∧
      ∀ h : H, (∀ y ∈ V, leftReg μ h y = y) → h ∈ O := by
  have hdet : ∀ g : (Oᶜ : Set H), ∃ V : Submodule ℝ (Lp ℝ 2 μ), FiniteDimensional ℝ V ∧
      (∀ h : H, ∀ y ∈ V, leftReg μ h y ∈ V) ∧ ∃ w ∈ V, leftReg μ g w ≠ w := by
    intro g
    have hg : (g : H) ≠ 1 := fun h => g.2 (h ▸ h1)
    obtain ⟨f, hf⟩ := leftReg_moves μ hg
    exact Covariance.exists_finiteDimensional_invariant_moved μ (continuous_leftReg μ) hf
  choose V hVfd hVinv hVmove using hdet
  set W : (Oᶜ : Set H) → Set H := fun g => {h | ∃ w ∈ V g, leftReg μ h w ≠ w} with hW
  have hWo : ∀ g, IsOpen (W g) := by
    intro g
    have : W g = ⋃ w ∈ V g, {h | leftReg μ h w ≠ w} := by ext h; simp [hW]
    rw [this]
    exact isOpen_biUnion fun w _ => isOpen_ne_fun (continuous_leftReg μ w) continuous_const
  have hcover : (Oᶜ : Set H) ⊆ ⋃ g, W g := fun g hg =>
    Set.mem_iUnion.2 ⟨⟨g, hg⟩, hVmove ⟨g, hg⟩⟩
  obtain ⟨t, ht⟩ := hO.isClosed_compl.isCompact.elim_finite_subcover W hWo hcover
  haveI : ∀ g, FiniteDimensional ℝ (V g) := hVfd
  refine ⟨t.sup V, Submodule.finiteDimensional_finset_sup t V, ?_, ?_⟩
  · intro h
    have hle : t.sup V ≤ (t.sup V).comap (leftReg μ h).toLinearEquiv.toLinearMap := by
      refine Finset.sup_le fun g hg => ?_
      intro y hy
      exact Finset.le_sup (f := V) hg (hVinv g h y hy)
    exact fun y hy => hle hy
  · intro h hfix
    by_contra hhO
    obtain ⟨g, hgt, hhg⟩ := Set.mem_iUnion₂.1 (ht hhO)
    obtain ⟨w, hwV, hw⟩ := hhg
    exact hw (hfix w (Finset.le_sup (f := V) hgt hwV))

end Regular

/-! ### Weak Peter–Weyl and the compact NSS quotient -/

section Main

universe u

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [T2Space H]

/-- **Weak Peter–Weyl.**  For every open neighbourhood `O` of the identity in a compact Hausdorff
group `H`, there is a continuous orthogonal representation of `H` on a finite-dimensional real
inner product space whose kernel is contained in `O`. -/
theorem weak_peter_weyl {O : Set H} (hO : IsOpen O) (h1 : (1 : H) ∈ O) :
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : FiniteDimensional ℝ V) (ρ : H →* (V →L[ℝ] V)ˣ),
      Continuous ρ ∧ (∀ h v, ‖(ρ h : V →L[ℝ] V) v‖ = ‖v‖) ∧ ∀ h, ρ h = 1 → h ∈ O := by
  borelize H
  set μ : Measure H := Measure.haarMeasure ⊤ with hμ
  haveI : IsProbabilityMeasure μ := ⟨by simpa using Measure.haarMeasure_self (G := H) (K₀ := ⊤)⟩
  obtain ⟨V, hfd, hinv, hfix⟩ := exists_invariant_subspace_fixer_subset μ hO h1
  exact ⟨V, inferInstance, inferInstance, hfd, restrictRep (leftReg μ) V hinv,
    continuous_restrictRep _ _ _ (continuous_leftReg μ), norm_restrictRep_apply _ _ _,
    fun h hh => hfix h ((restrictRep_eq_one_iff _ _ _ h).1 hh)⟩


end Main
end Lovasz.PeterWeyl
end

section
open scoped ContDiff Manifold Topology
open Filter Set Metric

namespace OMA.Mo449751

abbrev Alg (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] := H →L[ℝ] H

noncomputable def expA {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (X : Alg H) : Alg H :=
  NormedSpace.exp X

/-! ### Step 1: Quotient group `Q := G ⧸ φ.ker` and continuous injection `ψ : Q →* Alg H` -/

section Step1

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

noncomputable def psi (φ : G →* unitary (Alg H)) : G ⧸ φ.ker →* Alg H :=
  (Submonoid.subtype (unitary (Alg H))).comp (QuotientGroup.lift φ.ker φ fun _ hx => hx)

omit [TopologicalSpace G] in
lemma psi_mk (φ : G →* unitary (Alg H)) (g : G) :
    psi φ (QuotientGroup.mk g) = (φ g : Alg H) := rfl

lemma psi_continuous (φ : G →* unitary (Alg H)) (hφ : Continuous φ) :
    Continuous (psi φ) := by
  have h1 : Continuous (QuotientGroup.lift φ.ker φ fun _ hx => hx) :=
    continuous_quot_lift _ hφ
  exact continuous_subtype_val.comp h1

omit [TopologicalSpace G] in
lemma psi_injective (φ : G →* unitary (Alg H)) :
    Function.Injective (psi φ) := by
  intro x y hxy
  induction x using QuotientGroup.induction_on with
  | H a =>
    induction y using QuotientGroup.induction_on with
    | H b =>
      have hab : φ a = φ b := Subtype.ext hxy
      rw [QuotientGroup.eq]
      change φ (a⁻¹ * b) = 1
      rw [map_mul, map_inv, hab, inv_mul_cancel]

lemma t2Space_quotient (φ : G →* unitary (Alg H)) (hφ : Continuous φ) :
    T2Space (G ⧸ φ.ker) := by
  refine ⟨fun x y hxy => ?_⟩
  have hne : psi φ x ≠ psi φ y := fun h => hxy (psi_injective φ h)
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hne
  exact ⟨psi φ ⁻¹' u, psi φ ⁻¹' v, hu.preimage (psi_continuous φ hφ),
    hv.preimage (psi_continuous φ hφ), hxu, hyv, huv.preimage (psi φ)⟩

lemma exists_compact_nhds_one_quotient [IsTopologicalGroup G] [LocallyCompactSpace G]
    (φ : G →* unitary (Alg H)) :
    ∃ K : Set (G ⧸ φ.ker), IsCompact K ∧ K ∈ 𝓝 (1 : G ⧸ φ.ker) := by
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (1 : G)
  refine ⟨QuotientGroup.mk '' K₀, hK₀_comp.image continuous_quot_mk, ?_⟩
  have hopen := QuotientGroup.isOpenMap_coe (N := φ.ker)
  have hmem : QuotientGroup.mk (1 : G) = (1 : G ⧸ φ.ker) := rfl
  rw [← hmem]
  exact hopen.image_mem_nhds hK₀_nhds

end Step1

/-! ### Step 2: Compact neighborhood `K`, open symmetric `W`, trap threshold, and trapping lemmas -/

section Step2

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

structure TrapData (φ : G →* unitary (Alg H)) where
  K : Set (G ⧸ φ.ker)
  W : Set (G ⧸ φ.ker)
  rW : ℝ
  hK_comp : IsCompact K
  hK_nhds : K ∈ 𝓝 (1 : G ⧸ φ.ker)
  hW_open : IsOpen W
  hW_one : (1 : G ⧸ φ.ker) ∈ W
  hW_sub : W ⊆ K
  hW_inv : ∀ a ∈ W, a⁻¹ ∈ W
  hW_mul3 : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, a * b * c ∈ K
  hrW_pos : 0 < rW
  htrap : ∀ q ∈ K, ‖psi φ q - 1‖ < rW → q ∈ W

lemma exists_trapData [IsTopologicalGroup G] [LocallyCompactSpace G]
    (φ : G →* unitary (Alg H)) (hφ : Continuous φ) :
    Nonempty (TrapData φ) := by
  have : T2Space (G ⧸ φ.ker) := t2Space_quotient φ hφ
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_nhds_one_quotient φ
  have hmul3 : Continuous (fun p : (G ⧸ φ.ker) × (G ⧸ φ.ker) × (G ⧸ φ.ker) =>
      p.1 * p.2.1 * p.2.2) :=
    ((continuous_fst.mul (continuous_fst.comp continuous_snd)).mul
      (continuous_snd.comp continuous_snd))
  have h1 : (1 : G ⧸ φ.ker) * 1 * 1 ∈ interior K := by
    simpa using mem_interior_iff_mem_nhds.mpr hK_nhds
  have hpre : (fun p : (G ⧸ φ.ker) × (G ⧸ φ.ker) × (G ⧸ φ.ker) =>
      p.1 * p.2.1 * p.2.2) ⁻¹' interior K ∈ 𝓝 ((1 : G ⧸ φ.ker), (1, 1)) :=
    hmul3.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds h1)
  rw [nhds_prod_eq, nhds_prod_eq] at hpre
  obtain ⟨U₁, hU₁, U₂₃, hU₂₃, hsub1⟩ := mem_prod_iff.mp hpre
  obtain ⟨U₂, hU₂, U₃, hU₃, hsub2⟩ := mem_prod_iff.mp hU₂₃
  let U : Set (G ⧸ φ.ker) := interior (U₁ ∩ U₂ ∩ U₃ ∩ K)
  have hU_open : IsOpen U := isOpen_interior
  have hU_one : (1 : G ⧸ φ.ker) ∈ U := by
    apply mem_interior_iff_mem_nhds.mpr
    exact inter_mem (inter_mem (inter_mem hU₁ hU₂) hU₃) hK_nhds
  let W : Set (G ⧸ φ.ker) := U ∩ (Inv.inv ⁻¹' U)
  have hW_open : IsOpen W := hU_open.inter (hU_open.preimage continuous_inv)
  have hW_one : (1 : G ⧸ φ.ker) ∈ W := ⟨hU_one, by simpa using hU_one⟩
  have hW_sub : W ⊆ K := fun a ha => (interior_subset ha.1).2
  have hW_inv : ∀ a ∈ W, a⁻¹ ∈ W := fun a ha => ⟨ha.2, by simpa using ha.1⟩
  have hW_mul3 : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, a * b * c ∈ K := by
    intro a ha b hb c hc
    have ha1 : a ∈ U₁ := (interior_subset ha.1).1.1.1
    have hb2 : b ∈ U₂ := (interior_subset hb.1).1.1.2
    have hc3 : c ∈ U₃ := (interior_subset hc.1).1.2
    have hmem : (a, (b, c)) ∈ U₁ ×ˢ U₂₃ := ⟨ha1, hsub2 ⟨hb2, hc3⟩⟩
    exact interior_subset (hsub1 hmem)
  have hdiff_comp : IsCompact (K \ W) := hK_comp.diff hW_open
  have himg_closed : IsClosed (psi φ '' (K \ W)) :=
    (hdiff_comp.image (psi_continuous φ hφ)).isClosed
  have h1_not_mem : (1 : Alg H) ∉ psi φ '' (K \ W) := by
    rintro ⟨q, ⟨_, hqW⟩, hq1⟩
    have hq_eq : q = 1 := psi_injective φ (hq1.trans (map_one (psi φ)).symm)
    exact hqW (hq_eq ▸ hW_one)
  obtain ⟨rW, hrW_pos, hrW_ball⟩ :=
    Metric.isOpen_iff.mp himg_closed.isOpen_compl 1 h1_not_mem
  refine ⟨⟨K, W, rW, hK_comp, hK_nhds, hW_open, hW_one, hW_sub, hW_inv, hW_mul3, hrW_pos, ?_⟩⟩
  intro q hqK hdist
  by_contra hqW
  have hmem : psi φ q ∈ Metric.ball (1 : Alg H) rW := by
    simpa [Metric.mem_ball, dist_eq_norm] using hdist
  exact hrW_ball hmem ⟨q, ⟨hqK, hqW⟩, rfl⟩

lemma TrapData.tendsto_of_psi_tendsto {φ : G →* unitary (Alg H)} (hφ : Continuous φ)
    (T : TrapData φ) {ι : Type*} {l : Filter ι} {f : ι → G ⧸ φ.ker} {x : G ⧸ φ.ker}
    (hfK : ∀ᶠ i in l, f i ∈ T.K) (_hxK : x ∈ T.K)
    (hlim : Tendsto (fun i => psi φ (f i)) l (𝓝 (psi φ x))) :
    Tendsto f l (𝓝 x) := by
  rw [_root_.tendsto_nhds]
  intro U hU hxU
  have hdiff : IsCompact (T.K \ U) := T.hK_comp.diff hU
  have hcl : IsClosed (psi φ '' (T.K \ U)) := (hdiff.image (psi_continuous φ hφ)).isClosed
  have hnot : psi φ x ∉ psi φ '' (T.K \ U) := by
    rintro ⟨q, ⟨_, hqU⟩, hqx⟩
    exact hqU ((psi_injective φ hqx) ▸ hxU)
  have hev : ∀ᶠ i in l, psi φ (f i) ∈ (psi φ '' (T.K \ U))ᶜ :=
    hlim.eventually (hcl.isOpen_compl.mem_nhds hnot)
  filter_upwards [hfK, hev] with i hiK hni
  by_contra hiU
  exact hni ⟨f i, ⟨hiK, hiU⟩, rfl⟩

lemma TrapData.trap_pow {φ : G →* unitary (Alg H)} (T : TrapData φ)
    {q : G ⧸ φ.ker} (hq : q ∈ T.W) {k : ℕ}
    (hbound : ∀ j ≤ k, ‖psi φ (q ^ j) - 1‖ < T.rW) :
    ∀ j ≤ k, q ^ j ∈ T.W := by
  intro j hj
  induction j with
  | zero => simpa using T.hW_one
  | succ m ih =>
    have hm : q ^ m ∈ T.W := ih (Nat.le_of_succ_le hj)
    have hK : q ^ (m + 1) ∈ T.K := by
      rw [pow_succ]
      simpa using T.hW_mul3 (q ^ m) hm q hq 1 T.hW_one
    exact T.htrap _ hK (hbound (m + 1) hj)

lemma TrapData.trap_mul_pow {φ : G →* unitary (Alg H)} (T : TrapData φ)
    {a b : G ⧸ φ.ker} (ha : a ∈ T.W) (hb : b ∈ T.W) {k : ℕ}
    (hbound : ∀ j ≤ k, ‖psi φ ((a * b) ^ j) - 1‖ < T.rW) :
    ∀ j ≤ k, (a * b) ^ j ∈ T.W := by
  intro j hj
  induction j with
  | zero => simpa using T.hW_one
  | succ m ih =>
    have hm : (a * b) ^ m ∈ T.W := ih (Nat.le_of_succ_le hj)
    have hK : (a * b) ^ (m + 1) ∈ T.K := by
      rw [pow_succ, ← mul_assoc]
      exact T.hW_mul3 ((a * b) ^ m) hm a ha b hb
    exact T.htrap _ hK (hbound (m + 1) hj)

end Step2

/-! ### Step 3: `expA` and its local `C^∞` inverse `opLog` via Banach IFT -/

section Step3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma analyticAt_expA (X : Alg H) : AnalyticAt ℝ (expA (H := H)) X :=
  NormedSpace.exp_analytic X

lemma contDiff_expA : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (expA (H := H)) := by
  rw [contDiff_iff_contDiffAt]
  intro X
  exact (analyticAt_expA X).contDiffAt.of_le le_top

lemma contDiffAt_expA_zero_omega :
    ContDiffAt ℝ (⊤ : ℕ∞ω) (expA (H := H)) 0 :=
  (analyticAt_expA 0).contDiffAt

lemma hasFDerivAt_expA_zero :
    HasFDerivAt (expA (H := H)) ((ContinuousLinearEquiv.refl ℝ (Alg H) : Alg H →L[ℝ] Alg H)) 0 := by
  change HasFDerivAt NormedSpace.exp (1 : Alg H →L[ℝ] Alg H) 0
  exact hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Alg H)

noncomputable def expHomeo (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    OpenPartialHomeomorph (Alg H) (Alg H) :=
  (contDiffAt_expA_zero_omega (H := H)).toOpenPartialHomeomorph
    (expA (H := H)) (hasFDerivAt_expA_zero (H := H)) (by simp)

noncomputable def opLog (u : Alg H) : Alg H :=
  (contDiffAt_expA_zero_omega (H := H)).localInverse (hasFDerivAt_expA_zero (H := H)) (by simp) u

lemma opLog_eq_symm : (opLog (H := H)) = (expHomeo H).symm := rfl

lemma expHomeo_apply (X : Alg H) : (expHomeo H) X = expA X := rfl

lemma zero_mem_expHomeo_source : (0 : Alg H) ∈ (expHomeo H).source :=
  ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _

lemma one_mem_expHomeo_target : (1 : Alg H) ∈ (expHomeo H).target := by
  have h := ContDiffAt.image_mem_toOpenPartialHomeomorph_target
    (contDiffAt_expA_zero_omega (H := H)) (hasFDerivAt_expA_zero (H := H)) (by simp)
  change expA (0 : Alg H) ∈ (expHomeo H).target at h
  simpa [expA, NormedSpace.exp_zero] using h

lemma opLog_one : opLog (H := H) 1 = 0 := by
  have h := ContDiffAt.localInverse_apply_image
    (contDiffAt_expA_zero_omega (H := H)) (hasFDerivAt_expA_zero (H := H)) (by simp)
  change opLog (expA (0 : Alg H)) = 0 at h
  simpa [expA, NormedSpace.exp_zero] using h

lemma contDiffAt_opLog_one_omega :
    ContDiffAt ℝ (⊤ : ℕ∞ω) (opLog (H := H)) 1 := by
  have h := ContDiffAt.to_localInverse
    (contDiffAt_expA_zero_omega (H := H)) (hasFDerivAt_expA_zero (H := H)) (by simp)
  change ContDiffAt ℝ (⊤ : ℕ∞ω) (opLog (H := H)) (expA (0 : Alg H)) at h
  simpa [expA, NormedSpace.exp_zero] using h

lemma opLog_expA {X : Alg H} (hX : X ∈ (expHomeo H).source) :
    opLog (expA X) = X :=
  (expHomeo H).left_inv hX

lemma expA_opLog {u : Alg H} (hu : u ∈ (expHomeo H).target) :
    expA (opLog u) = u :=
  (expHomeo H).right_inv hu

lemma exists_opLog_ball :
    ∃ rLog > 0, Metric.ball (1 : Alg H) rLog ⊆ (expHomeo H).target ∧
      ∀ u ∈ Metric.ball (1 : Alg H) rLog,
        ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) (opLog (H := H)) u := by
  have hana : AnalyticAt ℝ (opLog (H := H)) 1 :=
    (contDiffAt_opLog_one_omega (H := H)).analyticAt
  have hev1 : ∀ᶠ u in 𝓝 (1 : Alg H), u ∈ (expHomeo H).target :=
    (expHomeo H).open_target.mem_nhds (one_mem_expHomeo_target (H := H))
  have hev : ∀ᶠ u in 𝓝 (1 : Alg H),
      u ∈ (expHomeo H).target ∧ AnalyticAt ℝ (opLog (H := H)) u :=
    hev1.and hana.eventually_analyticAt
  obtain ⟨rLog, hrLog_pos, hrLog_sub⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨rLog, hrLog_pos, fun u hu => (hrLog_sub u hu).1, fun u hu => ?_⟩
  exact (hrLog_sub u hu).2.contDiffAt.of_le le_top

lemma exists_exp_ball_into (r : ℝ) (hr : 0 < r) :
    ∃ δ > 0, Metric.closedBall (0 : Alg H) δ ⊆ (expHomeo H).source ∧
      ∀ X : Alg H, ‖X‖ ≤ δ → ‖expA X - 1‖ < r := by
  have hcont : Continuous (expA (H := H)) := (contDiff_expA (H := H)).continuous
  have hev1 : ∀ᶠ X in 𝓝 (0 : Alg H), X ∈ (expHomeo H).source :=
    (expHomeo H).open_source.mem_nhds (zero_mem_expHomeo_source (H := H))
  have hev2 : ∀ᶠ X in 𝓝 (0 : Alg H), ‖expA X - 1‖ < r := by
    have h0 : expA (0 : Alg H) = 1 := by simp [expA, NormedSpace.exp_zero]
    have hopen : IsOpen {X : Alg H | ‖expA X - 1‖ < r} :=
      isOpen_lt ((hcont.sub continuous_const).norm) continuous_const
    exact hopen.mem_nhds (by simpa [h0] using hr)
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff_ball.mp (hev1.and hev2)
  refine ⟨ε / 2, half_pos hε_pos, fun X hX => ?_, fun X hX => ?_⟩
  · have hmem : X ∈ Metric.ball (0 : Alg H) ε := by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_closedBall, dist_zero_right] at hX
      linarith
    exact (hε X hmem).1
  · have hmem : X ∈ Metric.ball (0 : Alg H) ε := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    exact (hε X hmem).2

end Step3

/-! ### Step 4: Quantitative Trotter formula, Lie algebra `𝔤`, finite-dimensionality, complement -/

section Step4

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma norm_one_alg_le : ‖(1 : Alg H)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp

lemma expA_add_of_commute {X Y : Alg H} (h : Commute X Y) :
    expA (X + Y) = expA X * expA Y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h
    ((NormedSpace.expSeries_radius_eq_top ℝ (Alg H)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ (Alg H)).symm ▸ edist_lt_top _ _)

lemma expA_nsmul (n : ℕ) (X : Alg H) : expA (n • X) = expA X ^ n := by
  induction n with
  | zero => simp [expA, NormedSpace.exp_zero]
  | succ m ih =>
    rw [succ_nsmul, pow_succ, expA_add_of_commute ((Commute.refl X).smul_left m), ih]

omit [CompleteSpace H] in
lemma norm_pow_alg_le (X : Alg H) (n : ℕ) : ‖X ^ n‖ ≤ ‖X‖ ^ n := by
  induction n with
  | zero => simpa using norm_one_alg_le (H := H)
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg X))

lemma norm_expA_le (X : Alg H) : ‖expA X‖ ≤ Real.exp ‖X‖ := by
  have hsum : HasSum (fun n : ℕ => ((Nat.factorial n : ℝ)⁻¹) • X ^ n) (expA X) :=
    NormedSpace.exp_series_hasSum_exp' X
  have hsumR : HasSum (fun n : ℕ => ‖X‖ ^ n / (Nat.factorial n : ℝ)) (Real.exp ‖X‖) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [div_eq_inv_mul] using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖)
  rw [← hsum.tsum_eq, ← hsumR.tsum_eq]
  have hnorm_sum : Summable (fun n : ℕ => ‖((Nat.factorial n : ℝ)⁻¹) • X ^ n‖) :=
    NormedSpace.norm_expSeries_summable' X
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
  refine hnorm_sum.tsum_le_tsum (fun n => ?_) hsumR.summable
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_alg_le X n)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma norm_expA_sub_one_sub_le (X : Alg H) :
    ‖expA X - 1 - X‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  have hsum : HasSum (fun n : ℕ => ((Nat.factorial n : ℝ)⁻¹) • X ^ n) (expA X) :=
    NormedSpace.exp_series_hasSum_exp' X
  have hsplit := hsum.summable.sum_add_tsum_nat_add 2
  rw [hsum.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
    Nat.factorial_one, pow_one] at hsplit
  have hdiff : expA X - 1 - X = ∑' n : ℕ, ((Nat.factorial (n + 2) : ℝ)⁻¹) • X ^ (n + 2) := by
    rw [← hsplit]; abel
  rw [hdiff]
  have hnorm_sum : Summable (fun n : ℕ => ‖((Nat.factorial (n + 2) : ℝ)⁻¹) • X ^ (n + 2)‖) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X).comp_injective (add_left_injective 2)
  have hsumR : HasSum (fun n : ℕ => ‖X‖ ^ 2 * (‖X‖ ^ n / (Nat.factorial n : ℝ)))
      (‖X‖ ^ 2 * Real.exp ‖X‖) := by
    have hR : HasSum (fun n : ℕ => ‖X‖ ^ n / (Nat.factorial n : ℝ)) (Real.exp ‖X‖) := by
      rw [Real.exp_eq_exp_ℝ]
      simpa [div_eq_inv_mul] using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖)
    exact hR.mul_left (‖X‖ ^ 2)
  rw [← hsumR.tsum_eq]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
  refine hnorm_sum.tsum_le_tsum (fun n => ?_) hsumR.summable
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hpow : ‖X ^ (n + 2)‖ ≤ ‖X‖ ^ 2 * ‖X‖ ^ n := by
    calc ‖X ^ (n + 2)‖ ≤ ‖X‖ ^ (n + 2) := norm_pow_alg_le X (n + 2)
      _ = ‖X‖ ^ 2 * ‖X‖ ^ n := by ring
  have hfac : (Nat.factorial (n + 2) : ℝ)⁻¹ ≤ (Nat.factorial n : ℝ)⁻¹ := by
    apply inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))
    exact_mod_cast Nat.factorial_le (Nat.le_add_right n 2)
  calc (Nat.factorial (n + 2) : ℝ)⁻¹ * ‖X ^ (n + 2)‖
      ≤ (Nat.factorial n : ℝ)⁻¹ * (‖X‖ ^ 2 * ‖X‖ ^ n) :=
        mul_le_mul hfac hpow (norm_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ‖X‖ ^ 2 * (‖X‖ ^ n / (Nat.factorial n : ℝ)) := by ring

omit [CompleteSpace H] in
lemma norm_pow_sub_pow_le {U V : Alg H} {M : ℝ} (hM1 : 1 ≤ M)
    (hU : ‖U‖ ≤ M) (hV : ‖V‖ ≤ M) (k : ℕ) :
    ‖U ^ k - V ^ k‖ ≤ (k : ℝ) * M ^ k * ‖U - V‖ := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep : U ^ (m + 1) - V ^ (m + 1) = (U ^ m - V ^ m) * U + V ^ m * (U - V) := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [hstep]
    have hM0 : 0 ≤ M := by linarith
    have h1 : ‖(U ^ m - V ^ m) * U‖ ≤ (m : ℝ) * M ^ (m + 1) * ‖U - V‖ := by
      calc ‖(U ^ m - V ^ m) * U‖
          ≤ ‖U ^ m - V ^ m‖ * ‖U‖ := norm_mul_le _ _
        _ ≤ ((m : ℝ) * M ^ m * ‖U - V‖) * M :=
            mul_le_mul ih hU (norm_nonneg _) (by positivity)
        _ = (m : ℝ) * M ^ (m + 1) * ‖U - V‖ := by rw [pow_succ]; ring
    have h2 : ‖V ^ m * (U - V)‖ ≤ M ^ (m + 1) * ‖U - V‖ := by
      have hVm : ‖V ^ m‖ ≤ M ^ m := (norm_pow_alg_le V m).trans (pow_le_pow_left₀ (norm_nonneg _) hV m)
      have hMm : M ^ m ≤ M ^ (m + 1) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hM0 m) hM1
      calc ‖V ^ m * (U - V)‖
          ≤ ‖V ^ m‖ * ‖U - V‖ := norm_mul_le _ _
        _ ≤ M ^ (m + 1) * ‖U - V‖ :=
            mul_le_mul_of_nonneg_right (hVm.trans hMm) (norm_nonneg _)
    calc ‖(U ^ m - V ^ m) * U + V ^ m * (U - V)‖
        ≤ ‖(U ^ m - V ^ m) * U‖ + ‖V ^ m * (U - V)‖ := norm_add_le _ _
      _ ≤ (m : ℝ) * M ^ (m + 1) * ‖U - V‖ + M ^ (m + 1) * ‖U - V‖ := add_le_add h1 h2
      _ = ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * ‖U - V‖ := by push_cast; ring

lemma exists_trotter_step_bound (X Y : Alg H) :
    ∃ C ≥ 0, ∀ s : ℝ, |s| ≤ 1 →
      ‖expA (s • X) * expA (s • Y) - expA (s • (X + Y))‖ ≤ C * s ^ 2 := by
  let RX := fun s : ℝ => expA (s • X) - 1 - s • X
  let RY := fun s : ℝ => expA (s • Y) - 1 - s • Y
  let RXY := fun s : ℝ => expA (s • (X + Y)) - 1 - s • (X + Y)
  let C : ℝ := ‖X‖ * ‖Y‖ +
    (1 + ‖X‖) * (‖Y‖ ^ 2 * Real.exp ‖Y‖) +
    (‖X‖ ^ 2 * Real.exp ‖X‖) * Real.exp ‖Y‖ +
    ‖X + Y‖ ^ 2 * Real.exp ‖X + Y‖
  refine ⟨C, by positivity, fun s hs => ?_⟩
  have hid : expA (s • X) * expA (s • Y) - expA (s • (X + Y)) =
      (s • X) * (s • Y) + (1 + s • X) * RY s + RX s * expA (s • Y) - RXY s := by
    dsimp only [RX, RY, RXY]
    simp only [smul_add, mul_sub, sub_mul, add_mul, one_mul, mul_one]
    abel
  rw [hid]
  have hRX : ‖RX s‖ ≤ s ^ 2 * (‖X‖ ^ 2 * Real.exp ‖X‖) := by
    have h1 := norm_expA_sub_one_sub_le (s • X)
    rw [norm_smul, Real.norm_eq_abs] at h1
    have hexp : Real.exp (|s| * ‖X‖) ≤ Real.exp ‖X‖ :=
      Real.exp_le_exp.mpr (by nlinarith [norm_nonneg X])
    calc ‖RX s‖ ≤ (|s| * ‖X‖) ^ 2 * Real.exp (|s| * ‖X‖) := h1
      _ ≤ (|s| * ‖X‖) ^ 2 * Real.exp ‖X‖ :=
          mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ = s ^ 2 * (‖X‖ ^ 2 * Real.exp ‖X‖) := by rw [mul_pow, sq_abs]; ring
  have hRY : ‖RY s‖ ≤ s ^ 2 * (‖Y‖ ^ 2 * Real.exp ‖Y‖) := by
    have h1 := norm_expA_sub_one_sub_le (s • Y)
    rw [norm_smul, Real.norm_eq_abs] at h1
    have hexp : Real.exp (|s| * ‖Y‖) ≤ Real.exp ‖Y‖ :=
      Real.exp_le_exp.mpr (by nlinarith [norm_nonneg Y])
    calc ‖RY s‖ ≤ (|s| * ‖Y‖) ^ 2 * Real.exp (|s| * ‖Y‖) := h1
      _ ≤ (|s| * ‖Y‖) ^ 2 * Real.exp ‖Y‖ :=
          mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ = s ^ 2 * (‖Y‖ ^ 2 * Real.exp ‖Y‖) := by rw [mul_pow, sq_abs]; ring
  have hRXY : ‖RXY s‖ ≤ s ^ 2 * (‖X + Y‖ ^ 2 * Real.exp ‖X + Y‖) := by
    have h1 := norm_expA_sub_one_sub_le (s • (X + Y))
    rw [norm_smul, Real.norm_eq_abs] at h1
    have hexp : Real.exp (|s| * ‖X + Y‖) ≤ Real.exp ‖X + Y‖ :=
      Real.exp_le_exp.mpr (by nlinarith [norm_nonneg (X + Y)])
    calc ‖RXY s‖ ≤ (|s| * ‖X + Y‖) ^ 2 * Real.exp (|s| * ‖X + Y‖) := h1
      _ ≤ (|s| * ‖X + Y‖) ^ 2 * Real.exp ‖X + Y‖ :=
          mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ = s ^ 2 * (‖X + Y‖ ^ 2 * Real.exp ‖X + Y‖) := by rw [mul_pow, sq_abs]; ring
  have h1X : ‖(1 : Alg H) + s • X‖ ≤ 1 + ‖X‖ := by
    calc ‖(1 : Alg H) + s • X‖ ≤ ‖(1 : Alg H)‖ + ‖s • X‖ := norm_add_le _ _
      _ ≤ 1 + |s| * ‖X‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add (norm_one_alg_le (H := H)) le_rfl
      _ ≤ 1 + ‖X‖ := by nlinarith [norm_nonneg X]
  have heY : ‖expA (s • Y)‖ ≤ Real.exp ‖Y‖ := by
    refine (norm_expA_le (s • Y)).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact Real.exp_le_exp.mpr (by nlinarith [norm_nonneg Y])
  have ht1 : ‖(s • X) * (s • Y)‖ ≤ ‖X‖ * ‖Y‖ * s ^ 2 := by
    calc ‖(s • X) * (s • Y)‖ ≤ ‖s • X‖ * ‖s • Y‖ := norm_mul_le _ _
      _ = (|s| * ‖X‖) * (|s| * ‖Y‖) := by rw [norm_smul, norm_smul, Real.norm_eq_abs]
      _ = ‖X‖ * ‖Y‖ * (|s| * |s|) := by ring
      _ = ‖X‖ * ‖Y‖ * s ^ 2 := by rw [← sq, sq_abs]
  have ht2 : ‖(1 + s • X) * RY s‖ ≤ (1 + ‖X‖) * (‖Y‖ ^ 2 * Real.exp ‖Y‖) * s ^ 2 := by
    calc ‖(1 + s • X) * RY s‖ ≤ ‖(1 : Alg H) + s • X‖ * ‖RY s‖ := norm_mul_le _ _
      _ ≤ (1 + ‖X‖) * (s ^ 2 * (‖Y‖ ^ 2 * Real.exp ‖Y‖)) :=
          mul_le_mul h1X hRY (norm_nonneg _) (by positivity)
      _ = (1 + ‖X‖) * (‖Y‖ ^ 2 * Real.exp ‖Y‖) * s ^ 2 := by ring
  have ht3 : ‖RX s * expA (s • Y)‖ ≤ (‖X‖ ^ 2 * Real.exp ‖X‖) * Real.exp ‖Y‖ * s ^ 2 := by
    calc ‖RX s * expA (s • Y)‖ ≤ ‖RX s‖ * ‖expA (s • Y)‖ := norm_mul_le _ _
      _ ≤ (s ^ 2 * (‖X‖ ^ 2 * Real.exp ‖X‖)) * Real.exp ‖Y‖ :=
          mul_le_mul hRX heY (norm_nonneg _) (by positivity)
      _ = (‖X‖ ^ 2 * Real.exp ‖X‖) * Real.exp ‖Y‖ * s ^ 2 := by ring
  have hsub : ‖(s • X) * (s • Y) + (1 + s • X) * RY s + RX s * expA (s • Y) - RXY s‖ ≤
      ‖(s • X) * (s • Y)‖ + ‖(1 + s • X) * RY s‖ + ‖RX s * expA (s • Y)‖ + ‖RXY s‖ := by
    calc ‖(s • X) * (s • Y) + (1 + s • X) * RY s + RX s * expA (s • Y) - RXY s‖
        ≤ ‖(s • X) * (s • Y) + (1 + s • X) * RY s + RX s * expA (s • Y)‖ + ‖RXY s‖ :=
          norm_sub_le _ _
      _ ≤ ‖(s • X) * (s • Y) + (1 + s • X) * RY s‖ + ‖RX s * expA (s • Y)‖ + ‖RXY s‖ := by
          linarith [norm_add_le ((s • X) * (s • Y) + (1 + s • X) * RY s) (RX s * expA (s • Y))]
      _ ≤ ‖(s • X) * (s • Y)‖ + ‖(1 + s • X) * RY s‖ + ‖RX s * expA (s • Y)‖ + ‖RXY s‖ := by
          linarith [norm_add_le ((s • X) * (s • Y)) ((1 + s • X) * RY s)]
  dsimp only [C]
  linarith

lemma trotter_uniform_bound (X Y : Alg H) (t : ℝ) :
    ∃ B ≥ 0, ∀ n : ℕ, (n : ℝ) ≥ max 1 |t| → ∀ k ≤ n,
      ‖(expA ((t / n) • X) * expA ((t / n) • Y)) ^ k - expA (((k : ℝ) * (t / n)) • (X + Y))‖ ≤
        B / n := by
  obtain ⟨C, hC0, hC⟩ := exists_trotter_step_bound X Y
  let B : ℝ := Real.exp (|t| * (‖X‖ + ‖Y‖)) * C * t ^ 2
  refine ⟨B, by positivity, fun n hn k hk => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := le_trans (le_max_left _ _) hn
  have hnt : |t| ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by linarith
  let s : ℝ := t / n
  have hs1 : |s| ≤ 1 := by
    rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]
    exact hnt
  let U : Alg H := expA (s • X) * expA (s • Y)
  let V : Alg H := expA (s • (X + Y))
  let M : ℝ := Real.exp (|s| * (‖X‖ + ‖Y‖))
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have hU : ‖U‖ ≤ M := by
    calc ‖U‖ ≤ ‖expA (s • X)‖ * ‖expA (s • Y)‖ := norm_mul_le _ _
      _ ≤ Real.exp ‖s • X‖ * Real.exp ‖s • Y‖ :=
          mul_le_mul (norm_expA_le _) (norm_expA_le _) (norm_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (|s| * (‖X‖ + ‖Y‖)) := by
          rw [← Real.exp_add, norm_smul, norm_smul, Real.norm_eq_abs]; ring_nf
  have hV : ‖V‖ ≤ M := by
    refine (norm_expA_le _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_add_le X Y) (abs_nonneg s)
  have hVk : V ^ k = expA (((k : ℝ) * s) • (X + Y)) := by
    dsimp only [V]
    rw [← expA_nsmul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [← hVk]
  have hMk : M ^ k ≤ Real.exp (|t| * (‖X‖ + ‖Y‖)) := by
    have hk_le : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
    have h1 : M ^ k = Real.exp ((k : ℝ) * (|s| * (‖X‖ + ‖Y‖))) := by
      dsimp only [M]; rw [← Real.exp_nat_mul]
    rw [h1]
    apply Real.exp_le_exp.mpr
    have : (k : ℝ) * |s| ≤ |t| := by
      dsimp only [s]
      rw [abs_div, abs_of_pos hn_pos, mul_div_assoc', div_le_iff₀ hn_pos]
      nlinarith [hk_le, abs_nonneg t]
    nlinarith [norm_nonneg X, norm_nonneg Y]
  have htel := norm_pow_sub_pow_le hM1 hU hV k
  have hUV : ‖U - V‖ ≤ C * s ^ 2 := hC s hs1
  have hk_le : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
  calc ‖U ^ k - V ^ k‖
      ≤ (k : ℝ) * M ^ k * ‖U - V‖ := htel
    _ ≤ (n : ℝ) * Real.exp (|t| * (‖X‖ + ‖Y‖)) * (C * s ^ 2) := by
        apply mul_le_mul
        · exact mul_le_mul hk_le hMk (pow_nonneg (by linarith) k) (by positivity)
        · exact hUV
        · exact norm_nonneg _
        · positivity
    _ = B / n := by
        dsimp only [B, s]
        field_simp [hn_pos.ne']

variable {G : Type*} [Group G] [TopologicalSpace G]

def lieAlgSet (φ : G →* unitary (Alg H)) (T : TrapData φ) : Set (Alg H) :=
  {X : Alg H | ∃ ε > 0, ∀ t : ℝ, |t| ≤ ε → expA (t • X) ∈ psi φ '' T.K}

lemma mem_lieAlg_trap {φ : G →* unitary (Alg H)} (T : TrapData φ) {X : Alg H}
    (hX : X ∈ lieAlgSet φ T) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ s : ℝ, |s| ≤ δ → ‖expA (s • X) - 1‖ < T.rW) :
    ∀ t : ℝ, |t| ≤ δ → expA (t • X) ∈ psi φ '' T.W := by
  obtain ⟨ε, hε_pos, hε⟩ := hX
  intro t ht
  obtain ⟨N, hN⟩ := exists_nat_gt (|t| / ε)
  have hN1 : 1 ≤ N + 1 := Nat.succ_pos N
  have hN_pos : (0 : ℝ) < (N + 1 : ℕ) := Nat.cast_pos.mpr hN1
  let s : ℝ := t / (N + 1 : ℕ)
  have hs_le_eps : |s| ≤ ε := by
    dsimp only [s]
    rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    have hlt : |t| < (N : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hN
    have : (N : ℝ) ≤ (N + 1 : ℕ) := by push_cast; linarith
    nlinarith
  have hs_le_delta : |s| ≤ δ := by
    dsimp only [s]
    rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    have h1 : (1 : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast hN1
    nlinarith
  obtain ⟨q, hqK, hq_eq⟩ := hε s hs_le_eps
  have hqW : q ∈ T.W := T.htrap q hqK (by rw [hq_eq]; exact hbound s hs_le_delta)
  have hpow : ∀ j ≤ N + 1, ‖psi φ (q ^ j) - 1‖ < T.rW := by
    intro j hj
    have hjs : |(j : ℝ) * s| ≤ δ := by
      rw [abs_mul, Nat.abs_cast]
      dsimp only [s]
      rw [abs_div, abs_of_pos hN_pos, mul_div_assoc', div_le_iff₀ hN_pos]
      have hjN : (j : ℝ) ≤ (N + 1 : ℕ) := Nat.cast_le.mpr hj
      nlinarith [abs_nonneg t]
    have hpsi_j : psi φ (q ^ j) = expA (((j : ℝ) * s) • X) := by
      rw [map_pow, hq_eq, ← expA_nsmul]
      congr 1
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rw [hpsi_j]
    exact hbound ((j : ℝ) * s) hjs
  have hqNW : q ^ (N + 1) ∈ T.W := T.trap_pow hqW hpow (N + 1) le_rfl
  refine ⟨q ^ (N + 1), hqNW, ?_⟩
  rw [map_pow, hq_eq, ← expA_nsmul]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  dsimp only [s]
  rw [mul_div_cancel₀ _ hN_pos.ne']

lemma zero_mem_lieAlgSet {φ : G →* unitary (Alg H)} (T : TrapData φ) :
    (0 : Alg H) ∈ lieAlgSet φ T := by
  refine ⟨1, one_pos, fun t _ => ?_⟩
  refine ⟨1, T.hW_sub T.hW_one, ?_⟩
  simp [expA, NormedSpace.exp_zero]

lemma smul_mem_lieAlgSet {φ : G →* unitary (Alg H)} (T : TrapData φ)
    (c : ℝ) {X : Alg H} (hX : X ∈ lieAlgSet φ T) :
    c • X ∈ lieAlgSet φ T := by
  by_cases hc : c = 0
  · subst hc; simpa using zero_mem_lieAlgSet T
  · obtain ⟨ε, hε_pos, hε⟩ := hX
    refine ⟨ε / |c|, div_pos hε_pos (abs_pos.mpr hc), fun t ht => ?_⟩
    rw [smul_smul]
    apply hε (t * c)
    rw [abs_mul]
    exact (le_div_iff₀ (abs_pos.mpr hc)).mp ht

lemma add_mem_lieAlgSet {φ : G →* unitary (Alg H)} (hφ : Continuous φ) (T : TrapData φ)
    {X Y : Alg H} (hX : X ∈ lieAlgSet φ T) (hY : Y ∈ lieAlgSet φ T) :
    X + Y ∈ lieAlgSet φ T := by
  obtain ⟨δ, hδ_pos, _, hδ⟩ := exists_exp_ball_into (H := H) (T.rW / 2) (half_pos T.hrW_pos)
  let M : ℝ := ‖X‖ + ‖Y‖ + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨δ / M, div_pos hδ_pos hM_pos, fun t ht => ?_⟩
  have htsub : ∀ s : ℝ, |s| ≤ |t| → ‖expA (s • (X + Y)) - 1‖ < T.rW / 2 := by
    intro s hs
    apply hδ
    rw [norm_smul, Real.norm_eq_abs]
    have hXY : ‖X + Y‖ ≤ M := (norm_add_le X Y).trans (by dsimp only [M]; linarith)
    have h1 : |s| * ‖X + Y‖ ≤ (δ / M) * M :=
      mul_le_mul (hs.trans ht) hXY (norm_nonneg _) (by positivity)
    rwa [div_mul_cancel₀ _ hM_pos.ne'] at h1
  obtain ⟨B, hB0, hB⟩ := trotter_uniform_bound X Y t
  have hX_trap : ∀ s : ℝ, |s| ≤ δ / M → expA (s • X) ∈ psi φ '' T.W := by
    apply mem_lieAlg_trap T hX (by positivity)
    intro s hs
    have h1 : ‖s • X‖ ≤ δ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hXM : ‖X‖ ≤ M := by dsimp only [M]; linarith [norm_nonneg Y]
      calc |s| * ‖X‖ ≤ (δ / M) * M := mul_le_mul hs hXM (norm_nonneg _) (by positivity)
        _ = δ := div_mul_cancel₀ _ hM_pos.ne'
    exact (hδ (s • X) h1).trans (half_lt_self T.hrW_pos)
  have hY_trap : ∀ s : ℝ, |s| ≤ δ / M → expA (s • Y) ∈ psi φ '' T.W := by
    apply mem_lieAlg_trap T hY (by positivity)
    intro s hs
    have h1 : ‖s • Y‖ ≤ δ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hYM : ‖Y‖ ≤ M := by dsimp only [M]; linarith [norm_nonneg X]
      calc |s| * ‖Y‖ ≤ (δ / M) * M := mul_le_mul hs hYM (norm_nonneg _) (by positivity)
        _ = δ := div_mul_cancel₀ _ hM_pos.ne'
    exact (hδ (s • Y) h1).trans (half_lt_self T.hrW_pos)
  have himg_closed : IsClosed (psi φ '' T.K) :=
    (T.hK_comp.image (psi_continuous φ hφ)).isClosed
  -- Show expA (t • (X + Y)) is the limit of (expA ((t/n) • X) * expA ((t/n) • Y))^n ∈ psi φ '' T.K
  have hseq : ∀ᶠ n : ℕ in atTop,
      (expA ((t / n) • X) * expA ((t / n) • Y)) ^ n ∈ psi φ '' T.K := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (max 1 (max |t| (2 * B / T.rW))) + 1)] with n hn
    have hn_gt : max 1 (max |t| (2 * B / T.rW)) < (n : ℝ) := by
      have h1 : max 1 (max |t| (2 * B / T.rW)) ≤ Nat.ceil (max 1 (max |t| (2 * B / T.rW))) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (max 1 (max |t| (2 * B / T.rW))) : ℝ) + 1 ≤ n := by exact_mod_cast hn
      linarith
    have hn1 : (1 : ℝ) ≤ n := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn_gt)
    have hnt : |t| ≤ n := le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hn_gt)
    have hnB : 2 * B / T.rW < n :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hn_gt
    have hn_pos : (0 : ℝ) < n := by linarith
    have hs_le : |t / n| ≤ δ / M := by
      rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
      nlinarith [div_nonneg hδ_pos.le hM_pos.le]
    obtain ⟨a, haW, ha_eq⟩ := hX_trap (t / n) hs_le
    obtain ⟨b, hbW, hb_eq⟩ := hY_trap (t / n) hs_le
    have hbound_k : ∀ k ≤ n, ‖psi φ ((a * b) ^ k) - 1‖ < T.rW := by
      intro k hk
      have hpsi_k : psi φ ((a * b) ^ k) = (expA ((t / n) • X) * expA ((t / n) • Y)) ^ k := by
        rw [map_pow, map_mul, ha_eq, hb_eq]
      rw [hpsi_k]
      have hkt : |(k : ℝ) * (t / n)| ≤ |t| := by
        rw [abs_mul, Nat.abs_cast, abs_div, abs_of_pos hn_pos, mul_div_assoc', div_le_iff₀ hn_pos]
        have hk_le : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
        nlinarith [hk_le, abs_nonneg t]
      have h1 := hB n (max_le hn1 hnt) k hk
      have h2 := htsub ((k : ℝ) * (t / n)) hkt
      have hBn : B / n < T.rW / 2 := by
        rw [div_lt_iff₀ hn_pos]
        have := (div_lt_iff₀ T.hrW_pos).mp hnB
        linarith
      calc ‖(expA ((t / n) • X) * expA ((t / n) • Y)) ^ k - 1‖
          ≤ ‖(expA ((t / n) • X) * expA ((t / n) • Y)) ^ k - expA (((k : ℝ) * (t / n)) • (X + Y))‖ +
            ‖expA (((k : ℝ) * (t / n)) • (X + Y)) - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < T.rW / 2 + T.rW / 2 := add_lt_add (lt_of_le_of_lt h1 hBn) h2
        _ = T.rW := add_halves T.rW
    have habn : (a * b) ^ n ∈ T.W := T.trap_mul_pow haW hbW hbound_k n le_rfl
    refine ⟨(a * b) ^ n, T.hW_sub habn, ?_⟩
    rw [map_pow, map_mul, ha_eq, hb_eq]
  have htend : Tendsto (fun n : ℕ => (expA ((t / n) • X) * expA ((t / n) • Y)) ^ n)
      atTop (𝓝 (expA (t • (X + Y)))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε_pos
    refine ⟨Nat.ceil (max 1 (max |t| (B / ε))) + 1, fun n hn => ?_⟩
    have hn_gt : max 1 (max |t| (B / ε)) < (n : ℝ) := by
      have h1 : max 1 (max |t| (B / ε)) ≤ Nat.ceil (max 1 (max |t| (B / ε))) := Nat.le_ceil _
      have h2 : (Nat.ceil (max 1 (max |t| (B / ε))) : ℝ) + 1 ≤ n := by exact_mod_cast hn
      linarith
    have hn1 : (1 : ℝ) ≤ n := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn_gt)
    have hnt : |t| ≤ n := le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hn_gt)
    have hnB : B / ε < n := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hn_gt
    have hn_pos : (0 : ℝ) < n := by linarith
    have h1 := hB n (max_le hn1 hnt) n le_rfl
    rw [mul_div_cancel₀ _ hn_pos.ne'] at h1
    rw [dist_eq_norm]
    calc ‖(expA ((t / n) • X) * expA ((t / n) • Y)) ^ n - expA (t • (X + Y))‖
        ≤ B / n := h1
      _ < ε := by
        rw [div_lt_iff₀ hn_pos]
        have := (div_lt_iff₀ hε_pos).mp hnB
        linarith
  exact himg_closed.mem_of_tendsto htend hseq

def lieAlg (φ : G →* unitary (Alg H)) (hφ : Continuous φ) (T : TrapData φ) :
    Submodule ℝ (Alg H) where
  carrier := lieAlgSet φ T
  zero_mem' := zero_mem_lieAlgSet T
  add_mem' := fun hX hY => add_mem_lieAlgSet hφ T hX hY
  smul_mem' := fun c _ hX => smul_mem_lieAlgSet T c hX

lemma isClosed_lieAlg (φ : G →* unitary (Alg H)) (hφ : Continuous φ) (T : TrapData φ) :
    IsClosed (lieAlg φ hφ T : Set (Alg H)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u X hu hlim
  obtain ⟨δ, hδ_pos, _, hδ⟩ := exists_exp_ball_into (H := H) T.rW T.hrW_pos
  have himg_closed : IsClosed (psi φ '' T.K) :=
    (T.hK_comp.image (psi_continuous φ hφ)).isClosed
  let M : ℝ := ‖X‖ + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨δ / M, div_pos hδ_pos hM_pos, fun t ht => ?_⟩
  have hnorm_ev : ∀ᶠ n in atTop, ‖u n‖ ≤ M := by
    have h1 : Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖X‖) := hlim.norm
    exact (h1.eventually (gt_mem_nhds (by dsimp only [M]; linarith))).mono fun _ h => le_of_lt h
  have hmem_ev : ∀ᶠ n in atTop, expA (t • u n) ∈ psi φ '' T.K := by
    filter_upwards [hnorm_ev] with n hnu
    have hW := mem_lieAlg_trap T (hu n) (div_nonneg hδ_pos.le hM_pos.le) (fun s hs => by
      apply hδ
      rw [norm_smul, Real.norm_eq_abs]
      calc |s| * ‖u n‖ ≤ (δ / M) * M := mul_le_mul hs hnu (norm_nonneg _) (by positivity)
        _ = δ := div_mul_cancel₀ _ hM_pos.ne') t ht
    exact image_mono T.hW_sub hW
  have htend : Tendsto (fun n => expA (t • u n)) atTop (𝓝 (expA (t • X))) :=
    ((contDiff_expA (H := H)).continuous.tendsto _).comp (hlim.const_smul t)
  exact himg_closed.mem_of_tendsto htend hmem_ev

lemma finiteDimensional_lieAlg (φ : G →* unitary (Alg H)) (hφ : Continuous φ) (T : TrapData φ) :
    FiniteDimensional ℝ (lieAlg φ hφ T) := by
  obtain ⟨rLog, hrLog_pos, hrLog_sub, _⟩ := exists_opLog_ball (H := H)
  let r' : ℝ := min (T.rW / 2) (rLog / 2)
  have hr'_pos : 0 < r' := lt_min (half_pos T.hrW_pos) (half_pos hrLog_pos)
  obtain ⟨δ, hδ_pos, hδ_src, hδ_ball⟩ := exists_exp_ball_into (H := H) r' hr'_pos
  have hK_sub : (psi φ '' T.K) ∩ Metric.closedBall (1 : Alg H) r' ⊆ (expHomeo H).target := by
    intro u hu
    apply hrLog_sub
    rw [Metric.mem_ball]
    have h1 : dist u 1 ≤ r' := Metric.mem_closedBall.mp hu.2
    have h2 : r' < rLog := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrLog_pos)
    linarith
  have hKA_comp : IsCompact ((psi φ '' T.K) ∩ Metric.closedBall (1 : Alg H) r') :=
    (T.hK_comp.image (psi_continuous φ hφ)).inter_right isClosed_closedBall
  have hopLog_cont : ContinuousOn (opLog (H := H))
      ((psi φ '' T.K) ∩ Metric.closedBall (1 : Alg H) r') :=
    (expHomeo H).continuousOn_symm.mono hK_sub
  have himg_comp : IsCompact (opLog '' ((psi φ '' T.K) ∩ Metric.closedBall (1 : Alg H) r')) :=
    hKA_comp.image_of_continuousOn hopLog_cont
  -- Show closedBall (0 : lieAlg) δ is compact
  have hsub : Subtype.val '' Metric.closedBall (0 : lieAlg φ hφ T) δ ⊆
      opLog '' ((psi φ '' T.K) ∩ Metric.closedBall (1 : Alg H) r') := by
    rintro _ ⟨X, hX, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hX
    have hX_norm : ‖(X : Alg H)‖ ≤ δ := hX
    have hX_src : (X : Alg H) ∈ (expHomeo H).source :=
      hδ_src (by rw [Metric.mem_closedBall, dist_zero_right]; exact hX_norm)
    have hexp_mem : expA (X : Alg H) ∈ psi φ '' T.K := by
      have hW := mem_lieAlg_trap T X.2 zero_le_one (fun s hs => by
        have hsn : ‖s • (X : Alg H)‖ ≤ δ := by
          rw [norm_smul, Real.norm_eq_abs]
          nlinarith [norm_nonneg (X : Alg H)]
        exact (hδ_ball _ hsn).trans_le (le_trans (min_le_left _ _) (half_le_self T.hrW_pos.le)))
        1 (by simp)
      rw [one_smul] at hW
      exact image_mono T.hW_sub hW
    have hexp_ball : expA (X : Alg H) ∈ Metric.closedBall (1 : Alg H) r' := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hδ_ball _ hX_norm).le
    exact ⟨expA (X : Alg H), ⟨hexp_mem, hexp_ball⟩, opLog_expA hX_src⟩
  have hcl_img : IsClosed (Subtype.val '' Metric.closedBall (0 : lieAlg φ hφ T) δ) := by
    have heq : Subtype.val '' Metric.closedBall (0 : lieAlg φ hφ T) δ =
        (lieAlg φ hφ T : Set (Alg H)) ∩ Metric.closedBall (0 : Alg H) δ := by
      ext y
      constructor
      · rintro ⟨⟨x, hx⟩, hxball, rfl⟩
        exact ⟨hx, hxball⟩
      · rintro ⟨hy, hyball⟩
        exact ⟨⟨y, hy⟩, hyball, rfl⟩
    rw [heq]
    exact (isClosed_lieAlg φ hφ T).inter isClosed_closedBall
  have hball_img_comp : IsCompact (Subtype.val '' Metric.closedBall (0 : lieAlg φ hφ T) δ) :=
    himg_comp.of_isClosed_subset hcl_img hsub
  have hball_comp : IsCompact (Metric.closedBall (0 : lieAlg φ hφ T) δ) :=
    (Topology.IsInducing.subtypeVal.isCompact_iff).mpr hball_img_comp
  exact FiniteDimensional.of_isCompact_closedBall ℝ hδ_pos hball_comp

lemma exists_proj_lieAlg (φ : G →* unitary (Alg H)) (hφ : Continuous φ) (T : TrapData φ) :
    ∃ P : Alg H →L[ℝ] lieAlg φ hφ T, ∀ X : lieAlg φ hφ T, P (X : Alg H) = X := by
  have : FiniteDimensional ℝ (lieAlg φ hφ T) := finiteDimensional_lieAlg φ hφ T
  let b := Module.finBasis ℝ (lieAlg φ hφ T)
  have hext : ∀ i, ∃ f : StrongDual ℝ (Alg H), ∀ X : lieAlg φ hφ T, f X = b.coord i X := by
    intro i
    let fi : StrongDual ℝ (lieAlg φ hφ T) :=
      (b.coord i).toContinuousLinearMap
    obtain ⟨f, hf, _⟩ := exists_extension_norm_eq (lieAlg φ hφ T) fi
    exact ⟨f, hf⟩
  choose f hf using hext
  refine ⟨∑ i, (f i).smulRight (b i), fun X => ?_⟩
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, hf]
  exact b.sum_repr X

end Step4

/-! ### Step 5: Banach IFT on `(X, Y) ↦ exp X * exp Y` and scaling-compactness -/

section AbstractMulIFT

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

lemma hasStrictFDerivAt_exp_mul_exp (𝔤 : Submodule ℝ A) [FiniteDimensional ℝ 𝔤]
    (P : A →L[ℝ] 𝔤) (hP : ∀ X : 𝔤, P (X : A) = X) :
    let M : Submodule ℝ A := LinearMap.ker P.toLinearMap
    ∃ (eSum : (𝔤 × M) ≃L[ℝ] A),
      (∀ p : 𝔤 × M, eSum p = (p.1 : A) + (p.2 : A)) ∧
      HasStrictFDerivAt (fun p : 𝔤 × M => NormedSpace.exp (p.1 : A) * NormedSpace.exp (p.2 : A))
        (eSum : (𝔤 × M) →L[ℝ] A) ((0 : 𝔤), (0 : M)) := by
  intro M
  let eSumLin : (𝔤 × M) ≃ₗ[ℝ] A :=
    { toFun := fun p => (p.1 : A) + (p.2 : A)
      map_add' := fun p q => by simp [add_assoc, add_left_comm]
      map_smul' := fun c p => by simp [smul_add]
      invFun := fun Z => (P Z, ⟨Z - (P Z : A), by
        change P (Z - (P Z : A)) = 0
        rw [map_sub, hP, sub_self]⟩)
      left_inv := fun ⟨X, Y⟩ => by
        refine Prod.ext ?_ (Subtype.ext ?_)
        · change P ((X : A) + (Y : A)) = X
          rw [map_add, hP, show P (Y : A) = 0 from Y.2, add_zero]
        · change ((X : A) + (Y : A)) - (P ((X : A) + (Y : A)) : A) = (Y : A)
          rw [map_add, hP, show P (Y : A) = 0 from Y.2, add_zero, add_sub_cancel_left]
      right_inv := fun Z => by
        change (P Z : A) + (Z - (P Z : A)) = Z
        abel }
  let eSum : (𝔤 × M) ≃L[ℝ] A :=
    { toLinearEquiv := eSumLin
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)
      continuous_invFun :=
        P.continuous.prodMk ((continuous_id.sub (continuous_subtype_val.comp P.continuous)).subtype_mk _) }
  refine ⟨eSum, fun _ => rfl, ?_⟩
  have hexp0 : HasStrictFDerivAt (NormedSpace.exp : A → A) (1 : A →L[ℝ] A) 0 :=
    hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)
  let π₁ : (𝔤 × M) →L[ℝ] A := 𝔤.subtypeL.comp (ContinuousLinearMap.fst ℝ 𝔤 M)
  let π₂ : (𝔤 × M) →L[ℝ] A := M.subtypeL.comp (ContinuousLinearMap.snd ℝ 𝔤 M)
  have hf₁ :=
    (show HasStrictFDerivAt (NormedSpace.exp : A → A) (1 : A →L[ℝ] A) (π₁ ((0 : 𝔤), (0 : M))) by
      simpa [π₁] using hexp0).comp ((0 : 𝔤), (0 : M)) (π₁.hasStrictFDerivAt (x := ((0 : 𝔤), (0 : M))))
  have hf₂ :=
    (show HasStrictFDerivAt (NormedSpace.exp : A → A) (1 : A →L[ℝ] A) (π₂ ((0 : 𝔤), (0 : M))) by
      simpa [π₂] using hexp0).comp ((0 : 𝔤), (0 : M)) (π₂.hasStrictFDerivAt (x := ((0 : 𝔤), (0 : M))))
  have hmul := (ContinuousLinearMap.mul ℝ A).hasStrictFDerivAt_of_bilinear hf₁ hf₂
  have hderiv :
      (((ContinuousLinearMap.precompR (𝔤 × M) (ContinuousLinearMap.mul ℝ A))
        (NormedSpace.exp (π₁ ((0 : 𝔤), (0 : M))))) ((1 : A →L[ℝ] A).comp π₂) +
      ((ContinuousLinearMap.precompL (𝔤 × M) (ContinuousLinearMap.mul ℝ A))
        ((1 : A →L[ℝ] A).comp π₁)) (NormedSpace.exp (π₂ ((0 : 𝔤), (0 : M))))) =
      (eSum : (𝔤 × M) →L[ℝ] A) := by
    apply ContinuousLinearMap.ext
    rintro ⟨X, Y⟩
    simp [eSum, eSumLin, π₁, π₂, NormedSpace.exp_zero, add_comm]
  rw [hderiv] at hmul
  exact hmul

noncomputable def mulExpHomeo (𝔤 : Submodule ℝ A) [FiniteDimensional ℝ 𝔤]
    (P : A →L[ℝ] 𝔤) (hP : ∀ X : 𝔤, P (X : A) = X) :
    OpenPartialHomeomorph (𝔤 × LinearMap.ker P.toLinearMap) A := by
  have hM_closed : IsClosed (LinearMap.ker P.toLinearMap : Set A) :=
    isClosed_singleton.preimage P.continuous
  have : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  have : CompleteSpace (LinearMap.ker P.toLinearMap) := hM_closed.completeSpace_coe
  have h := hasStrictFDerivAt_exp_mul_exp 𝔤 P hP
  exact (Classical.choose_spec h).2.toOpenPartialHomeomorph _

lemma mulExpHomeo_apply (𝔤 : Submodule ℝ A) [FiniteDimensional ℝ 𝔤]
    (P : A →L[ℝ] 𝔤) (hP : ∀ X : 𝔤, P (X : A) = X)
    (p : 𝔤 × LinearMap.ker P.toLinearMap) :
    mulExpHomeo 𝔤 P hP p = NormedSpace.exp (p.1 : A) * NormedSpace.exp (p.2 : A) := rfl

lemma zero_mem_mulExpHomeo_source (𝔤 : Submodule ℝ A) [FiniteDimensional ℝ 𝔤]
    (P : A →L[ℝ] 𝔤) (hP : ∀ X : 𝔤, P (X : A) = X) :
    ((0 : 𝔤), (0 : LinearMap.ker P.toLinearMap)) ∈ (mulExpHomeo 𝔤 P hP).source := by
  unfold mulExpHomeo
  exact HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _

lemma one_mem_mulExpHomeo_target (𝔤 : Submodule ℝ A) [FiniteDimensional ℝ 𝔤]
    (P : A →L[ℝ] 𝔤) (hP : ∀ X : 𝔤, P (X : A) = X) :
    (1 : A) ∈ (mulExpHomeo 𝔤 P hP).target := by
  have h : mulExpHomeo 𝔤 P hP ((0 : 𝔤), (0 : LinearMap.ker P.toLinearMap)) ∈
      (mulExpHomeo 𝔤 P hP).target :=
    (mulExpHomeo 𝔤 P hP).map_source (zero_mem_mulExpHomeo_source 𝔤 P hP)
  simpa [mulExpHomeo_apply, NormedSpace.exp_zero] using h

end AbstractMulIFT

section Step5

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma expA_neg_mul_self (X : Alg H) : expA (-X) * expA X = 1 := by
  rw [← expA_add_of_commute (Commute.refl X).neg_left, neg_add_cancel, expA, NormedSpace.exp_zero]

lemma expA_mul_neg_self (X : Alg H) : expA X * expA (-X) = 1 := by
  rw [← expA_add_of_commute (Commute.refl X).neg_right, add_neg_cancel, expA, NormedSpace.exp_zero]

lemma exists_exp_lieAlg_mem_nhds_one
    (φ : G →* unitary (Alg H)) (hφ : Continuous φ) (T : TrapData φ)
    (P : Alg H →L[ℝ] lieAlg φ hφ T) (hP : ∀ X : lieAlg φ hφ T, P (X : Alg H) = X) :
    ∃ rLog > 0, ∃ δ > 0,
      Metric.ball (1 : Alg H) rLog ⊆ (expHomeo H).target ∧
      (∀ u ∈ Metric.ball (1 : Alg H) rLog, ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) (opLog (H := H)) u) ∧
      Metric.closedBall (0 : Alg H) δ ⊆ (expHomeo H).source ∧
      (∀ X : Alg H, ‖X‖ ≤ δ → ‖expA X - 1‖ < min (T.rW / 2) (rLog / 2)) ∧
      {q ∈ T.W | ∃ X : lieAlg φ hφ T, ‖X‖ < δ ∧ psi φ q = expA (X : Alg H)} ∈
        𝓝 (1 : G ⧸ φ.ker) := by
  have : FiniteDimensional ℝ (lieAlg φ hφ T) := finiteDimensional_lieAlg φ hφ T
  let 𝔤 := lieAlg φ hφ T
  let M : Submodule ℝ (Alg H) := LinearMap.ker P.toLinearMap
  have hM_closed : IsClosed (M : Set (Alg H)) :=
    isClosed_singleton.preimage P.continuous
  let ΦHomeo : OpenPartialHomeomorph (𝔤 × M) (Alg H) := mulExpHomeo 𝔤 P hP
  have h0_src : ((0 : 𝔤), (0 : M)) ∈ ΦHomeo.source := zero_mem_mulExpHomeo_source 𝔤 P hP
  have h1_tgt : (1 : Alg H) ∈ ΦHomeo.target := one_mem_mulExpHomeo_target 𝔤 P hP
  have hΦ_symm_1 : ΦHomeo.symm 1 = ((0 : 𝔤), (0 : M)) := by
    have h00 : ΦHomeo ((0 : 𝔤), (0 : M)) = 1 := by
      dsimp only [ΦHomeo]
      rw [mulExpHomeo_apply]
      simp [NormedSpace.exp_zero]
    have h := ΦHomeo.left_inv h0_src
    rwa [h00] at h
  -- Choose rLog and δ₁
  obtain ⟨rLog, hrLog_pos, hrLog_sub, hrLog_diff⟩ := exists_opLog_ball (H := H)
  let r' : ℝ := min (T.rW / 2) (rLog / 2)
  have hr'_pos : 0 < r' := lt_min (half_pos T.hrW_pos) (half_pos hrLog_pos)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_src, hδ₁_ball⟩ := exists_exp_ball_into (H := H) r' hr'_pos
  refine ⟨rLog, hrLog_pos, δ₁, hδ₁_pos, hrLog_sub, hrLog_diff, hδ₁_src, hδ₁_ball, ?_⟩
  -- Prove S := {q ∈ T.W | ∃ X : 𝔤, ‖X‖ < δ₁ ∧ psi φ q = expA X} ∈ 𝓝 1 by contradiction
  let S : Set (G ⧸ φ.ker) :=
    {q ∈ T.W | ∃ X : 𝔤, ‖X‖ < δ₁ ∧ psi φ q = expA (X : Alg H)}
  by_contra hS_not_nhds
  -- Extract a sequence q n ∈ T.W \ S with ‖psi φ (q n) - 1‖ < 1 / (n + 1)
  have hex_q : ∀ n : ℕ, ∃ q ∈ T.W, ‖psi φ q - 1‖ < 1 / ((n : ℝ) + 1) ∧ q ∉ S := by
    intro n
    let U : Set (G ⧸ φ.ker) :=
      T.W ∩ (psi φ ⁻¹' Metric.ball (1 : Alg H) (1 / ((n : ℝ) + 1)))
    have hU_open : IsOpen U :=
      T.hW_open.inter (Metric.isOpen_ball.preimage (psi_continuous φ hφ))
    have hU_one : (1 : G ⧸ φ.ker) ∈ U := by
      refine ⟨T.hW_one, ?_⟩
      rw [mem_preimage, map_one, Metric.mem_ball, dist_self]
      positivity
    have hnot_sub : ¬ (U ⊆ S) := fun hsub => hS_not_nhds (mem_of_superset (hU_open.mem_nhds hU_one) hsub)
    rw [not_subset] at hnot_sub
    obtain ⟨q, ⟨hqW, hqball⟩, hqS⟩ := hnot_sub
    rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at hqball
    exact ⟨q, hqW, hqball, hqS⟩
  choose q hqW hqdist hqnotS using hex_q
  have hpsi_q_lim : Tendsto (fun n => psi φ (q n)) atTop (𝓝 (1 : Alg H)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 : 1 / ((n : ℝ) + 1) < η := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 : 1 < (N : ℝ) * η := (div_lt_iff₀ hη).mp hN
      have h3 : (N : ℝ) ≤ (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith
      nlinarith
    exact (hqdist n).trans h1
  have hq_lim : Tendsto q atTop (𝓝 (1 : G ⧸ φ.ker)) :=
    T.tendsto_of_psi_tendsto hφ (Eventually.of_forall fun n => T.hW_sub (hqW n))
      (T.hW_sub T.hW_one) (by simpa using hpsi_q_lim)
  -- Apply ΦHomeo.symm to psi φ (q n)
  let X : ℕ → 𝔤 := fun n => (ΦHomeo.symm (psi φ (q n))).1
  let Y : ℕ → M := fun n => (ΦHomeo.symm (psi φ (q n))).2
  have hXY_lim : Tendsto (fun n => ΦHomeo.symm (psi φ (q n))) atTop (𝓝 ((0 : 𝔤), (0 : M))) := by
    rw [← hΦ_symm_1]
    exact (ΦHomeo.continuousAt_symm h1_tgt).tendsto.comp hpsi_q_lim
  have hX_lim : Tendsto X atTop (𝓝 (0 : 𝔤)) := continuous_fst.continuousAt.tendsto.comp hXY_lim
  have hY_lim : Tendsto Y atTop (𝓝 (0 : M)) := continuous_snd.continuousAt.tendsto.comp hXY_lim
  have hpsi_tgt : ∀ᶠ n in atTop, psi φ (q n) ∈ ΦHomeo.target :=
    hpsi_q_lim.eventually (ΦHomeo.open_target.mem_nhds h1_tgt)
  have hX_small : ∀ᶠ n in atTop, ‖X n‖ < δ₁ := by
    have h1 : Tendsto (fun n => ‖X n‖) atTop (𝓝 0) := by simpa using hX_lim.norm
    exact h1.eventually (gt_mem_nhds hδ₁_pos)
  -- Helper: for any X₀ : 𝔤 with ‖X₀‖ ≤ δ₁, expA X₀ ∈ psi φ '' T.W
  have hexp_𝔤 : ∀ X₀ : 𝔤, ‖X₀‖ ≤ δ₁ → ∃ g ∈ T.W, psi φ g = expA (X₀ : Alg H) := by
    intro X₀ hX₀
    have hW := mem_lieAlg_trap T X₀.2 zero_le_one (fun s hs => by
      have hsn : ‖s • (X₀ : Alg H)‖ ≤ δ₁ := by
        rw [norm_smul, Real.norm_eq_abs]
        have : ‖(X₀ : Alg H)‖ ≤ δ₁ := hX₀
        nlinarith [norm_nonneg (X₀ : Alg H)]
      exact (hδ₁_ball _ hsn).trans_le (le_trans (min_le_left _ _) (half_le_self T.hrW_pos.le)))
      1 (by simp)
    rw [one_smul] at hW
    exact hW
  -- Choose g n ∈ T.W with psi φ (g n) = expA (X n) when ‖X n‖ ≤ δ₁ (else 1)
  have hex_g : ∀ n : ℕ, ∃ g ∈ T.W, ‖X n‖ ≤ δ₁ → psi φ g = expA (X n : Alg H) := by
    intro n
    by_cases h : ‖X n‖ ≤ δ₁
    · obtain ⟨g, hgW, hg_eq⟩ := hexp_𝔤 (X n) h
      exact ⟨g, hgW, fun _ => hg_eq⟩
    · exact ⟨1, T.hW_one, fun h' => (h h').elim⟩
  choose g hgW hg_eq using hex_g
  have hg_lim : Tendsto g atTop (𝓝 (1 : G ⧸ φ.ker)) := by
    apply T.tendsto_of_psi_tendsto hφ (Eventually.of_forall fun n => T.hW_sub (hgW n))
      (T.hW_sub T.hW_one)
    have hexpX_lim : Tendsto (fun n => expA (X n : Alg H)) atTop (𝓝 (1 : Alg H)) := by
      have h1 : Tendsto (fun n => (X n : Alg H)) atTop (𝓝 (0 : Alg H)) :=
        continuous_subtype_val.continuousAt.tendsto.comp hX_lim
      have h2 : Tendsto (fun n => expA (X n : Alg H)) atTop (𝓝 (expA (0 : Alg H))) :=
        ((contDiff_expA (H := H)).continuous.tendsto 0).comp h1
      rwa [show expA (0 : Alg H) = 1 by simp [expA, NormedSpace.exp_zero]] at h2
    rw [map_one]
    refine hexpX_lim.congr' ?_
    filter_upwards [hX_small] with n hn
    exact (hg_eq n hn.le).symm
  -- Define q' n := (g n)⁻¹ * q n
  let q' : ℕ → G ⧸ φ.ker := fun n => (g n)⁻¹ * q n
  have hq'_lim : Tendsto q' atTop (𝓝 (1 : G ⧸ φ.ker)) := by
    simpa using (hg_lim.inv).mul hq_lim
  have hq'_W : ∀ᶠ n in atTop, q' n ∈ T.W :=
    hq'_lim.eventually (T.hW_open.mem_nhds T.hW_one)
  have hq'_psi : ∀ᶠ n in atTop, psi φ (q' n) = expA (Y n : Alg H) := by
    filter_upwards [hpsi_tgt, hX_small] with n htgt hXs
    have hfac : psi φ (q n) = expA (X n : Alg H) * expA (Y n : Alg H) :=
      (ΦHomeo.right_inv htgt).symm
    have hgn : psi φ (g n) = expA (X n : Alg H) := hg_eq n hXs.le
    dsimp only [q']
    rw [map_mul, hfac, ← hgn, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hY_ne : ∀ᶠ n in atTop, Y n ≠ 0 := by
    filter_upwards [hpsi_tgt, hX_small] with n htgt hXs
    intro hY0
    have hfac : psi φ (q n) = expA (X n : Alg H) * expA (Y n : Alg H) :=
      (ΦHomeo.right_inv htgt).symm
    rw [hY0] at hfac
    have hqeq : psi φ (q n) = expA (X n : Alg H) := by
      simpa [expA, NormedSpace.exp_zero] using hfac
    exact hqnotS n ⟨hqW n, X n, hXs, hqeq⟩
  -- Scaling with ε := δ₁ / 2
  let ε : ℝ := δ₁ / 2
  have hε_pos : 0 < ε := half_pos hδ₁_pos
  have hY_small : ∀ᶠ n in atTop, ‖(Y n : Alg H)‖ < ε := by
    have h1 : Tendsto (fun n => ‖(Y n : Alg H)‖) atTop (𝓝 0) := by
      simpa using (continuous_subtype_val.continuousAt.tendsto.comp hY_lim).norm
    exact h1.eventually (gt_mem_nhds hε_pos)
  let m : ℕ → ℕ := fun n => Nat.floor (ε / ‖(Y n : Alg H)‖)
  -- Eventual properties of m n
  have hm_ev : ∀ᶠ n in atTop,
      q' n ∈ T.W ∧ psi φ (q' n) = expA (Y n : Alg H) ∧
      0 < ‖(Y n : Alg H)‖ ∧ ‖(Y n : Alg H)‖ < ε ∧
      1 ≤ m n ∧ (m n : ℝ) * ‖(Y n : Alg H)‖ ≤ ε ∧
      ε - ‖(Y n : Alg H)‖ < (m n : ℝ) * ‖(Y n : Alg H)‖ := by
    filter_upwards [hq'_W, hq'_psi, hY_ne, hY_small] with n hW hpsi hne hsm
    have hpos : 0 < ‖(Y n : Alg H)‖ := norm_pos_iff.mpr (by
      intro h0; exact hne (Subtype.ext h0))
    have hge1 : 1 ≤ ε / ‖(Y n : Alg H)‖ := (one_le_div hpos).mpr hsm.le
    have hm1 : 1 ≤ m n := Nat.le_floor (by exact_mod_cast hge1)
    have hm_le : (m n : ℝ) * ‖(Y n : Alg H)‖ ≤ ε := by
      have := Nat.floor_le (div_nonneg hε_pos.le hpos.le)
      exact (le_div_iff₀ hpos).mp this
    have hm_gt : ε - ‖(Y n : Alg H)‖ < (m n : ℝ) * ‖(Y n : Alg H)‖ := by
      have := Nat.lt_floor_add_one (ε / ‖(Y n : Alg H)‖)
      have h1 : ε < ((m n : ℝ) + 1) * ‖(Y n : Alg H)‖ := (div_lt_iff₀ hpos).mp this
      linarith
    exact ⟨hW, hpsi, hpos, hsm, hm1, hm_le, hm_gt⟩
  -- For eventually all n, expA ((m n : ℝ) • Y n) ∈ psi φ '' T.K ∩ closedBall 1 r'
  have hmem_comp : ∀ᶠ n in atTop,
      expA ((m n : ℝ) • (Y n : Alg H)) ∈ (psi φ '' T.K) ∩ Metric.closedBall (1 : Alg H) r' := by
    filter_upwards [hm_ev] with n ⟨hW, hpsi, _, _, _, hm_le, _⟩
    have hpow_bound : ∀ k ≤ m n, ‖psi φ ((q' n) ^ k) - 1‖ < T.rW := by
      intro k hk
      have hpsi_k : psi φ ((q' n) ^ k) = expA ((k : ℝ) • (Y n : Alg H)) := by
        rw [map_pow, hpsi, ← expA_nsmul]
        congr 1; rw [Nat.cast_smul_eq_nsmul]
      rw [hpsi_k]
      have hkn : ‖(k : ℝ) • (Y n : Alg H)‖ ≤ δ₁ := by
        rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast]
        have hk_le : (k : ℝ) ≤ m n := Nat.cast_le.mpr hk
        have : (k : ℝ) * ‖(Y n : Alg H)‖ ≤ (m n : ℝ) * ‖(Y n : Alg H)‖ :=
          mul_le_mul_of_nonneg_right hk_le (norm_nonneg _)
        dsimp only [ε] at hm_le
        linarith
      exact (hδ₁_ball _ hkn).trans_le (le_trans (min_le_left _ _) (half_le_self T.hrW_pos.le))
    have hqmW : (q' n) ^ (m n) ∈ T.W := T.trap_pow hW hpow_bound (m n) le_rfl
    have hpsi_m : psi φ ((q' n) ^ (m n)) = expA ((m n : ℝ) • (Y n : Alg H)) := by
      rw [map_pow, hpsi, ← expA_nsmul]
      congr 1; rw [Nat.cast_smul_eq_nsmul]
    refine ⟨⟨(q' n) ^ (m n), T.hW_sub hqmW, hpsi_m⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hmn : ‖(m n : ℝ) • (Y n : Alg H)‖ ≤ δ₁ := by
      rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast]
      dsimp only [ε] at hm_le; linarith
    exact (hδ₁_ball _ hmn).le
  -- Extract a convergent subsequence from the compact set (psi φ '' T.K) ∩ closedBall 1 r'
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hm_ev.and hmem_comp)
  have hKA_comp : IsCompact ((psi φ '' T.K) ∩ Metric.closedBall (1 : Alg H) r') :=
    (T.hK_comp.image (psi_continuous φ hφ)).inter_right isClosed_closedBall
  have hseq_in : ∀ k : ℕ,
      expA ((m (k + N₀) : ℝ) • (Y (k + N₀) : Alg H)) ∈
        (psi φ '' T.K) ∩ Metric.closedBall (1 : Alg H) r' :=
    fun k => (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2
  obtain ⟨uStar, huStar_mem, σ₀, hσ₀_mono, huStar_lim⟩ :=
    hKA_comp.tendsto_subseq hseq_in
  let σ : ℕ → ℕ := fun k => σ₀ k + N₀
  have hσ_tend : Tendsto σ atTop atTop :=
    (tendsto_add_atTop_nat N₀).comp hσ₀_mono.tendsto_atTop
  -- Apply opLog to get (m (σ k) : ℝ) • Y (σ k) → YStar := opLog uStar
  have huStar_tgt : uStar ∈ (expHomeo H).target := by
    apply hrLog_sub
    rw [Metric.mem_ball]
    have h1 : dist uStar 1 ≤ r' := Metric.mem_closedBall.mp huStar_mem.2
    have h2 : r' < rLog := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrLog_pos)
    linarith
  let YStar : Alg H := opLog uStar
  have hYStar_lim : Tendsto (fun k => (m (σ k) : ℝ) • (Y (σ k) : Alg H)) atTop (𝓝 YStar) := by
    have h1 : Tendsto (fun k => opLog (expA ((m (σ k) : ℝ) • (Y (σ k) : Alg H)))) atTop (𝓝 YStar) :=
      ((expHomeo H).continuousAt_symm huStar_tgt).tendsto.comp huStar_lim
    refine h1.congr fun k => ?_
    have hmk : ‖(m (σ k) : ℝ) • (Y (σ k) : Alg H)‖ ≤ δ₁ := by
      rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast]
      have hle := (hN₀ (σ k) (Nat.le_add_left N₀ (σ₀ k))).1.2.2.2.2.2.1
      dsimp only [ε] at hle; linarith
    exact opLog_expA (hδ₁_src (by rw [Metric.mem_closedBall, dist_zero_right]; exact hmk))
  -- Property 1: YStar ∈ M
  have hYStar_M : YStar ∈ M := by
    refine hM_closed.mem_of_tendsto hYStar_lim (Eventually.of_forall fun k => ?_)
    exact M.smul_mem (m (σ k) : ℝ) (Y (σ k)).2
  -- Property 2: ‖YStar‖ = ε
  have hYStar_norm : ‖YStar‖ = ε := by
    have hnorm_lim : Tendsto (fun k => ‖(m (σ k) : ℝ) • (Y (σ k) : Alg H)‖) atTop (𝓝 ‖YStar‖) :=
      hYStar_lim.norm
    have hnorm_eps : Tendsto (fun k => ‖(m (σ k) : ℝ) • (Y (σ k) : Alg H)‖) atTop (𝓝 ε) := by
      have hY0 : Tendsto (fun k => ‖(Y (σ k) : Alg H)‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => ‖(Y n : Alg H)‖) atTop (𝓝 0) := by
          simpa using (continuous_subtype_val.continuousAt.tendsto.comp hY_lim).norm
        exact h1.comp hσ_tend
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub hY0) tendsto_const_nhds (fun k => ?_) (fun k => ?_)
      · rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast]
        exact (hN₀ (σ k) (Nat.le_add_left N₀ (σ₀ k))).1.2.2.2.2.2.2.le
      · rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast]
        exact (hN₀ (σ k) (Nat.le_add_left N₀ (σ₀ k))).1.2.2.2.2.2.1
    exact tendsto_nhds_unique hnorm_lim hnorm_eps
  -- Property 3: YStar ∈ 𝔤 (for every |t| ≤ 1, expA (t • YStar) ∈ psi φ '' T.K)
  have hYStar_𝔤 : YStar ∈ (𝔤 : Set (Alg H)) := by
    refine ⟨1, one_pos, fun t ht => ?_⟩
    have himg_closed : IsClosed (psi φ '' T.K) :=
      (T.hK_comp.image (psi_continuous φ hφ)).isClosed
    have habs_le : |t| ≤ 1 := ht
    -- Define j k := Nat.floor (|t| * m (σ k)) ≤ m (σ k)
    let j : ℕ → ℕ := fun k => Nat.floor (|t| * (m (σ k) : ℝ))
    have hj_le : ∀ k, j k ≤ m (σ k) := fun k => by
      apply Nat.floor_le_of_le
      nlinarith [abs_nonneg t, (Nat.cast_nonneg (m (σ k)) : (0 : ℝ) ≤ m (σ k))]
    have hj_lim : Tendsto (fun k => (j k : ℝ) • (Y (σ k) : Alg H)) atTop (𝓝 (|t| • YStar)) := by
      have hdiff_lim : Tendsto (fun k => (j k : ℝ) • (Y (σ k) : Alg H) -
          |t| • ((m (σ k) : ℝ) • (Y (σ k) : Alg H))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hY0 : Tendsto (fun k => ‖(Y (σ k) : Alg H)‖) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n => ‖(Y n : Alg H)‖) atTop (𝓝 0) := by
            simpa using (continuous_subtype_val.continuousAt.tendsto.comp hY_lim).norm
          exact h1.comp hσ_tend
        refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hY0
        rw [smul_smul, ← sub_smul, norm_smul, Real.norm_eq_abs]
        have h1 : (j k : ℝ) ≤ |t| * (m (σ k) : ℝ) :=
          Nat.floor_le (mul_nonneg (abs_nonneg t) (Nat.cast_nonneg _))
        have h2 : |t| * (m (σ k) : ℝ) < (j k : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have habs : |(j k : ℝ) - |t| * (m (σ k) : ℝ)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        nlinarith [norm_nonneg (Y (σ k) : Alg H)]
      have hmul_lim : Tendsto (fun k => |t| • ((m (σ k) : ℝ) • (Y (σ k) : Alg H)))
          atTop (𝓝 (|t| • YStar)) := hYStar_lim.const_smul |t|
      simpa using hdiff_lim.add hmul_lim
    by_cases ht0 : 0 ≤ t
    · have ht_eq : |t| = t := abs_of_nonneg ht0
      rw [ht_eq] at hj_lim
      have hexp_lim : Tendsto (fun k => expA ((j k : ℝ) • (Y (σ k) : Alg H)))
          atTop (𝓝 (expA (t • YStar))) :=
        ((contDiff_expA (H := H)).continuous.tendsto _).comp hj_lim
      refine himg_closed.mem_of_tendsto hexp_lim (Eventually.of_forall fun k => ?_)
      have hdata := (hN₀ (σ k) (Nat.le_add_left N₀ (σ₀ k))).1
      have hpow_bound : ∀ l ≤ m (σ k), ‖psi φ ((q' (σ k)) ^ l) - 1‖ < T.rW := by
        intro l hl
        have hpsi_l : psi φ ((q' (σ k)) ^ l) = expA ((l : ℝ) • (Y (σ k) : Alg H)) := by
          rw [map_pow, hdata.2.1, ← expA_nsmul]
          congr 1; rw [Nat.cast_smul_eq_nsmul]
        rw [hpsi_l]
        have hln : ‖(l : ℝ) • (Y (σ k) : Alg H)‖ ≤ δ₁ := by
          rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast]
          have hl_le : (l : ℝ) ≤ m (σ k) := Nat.cast_le.mpr hl
          have hle := hdata.2.2.2.2.2.1
          have : (l : ℝ) * ‖(Y (σ k) : Alg H)‖ ≤ (m (σ k) : ℝ) * ‖(Y (σ k) : Alg H)‖ :=
            mul_le_mul_of_nonneg_right hl_le (norm_nonneg _)
          dsimp only [ε] at hle; linarith
        exact (hδ₁_ball _ hln).trans_le (le_trans (min_le_left _ _) (half_le_self T.hrW_pos.le))
      have hqW_j : (q' (σ k)) ^ (j k) ∈ T.W := T.trap_pow hdata.1 hpow_bound (j k) (hj_le k)
      refine ⟨(q' (σ k)) ^ (j k), T.hW_sub hqW_j, ?_⟩
      rw [map_pow, hdata.2.1, ← expA_nsmul]
      congr 1; rw [Nat.cast_smul_eq_nsmul]
    · have ht_eq : |t| = -t := abs_of_neg (lt_of_not_ge ht0)
      have hj_neg_lim : Tendsto (fun k => (j k : ℝ) • (-(Y (σ k) : Alg H)))
          atTop (𝓝 (t • YStar)) := by
        have h1 : Tendsto (fun k => -((j k : ℝ) • (Y (σ k) : Alg H)))
            atTop (𝓝 (-(|t| • YStar))) := hj_lim.neg
        rw [ht_eq, neg_smul, neg_neg] at h1
        simpa [smul_neg] using h1
      have hexp_lim : Tendsto (fun k => expA ((j k : ℝ) • (-(Y (σ k) : Alg H))))
          atTop (𝓝 (expA (t • YStar))) :=
        ((contDiff_expA (H := H)).continuous.tendsto _).comp hj_neg_lim
      refine himg_closed.mem_of_tendsto hexp_lim (Eventually.of_forall fun k => ?_)
      have hdata := (hN₀ (σ k) (Nat.le_add_left N₀ (σ₀ k))).1
      have hinv_psi : psi φ ((q' (σ k))⁻¹) = expA (-(Y (σ k) : Alg H)) := by
        have h1 : psi φ ((q' (σ k))⁻¹) * psi φ (q' (σ k)) = 1 := by
          rw [← map_mul, inv_mul_cancel, map_one]
        calc psi φ ((q' (σ k))⁻¹)
            = psi φ ((q' (σ k))⁻¹) * (expA (Y (σ k) : Alg H) * expA (-(Y (σ k) : Alg H))) := by
                rw [expA_mul_neg_self, mul_one]
          _ = (psi φ ((q' (σ k))⁻¹) * psi φ (q' (σ k))) * expA (-(Y (σ k) : Alg H)) := by
                rw [← hdata.2.1, mul_assoc]
          _ = expA (-(Y (σ k) : Alg H)) := by rw [h1, one_mul]
      have hpow_bound : ∀ l ≤ m (σ k), ‖psi φ (((q' (σ k))⁻¹) ^ l) - 1‖ < T.rW := by
        intro l hl
        have hpsi_l : psi φ (((q' (σ k))⁻¹) ^ l) = expA ((l : ℝ) • (-(Y (σ k) : Alg H))) := by
          rw [map_pow, hinv_psi, ← expA_nsmul]
          congr 1; rw [Nat.cast_smul_eq_nsmul]
        rw [hpsi_l]
        have hln : ‖(l : ℝ) • (-(Y (σ k) : Alg H))‖ ≤ δ₁ := by
          rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast, norm_neg]
          have hl_le : (l : ℝ) ≤ m (σ k) := Nat.cast_le.mpr hl
          have hle := hdata.2.2.2.2.2.1
          have : (l : ℝ) * ‖(Y (σ k) : Alg H)‖ ≤ (m (σ k) : ℝ) * ‖(Y (σ k) : Alg H)‖ :=
            mul_le_mul_of_nonneg_right hl_le (norm_nonneg _)
          dsimp only [ε] at hle; linarith
        exact (hδ₁_ball _ hln).trans_le (le_trans (min_le_left _ _) (half_le_self T.hrW_pos.le))
      have hqW_j : ((q' (σ k))⁻¹) ^ (j k) ∈ T.W :=
        T.trap_pow (T.hW_inv _ hdata.1) hpow_bound (j k) (hj_le k)
      refine ⟨((q' (σ k))⁻¹) ^ (j k), T.hW_sub hqW_j, ?_⟩
      rw [map_pow, hinv_psi, ← expA_nsmul]
      congr 1; rw [Nat.cast_smul_eq_nsmul]
  -- Contradiction: YStar ∈ 𝔤 ∩ M = {0}, but ‖YStar‖ = ε > 0
  have hYStar_zero : YStar = 0 := by
    have hP0 : P YStar = 0 := hYStar_M
    have hP1 : P (⟨YStar, hYStar_𝔤⟩ : 𝔤) = ⟨YStar, hYStar_𝔤⟩ := hP ⟨YStar, hYStar_𝔤⟩
    have h0 : (⟨YStar, hYStar_𝔤⟩ : 𝔤) = 0 := hP1.symm.trans hP0
    exact congrArg Subtype.val h0
  rw [hYStar_zero, norm_zero] at hYStar_norm
  linarith

end Step5

end OMA.Mo449751
end

namespace OMA.P_mo_289631_R1_H2

open scoped Topology Pointwise InnerProductSpace
open Filter Set Metric MeasureTheory ContinuousLinearMap

section FrobeniusClosest

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable def frobInner (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (T S : V →L[ℝ] V) : ℝ :=
  ∑ i, ⟪T (b i), S (b i)⟫_ℝ

private noncomputable def frobSq (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (T : V →L[ℝ] V) : ℝ :=
  ∑ i, ‖T (b i)‖ ^ 2

private lemma frobSq_nonneg (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (T : V →L[ℝ] V) : 0 ≤ frobSq b T :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma continuous_frobSq (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) :
    Continuous (frobSq b) := by
  unfold frobSq
  refine continuous_finset_sum _ fun i _ => ?_
  exact ((ContinuousLinearMap.apply ℝ V (b i)).continuous.norm).pow 2

private lemma frobSq_left_isometry (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (U T S : V →L[ℝ] V) (hU : ∀ v, ‖U v‖ = ‖v‖) :
    frobSq b (U * T - U * S) = frobSq b (T - S) := by
  unfold frobSq
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : (U * T - U * S) (b i) = U ((T - S) (b i)) := by
    simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply]
  rw [heq, hU]

private lemma opNorm_le_card_mul_sqrt_frobSq
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) (T : V →L[ℝ] V) :
    ‖T‖ ≤ ((Module.finrank ℝ V + 1 : ℕ) : ℝ) * Real.sqrt (frobSq b T) := by
  refine T.opNorm_le_bound (by positivity) fun v => ?_
  have hv : v = ∑ i, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
  have h1 : T v = ∑ i, ⟪b i, v⟫_ℝ • T (b i) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul T _ _
  rw [h1]
  have hle_each : ∀ i, ‖T (b i)‖ ≤ Real.sqrt (frobSq b T) := fun i => by
    rw [← Real.sqrt_sq (norm_nonneg (T (b i)))]
    apply Real.sqrt_le_sqrt
    unfold frobSq
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖T (b j)‖) (Finset.mem_univ i)
  calc ‖∑ i, ⟪b i, v⟫_ℝ • T (b i)‖
      ≤ ∑ i, ‖⟪b i, v⟫_ℝ • T (b i)‖ := norm_sum_le _ _
    _ = ∑ i, |⟪b i, v⟫_ℝ| * ‖T (b i)‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ _i : Fin (Module.finrank ℝ V), ‖v‖ * Real.sqrt (frobSq b T) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hcs : |⟪b i, v⟫_ℝ| ≤ ‖v‖ := by
          calc |⟪b i, v⟫_ℝ| ≤ ‖b i‖ * ‖v‖ := abs_real_inner_le_norm (b i) v
            _ = 1 * ‖v‖ := by rw [b.norm_eq_one i]
            _ = ‖v‖ := one_mul _
        exact mul_le_mul hcs (hle_each i) (norm_nonneg _) (norm_nonneg _)
    _ = (Module.finrank ℝ V : ℝ) * (‖v‖ * Real.sqrt (frobSq b T)) := by
        simp
    _ ≤ ((Module.finrank ℝ V + 1 : ℕ) : ℝ) * Real.sqrt (frobSq b T) * ‖v‖ := by
        push_cast
        nlinarith [norm_nonneg v, Real.sqrt_nonneg (frobSq b T)]

private lemma frobSq_sub_isometry_eq (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (B Q : V →L[ℝ] V) (hQ : ∀ v, ‖Q v‖ = ‖v‖) :
    frobSq b (B - Q) - frobSq b (B - 1) = -2 * frobInner b B (Q - 1) := by
  unfold frobSq frobInner
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hQi : ‖Q (b i)‖ = 1 := by rw [hQ, b.norm_eq_one]
  have h1i : ‖(1 : V →L[ℝ] V) (b i)‖ = 1 := by simp [b.norm_eq_one]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
  rw [norm_sub_sq_real, norm_sub_sq_real, hQi, b.norm_eq_one i, inner_sub_right]
  ring

private lemma frobInner_one_sub_isometry (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (Q : V →L[ℝ] V) (hQ : ∀ v, ‖Q v‖ = ‖v‖) :
    frobSq b (Q - 1) = -2 * frobInner b 1 (Q - 1) := by
  have h := frobSq_sub_isometry_eq b 1 Q hQ
  have hsub : frobSq b (1 - Q) = frobSq b (Q - 1) := by
    unfold frobSq
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ContinuousLinearMap.sub_apply, norm_sub_rev]
  have h0 : frobSq b ((1 : V →L[ℝ] V) - 1) = 0 := by simp [frobSq]
  linarith

private lemma skew_inner_self_eq_zero (X : V →L[ℝ] V)
    (hiso : ∃ ε > 0, ∀ t : ℝ, |t| ≤ ε → ∀ v : V, ‖OMA.Mo449751.expA (t • X) v‖ = ‖v‖)
    (v : V) : ⟪X v, v⟫_ℝ = 0 := by
  obtain ⟨ε, hε_pos, hε⟩ := hiso
  have hd0 : HasDerivAt (fun t : ℝ => OMA.Mo449751.expA (t • X)) X 0 := by
    simpa [OMA.Mo449751.expA] using hasDerivAt_exp_smul_const X (0 : ℝ)
  have hdv : HasDerivAt (fun t : ℝ => OMA.Mo449751.expA (t • X) v) (X v) 0 :=
    (ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd0
  have hd_in : HasDerivAt
      (fun t : ℝ => ⟪OMA.Mo449751.expA (t • X) v, OMA.Mo449751.expA (t • X) v⟫_ℝ)
      (⟪v, X v⟫_ℝ + ⟪X v, v⟫_ℝ) 0 := by
    simpa [OMA.Mo449751.expA] using hdv.inner ℝ hdv
  have hev : (fun t : ℝ => ⟪OMA.Mo449751.expA (t • X) v, OMA.Mo449751.expA (t • X) v⟫_ℝ) =ᶠ[𝓝 0]
      fun _ => ‖v‖ ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε_pos] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [real_inner_self_eq_norm_sq, hε t ht.le v]
  have hd_c : HasDerivAt
      (fun t : ℝ => ⟪OMA.Mo449751.expA (t • X) v, OMA.Mo449751.expA (t • X) v⟫_ℝ) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (‖v‖ ^ 2)).congr_of_eventuallyEq hev
  have hsum0 : ⟪v, X v⟫_ℝ + ⟪X v, v⟫_ℝ = 0 := hd_in.unique hd_c
  have hcomm : ⟪v, X v⟫_ℝ = ⟪X v, v⟫_ℝ := real_inner_comm (X v) v
  linarith

private lemma frobInner_B_X_eq_zero (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (B X : V →L[ℝ] V)
    (hiso : ∃ ε > 0, ∀ t : ℝ, |t| ≤ ε →
      (∀ v : V, ‖OMA.Mo449751.expA (t • X) v‖ = ‖v‖) ∧
      frobSq b (B - 1) ≤ frobSq b (B - OMA.Mo449751.expA (t • X))) :
    frobInner b B X = 0 := by
  obtain ⟨ε, hε_pos, hε⟩ := hiso
  let g : ℝ → ℝ := fun t => frobInner b B (OMA.Mo449751.expA (t • X) - 1)
  have hd0 : HasDerivAt (fun t : ℝ => OMA.Mo449751.expA (t • X)) X 0 := by
    simpa [OMA.Mo449751.expA] using hasDerivAt_exp_smul_const X (0 : ℝ)
  have hdg : HasDerivAt g (frobInner b B X) 0 := by
    unfold g frobInner
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hdi : HasDerivAt (fun t : ℝ => (OMA.Mo449751.expA (t • X) - 1) (b i)) (X (b i)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => OMA.Mo449751.expA (t • X) (b i)) (X (b i)) 0 :=
        (ContinuousLinearMap.apply ℝ V (b i)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd0
      exact h1.sub_const ((1 : V →L[ℝ] V) (b i))
    have hc : HasDerivAt (fun _ : ℝ => B (b i)) (0 : V) (0 : ℝ) :=
      hasDerivAt_const (0 : ℝ) (B (b i))
    have hin := hc.inner ℝ hdi
    rw [inner_zero_left, add_zero] at hin
    exact hin
  have hg0 : g 0 = 0 := by
    simp [g, frobInner, OMA.Mo449751.expA, NormedSpace.exp_zero]
  have hmax : IsLocalMax g 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε_pos] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    obtain ⟨hisot, hmin_t⟩ := hε t ht.le
    have hrel := frobSq_sub_isometry_eq b B (OMA.Mo449751.expA (t • X)) hisot
    change g t ≤ g 0
    rw [hg0]
    dsimp only [g]
    linarith
  exact hmax.hasDerivAt_eq_zero hdg

private lemma exp_eq_zero_of_double_minimizer
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (B X : V →L[ℝ] V)
    (hX_norm : ‖X‖ < 1 / 6)
    (hB_norm : ‖B - 1‖ ≤ 1 / (96 * ((Module.finrank ℝ V + 1 : ℕ) : ℝ) ^ 3))
    (hQ_iso : ∀ v : V, ‖OMA.Mo449751.expA X v‖ = ‖v‖)
    (heq_min : frobSq b (B - OMA.Mo449751.expA X) = frobSq b (B - 1))
    (hcurve : ∃ ε > 0, ∀ t : ℝ, |t| ≤ ε →
      (∀ v : V, ‖OMA.Mo449751.expA (t • X) v‖ = ‖v‖) ∧
      frobSq b (B - 1) ≤ frobSq b (B - OMA.Mo449751.expA (t • X))) :
    X = 0 := by
  let m := Module.finrank ℝ V
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hBX : frobInner b B X = 0 := frobInner_B_X_eq_zero b B X hcurve
  have hBQ1 : frobInner b B (OMA.Mo449751.expA X - 1) = 0 := by
    have h1 := frobSq_sub_isometry_eq b B (OMA.Mo449751.expA X) hQ_iso
    linarith
  have h1X : frobInner b 1 X = 0 := by
    unfold frobInner
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [ContinuousLinearMap.one_apply]
    rw [real_inner_comm]
    exact skew_inner_self_eq_zero X
      (let ⟨ε, hε, h⟩ := hcurve; ⟨ε, hε, fun t ht => (h t ht).1⟩) (b i)
  let R : V →L[ℝ] V := OMA.Mo449751.expA X - 1 - X
  have hBR : frobInner b B R = 0 := by
    have heq : frobInner b B R = frobInner b B (OMA.Mo449751.expA X - 1) - frobInner b B X := by
      unfold frobInner R
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [ContinuousLinearMap.sub_apply, inner_sub_right]
    rw [heq, hBQ1, hBX, sub_zero]
  have h1R : frobInner b 1 R = -(1 / 2) * frobSq b (OMA.Mo449751.expA X - 1) := by
    have heq : frobInner b 1 R = frobInner b 1 (OMA.Mo449751.expA X - 1) - frobInner b 1 X := by
      unfold frobInner R
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [ContinuousLinearMap.sub_apply, inner_sub_right]
    have hpol := frobInner_one_sub_isometry b (OMA.Mo449751.expA X) hQ_iso
    rw [heq, h1X, sub_zero]
    linarith
  have hsplitB : frobInner b B R = frobInner b 1 R + frobInner b (B - 1) R := by
    unfold frobInner
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hBi : B (b i) = (1 : V →L[ℝ] V) (b i) + (B - 1) (b i) := by
      simp [ContinuousLinearMap.sub_apply]
    rw [hBi, inner_add_left]
  have hkey : (1 / 2) * frobSq b (OMA.Mo449751.expA X - 1) = frobInner b (B - 1) R := by
    linarith
  have hexp_le3 : Real.exp ‖X‖ ≤ 3 := by
    calc Real.exp ‖X‖ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
  have hR_norm : ‖R‖ ≤ 3 * ‖X‖ ^ 2 := by
    have h1 := OMA.Mo449751.norm_expA_sub_one_sub_le X
    nlinarith [sq_nonneg ‖X‖]
  have hRHS : frobInner b (B - 1) R ≤
      3 * ((m + 1 : ℕ) : ℝ) * ‖B - 1‖ * ‖X‖ ^ 2 := by
    unfold frobInner
    calc ∑ i : Fin m, ⟪(B - 1) (b i), R (b i)⟫_ℝ
        ≤ ∑ i : Fin m, ‖(B - 1) (b i)‖ * ‖R (b i)‖ :=
          Finset.sum_le_sum fun i _ => real_inner_le_norm _ _
      _ ≤ ∑ _i : Fin m, ‖B - 1‖ * (3 * ‖X‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : ‖(B - 1) (b i)‖ ≤ ‖B - 1‖ := by
            have h := le_opNorm (B - 1) (b i)
            rwa [b.norm_eq_one i, mul_one] at h
          have h2 : ‖R (b i)‖ ≤ 3 * ‖X‖ ^ 2 := by
            have := le_opNorm R (b i)
            rw [b.norm_eq_one i, mul_one] at this
            exact this.trans hR_norm
          exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
      _ = (m : ℝ) * (‖B - 1‖ * (3 * ‖X‖ ^ 2)) := by simp
      _ ≤ 3 * ((m + 1 : ℕ) : ℝ) * ‖B - 1‖ * ‖X‖ ^ 2 := by
          push_cast
          nlinarith [norm_nonneg (B - 1), sq_nonneg ‖X‖]
  have hX_le_diff : (1 / 2) * ‖X‖ ≤ ‖OMA.Mo449751.expA X - 1‖ := by
    have htri : ‖X‖ ≤ ‖OMA.Mo449751.expA X - 1‖ + ‖R‖ := by
      have heq : X = (OMA.Mo449751.expA X - 1) - R := by dsimp only [R]; abel
      conv_lhs => rw [heq]
      exact norm_sub_le _ _
    have hR_half : ‖R‖ ≤ (1 / 2) * ‖X‖ := by nlinarith [norm_nonneg X]
    linarith
  have hLHS : ‖X‖ ^ 2 / (8 * ((m + 1 : ℕ) : ℝ) ^ 2) ≤
      (1 / 2) * frobSq b (OMA.Mo449751.expA X - 1) := by
    have hop := opNorm_le_card_mul_sqrt_frobSq b (OMA.Mo449751.expA X - 1)
    have hsq : ‖OMA.Mo449751.expA X - 1‖ ^ 2 ≤
        ((m + 1 : ℕ) : ℝ) ^ 2 * frobSq b (OMA.Mo449751.expA X - 1) := by
      have h1 : ‖OMA.Mo449751.expA X - 1‖ ^ 2 ≤
          (((m + 1 : ℕ) : ℝ) * Real.sqrt (frobSq b (OMA.Mo449751.expA X - 1))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hop 2
      rwa [mul_pow, Real.sq_sqrt (frobSq_nonneg b _)] at h1
    have hquarter : (1 / 4) * ‖X‖ ^ 2 ≤ ‖OMA.Mo449751.expA X - 1‖ ^ 2 := by
      have h1 : ((1 / 2) * ‖X‖) ^ 2 ≤ ‖OMA.Mo449751.expA X - 1‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hX_le_diff 2
      linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hRHS2 : 3 * ((m + 1 : ℕ) : ℝ) * ‖B - 1‖ * ‖X‖ ^ 2 ≤
      ‖X‖ ^ 2 / (32 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
    have hB2 : 3 * ((m + 1 : ℕ) : ℝ) * ‖B - 1‖ ≤ 1 / (32 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
      calc 3 * ((m + 1 : ℕ) : ℝ) * ‖B - 1‖
          ≤ 3 * ((m + 1 : ℕ) : ℝ) * (1 / (96 * ((m + 1 : ℕ) : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_left hB_norm (by positivity)
        _ = 1 / (32 * ((m + 1 : ℕ) : ℝ) ^ 2) := by field_simp; ring
    calc 3 * ((m + 1 : ℕ) : ℝ) * ‖B - 1‖ * ‖X‖ ^ 2
        ≤ (1 / (32 * ((m + 1 : ℕ) : ℝ) ^ 2)) * ‖X‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hB2 (sq_nonneg _)
      _ = ‖X‖ ^ 2 / (32 * ((m + 1 : ℕ) : ℝ) ^ 2) := by ring
  have hcomb : ‖X‖ ^ 2 / (8 * ((m + 1 : ℕ) : ℝ) ^ 2) ≤
      ‖X‖ ^ 2 / (32 * ((m + 1 : ℕ) : ℝ) ^ 2) :=
    hLHS.trans (hkey ▸ (hRHS.trans hRHS2))
  have hpos_den : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hsq0 : ‖X‖ ^ 2 ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_right hcomb (show (0 : ℝ) ≤ 32 * ((m + 1 : ℕ) : ℝ) ^ 2 by positivity)
    have heq1 : ‖X‖ ^ 2 / (8 * ((m + 1 : ℕ) : ℝ) ^ 2) * (32 * ((m + 1 : ℕ) : ℝ) ^ 2) = 4 * ‖X‖ ^ 2 := by
      field_simp; ring
    have heq2 : ‖X‖ ^ 2 / (32 * ((m + 1 : ℕ) : ℝ) ^ 2) * (32 * ((m + 1 : ℕ) : ℝ) ^ 2) = ‖X‖ ^ 2 := by
      field_simp
    linarith
  exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg X]) (norm_nonneg X))

end FrobeniusClosest

private lemma mem_unitary_of_isometry {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (u : (V →L[ℝ] V)ˣ)
    (hiso : ∀ v : V, ‖(u : V →L[ℝ] V) v‖ = ‖v‖) :
    (u : V →L[ℝ] V) ∈ unitary (V →L[ℝ] V) := by
  have hinner : ∀ x y : V, ⟪(u : V →L[ℝ] V) x, (u : V →L[ℝ] V) y⟫_ℝ = ⟪x, y⟫_ℝ :=
    (LinearMap.norm_map_iff_inner_map_map (u : V →L[ℝ] V).toLinearMap).mp hiso
  have hstar_mul : star (u : V →L[ℝ] V) * (u : V →L[ℝ] V) = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.one_apply]
    exact hinner x y
  have hstar_eq_inv : star (u : V →L[ℝ] V) = ↑(u⁻¹) := by
    calc star (u : V →L[ℝ] V)
        = (star (u : V →L[ℝ] V) * (u : V →L[ℝ] V)) * ↑(u⁻¹) := by
            rw [mul_assoc, Units.mul_inv, mul_one]
      _ = ↑(u⁻¹) := by rw [hstar_mul, one_mul]
  rw [Unitary.mem_iff]
  exact ⟨hstar_mul, by rw [hstar_eq_inv, Units.mul_inv]⟩

theorem h2_proof : OMA.R_mo_289631_R1.H2 := by
  unfold OMA.R_mo_289631_R1.H2
  intro E _ _ _ _ _ K hK_norm hKc hKnss
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  obtain ⟨WK, hWK_nhds, hWK_sub⟩ := hKnss
  obtain ⟨OK, hOK_sub, hOK_open, h1OK⟩ := mem_nhds_iff.mp hWK_nhds
  obtain ⟨V, _, _, hVfd, ρ, hρ_cont, hρ_iso, hρ_ker⟩ :=
    Lovasz.PeterWeyl.weak_peter_weyl (H := K) hOK_open h1OK
  haveI : FiniteDimensional ℝ V := hVfd
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  let φ : K →* unitary (OMA.Mo449751.Alg V) :=
    { toFun := fun k => ⟨(ρ k : V →L[ℝ] V), mem_unitary_of_isometry (ρ k) (hρ_iso k)⟩
      map_one' := by ext1; simp
      map_mul' := fun a b => by ext1; simp }
  let ι : K →* (V →L[ℝ] V) := (Units.coeHom (V →L[ℝ] V)).comp ρ
  have hι_cont : Continuous ι := (Units.continuous_iff.mp hρ_cont).1
  have hφ_cont : Continuous φ := hι_cont.subtype_mk _
  have hφ_ker_bot : φ.ker = ⊥ := by
    refine hWK_sub φ.ker fun k hk => hOK_sub (hρ_ker k ?_)
    apply Units.ext
    exact congrArg Subtype.val (MonoidHom.mem_ker.mp hk)
  have hι_inj : Function.Injective ι := by
    intro a b hab
    have hρ_eq : ρ a = ρ b := Units.ext hab
    have h1 : a⁻¹ * b ∈ φ.ker := by
      rw [MonoidHom.mem_ker]
      apply Subtype.ext
      change ((ρ (a⁻¹ * b) : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) = 1
      rw [map_mul, map_inv, hρ_eq]
      exact Units.inv_mul (ρ b)
    rw [hφ_ker_bot, Subgroup.mem_bot] at h1
    exact inv_mul_eq_one.mp h1
  -- Apply von Neumann local exponential theorem to φ
  obtain ⟨T⟩ := OMA.Mo449751.exists_trapData φ hφ_cont
  obtain ⟨P, hP⟩ := OMA.Mo449751.exists_proj_lieAlg φ hφ_cont T
  obtain ⟨rLog, _, δ, hδ_pos, _, _, hδ_src, _, hS_nhds⟩ :=
    OMA.Mo449751.exists_exp_lieAlg_mem_nhds_one φ hφ_cont T P hP
  have hpsi_iso : ∀ u ∈ OMA.Mo449751.psi φ '' T.K, ∀ v : V, ‖u v‖ = ‖v‖ := by
    rintro _ ⟨q, -, rfl⟩ v
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
    exact hρ_iso k v
  let Uexp : Set K :=
    {k : K | ∃ X : OMA.Mo449751.lieAlg φ hφ_cont T,
      ‖(X : V →L[ℝ] V)‖ < 1 / 6 ∧ ι k = OMA.Mo449751.expA (X : V →L[ℝ] V)}
  have hUexp_nhds : Uexp ∈ 𝓝 (1 : K) := by
    have hmk_nhds : (QuotientGroup.mk : K → K ⧸ φ.ker) ⁻¹'
        {q ∈ T.W | ∃ X : OMA.Mo449751.lieAlg φ hφ_cont T,
          ‖X‖ < δ ∧ OMA.Mo449751.psi φ q = OMA.Mo449751.expA (X : V →L[ℝ] V)} ∈ 𝓝 (1 : K) :=
      QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds (by simpa using hS_nhds)
    have h1_tgt : (1 : V →L[ℝ] V) ∈ (OMA.Mo449751.expHomeo V).target :=
      OMA.Mo449751.one_mem_expHomeo_target
    have hlog_cont : ContinuousAt (fun k : K => OMA.Mo449751.opLog (H := V) (ι k)) 1 := by
      have hc1 : ContinuousAt (OMA.Mo449751.opLog (H := V)) (ι 1) := by
        rw [map_one]
        exact (OMA.Mo449751.expHomeo V).continuousAt_symm h1_tgt
      exact hc1.comp hι_cont.continuousAt
    have hlog_nhds : (fun k : K => OMA.Mo449751.opLog (H := V) (ι k)) ⁻¹'
        Metric.ball (0 : V →L[ℝ] V) (1 / 6) ∈ 𝓝 (1 : K) := by
      refine hlog_cont.preimage_mem_nhds ?_
      change Metric.ball (0 : V →L[ℝ] V) (1 / 6) ∈ 𝓝 (OMA.Mo449751.opLog (H := V) (ι 1))
      rw [map_one, OMA.Mo449751.opLog_one]
      exact Metric.ball_mem_nhds 0 (by norm_num)
    filter_upwards [hmk_nhds, hlog_nhds] with k ⟨_, X, hXδ, hXeq⟩ hklog
    have hι_eq : ι k = OMA.Mo449751.expA (X : V →L[ℝ] V) := hXeq
    have hX_src : (X : V →L[ℝ] V) ∈ (OMA.Mo449751.expHomeo V).source :=
      hδ_src (by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_lt hXδ)
    have hlogX : OMA.Mo449751.opLog (H := V) (ι k) = (X : V →L[ℝ] V) := by
      rw [hι_eq]
      exact OMA.Mo449751.opLog_expA hX_src
    rw [Set.mem_preimage, hlogX, Metric.mem_ball, dist_zero_right] at hklog
    exact ⟨X, hklog, hι_eq⟩
  have hex_η : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ k : K, ‖ι k - 1‖ < η₀ → k ∈ Uexp := by
    let Kbad : Set K := (interior Uexp)ᶜ
    have hKbad_comp : IsCompact Kbad := isOpen_interior.isClosed_compl.isCompact
    by_cases hne : Kbad.Nonempty
    · obtain ⟨k₀, hk₀_bad, hk₀_min⟩ :=
        hKbad_comp.exists_isMinOn hne ((hι_cont.sub continuous_const).norm).continuousOn
      have hpos : 0 < ‖ι k₀ - 1‖ := by
        refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 => hk₀_bad ?_)
        have hk1 : k₀ = 1 := hι_inj (by rw [map_one]; exact sub_eq_zero.mp (norm_eq_zero.mp h0))
        rw [hk1]
        exact mem_interior_iff_mem_nhds.mpr hUexp_nhds
      refine ⟨‖ι k₀ - 1‖, hpos, fun k hk => ?_⟩
      by_contra hnot
      have hnot_int : k ∈ Kbad := fun hi => hnot (interior_subset hi)
      have hle := isMinOn_iff.mp hk₀_min k hnot_int
      change ‖ι k₀ - 1‖ ≤ ‖ι k - 1‖ at hle
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun k _ => ?_⟩
      by_contra hnot
      have hmem : k ∈ Kbad := fun hi => hnot (interior_subset hi)
      rw [hne] at hmem
      exact hmem
  obtain ⟨η₀, hη₀_pos, hη₀_exp⟩ := hex_η
  -- Frobenius closest-point retraction onto K
  let m := Module.finrank ℝ V
  let b : OrthonormalBasis (Fin m) ℝ V := stdOrthonormalBasis ℝ V
  let ε_op : ℝ := min (η₀ / 2) (1 / (48 * ((m + 1 : ℕ) : ℝ) ^ 3))
  have hε_op_pos : 0 < ε_op := lt_min (half_pos hη₀_pos) (by positivity)
  let ε_F : ℝ := ε_op / (2 * ((m + 1 : ℕ) : ℝ))
  have hε_F_pos : 0 < ε_F := div_pos hε_op_pos (by positivity)
  let Wmat : Set (V →L[ℝ] V) := {A | ∃ k : K, frobSq b (A - ι k) < ε_F ^ 2}
  have hWmat_open : IsOpen Wmat := by
    have heq : Wmat = ⋃ k : K, {A | frobSq b (A - ι k) < ε_F ^ 2} := by
      ext A; simp [Wmat]
    rw [heq]
    exact isOpen_iUnion fun k =>
      isOpen_lt ((continuous_frobSq b).comp (continuous_id.sub continuous_const)) continuous_const
  have h1_Wmat : (1 : V →L[ℝ] V) ∈ Wmat :=
    ⟨1, by rw [map_one, sub_self]; simp [frobSq]; positivity⟩
  have hWmat_left : ∀ (h : K) {A : V →L[ℝ] V}, A ∈ Wmat → ι h * A ∈ Wmat := by
    rintro h A ⟨k, hk⟩
    refine ⟨h * k, ?_⟩
    rw [map_mul, frobSq_left_isometry b (ι h) A (ι k) (hρ_iso h)]
    exact hk
  have hex_min : ∀ A : V →L[ℝ] V, ∃ k₀ : K, ∀ k : K, frobSq b (A - ι k₀) ≤ frobSq b (A - ι k) := by
    intro A
    obtain ⟨k₀, -, hk₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (((continuous_frobSq b).comp (continuous_const.sub hι_cont)).continuousOn)
    exact ⟨k₀, fun k => isMinOn_iff.mp hk₀ k (Set.mem_univ k)⟩
  have huniq_min : ∀ {A : V →L[ℝ] V}, A ∈ Wmat → ∀ {k₁ k₂ : K},
      (∀ k : K, frobSq b (A - ι k₁) ≤ frobSq b (A - ι k)) →
      (∀ k : K, frobSq b (A - ι k₂) ≤ frobSq b (A - ι k)) → k₁ = k₂ := by
    rintro A ⟨kw, hkw⟩ k₁ k₂ hmin₁ hmin₂
    have hfk₁ : frobSq b (A - ι k₁) < ε_F ^ 2 := (hmin₁ kw).trans_lt hkw
    have heq_f : frobSq b (A - ι k₂) = frobSq b (A - ι k₁) :=
      le_antisymm (hmin₂ k₁) (hmin₁ k₂)
    let B : V →L[ℝ] V := ι k₁⁻¹ * A
    let h : K := k₁⁻¹ * k₂
    have hB_min : ∀ k : K, frobSq b (B - 1) ≤ frobSq b (B - ι k) := by
      intro k
      have h1 : frobSq b (B - 1) = frobSq b (A - ι k₁) := by
        have := frobSq_left_isometry b (ι k₁⁻¹) A (ι k₁) (hρ_iso k₁⁻¹)
        rwa [← map_mul, inv_mul_cancel, map_one] at this
      have h2 : frobSq b (B - ι k) = frobSq b (A - ι (k₁ * k)) := by
        have h0 := frobSq_left_isometry b (ι k₁⁻¹) A (ι (k₁ * k)) (hρ_iso k₁⁻¹)
        have hmul : ι k₁⁻¹ * ι (k₁ * k) = ι k := by
          rw [← map_mul, inv_mul_cancel_left]
        rwa [hmul] at h0
      rw [h1, h2]
      exact hmin₁ (k₁ * k)
    have hBh_eq : frobSq b (B - ι h) = frobSq b (B - 1) := by
      have h1 : frobSq b (B - 1) = frobSq b (A - ι k₁) := by
        have := frobSq_left_isometry b (ι k₁⁻¹) A (ι k₁) (hρ_iso k₁⁻¹)
        rwa [← map_mul, inv_mul_cancel, map_one] at this
      have h2 : frobSq b (B - ι h) = frobSq b (A - ι k₂) := by
        have := frobSq_left_isometry b (ι k₁⁻¹) A (ι k₂) (hρ_iso k₁⁻¹)
        rwa [show ι k₁⁻¹ * ι k₂ = ι h by rw [← map_mul]] at this
      rw [h1, h2, heq_f]
    have hB1_frob : frobSq b (B - 1) < ε_F ^ 2 := by
      have h1 : frobSq b (B - 1) = frobSq b (A - ι k₁) := by
        have := frobSq_left_isometry b (ι k₁⁻¹) A (ι k₁) (hρ_iso k₁⁻¹)
        rwa [← map_mul, inv_mul_cancel, map_one] at this
      rwa [h1]
    have hB1_op : ‖B - 1‖ ≤ ε_op / 2 := by
      have hop := opNorm_le_card_mul_sqrt_frobSq b (B - 1)
      have hsq : Real.sqrt (frobSq b (B - 1)) ≤ ε_F := by
        rw [← Real.sqrt_sq hε_F_pos.le]
        exact Real.sqrt_le_sqrt hB1_frob.le
      calc ‖B - 1‖ ≤ ((m + 1 : ℕ) : ℝ) * Real.sqrt (frobSq b (B - 1)) := hop
        _ ≤ ((m + 1 : ℕ) : ℝ) * ε_F := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = ε_op / 2 := by dsimp only [ε_F]; field_simp
    have hBh_op : ‖B - ι h‖ ≤ ε_op / 2 := by
      have hop := opNorm_le_card_mul_sqrt_frobSq b (B - ι h)
      have hsq : Real.sqrt (frobSq b (B - ι h)) ≤ ε_F := by
        rw [hBh_eq, ← Real.sqrt_sq hε_F_pos.le]
        exact Real.sqrt_le_sqrt hB1_frob.le
      calc ‖B - ι h‖ ≤ ((m + 1 : ℕ) : ℝ) * Real.sqrt (frobSq b (B - ι h)) := hop
        _ ≤ ((m + 1 : ℕ) : ℝ) * ε_F := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = ε_op / 2 := by dsimp only [ε_F]; field_simp
    have hh_small : ‖ι h - 1‖ < η₀ := by
      have htri : ‖ι h - 1‖ ≤ ‖B - 1‖ + ‖B - ι h‖ := by
        have heq : ι h - 1 = (B - 1) - (B - ι h) := by abel
        rw [heq]; exact norm_sub_le _ _
      have hle1 : ε_op ≤ η₀ / 2 := min_le_left _ _
      linarith
    obtain ⟨X, hX_norm, hX_eq⟩ := hη₀_exp h hh_small
    have hB_bound : ‖B - 1‖ ≤ 1 / (96 * ((m + 1 : ℕ) : ℝ) ^ 3) := by
      have hle2 : ε_op ≤ 1 / (48 * ((m + 1 : ℕ) : ℝ) ^ 3) := min_le_right _ _
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      calc ‖B - 1‖ ≤ ε_op / 2 := hB1_op
        _ ≤ (1 / (48 * ((m + 1 : ℕ) : ℝ) ^ 3)) / 2 :=
            div_le_div_of_nonneg_right hle2 (by norm_num)
        _ = 1 / (96 * ((m + 1 : ℕ) : ℝ) ^ 3) := by field_simp; ring
    have hcurve : ∃ ε > 0, ∀ t : ℝ, |t| ≤ ε →
        (∀ v : V, ‖OMA.Mo449751.expA (t • (X : V →L[ℝ] V)) v‖ = ‖v‖) ∧
        frobSq b (B - 1) ≤ frobSq b (B - OMA.Mo449751.expA (t • (X : V →L[ℝ] V))) := by
      obtain ⟨ε, hε_pos, hε_mem⟩ := X.2
      refine ⟨ε, hε_pos, fun t ht => ?_⟩
      obtain ⟨qt, hqtK, hqt_eq⟩ := hε_mem t ht
      obtain ⟨kt, rfl⟩ := QuotientGroup.mk_surjective qt
      have hkt_eq : OMA.Mo449751.expA (t • (X : V →L[ℝ] V)) = ι kt := hqt_eq.symm
      rw [hkt_eq]
      exact ⟨hρ_iso kt, hB_min kt⟩
    have hX0 : (X : V →L[ℝ] V) = 0 :=
      exp_eq_zero_of_double_minimizer b B (X : V →L[ℝ] V) hX_norm hB_bound
        (hX_eq ▸ hρ_iso h) (hX_eq ▸ hBh_eq) hcurve
    have hh1 : ι h = ι 1 := by
      rw [hX_eq, hX0, map_one]
      simp [OMA.Mo449751.expA, NormedSpace.exp_zero]
    exact inv_mul_eq_one.mp (hι_inj hh1)
  choose r r_spec using hex_min
  have hr_one : r 1 = 1 :=
    huniq_min h1_Wmat (r_spec 1) fun k => by
      rw [map_one, sub_self]
      have h0 : frobSq b (0 : V →L[ℝ] V) = 0 := by simp [frobSq]
      rw [h0]
      exact frobSq_nonneg b _
  have hr_equiv : ∀ (h : K) {A : V →L[ℝ] V}, A ∈ Wmat → r (ι h * A) = h * r A := by
    intro h A hA
    refine huniq_min (hWmat_left h hA) (r_spec (ι h * A)) fun k => ?_
    have h1 : frobSq b (ι h * A - ι (h * r A)) = frobSq b (A - ι (r A)) := by
      rw [map_mul]
      exact frobSq_left_isometry b (ι h) A (ι (r A)) (hρ_iso h)
    have h2 : frobSq b (ι h * A - ι k) = frobSq b (A - ι (h⁻¹ * k)) := by
      have h0 := frobSq_left_isometry b (ι h⁻¹) (ι h * A) (ι k) (hρ_iso h⁻¹)
      rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul, ← map_mul] at h0
      exact h0.symm
    rw [h1, h2]
    exact r_spec A (h⁻¹ * k)
  have hr_cont : ContinuousOn r Wmat := by
    intro A₀ hA₀
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt, tendsto_iff_ultrafilter]
    intro 𝒰 h𝒰
    obtain ⟨klim, -, hklim⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map r) (by simp)
    have hr_lim : Tendsto r (𝒰 : Filter (V →L[ℝ] V)) (𝓝 klim) := hklim
    have hA_lim : Tendsto id (𝒰 : Filter (V →L[ℝ] V)) (𝓝 A₀) := h𝒰
    have hklim_min : ∀ k : K, frobSq b (A₀ - ι klim) ≤ frobSq b (A₀ - ι k) := by
      intro k
      have hlhs : Tendsto (fun A => frobSq b (A - ι (r A))) (𝒰 : Filter _)
          (𝓝 (frobSq b (A₀ - ι klim))) :=
        (continuous_frobSq b).continuousAt.tendsto.comp (hA_lim.sub (hι_cont.continuousAt.tendsto.comp hr_lim))
      have hrhs : Tendsto (fun A => frobSq b (A - ι k)) (𝒰 : Filter _)
          (𝓝 (frobSq b (A₀ - ι k))) :=
        (continuous_frobSq b).continuousAt.tendsto.comp (hA_lim.sub tendsto_const_nhds)
      exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun A => r_spec A k)
    have heq : klim = r A₀ := huniq_min hA₀ hklim_min (r_spec A₀)
    rwa [heq] at hklim
  -- Tietze extension on C := (K : Set E) * C₀ and left Haar averaging
  obtain ⟨C₀, hC₀_comp, hC₀_nhds⟩ := exists_compact_mem_nhds (1 : E)
  let C : Set E := (K : Set E) * C₀
  have hCc : IsCompact C := hKc.mul hC₀_comp
  haveI : CompactSpace C := isCompact_iff_compactSpace.mp hCc
  have h1C₀ : (1 : E) ∈ C₀ := mem_of_mem_nhds hC₀_nhds
  have hK_sub_C : (K : Set E) ⊆ C := fun k hk => ⟨k, hk, 1, h1C₀, mul_one k⟩
  have hK_mul_C : ∀ (k : K) (x : C), (k : E) * (x : E) ∈ C := by
    rintro k ⟨_, a, ha, c, hc, rfl⟩
    exact ⟨(k : E) * a, K.mul_mem k.2 ha, c, hc, mul_assoc (k : E) a c⟩
  let KC : Set C := ((↑) : C → E) ⁻¹' (K : Set E)
  have hKC_closed : IsClosed KC := hKc.isClosed.preimage continuous_subtype_val
  let bA := Module.finBasis ℝ (V →L[ℝ] V)
  let eA : (V →L[ℝ] V) ≃L[ℝ] (Fin (Module.finrank ℝ (V →L[ℝ] V)) → ℝ) :=
    bA.equivFun.toContinuousLinearEquiv
  let fKC : C(KC, Fin (Module.finrank ℝ (V →L[ℝ] V)) → ℝ) :=
    ⟨fun x => eA (ι ⟨(x.1 : E), x.2⟩),
     eA.continuous.comp (hι_cont.comp (continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _))⟩
  obtain ⟨gC, hgC⟩ := ContinuousMap.exists_restrict_eq hKC_closed fKC
  let F₀ : C(C, V →L[ℝ] V) := ⟨fun x => eA.symm (gC x), eA.symm.continuous.comp gC.continuous⟩
  have hF₀_on_K : ∀ k : K, F₀ ⟨(k : E), hK_sub_C k.2⟩ = ι k := by
    intro k
    let xk : KC := ⟨⟨(k : E), hK_sub_C k.2⟩, k.2⟩
    have h1 : gC xk.1 = fKC xk := congrFun (congrArg DFunLike.coe hgC) xk
    dsimp only [F₀, ContinuousMap.coe_mk]
    rw [h1]
    exact eA.symm_apply_apply (ι k)
  letI : MeasurableSpace ↥K := borel ↥K
  haveI : BorelSpace ↥K := ⟨rfl⟩
  let Ktop : TopologicalSpace.PositiveCompacts ↥K := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ : Measure ↥K := Measure.haarMeasure Ktop
  haveI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let integrand : C(K × C, V →L[ℝ] V) :=
    ⟨fun p => ι p.1 * F₀ ⟨((p.1⁻¹ : K) : E) * (p.2 : E), hK_mul_C p.1⁻¹ p.2⟩,
     (hι_cont.comp continuous_fst).mul
       (F₀.continuous.comp (((continuous_subtype_val.comp (continuous_inv.comp continuous_fst)).mul
         (continuous_subtype_val.comp continuous_snd)).subtype_mk _))⟩
  have hint_slice : ∀ x : C, Integrable (fun k : K => integrand (k, x)) μ :=
    fun x => (integrand.continuous.comp
      (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hΦ_cont : Continuous (fun x : C => ∫ k : K, integrand (k, x) ∂μ) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let Oε : Set (K × C) := {p : K × C | ‖integrand p - integrand (p.1, x₀)‖ < ε / 2}
    have hOε_open : IsOpen Oε :=
      isOpen_lt
        ((integrand.continuous.sub
          (integrand.continuous.comp (continuous_fst.prodMk continuous_const))).norm)
        continuous_const
    have hOε_sub : (Set.univ : Set K) ×ˢ ({x₀} : Set C) ⊆ Oε := by
      rintro ⟨k, x⟩ ⟨-, hx⟩
      have hx0 : x = x₀ := Set.mem_singleton_iff.mp hx
      show ‖integrand (k, x) - integrand (k, x₀)‖ < ε / 2
      rw [hx0, sub_self, norm_zero]
      linarith
    obtain ⟨uK, Wx₀, _, hWx₀_open, huK_univ, hx₀_Wx₀, hprod_Oε⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hOε_open hOε_sub
    filter_upwards [hWx₀_open.mem_nhds (hx₀_Wx₀ (Set.mem_singleton x₀))] with x hx
    rw [dist_eq_norm, ← integral_sub (hint_slice x) (hint_slice x₀)]
    have hle : ‖∫ k : K, (integrand (k, x) - integrand (k, x₀)) ∂μ‖ ≤
        (ε / 2) * μ.real Set.univ :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall fun k => by
        have hmem : (k, x) ∈ uK ×ˢ Wx₀ := ⟨huK_univ (Set.mem_univ k), hx⟩
        exact le_of_lt (hprod_Oε hmem))
    have hμ1 : μ.real Set.univ = 1 := by simp [Measure.real]
    rw [hμ1, mul_one] at hle
    linarith
  let Φ : C(C, V →L[ℝ] V) := ⟨fun x => ∫ k : K, integrand (k, x) ∂μ, hΦ_cont⟩
  have hΦ_apply : ∀ x : C, Φ x = ∫ k : K, ι k * F₀ ⟨((k⁻¹ : K) : E) * (x : E), hK_mul_C k⁻¹ x⟩ ∂μ :=
    fun _ => rfl
  have hΦ_one : Φ ⟨1, hK_sub_C K.one_mem⟩ = 1 := by
    rw [hΦ_apply]
    have hcongr : (fun k : K => ι k * F₀ ⟨((k⁻¹ : K) : E) * 1, hK_mul_C k⁻¹ ⟨1, hK_sub_C K.one_mem⟩⟩) =
        fun _ : K => (1 : V →L[ℝ] V) := by
      ext1 k
      have hk1 : (⟨((k⁻¹ : K) : E) * 1, hK_mul_C k⁻¹ ⟨1, hK_sub_C K.one_mem⟩⟩ : C) =
          ⟨((k⁻¹ : K) : E), hK_sub_C k⁻¹.2⟩ := by ext; exact mul_one _
      rw [hk1, hF₀_on_K k⁻¹, ← map_mul, mul_inv_cancel, map_one]
    rw [hcongr, integral_const]
    simp [Measure.real]
  have hΦ_equiv : ∀ (h : K) (x : C),
      Φ ⟨(h : E) * (x : E), hK_mul_C h x⟩ = ι h * Φ x := by
    intro h x
    rw [hΦ_apply, hΦ_apply]
    let Lmul : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) := ContinuousLinearMap.mul ℝ (V →L[ℝ] V) (ι h)
    have hint_x : Integrable (fun k : K => ι k * F₀ ⟨((k⁻¹ : K) : E) * (x : E), hK_mul_C k⁻¹ x⟩) μ :=
      (hι_cont.mul (F₀.continuous.comp
        (((continuous_subtype_val.comp continuous_inv).mul continuous_const).subtype_mk _))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcomm : ι h * ∫ k : K, ι k * F₀ ⟨((k⁻¹ : K) : E) * (x : E), hK_mul_C k⁻¹ x⟩ ∂μ =
        ∫ k : K, ι (h * k) * F₀ ⟨((k⁻¹ : K) : E) * (x : E), hK_mul_C k⁻¹ x⟩ ∂μ := by
      change Lmul (∫ k : K, _ ∂μ) = _
      rw [← Lmul.integral_comp_comm hint_x]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      change ι h * (ι k * _) = _
      rw [← mul_assoc, ← map_mul]
    rw [hcomm, ← integral_mul_left_eq_self
      (fun u : K => ι (h * u) * F₀ ⟨((u⁻¹ : K) : E) * (x : E), hK_mul_C u⁻¹ x⟩) h⁻¹]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    dsimp only
    have hmul1 : h * (h⁻¹ * k) = k := mul_inv_cancel_left h k
    have hsub_eq : (⟨(((h⁻¹ * k)⁻¹ : K) : E) * (x : E), hK_mul_C (h⁻¹ * k)⁻¹ x⟩ : C) =
        ⟨((k⁻¹ : K) : E) * ((h : E) * (x : E)), hK_mul_C k⁻¹ ⟨(h : E) * (x : E), hK_mul_C h x⟩⟩ := by
      ext
      change (((h⁻¹ * k)⁻¹ : K) : E) * (x : E) = ((k⁻¹ : K) : E) * ((h : E) * (x : E))
      simp only [Subgroup.coe_inv, Subgroup.coe_mul]
      group
    rw [hmul1, hsub_eq]
  -- Build left-K-invariant open neighborhood U₁ ⊆ C of 1
  have hK_sub_intC : (K : Set E) ⊆ interior C := by
    intro k hk
    have hopen_k : IsOpen (((k * ·) : E → E) '' interior C₀) :=
      (Homeomorph.mulLeft k).isOpenMap _ isOpen_interior
    have hsub_k : (((k * ·) : E → E) '' interior C₀) ⊆ C := by
      rintro _ ⟨c, hc, rfl⟩
      exact ⟨k, hk, c, interior_subset hc, rfl⟩
    exact mem_interior.mpr ⟨_, hsub_k, hopen_k, ⟨1, mem_interior_iff_mem_nhds.mpr hC₀_nhds, mul_one k⟩⟩
  have htube_sub : (K : Set E) ×ˢ ({1} : Set E) ⊆ {p : E × E | p.1 * p.2 ∈ interior C} := by
    rintro ⟨k, y⟩ ⟨hk, hy⟩
    have hy1 : y = 1 := Set.mem_singleton_iff.mp hy
    show k * y ∈ interior C
    rw [hy1, mul_one]
    exact hK_sub_intC hk
  obtain ⟨uTube, Wx, _, hWx_open, hKuTube, h1Wx, hKWx⟩ :=
    generalized_tube_lemma hKc isCompact_singleton (isOpen_interior.preimage continuous_mul)
      htube_sub
  let U₀ : Set E := (K : Set E) * Wx
  have hU₀_open : IsOpen U₀ := hWx_open.mul_left
  have h1U₀ : (1 : E) ∈ U₀ := ⟨1, K.one_mem, 1, h1Wx (Set.mem_singleton 1), mul_one 1⟩
  have hU₀_sub_C : U₀ ⊆ C := by
    rintro _ ⟨k, hk, w, hw, rfl⟩
    have hmem : (k, w) ∈ uTube ×ˢ Wx := ⟨hKuTube hk, hw⟩
    exact interior_subset (hKWx hmem)
  have hU₀_left : ∀ (k : K), ∀ {x : E}, x ∈ U₀ → (k : E) * x ∈ U₀ := by
    rintro k _ ⟨k', hk', w, hw, rfl⟩
    exact ⟨(k : E) * k', K.mul_mem k.2 hk', w, hw, mul_assoc (k : E) k' w⟩
  let ΦU₀ : C(U₀, V →L[ℝ] V) :=
    ⟨fun x => Φ ⟨x.1, hU₀_sub_C x.2⟩, Φ.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  let Wsub : Set U₀ := ΦU₀ ⁻¹' Wmat
  have hWsub_open : IsOpen Wsub := hWmat_open.preimage ΦU₀.continuous
  let U₁ : Set E := ((↑) : U₀ → E) '' Wsub
  have hU₁_open : IsOpen U₁ := hU₀_open.isOpenMap_subtype_val Wsub hWsub_open
  have h1_Wsub : (⟨1, h1U₀⟩ : U₀) ∈ Wsub := by
    show Φ ⟨1, hU₀_sub_C h1U₀⟩ ∈ Wmat
    rw [hΦ_one]
    exact h1_Wmat
  have h1U₁ : (1 : E) ∈ U₁ := ⟨⟨1, h1U₀⟩, h1_Wsub, rfl⟩
  have hU₁_sub_U₀ : U₁ ⊆ U₀ := by rintro _ ⟨u, -, rfl⟩; exact u.2
  have hU₁_sub_C : U₁ ⊆ C := hU₁_sub_U₀.trans hU₀_sub_C
  have hU₁_in_Wmat : ∀ (x : E) (hx : x ∈ U₁), Φ ⟨x, hU₁_sub_C hx⟩ ∈ Wmat := by
    rintro _ ⟨u, hu, rfl⟩; exact hu
  have hU₁_left : ∀ (k : K), ∀ {x : E}, x ∈ U₁ → (k : E) * x ∈ U₁ := by
    intro k x hx
    have hkx_U₀ : (k : E) * x ∈ U₀ := hU₀_left k (hU₁_sub_U₀ hx)
    refine ⟨⟨(k : E) * x, hkx_U₀⟩, ?_, rfl⟩
    show Φ ⟨(k : E) * x, hU₀_sub_C hkx_U₀⟩ ∈ Wmat
    have heq : (⟨(k : E) * x, hU₀_sub_C hkx_U₀⟩ : C) =
        ⟨(k : E) * (⟨x, hU₁_sub_C hx⟩ : C), hK_mul_C k ⟨x, hU₁_sub_C hx⟩⟩ := rfl
    rw [heq, hΦ_equiv k ⟨x, hU₁_sub_C hx⟩]
    exact hWmat_left k (hU₁_in_Wmat x hx)
  let ψ : U₁ → K := fun u => r (Φ ⟨u.1, hU₁_sub_C u.2⟩)
  have hψ_cont : Continuous ψ :=
    hr_cont.comp_continuous
      (Φ.continuous.comp (continuous_subtype_val.subtype_mk _))
      (fun u => hU₁_in_Wmat u.1 u.2)
  have hψ_one : ψ ⟨1, h1U₁⟩ = 1 := by
    dsimp only [ψ]
    rw [hΦ_one, hr_one]
  have hψ_equiv : ∀ (k : K) (u : U₁),
      ψ ⟨(k : E) * u.1, hU₁_left k u.2⟩ = k * ψ u := by
    intro k u
    dsimp only [ψ]
    have heq : (⟨(k : E) * u.1, hU₁_sub_C (hU₁_left k u.2)⟩ : C) =
        ⟨(k : E) * (⟨u.1, hU₁_sub_C u.2⟩ : C), hK_mul_C k ⟨u.1, hU₁_sub_C u.2⟩⟩ := rfl
    rw [heq, hΦ_equiv k ⟨u.1, hU₁_sub_C u.2⟩]
    exact hr_equiv k (hU₁_in_Wmat u.1 u.2)
  let secU₁ : C(U₁, E) :=
    ⟨fun u => ((ψ u : K) : E)⁻¹ * u.1,
     ((continuous_subtype_val.comp hψ_cont).inv).mul continuous_subtype_val⟩
  have hsec_one : secU₁ ⟨1, h1U₁⟩ = 1 := by
    change ((ψ ⟨1, h1U₁⟩ : K) : E)⁻¹ * 1 = 1
    rw [hψ_one]; simp
  have hsec_mk : ∀ u : U₁, (QuotientGroup.mk (secU₁ u) : E ⧸ K) = QuotientGroup.mk u.1 := by
    intro u
    change (QuotientGroup.mk (((ψ u : K) : E)⁻¹ * u.1) : E ⧸ K) = QuotientGroup.mk u.1
    rw [QuotientGroup.eq]
    have hinv : (((ψ u : K) : E)⁻¹ * u.1)⁻¹ * u.1 = u.1⁻¹ * ((ψ u : K) : E) * (u.1⁻¹)⁻¹ := by group
    rw [hinv]
    exact hK_norm.conj_mem _ (ψ u).2 u.1⁻¹
  have hsec_const : ∀ u₁ u₂ : U₁,
      (QuotientGroup.mk u₁.1 : E ⧸ K) = QuotientGroup.mk u₂.1 → secU₁ u₁ = secU₁ u₂ := by
    intro u₁ u₂ hmk
    have hmem : (u₁.1)⁻¹ * u₂.1 ∈ K := QuotientGroup.eq.mp hmk
    have hconj : u₁.1 * ((u₁.1)⁻¹ * u₂.1) * (u₁.1)⁻¹ ∈ K :=
      hK_norm.conj_mem _ hmem u₁.1
    have hsimp : u₁.1 * ((u₁.1)⁻¹ * u₂.1) * (u₁.1)⁻¹ = u₂.1 * (u₁.1)⁻¹ := by group
    rw [hsimp] at hconj
    let k : K := ⟨u₂.1 * (u₁.1)⁻¹, hconj⟩
    have hu₂_eq : u₂ = ⟨(k : E) * u₁.1, hU₁_left k u₁.2⟩ := by
      ext
      change u₂.1 = (u₂.1 * (u₁.1)⁻¹) * u₁.1
      group
    rw [hu₂_eq]
    change secU₁ u₁ = (((ψ ⟨(k : E) * u₁.1, hU₁_left k u₁.2⟩ : K) : E)⁻¹ * ((k : E) * u₁.1))
    rw [hψ_equiv k u₁]
    change ((ψ u₁ : K) : E)⁻¹ * u₁.1 = (((k * ψ u₁ : K) : E))⁻¹ * ((k : E) * u₁.1)
    rw [Subgroup.coe_mul]
    group
  -- Descend secU₁ along QuotientGroup.mk to V := mk '' U₁
  let Vset : Set (E ⧸ K) := (QuotientGroup.mk : E → E ⧸ K) '' U₁
  have hVset_open : IsOpen Vset := QuotientGroup.isOpenMap_coe (N := K) U₁ hU₁_open
  have h1_Vset : (1 : E ⧸ K) ∈ Vset := ⟨1, h1U₁, rfl⟩
  classical
  let s : E ⧸ K → E := fun v =>
    if hv : v ∈ Vset then secU₁ ⟨Classical.choose hv, (Classical.choose_spec hv).1⟩ else 1
  have hs_on_mk : ∀ u : U₁, s (QuotientGroup.mk u.1) = secU₁ u := by
    intro u
    have hv : (QuotientGroup.mk u.1 : E ⧸ K) ∈ Vset := ⟨u.1, u.2, rfl⟩
    dsimp only [s]
    rw [dif_pos hv]
    apply hsec_const
    exact (Classical.choose_spec hv).2
  have hs_one : s 1 = 1 := by
    have h1eq : (1 : E ⧸ K) = QuotientGroup.mk (⟨1, h1U₁⟩ : U₁).1 := rfl
    rw [h1eq, hs_on_mk ⟨1, h1U₁⟩, hsec_one]
  have hs_sec : ∀ v ∈ Vset, (QuotientGroup.mk (s v) : E ⧸ K) = v := by
    intro v hv
    dsimp only [s]
    rw [dif_pos hv, hsec_mk]
    exact (Classical.choose_spec hv).2
  have hs_cont : ContinuousOn s Vset := by
    rw [continuousOn_iff_continuous_restrict]
    let pRes : U₁ → Vset := fun u => ⟨QuotientGroup.mk u.1, ⟨u.1, u.2, rfl⟩⟩
    have hp_surj : Function.Surjective pRes := by
      rintro ⟨v, x, hxU₁, rfl⟩
      exact ⟨⟨x, hxU₁⟩, rfl⟩
    have hp_cont : Continuous pRes :=
      (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
    have hp_open : IsOpenMap pRes := by
      intro O hO
      let OE : Set E := ((↑) : U₁ → E) '' O
      have hOE_open : IsOpen OE := hU₁_open.isOpenMap_subtype_val O hO
      let OV : Set (E ⧸ K) := (QuotientGroup.mk : E → E ⧸ K) '' OE
      have hOV_open : IsOpen OV := QuotientGroup.isOpenMap_coe (N := K) OE hOE_open
      have himg : pRes '' O = ((↑) : Vset → E ⧸ K) ⁻¹' OV := by
        ext ⟨v, hv⟩
        simp only [pRes, Set.mem_image, Set.mem_preimage, OV, OE]
        constructor
        · rintro ⟨u, huO, hpu⟩
          exact ⟨u.1, ⟨u, huO, rfl⟩, congrArg Subtype.val hpu⟩
        · rintro ⟨x, ⟨u, huO, rfl⟩, hxv⟩
          exact ⟨u, huO, Subtype.ext hxv⟩
      rw [himg]
      exact hOV_open.preimage continuous_subtype_val
    have hp_quot : Topology.IsQuotientMap pRes :=
      hp_open.isQuotientMap hp_cont hp_surj
    rw [hp_quot.continuous_iff]
    have hcomp : Vset.domRestrict s ∘ pRes = secU₁ := by
      ext u
      change s (QuotientGroup.mk u.1) = secU₁ u
      exact hs_on_mk u
    rw [hcomp]
    exact secU₁.continuous
  exact ⟨Vset, s, hVset_open, h1_Vset, hs_cont, hs_one, hs_sec⟩

end OMA.P_mo_289631_R1_H2

theorem OMA.solution : OMA.R_mo_289631_R1.H2 :=
  OMA.P_mo_289631_R1_H2.h2_proof
/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      'License' shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      'Licensor' shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      'Legal Entity' shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      'control' means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      'You' (or 'Your') shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      'Source' form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      'Object' form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      'Work' shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      'Derivative Works' shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      'Contribution' shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to the Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, 'submitted'
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purposes of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as 'Not a Contribution.'

      'Contributor' shall mean Licensor and any individual or Legal Entity
      authorized to submit on behalf of the Contributor and whose
      Contribution has been incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) were submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or indirect patent infringement, then any patent licenses
      granted to You under this License under this License for that Work
      shall terminate as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright notices, patent notices,
          and trademarks that are in the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Work; and

      (d) If the Work includes a 'NOTICE' text file as part of its
          distribution, You must retain, in any Derivative Works that
          You distribute, a readable copy of the attribution notices
          contained within such NOTICE file, excluding those notices
          that do not pertain to any part of the Work, in at least one
          of the following places: within a NOTICE file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own NOTICE
          notices within Derivative Works, alongside or as a separate
          text file from the Work, provided that such additional
          notices cannot be construed as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, or distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor for inclusion in the Work shall be under the
      terms and conditions of this License, without any additional terms
      or conditions. Notwithstanding the above, nothing herein shall
      supersede or modify the terms of any separate license agreement you
      may have executed with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, or service marks of the Licensor, except as required
      for reasonable and customary use in describing the origin of the Work
      and reproducing the content of the Work.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contribution) on an 'AS IS' BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of the Work and carrying out the License.

   8. Limitation of Liability. In no event and under no Legal Entity
      shall any Contributor be liable to You for damages, including any
      direct, indirect, incidental, or consequential damages of any
      character arising as of this License or out of the use or inability
      to use the Work (including but not limited to damages for loss of
      profit, loss of goodwill, loss of data or work stoppage, computer
      failure or malfunction, or any other commercial damages or losses),
      even if such Contributor has been advised of the possibility of
      such damages.

   9. Accepting Warranty or Liability. While redistributing
      the Work or Derivative Works thereof, You may act only on Your own
      basis, and not on behalf of any Contributor. You may accept
      support, warranty, or indemnity obligations for any such
      obligations, and only if You agree to indemnify, defend, and
      hold each Contributor harmless for any liability incurred by, or
      claims asserted against, such Contributor by reason of your accepting
      any such warranty or liability.

   END OF TERMS AND CONDITIONS

   Copyright 2026 Nearly-spanning-Lovasz contributors (Bucic, Christoph, Pokrovskiy, Steiner)

   Licensed under the Apache License, Version 2.0 (the 'License');
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an 'AS IS' BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
