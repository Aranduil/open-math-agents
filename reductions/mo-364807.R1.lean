import OMAStatements.S_mo_364807

-- Reduction mo-364807.R1 of Isometric immersions of $\mathbb{S}^n$ into $\mathbb{S}^{2n}$
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_364807_R1

open scoped ContDiff InnerProductSpace
open Set Filter Topology

/-
The proof separates a local Taylor expansion from a global problem about a
Euclidean isometric immersion with a specified leading term at infinity.
The derivative of the radial extension is isometric. Its chord inequality
gives a supporting half-space for each sum of opposite images. If such a
sum is zero, equality and differentiation give rigidity (the antipodal
observation of @qadmium on the board). Otherwise compactness gives a
strictly positive height. Choose a minimum p and use the level

    inner (g p) (g z) - inner p z = 1

to parametrize a Euclidean immersion on the entire tangent plane at p.
Diagonalizing the second derivative in the normal space gives the
coordinate squares in H2. The diagonalizing change on the domain need
not preserve the inner product.
-/

/- H1 concerns a germ at zero. Along the line r v write B for the second
derivative of u at zero. Differentiating the metric gives normality and
the flat Gauss identity. The expected fourth-order coefficient of
inner (u 0) (u (r v)) - 1 is the squared norm of B v v divided by 24.
The height inequality makes this positive off zero. After division by
r to the fourth power, set r = s d and solve for d near its positive
root by the implicit function theorem. The coefficient c is d at s = 0
divided by two. -/

/- H2 only concerns two maps between Euclidean n-spaces. In the variables
x = v / s^3 their rescaled deviations must extend smoothly to s = 0.
The given value of S fixes the angular dependence as well as the growth
of the transverse component. The issue is smooth existence on all of the
domain, including its bounded part. -/

def H1 : Prop :=
  ∀ (n : ℕ),
    let V := EuclideanSpace ℝ (Fin n)
    let F := EuclideanSpace ℝ (Fin (2 * n + 1))
    ∀ (u : V → F) (a : F), ContDiff ℝ ∞ u → 0 < ⟪a, u 0⟫_ℝ →
      (∀ᶠ x in 𝓝 (0 : V), ‖u x‖ ^ 2 = 1 + ‖x‖ ^ 2 ∧
        (∀ w, ‖fderiv ℝ u x w‖ = ‖w‖) ∧ ⟪a, u 0⟫_ℝ * ‖u x‖ ≤ ⟪a, u x⟫_ℝ) →
      let L := fderiv ℝ u 0
      ∃ B : V →L[ℝ] V →L[ℝ] F,
        (∀ v, ⟪u 0, L v⟫_ℝ = 0) ∧ (∀ v w, B v w = B w v) ∧
        (∀ v w, ⟪u 0, B v w⟫_ℝ = 0 ∧ ∀ x, ⟪L x, B v w⟫_ℝ = 0) ∧
        (∀ v w, ⟪B v v, B w w⟫_ℝ = ‖B v w‖ ^ 2) ∧
        (∀ v, v ≠ 0 → 0 < ⟪a, B v v⟫_ℝ) ∧
        ∀ v : V, v ≠ 0 → ∃ (c : ℝ) (R : ℝ × V → F), 0 < c ∧
          c ^ 3 * ‖B v v‖ ^ 2 = 3 ∧ R (0, v) = c • B v v ∧
          ContDiffAt ℝ ∞ R (0, v) ∧
          ∀ᶠ z in 𝓝 ((0 : ℝ), v), 0 < z.1 → ∃ r : ℝ, 0 < r ∧
            ⟪u 0, u (r • z.2)⟫_ℝ - 1 = z.1 ^ 3 * r ∧
            R z = (z.1 * r)⁻¹ • (u (r • z.2) - u 0 - r • L z.2) - z.1 ^ 2 • u 0

def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    let V := EuclideanSpace ℝ (Fin n)
    ∀ (Z W : V → V) (T : V ≃L[ℝ] V), ContDiff ℝ ∞ Z → ContDiff ℝ ∞ W →
      (∀ x v, ‖fderiv ℝ Z x v‖ ^ 2 + ‖fderiv ℝ W x v‖ ^ 2 = ‖v‖ ^ 2) →
      (∀ v : V, v ≠ 0 → ∃ (c : ℝ) (R S : ℝ × V → V),
        0 < c ∧ c * ‖S (0, v)‖ ^ 2 = 3 ∧ R (0, v) = 0 ∧
        (∀ i, S (0, v) i = c * (T v i) ^ 2) ∧
        ContDiffAt ℝ ∞ R (0, v) ∧ ContDiffAt ℝ ∞ S (0, v) ∧
        ∀ᶠ z in 𝓝 ((0 : ℝ), v), 0 < z.1 →
          R z = z.1 ^ 2 • (Z ((z.1 ^ 3)⁻¹ • z.2) - (z.1 ^ 3)⁻¹ • z.2) ∧
          S z = z.1 ^ 2 • W ((z.1 ^ 3)⁻¹ • z.2)) → False

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma unitTangent {u : E → F} {x : E} {D : E →L[ℝ] F}
    (du : HasFDerivAt u D x) (hu : ∀ᶠ z in 𝓝 x, ‖u z‖ = 1) (v : E) :
    ⟪u x, D v⟫_ℝ = 0 := by
  have eq : (fun z => ⟪u z, u z⟫_ℝ) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hu] with z hz
    rw [real_inner_self_eq_norm_sq, hz, one_pow]
  have he := (du.inner ℝ du).unique ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq eq)
  have hv := DFunLike.congr_fun he v
  simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, zero_apply] at hv
  rw [real_inner_comm (u x)] at hv
  linarith

lemma radialPythagoras (u w : E) (hu : ‖u‖ = 1) (hw : ⟪u, w⟫_ℝ = 0) (a b : ℝ) :
    ‖a • w + b • u‖ ^ 2 = (|a| * ‖w‖) ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, real_inner_comm u, hw,
    norm_smul, norm_smul, hu, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, sq_abs]
  ring

lemma coneDefect {g : E → F} (hn : ∀ x, ‖g x‖ = ‖x‖)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ g x ∧ ∀ v, ‖fderiv ℝ g x v‖ = ‖v‖)
    (x y : E) : ⟪x, y⟫_ℝ ≤ ⟪g x, g y⟫_ℝ := by
  have h : ‖g x - g y‖ ≤ ‖x - y‖ := by
    by_cases he : (0 : E) ∈ segment ℝ y x
    · have e := (mem_segment_iff_wbtw.mp he).dist_add_dist
      rw [dist_zero_right, dist_zero_left, dist_comm y x, dist_eq_norm] at e
      rw [← e, add_comm]
      simpa only [hn] using norm_sub_le (g x) (g y)
    have hne : ∀ z ∈ segment ℝ y x, z ≠ 0 := fun z hz h0 => he (h0 ▸ hz)
    have hbound : ∀ z ∈ segment ℝ y x, ‖fderiv ℝ g z‖ ≤ 1 := by
      intro z hz
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v =>
        le_of_eq (by rw [(hd z (hne z hz)).2 v, one_mul])
    simpa only [one_mul] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hd z (hne z hz)).1) hbound (convex_segment y x)
        (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sub_sq_real, norm_sub_sq_real, hn, hn] at h2
  linarith

lemma coneExtension {f : E → F}
    (hf : ∀ x, ‖x‖ = 1 → ContDiffAt ℝ ∞ f x)
    (hn : ∀ x, ‖x‖ = 1 → ‖f x‖ = 1)
    (hi : ∀ x, ‖x‖ = 1 → ∀ v, ⟪x, v⟫_ℝ = 0 → ‖fderiv ℝ f x v‖ = ‖v‖) :
    ∃ g : E → F, (∀ x, ‖x‖ = 1 → g x = f x) ∧ (∀ x, ‖g x‖ = ‖x‖) ∧
      (∀ x, g x = ‖x‖ • g (‖x‖⁻¹ • x)) ∧
      (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ g x ∧ ∀ v, ‖fderiv ℝ g x v‖ = ‖v‖) := by
  let u : E → E := fun x => ‖x‖⁻¹ • x
  have hu : ∀ x, x ≠ 0 → ‖u x‖ = 1 := by
    intro x hx
    simp only [u, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hex : ∀ x, ‖x‖ • u x = x := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x
  let g : E → F := fun x => ‖x‖ • f (u x)
  refine ⟨g, fun x hx => by simp [g, u, hx], ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · simp [g, hx]
    · rw [show g x = ‖x‖ • f (u x) from rfl, norm_smul, norm_norm, hn _ (hu _ hx), mul_one]
  · intro x
    by_cases hx : x = 0
    · simp [g, hx]
    have hgu : g (u x) = f (u x) := by
      change ‖u x‖ • f (‖u x‖⁻¹ • u x) = _
      rw [hu x hx, inv_one, one_smul, one_smul]
    exact congrArg (fun z => ‖x‖ • z) hgu.symm
  intro x hx
  have did : ContDiffAt ℝ ∞ (id : E → E) x := contDiffAt_id
  have dr : ContDiffAt ℝ ∞ (fun z : E => ‖z‖) x := did.norm ℝ hx
  have du : ContDiffAt ℝ ∞ u x := (dr.inv (norm_ne_zero_iff.mpr hx)).smul did
  have df := hf (u x) (hu x hx)
  refine ⟨dr.smul (df.comp x du), ?_⟩
  intro v
  have dR := (dr.differentiableAt (by simp)).hasFDerivAt
  have dU := (du.differentiableAt (by simp)).hasFDerivAt
  have dF := (df.differentiableAt (by simp)).hasFDerivAt.comp x dU
  have evt : ∀ᶠ z in 𝓝 x, ‖u z‖ = 1 := by
    filter_upwards [eventually_ne_nhds hx] with z hz using hu _ hz
  have v1 := unitTangent dU evt v
  have v2 := unitTangent dF (evt.mono fun z hz => hn _ hz) v
  have e1 := (dR.smul dU).unique ((hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq
    (Eventually.of_forall hex))
  have e2 : fderiv ℝ g x = _ := (dR.smul dF).fderiv
  have ev := DFunLike.congr_fun e1 v
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at ev
  have hsq : ‖fderiv ℝ g x v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [e2, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, Function.comp_apply, radialPythagoras _ _ (hn _ (hu _ hx)) v2,
      ContinuousLinearMap.comp_apply, hi _ (hu _ hx) _ v1, ← radialPythagoras _ _ (hu _ hx) v1, ev]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma coneContact {g : E → F} (hn : ∀ x, ‖g x‖ = ‖x‖)
    (h : ∀ x y, ⟪x, y⟫_ℝ ≤ ⟪g x, g y⟫_ℝ)
    {x : E} (hd : DifferentiableAt ℝ g x) (hi : ∀ v, ‖fderiv ℝ g x v‖ = ‖v‖)
    (y : E) (he : ⟪x, y⟫_ℝ = ⟪g x, g y⟫_ℝ) : fderiv ℝ g x y = g y := by
  have hm : IsLocalMin (fun z => ⟪g z, g y⟫_ℝ - ⟪z, y⟫_ℝ) x := by
    apply Eventually.mono (Eventually.of_forall fun z => h z y)
    intro z hz
    dsimp
    linarith
  have df := (hd.hasFDerivAt.inner ℝ (hasFDerivAt_const (g y) x)).sub
    ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_const y x))
  have h0 := DFunLike.congr_fun (hm.hasFDerivAt_eq_zero df) y
  simp only [sub_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, zero_apply, inner_zero_right, zero_add,
    ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] at h0
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hsq := norm_sub_sq_real (fderiv ℝ g x y) (g y)
  rw [hi, hn] at hsq
  nlinarith

lemma antipodalRigid {g : E → F} (hn : ∀ x, ‖g x‖ = ‖x‖)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ g x ∧ ∀ v, ‖fderiv ℝ g x v‖ = ‖v‖)
    {x : E} (hx : x ≠ 0) (ha : g x + g (-x) = 0) :
    ∀ y, fderiv ℝ g x y = g y := by
  intro y
  have h := coneDefect hn hd
  apply coneContact hn h (hd x hx).1 (hd x hx).2
  have hp := h (-x) y
  have hsum := congrArg (fun z => ⟪z, g y⟫_ℝ) ha
  simp only [inner_add_left, inner_zero_left] at hsum
  rw [inner_neg_left] at hp
  linarith [h x y]

lemma strictHemisphere [FiniteDimensional ℝ E] {g : E → F}
    (hn : ∀ x, ‖g x‖ = ‖x‖)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ g x ∧ ∀ v, ‖fderiv ℝ g x v‖ = ‖v‖)
    (ha : ∀ x, ‖x‖ = 1 → g x + g (-x) ≠ 0) :
    ∃ a : F, ∀ x, ‖x‖ = 1 → 0 < ⟪a, g x⟫_ℝ := by
  let w : E → F := fun z => g z + g (-z)
  have hs : ∀ z y, 0 ≤ ⟪w z, g y⟫_ℝ := by
    intro z y
    have h := coneDefect hn hd (-z) y
    rw [inner_neg_left] at h
    simp only [w, inner_add_left]
    linarith [coneDefect hn hd z y]
  have hp : ∀ x, ‖x‖ = 1 → 0 < ⟪w x, g x⟫_ℝ := by
    intro x hx
    have h := sq_pos_of_pos (norm_pos_iff.mpr (ha x hx))
    rw [norm_add_sq_real, hn, hn, norm_neg] at h
    simp only [w, inner_add_left, real_inner_self_eq_norm_sq, hn, real_inner_comm (g x) (g (-x))]
    linarith
  let s := Metric.sphere (0 : E) 1
  have hc : IsCompact (g '' s) := by
    apply (isCompact_sphere (0 : E) 1).image_of_continuousOn
    intro x hx
    exact (hd x (by rintro rfl; simpa using mem_sphere_zero_iff_norm.mp hx)).1.continuousAt.continuousWithinAt
  let U : E → Set F := fun z => {y | 0 < ⟪w z, y⟫_ℝ}
  have ho : ∀ z, IsOpen (U z) := fun z =>
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hcov : g '' s ⊆ ⋃ z, U z := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion.mpr ⟨x, hp x (mem_sphere_zero_iff_norm.mp hx)⟩
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U ho hcov
  refine ⟨∑ z ∈ t, w z, ?_⟩
  intro x hx
  have hm := ht (mem_image_of_mem g (show x ∈ s from mem_sphere_zero_iff_norm.mpr hx))
  rw [sum_inner]
  obtain ⟨z, hz⟩ := mem_iUnion.mp hm
  obtain ⟨hz1, hz2⟩ := mem_iUnion.mp hz
  exact Finset.sum_pos' (fun i _ => hs i x) ⟨z, hz1, hz2⟩

lemma coneSupport {g : E → F} {p : E} (hd : DifferentiableAt ℝ g p)
    (a : F) (b : E) (h : ∀ x, ⟪b, x⟫_ℝ ≤ ⟪a, g x⟫_ℝ) (he : ⟪a, g p⟫_ℝ = ⟪b, p⟫_ℝ)
    (v : E) : ⟪a, fderiv ℝ g p v⟫_ℝ = ⟪b, v⟫_ℝ := by
  have hmin : IsLocalMin (fun z => ⟪a, g z⟫_ℝ - ⟪b, z⟫_ℝ) p := by
    apply Eventually.mono (Eventually.of_forall h)
    intro z hz
    dsimp
    rw [he, sub_self]
    exact sub_nonneg.mpr hz
  have df := ((hasFDerivAt_const a p).inner ℝ hd.hasFDerivAt).sub
    ((hasFDerivAt_const b p).inner ℝ (hasFDerivAt_id p))
  have h0 := DFunLike.congr_fun (hmin.hasFDerivAt_eq_zero df) v
  simpa [fderivInnerCLM_apply, sub_eq_zero] using h0

lemma minSupport {g : E → F}
    (hn : ∀ x, ‖g x‖ = ‖x‖)
    (hhom : ∀ x, g x = ‖x‖ • g (‖x‖⁻¹ • x))
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ g x ∧ ∀ v, ‖fderiv ℝ g x v‖ = ‖v‖)
    (a : F) (p : E) (hp : ‖p‖ = 1) (hc : 0 < ⟪a, g p⟫_ℝ)
    (hm : ∀ y, ‖y‖ = 1 → ⟪a, g p⟫_ℝ ≤ ⟪a, g y⟫_ℝ) :
    ∀ x, ‖x‖ = 1 → x ≠ p → ⟪p, x⟫_ℝ < ⟪g p, g x⟫_ℝ := by
  let c := ⟪a, g p⟫_ℝ
  have h := coneDefect hn hd
  have hmin : ∀ x, ⟪c • p, x⟫_ℝ ≤ ⟪a, g x⟫_ℝ := by
    intro x
    rw [hhom x, real_inner_smul_right, real_inner_smul_left]
    by_cases hx : x = 0
    · simp [hx]
    have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hb := real_inner_le_norm p x
    rw [hp, one_mul] at hb
    refine (mul_le_mul_of_nonneg_left hb hc.le).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hm _ hu) (norm_nonneg _)
  have hp0 : p ≠ 0 := by intro e; simp [e] at hp
  intro x hx hxp
  refine (h p x).lt_of_ne ?_
  intro he
  have h0 : ⟪a, g p⟫_ℝ = ⟪c • p, p⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hp, one_pow, mul_one]
  have hdv := coneSupport (hd p hp0).1 a (c • p) hmin h0 x
  rw [coneContact hn h (hd p hp0).1 (hd p hp0).2 x he, real_inner_smul_left] at hdv
  have hw := hm x hx
  rw [hdv] at hw
  have hdist := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxp)))
  rw [norm_sub_sq_real, hp, hx] at hdist
  dsimp [c] at hw
  nlinarith

lemma coneShort {g : E → F} (hn : ∀ x, ‖g x‖ = ‖x‖)
    (h : ∀ x y, ⟪x, y⟫_ℝ ≤ ⟪g x, g y⟫_ℝ) (x y : E) :
    ‖g x - g y‖ ≤ ‖x - y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, norm_sub_sq_real, hn, hn]
  linarith [h x y]

lemma coneRegular {g : E → F} {p z : E}
    (hn : ∀ x, ‖g x‖ = ‖x‖)
    (h : ∀ x y, ⟪x, y⟫_ℝ ≤ ⟪g x, g y⟫_ℝ)
    (hd : DifferentiableAt ℝ g z)
    (hi : ∀ v, ‖fderiv ℝ g z v‖ = ‖v‖)
    (hz : ⟪g p, g z⟫_ℝ - ⟪p, z⟫_ℝ = 1) :
    ⟪g p, fderiv ℝ g z p⟫_ℝ ≠ ⟪p, p⟫_ℝ := by
  intro he
  have e : fderiv ℝ g z p = g p := by
    have hs := norm_sub_sq_real (g p) (fderiv ℝ g z p)
    rw [hi, hn, he, real_inner_self_eq_norm_sq] at hs
    symm
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith
  have heq := coneSupport hd (g z) z (h z)
    (by rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn]) p
  rw [e, real_inner_comm (g p), real_inner_comm p] at heq
  linarith

lemma coneLevelNe {g : E → F} {p z : E} (hn : ∀ x, ‖g x‖ = ‖x‖)
    (hz : ⟪g p, g z⟫_ℝ - ⟪p, z⟫_ℝ = 1) : z ≠ 0 := by
  intro h0
  have hg0 : g 0 = 0 := norm_eq_zero.mp (by rw [hn, norm_zero])
  simp [h0, hg0] at hz

lemma coneUnique {g : E → F} {p : E} (hp : ‖p‖ = 1)
    (hn : ∀ x, ‖g x‖ = ‖x‖)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ g x ∧ ∀ v, ‖fderiv ℝ g x v‖ = ‖v‖)
    (x : E) (t s : ℝ)
    (ht : ⟪g p, g (x + t • p)⟫_ℝ - ⟪p, x + t • p⟫_ℝ = 1)
    (hs : ⟪g p, g (x + s • p)⟫_ℝ - ⟪p, x + s • p⟫_ℝ = 1) : t = s := by
  let z := x + t • p
  let y := x + s • p
  have hyz : y - z = (s - t) • p := by simp [y, z, sub_smul]
  have h := coneDefect hn hd
  obtain ⟨d, i⟩ := hd z (coneLevelNe hn ht)
  have k : ⟪g p, g y - g z⟫_ℝ = s - t := by
    rw [inner_sub_right]
    have hz : ⟪p, y⟫_ℝ - ⟪p, z⟫_ℝ = s - t := by
      rw [← inner_sub_right, hyz, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
      ring
    change ⟪g p, g z⟫_ℝ - ⟪p, z⟫_ℝ = 1 at ht
    change ⟪g p, g y⟫_ℝ - ⟪p, y⟫_ℝ = 1 at hs
    linarith
  have low := abs_real_inner_le_norm (g p) (g y - g z)
  rw [k, hn, hp, one_mul] at low
  have eq : ‖g y - g z‖ = ‖y - z‖ := by
    refine le_antisymm (coneShort hn h y z) ?_
    rwa [hyz, norm_smul, hp, mul_one, Real.norm_eq_abs]
  have ep : ⟪z, y⟫_ℝ = ⟪g z, g y⟫_ℝ := by
    have e := congrArg (fun a : ℝ => a ^ 2) eq
    rw [norm_sub_sq_real, norm_sub_sq_real, hn, hn, real_inner_comm z y,
      real_inner_comm (g z) (g y)] at e
    linarith
  have e1 := coneContact hn h d i y ep
  have e2 := coneContact hn h d i z
    (by rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn])
  rw [← e1, ← e2, ← map_sub, hyz, map_smul, real_inner_smul_right] at k
  have hr := coneRegular hn h d i ht
  rw [real_inner_self_eq_norm_sq, hp, one_pow] at hr
  change ⟪g p, fderiv ℝ g z p⟫_ℝ ≠ 1 at hr
  by_contra hne
  exact (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hne)) (sub_ne_zero.mpr hr)) (by linarith)

lemma coneContinuous {g : E → F} (hn : ∀ x, ‖g x‖ = ‖x‖)
    (h : ∀ x y, ⟪x, y⟫_ℝ ≤ ⟪g x, g y⟫_ℝ) : Continuous g := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [dist_eq_norm] using coneShort hn h x y

lemma coneExists {g : E → F} {p : E} (hp : ‖p‖ = 1)
    (hn : ∀ x, ‖g x‖ = ‖x‖)
    (hhom : ∀ x, g x = ‖x‖ • g (‖x‖⁻¹ • x))
    (h : ∀ x y, ⟪x, y⟫_ℝ ≤ ⟪g x, g y⟫_ℝ)
    (ha : -1 < ⟪g p, g (-p)⟫_ℝ) (x : E) (hx : ⟪p, x⟫_ℝ = 0) :
    ∃ t : ℝ, ⟪g p, g (x + t • p)⟫_ℝ - ⟪p, x + t • p⟫_ℝ = 1 := by
  let H : ℝ → ℝ := fun t => ⟪g p, g (x + t • p)⟫_ℝ - ⟪p, x + t • p⟫_ℝ
  have hH : Continuous H := by
    have hg := coneContinuous hn h
    unfold H
    fun_prop
  have ep : ∀ t : ℝ, ⟪p, x + t • p⟫_ℝ = t := by
    intro t
    rw [inner_add_right, hx, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
    ring
  let b := ‖x‖ ^ 2
  have hb : H b ≤ 1 := by
    have hh := real_inner_le_norm (g p) (g (x + b • p))
    rw [hn, hn, hp, one_mul] at hh
    have sq := norm_add_sq_real x (b • p)
    rw [real_inner_smul_right, real_inner_comm p x, hx, norm_smul, hp, mul_one,
      Real.norm_eq_abs, sq_abs] at sq
    have hb0 : 0 ≤ b := sq_nonneg _
    change ⟪g p, g (x + b • p)⟫_ℝ - ⟪p, x + b • p⟫_ℝ ≤ 1
    rw [ep]
    have e : ‖x‖ ^ 2 = b := rfl
    nlinarith
  let r := (1 + ‖x‖) / (1 + ⟪g p, g (-p)⟫_ℝ)
  have he : 0 < 1 + ⟪g p, g (-p)⟫_ℝ := by linarith
  have hr : 0 < r := div_pos (by positivity) he
  have hgr : g (-r • p) = r • g (-p) := by
    have nr : ‖-r • p‖ = r := by
      rw [norm_smul, hp, mul_one, norm_neg, Real.norm_eq_abs, abs_of_pos hr]
    rw [hhom (-r • p), nr, neg_smul, smul_neg, inv_smul_smul₀ hr.ne']
  have hlow : 1 ≤ H (-r) := by
    have hh := real_inner_le_norm (g p) (g (-r • p) - g (x + -r • p))
    have kk := coneShort hn h (-r • p) (x + -r • p)
    have e : -r • p - (x + -r • p) = -x := by abel
    rw [e, norm_neg, hgr] at kk
    rw [hn, hp, one_mul, inner_sub_right, hgr, real_inner_smul_right] at hh
    have eq : r * (1 + ⟪g p, g (-p)⟫_ℝ) = 1 + ‖x‖ := div_mul_cancel₀ _ he.ne'
    unfold H
    rw [ep]
    linarith
  exact intermediate_value_univ b (-r) hH (show (1 : ℝ) ∈ Icc (H b) (H (-r)) from ⟨hb, hlow⟩)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma scalarInvertible (f : ℝ →L[ℝ] ℝ) (hf : f 1 ≠ 0) : f.IsInvertible := by
  have e : ∀ t : ℝ, f t = t * f 1 := by
    intro t
    simpa using f.map_smul t (1 : ℝ)
  let g := (f 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := g)
  · apply ContinuousLinearMap.ext
    intro t
    simp only [ContinuousLinearMap.comp_apply, g, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [e]
    field_simp
  · apply ContinuousLinearMap.ext
    intro t
    simp only [ContinuousLinearMap.comp_apply, g, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [e t]
    field_simp

lemma smoothRoot [CompleteSpace V] (H : V × ℝ → ℝ) (t : V → ℝ)
    (h : ∀ x, H (x, t x) = 1) (hu : ∀ x s, H (x, s) = 1 → s = t x)
    (hd : ∀ x, ContDiffAt ℝ ∞ H (x, t x))
    (hr : ∀ x, fderiv ℝ H (x, t x) (0, 1) ≠ 0) : ContDiff ℝ ∞ t := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hinv : ((fderiv ℝ H (x, t x)).comp (ContinuousLinearMap.inr ℝ V ℝ)).IsInvertible := by
    apply scalarInvertible
    exact hr x
  have k := (hd x).contDiffAt_implicitFunction (by simp) hinv
  apply k.congr_of_eventuallyEq
  filter_upwards [(hd x).eventually_apply_implicitFunction (by simp) hinv] with y hy
  exact (hu y _ (hy.trans (h x))).symm

lemma coneCoordinate [CompleteSpace V] {g : E → F} {p : E} (hp : ‖p‖ = 1)
    (hn : ∀ x, ‖g x‖ = ‖x‖)
    (hhom : ∀ x, g x = ‖x‖ • g (‖x‖⁻¹ • x))
    (hd : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ g x ∧ ∀ v, ‖fderiv ℝ g x v‖ = ‖v‖)
    (ha : -1 < ⟪g p, g (-p)⟫_ℝ) (A : V →L[ℝ] E) (hA : ∀ v, ⟪p, A v⟫_ℝ = 0) :
    ∃ t : V → ℝ, ContDiff ℝ ∞ t ∧
      ∀ x, ⟪g p, g (A x + t x • p)⟫_ℝ - ⟪p, A x + t x • p⟫_ℝ = 1 := by
  have d : ∀ x, x ≠ 0 → DifferentiableAt ℝ g x ∧ ∀ v, ‖fderiv ℝ g x v‖ = ‖v‖ :=
    fun x hx => ⟨(hd _ hx).1.differentiableAt (by simp), (hd _ hx).2⟩
  have h := coneDefect hn d
  choose t ht using fun x => coneExists hp hn hhom h ha (A x) (hA x)
  let Z : V × ℝ → E := fun u => A u.1 + u.2 • p
  let H : V × ℝ → ℝ := fun u => ⟪g p, g (Z u)⟫_ℝ - ⟪p, Z u⟫_ℝ
  have hz : ContDiff ℝ ∞ Z := by unfold Z; fun_prop
  have nz : ∀ x, Z (x, t x) ≠ 0 := fun x => coneLevelNe hn (ht x)
  refine ⟨t, smoothRoot H t ht (fun x s hs => coneUnique hp hn d _ s _ hs (ht x)) ?_ ?_, ht⟩
  · intro x
    exact (contDiffAt_const.inner ℝ ((hd _ (nz x)).1.comp _ hz.contDiffAt)).sub
      (contDiffAt_const.inner ℝ hz.contDiffAt)
  intro x
  let u := (x, t x)
  have dz := (A.hasFDerivAt.comp u hasFDerivAt_fst).add (hasFDerivAt_snd.smul_const p)
  have dg := (d _ (nz x)).1.hasFDerivAt.comp u dz
  have dh := ((hasFDerivAt_const (g p) u).inner ℝ dg).sub ((hasFDerivAt_const p u).inner ℝ dz)
  have ee : fderiv ℝ H (x, t x) = _ := dh.fderiv
  rw [ee]
  have k := coneRegular hn h (d _ (nz x)).1 (d _ (nz x)).2 (ht x)
  simpa [Z, u, fderivInnerCLM_apply, sub_eq_zero] using k

lemma flatChart {g : E → F} {p : E} (hp : ‖p‖ = 1)
    (hn : ∀ x, ‖g x‖ = ‖x‖)
    (hd : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ g x ∧ ∀ v, ‖fderiv ℝ g x v‖ = ‖v‖)
    (A : V →L[ℝ] E) (hA : ∀ v, ⟪p, A v⟫_ℝ = 0) (hi : ∀ v, ‖A v‖ = ‖v‖)
    (t : V → ℝ) (ht : ContDiff ℝ ∞ t)
    (he : ∀ x, ⟪g p, g (A x + t x • p)⟫_ℝ - ⟪p, A x + t x • p⟫_ℝ = 1) :
    ∃ Y : V → F, (∀ x, Y x = g (A x + t x • p) - (1 + t x) • g p) ∧
      ContDiff ℝ ∞ Y ∧ (∀ x, ⟪g p, Y x⟫_ℝ = 0) ∧
      (∀ x v, ‖fderiv ℝ Y x v‖ = ‖v‖) := by
  let Z : V → E := fun x => A x + t x • p
  let Y : V → F := fun x => g (Z x) - (1 + t x) • g p
  have nz : ∀ x, Z x ≠ 0 := fun x => coneLevelNe hn (he x)
  have dz : ContDiff ℝ ∞ Z := by unfold Z; fun_prop
  have dg : ContDiff ℝ ∞ (g ∘ Z) := contDiff_iff_contDiffAt.mpr fun x =>
    (hd _ (nz x)).1.comp x dz.contDiffAt
  have dy : ContDiff ℝ ∞ Y := dg.sub ((contDiff_const.add ht).smul contDiff_const)
  have eq : ∀ x, ⟪g p, Y x⟫_ℝ = 0 := by
    intro x
    have ex := he x
    rw [inner_add_right p, hA, real_inner_smul_right, real_inner_self_eq_norm_sq, hp] at ex
    simp only [Y, Z, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, hp]
    linarith
  refine ⟨Y, fun _ => rfl, dy, eq, ?_⟩
  intro x v
  have dt := (ht.differentiable (by simp) x).hasFDerivAt
  have dZ := A.hasFDerivAt.add (dt.smul_const p)
  have dY := (dy.differentiable (by simp) x).hasFDerivAt
  have hg := ((hd _ (nz x)).1.differentiableAt (by simp)).hasFDerivAt.comp x dZ
  have e := hg.unique ((dY.add (((hasFDerivAt_const (1 : ℝ) x).add dt).smul_const (g p))).congr_of_eventuallyEq
    (Eventually.of_forall fun y => (sub_add_cancel (g (Z y)) ((1 + t y) • g p)).symm))
  have ev := DFunLike.congr_fun e v
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    zero_add] at ev
  have hh := ((hasFDerivAt_const (g p) x).inner ℝ dY).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq (Eventually.of_forall eq))
  have ort : ⟪g p, fderiv ℝ Y x v⟫_ℝ = 0 := by
    simpa [fderivInnerCLM_apply] using DFunLike.congr_fun hh v
  have hs := (hd _ (nz x)).2 (A v + fderiv ℝ t x v • p)
  rw [ev] at hs
  have hsq := congrArg (fun a : ℝ => a ^ 2) hs
  rw [norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, hn, hp, hi,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm (g p), ort,
    real_inner_comm p, hA] at hsq
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith

lemma poleOfCone [FiniteDimensional ℝ E] [Nontrivial E] {g : E → F}
    (hn : ∀ x, ‖g x‖ = ‖x‖)
    (hhom : ∀ x, g x = ‖x‖ • g (‖x‖⁻¹ • x))
    (hd : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ g x ∧ ∀ v, ‖fderiv ℝ g x v‖ = ‖v‖)
    (ha : ∀ x, ‖x‖ = 1 → g x + g (-x) ≠ 0) :
    ∃ (p : E) (a : F), ‖p‖ = 1 ∧ 0 < ⟪a, g p⟫_ℝ ∧
      (∀ y, ‖y‖ = 1 → ⟪a, g p⟫_ℝ ≤ ⟪a, g y⟫_ℝ) ∧
      (∀ y, ‖y‖ = 1 → y ≠ p → ⟪p, y⟫_ℝ < ⟪g p, g y⟫_ℝ) := by
  have d : ∀ x, x ≠ 0 → DifferentiableAt ℝ g x ∧ ∀ v, ‖fderiv ℝ g x v‖ = ‖v‖ :=
    fun x hx => ⟨(hd _ hx).1.differentiableAt (by simp), (hd _ hx).2⟩
  obtain ⟨a, ha'⟩ := strictHemisphere hn d ha
  have hc : Continuous (fun y => ⟪a, g y⟫_ℝ) :=
    continuous_const.inner (coneContinuous hn (coneDefect hn d))
  obtain ⟨p, hp, hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  have hp' := mem_sphere_zero_iff_norm.mp hp
  have hmin : ∀ y, ‖y‖ = 1 → ⟪a, g p⟫_ℝ ≤ ⟪a, g y⟫_ℝ :=
    fun _ hy => hm (mem_sphere_zero_iff_norm.mpr hy)
  exact ⟨p, a, hp', ha' p hp', hmin, minSupport hn hhom d a p hp' (ha' p hp') hmin⟩

lemma tangentFrame [FiniteDimensional ℝ E] {n : ℕ} (hn : Module.finrank ℝ E = n + 1)
    {p : E} (hp : ‖p‖ = 1) :
    ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] E,
      (∀ v, ⟪p, A v⟫_ℝ = 0) ∧ ∀ v, ‖A v‖ = ‖v‖ := by
  let _ : Fact (Module.finrank ℝ E = n + 1) := ⟨hn⟩
  have hp0 : p ≠ 0 := by intro e; simp [e] at hp
  let S := (Submodule.span ℝ ({p} : Set E))ᗮ
  have he : Module.finrank ℝ S = n :=
    Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := n) hp0
  let e := (stdOrthonormalBasis ℝ S).reindex (finCongr he)
  refine ⟨S.subtypeL.comp e.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap, ?_, ?_⟩
  · intro v
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e.repr.symm v).property
  · intro v
    exact e.repr.symm.norm_map v

lemma coneScale {g : E → F} (hhom : ∀ x, g x = ‖x‖ • g (‖x‖⁻¹ • x))
    (z : E) {b : ℝ} (hb : 0 < b) : g (b • z) = b • g z := by
  have e : b • g z = b • ‖z‖ • g (‖z‖⁻¹ • z) := congrArg (fun y => b • y) (hhom z)
  rw [e, hhom (b • z), norm_smul, Real.norm_eq_abs, abs_of_pos hb,
    mul_inv_rev, mul_smul, mul_smul, inv_smul_smul₀ hb.ne']

lemma sliceData {g : E → F} {p : E} (hp : ‖p‖ = 1)
    (hn : ∀ x, ‖g x‖ = ‖x‖)
    (hhom : ∀ x, g x = ‖x‖ • g (‖x‖⁻¹ • x))
    (hd : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ g x ∧ ∀ v, ‖fderiv ℝ g x v‖ = ‖v‖)
    (a : F) (hm : ∀ y, ‖y‖ = 1 → ⟪a, g p⟫_ℝ ≤ ⟪a, g y⟫_ℝ)
    (A : V →L[ℝ] E) (hA : ∀ v, ⟪p, A v⟫_ℝ = 0) (hi : ∀ v, ‖A v‖ = ‖v‖)
    (u : V → F) (hu : ∀ v, u v = g (p + A v)) :
    ContDiff ℝ ∞ u ∧ (∀ v, ‖u v‖ ^ 2 = 1 + ‖v‖ ^ 2) ∧
      (∀ v w, ‖fderiv ℝ u v w‖ = ‖w‖) ∧
      (∀ v, ⟪a, g p⟫_ℝ * ‖u v‖ ≤ ⟪a, u v⟫_ℝ) := by
  have hs : ∀ v, ‖p + A v‖ ^ 2 = 1 + ‖v‖ ^ 2 := by
    intro v
    rw [norm_add_sq_real, hp, hA, hi]
    ring
  have nz : ∀ v, p + A v ≠ 0 := by
    intro v he
    have e := hs v
    rw [he, norm_zero] at e
    nlinarith [sq_nonneg ‖v‖]
  have eu : u = g ∘ (fun v => p + A v) := funext hu
  refine ⟨?_, fun v => by rw [hu, hn, hs], ?_, ?_⟩
  · rw [eu, contDiff_iff_contDiffAt]
    exact fun v => (hd _ (nz v)).1.comp v (contDiffAt_const.add A.contDiff.contDiffAt)
  · intro v w
    have dh := ((hd _ (nz v)).1.differentiableAt (by simp)).hasFDerivAt.comp v
      ((hasFDerivAt_const p v).add A.hasFDerivAt)
    have he : fderiv ℝ u v = (fderiv ℝ g (p + A v)).comp (0 + A) := by
      rw [eu]
      exact dh.fderiv
    rw [he, ContinuousLinearMap.comp_apply, zero_add, (hd _ (nz v)).2, hi]
  · intro v
    let z := p + A v
    have hv : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz v))]
    rw [hu, hn, hhom (p + A v), real_inner_smul_right, mul_comm]
    exact mul_le_mul_of_nonneg_left (hm _ hv) (norm_nonneg _)

lemma chartRescale {g : E → F} {p : E} (hp : ‖p‖ = 1)
    (hn : ∀ x, ‖g x‖ = ‖x‖)
    (hhom : ∀ x, g x = ‖x‖ • g (‖x‖⁻¹ • x))
    (hd : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ g x ∧ ∀ v, ‖fderiv ℝ g x v‖ = ‖v‖)
    (A : V →L[ℝ] E) (hA : ∀ v, ⟪p, A v⟫_ℝ = 0)
    (t : V → ℝ)
    (he : ∀ x, ⟪g p, g (A x + t x • p)⟫_ℝ - ⟪p, A x + t x • p⟫_ℝ = 1)
    (Y : V → F) (hY : ∀ x, Y x = g (A x + t x • p) - (1 + t x) • g p)
    (u : V → F) (hu : ∀ v, u v = g (p + A v))
    (L : V →L[ℝ] F) (v : V) {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (heq : ⟪u 0, u (r • v)⟫_ℝ - 1 = s ^ 3 * r) :
    s ^ 2 • (Y ((s ^ 3)⁻¹ • v) - (s ^ 3)⁻¹ • L v) =
      (s * r)⁻¹ • (u (r • v) - u 0 - r • L v) - s ^ 2 • u 0 := by
  let x := (s ^ 3)⁻¹ • v
  let b := (s ^ 3 * r)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have hu0 : u 0 = g p := by rw [hu, map_zero, add_zero]
  have hg : g (A x + b • p) = b • u (r • v) := by
    have hbr : b * r = (s ^ 3)⁻¹ := by unfold b; field_simp
    rw [hu, ← coneScale hhom _ hb, smul_add, map_smul A r, smul_smul, hbr,
      add_comm, show A x = (s ^ 3)⁻¹ • A v from map_smul A _ _]
  have he1 : ⟪g p, g (A x + b • p)⟫_ℝ - ⟪p, A x + b • p⟫_ℝ = 1 := by
    rw [hg, real_inner_smul_right, inner_add_right, hA, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hp, ← hu0]
    have he2 : b * (s ^ 3 * r) = 1 := inv_mul_cancel₀ (by positivity)
    linarith [congrArg (fun w : ℝ => b * w) heq]
  have d : ∀ z, z ≠ 0 → DifferentiableAt ℝ g z ∧ ∀ v, ‖fderiv ℝ g z v‖ = ‖v‖ :=
    fun z hz => ⟨(hd _ hz).1.differentiableAt (by simp), (hd _ hz).2⟩
  have te := coneUnique hp hn d _ (t x) b (he x) he1
  change s ^ 2 • (Y x - (s ^ 3)⁻¹ • L v) = _
  rw [hY, te, hg, ← hu0]
  unfold b
  match_scalars <;> field_simp
  ring


open Module

lemma gaussPolar (B : E →L[ℝ] E →L[ℝ] F)
    (hs : ∀ u v, B u v = B v u)
    (hg : ∀ u v, ⟪B u u, B v v⟫_ℝ = ‖B u v‖ ^ 2) (x y z w : E) :
    ⟪B x y, B z w⟫_ℝ = ⟪B x z, B y w⟫_ℝ := by
  have h : ∀ a b c, ⟪B a a, B b c⟫_ℝ = ⟪B a b, B a c⟫_ℝ := by
    intro a b c
    have h1 := hg a (b + c)
    simp only [map_add, add_apply, inner_add_right, hs c b, norm_add_sq_real] at h1
    linarith [hg a b, hg a c]
  have k : ∀ a b c d, 2 * ⟪B a b, B c d⟫_ℝ =
      ⟪B a c, B b d⟫_ℝ + ⟪B b c, B a d⟫_ℝ := by
    intro a b c d
    have h1 := h (a + b) c d
    simp only [map_add, add_apply, inner_add_right, inner_add_left, hs b a] at h1
    linarith [h a c d, h b c d]
  have h2 := k x z y w
  rw [hs z y] at h2
  linarith [k x y z w]

lemma regularDirection [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] F)
    (hg : ∀ x y z w, ⟪B x y, B z w⟫_ℝ = ⟪B x z, B y w⟫_ℝ)
    (hn : ∀ v, v ≠ 0 → B v v ≠ 0) : ∃ x, Function.Injective (B x) := by
  classical
  let K : E → Submodule ℝ E := fun x => LinearMap.ker (B x).toLinearMap
  have hb : ∃ n : ℕ, ∃ x, finrank ℝ (K x) = n := ⟨_, 0, rfl⟩
  obtain ⟨x, hx⟩ := Nat.find_spec hb
  refine ⟨x, ?_⟩
  suffices h : K x = ⊥ from (LinearMap.ker_eq_bot (f := (B x).toLinearMap)).mp h
  apply eq_bot_iff.mpr
  intro y hy
  change B x y = 0 at hy
  have hle : K (x + y) ≤ K x := by
    intro z hz
    change B (x + y) z = 0 at hz
    rw [map_add, add_apply] at hz
    have he := hg x z y z
    rw [hy, inner_zero_left] at he
    have hh := norm_add_sq_real (B x z) (B y z)
    rw [hz, norm_zero, he] at hh
    change B x z = 0
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖B y z‖]
  have hr : finrank ℝ (K x) ≤ finrank ℝ (K (x + y)) := by
    rw [hx]
    exact Nat.find_min' hb ⟨x + y, rfl⟩
  have e := Submodule.eq_of_le_of_finrank_le hle hr
  have hm : y ∈ K (x + y) := by rw [e]; exact hy
  change B (x + y) y = 0 at hm
  rw [map_add, add_apply, hy, zero_add] at hm
  exact show y = 0 from by_contra fun h => hn y h hm

lemma jointBasis [FiniteDimensional ℝ E] {n : ℕ} (hn : finrank ℝ E = n)
    {ι : Type*} (T : ι → E →ₗ[ℝ] E)
    (hs : ∀ i, (T i).IsSymmetric) (hc : ∀ i j, Commute (T i) (T j)) :
    ∃ e : Basis (Fin n) ℝ E, ∀ i j, ∃ a : ℝ, T j (e i) = a • e i := by
  classical
  let S : Set E := {v | ∀ j, ∃ a : ℝ, T j v = a • v}
  have htop : ⊤ ≤ Submodule.span ℝ S := by
    rw [← LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hs (fun i j _ => hc i j)]
    apply iSup_le
    intro χ y hy
    apply Submodule.subset_span
    exact fun j => ⟨χ j, Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hy j)⟩
  obtain ⟨b, hb, he, hli⟩ := exists_linearIndependent ℝ S
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : b → E)) := by
    rw [Subtype.range_coe, he]
    exact htop
  let e := Basis.mk hli hsp
  let _ := hli.finite
  let _ := Fintype.ofFinite b
  let σ := Fintype.equivFinOfCardEq ((finrank_eq_card_basis e).symm.trans hn)
  refine ⟨e.reindex σ, fun i j => ?_⟩
  unfold e
  rw [Basis.reindex_apply, Basis.mk_apply]
  exact hb (σ.symm i).property j

lemma diagonalBasis [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {n : ℕ}
    (he : finrank ℝ E = n)
    (B : E →L[ℝ] E →L[ℝ] F) (hs : ∀ u v, B u v = B v u)
    (hf : ∀ u v, ⟪B u u, B v v⟫_ℝ = ‖B u v‖ ^ 2)
    (hn : ∀ v, v ≠ 0 → B v v ≠ 0)
    (K : Submodule ℝ F) (hk : finrank ℝ K = n) (hb : ∀ u v, B u v ∈ K) :
    ∃ e : Basis (Fin n) ℝ E, ∀ i j, i ≠ j → B (e i) (e j) = 0 := by
  have g := gaussPolar B hs hf
  obtain ⟨x, hxy⟩ := regularDirection B g hn
  let D : E → E →ₗ[ℝ] K := fun v => (B v).toLinearMap.codRestrict K (hb v)
  let M := (D x).linearEquivOfInjective (fun _ _ h => hxy (congrArg Subtype.val h))
    (he.trans hk.symm)
  let T : E → K →ₗ[ℝ] K := fun v => (D v).comp M.symm.toLinearMap
  have eT : ∀ v w, T v (M w) = D v w := by
    intro v w
    change D v (M.symm (M w)) = _
    rw [M.symm_apply_apply]
  have sym : ∀ v, (T v).IsSymmetric := by
    intro v i j
    obtain ⟨a, rfl⟩ := M.surjective i
    obtain ⟨b, rfl⟩ := M.surjective j
    rw [eT, eT]
    change ⟪B v a, B x b⟫_ℝ = ⟪B x a, B v b⟫_ℝ
    rw [g v a x b, g x a v b, hs v x]
  have comm : ∀ v w, Commute (T v) (T w) := by
    intro v w
    apply LinearMap.ext
    intro i
    obtain ⟨a, rfl⟩ := M.surjective i
    apply ext_inner_right ℝ
    intro j
    obtain ⟨b, rfl⟩ := M.surjective j
    change ⟪T v (T w (M a)), M b⟫_ℝ = ⟪T w (T v (M a)), M b⟫_ℝ
    rw [sym v, sym w (T v (M a)), eT, eT, eT, eT]
    change ⟪B w a, B v b⟫_ℝ = ⟪B v a, B w b⟫_ℝ
    rw [g w a v b, g v a w b, hs w v]
  obtain ⟨b, eig⟩ := jointBasis hk T sym comm
  let e := b.map M.symm
  have me : ∀ i, M (e i) = b i := fun i => M.apply_symm_apply _
  have eb : ∀ u i, ∃ a : ℝ, D u (e i) = a • b i := by
    intro u i
    rw [← eT, me]
    exact eig i u
  refine ⟨e, ?_⟩
  intro i j hij
  obtain ⟨a, ha⟩ := eb (e i) j
  obtain ⟨d, hd⟩ := eb (e j) i
  have eq : a • b j = d • b i := by
    rw [← ha, ← hd]
    exact Subtype.ext (hs _ _)
  have hd0 := congrArg (b.coord i) eq
  simp [Basis.coord_apply, hij] at hd0
  rw [← hd0, zero_smul] at hd
  rw [hs]
  exact congrArg Subtype.val hd

lemma normalMaps [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {n : ℕ}
    (he : finrank ℝ E = n) (hf : finrank ℝ F = 2 * n + 1)
    (q : F) (L : E →L[ℝ] F)
    (hq : ‖q‖ = 1) (hl : ∀ x, ‖L x‖ = ‖x‖) (ho : ∀ x, ⟪q, L x⟫_ℝ = 0) :
    ∃ (K : Submodule ℝ F) (P : F →L[ℝ] E) (D : F →L[ℝ] K),
      finrank ℝ K = n ∧ (∀ x, P (L x) = x ∧ D (L x) = 0) ∧
      (∀ y, ⟪q, y⟫_ℝ = 0 → (∀ x, ⟪L x, y⟫_ℝ = 0) → y ∈ K ∧ P y = 0 ∧ ↑(D y) = y) ∧
      (∀ y, ⟪q, y⟫_ℝ = 0 → ‖P y‖ ^ 2 + ‖D y‖ ^ 2 = ‖y‖ ^ 2) := by
  let P := ContinuousLinearMap.adjoint L
  have hi : ∀ u v, ⟪L u, L v⟫_ℝ = ⟪u, v⟫_ℝ :=
    (LinearIsometry.mk L.toLinearMap hl : E →ₗᵢ[ℝ] F).inner_map_map
  have pe : ∀ x y, ⟪x, P y⟫_ℝ = ⟪L x, y⟫_ℝ := L.adjoint_inner_right
  have pl : ∀ x, P (L x) = x := fun x => ext_inner_left ℝ fun w => (pe w _).trans (hi w x)
  have pq : P q = 0 := by
    apply ext_inner_left ℝ
    intro w
    rw [pe, real_inner_comm q, ho, inner_zero_right]
  let H : F →ₗ[ℝ] ℝ × E := (innerSL ℝ q).toLinearMap.prod P.toLinearMap
  let K := H.ker
  have hk : ∀ y, y ∈ K ↔ ⟪q, y⟫_ℝ = 0 ∧ P y = 0 := by
    intro y
    change (⟪q, y⟫_ℝ, P y) = ((0 : ℝ), (0 : E)) ↔ _
    exact Prod.mk.injEq _ _ _ _ |>.to_iff
  have hh : LinearMap.range H = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨a, x⟩
    refine ⟨a • q + L x, ?_⟩
    change (⟪q, a • q + L x⟫_ℝ, P (a • q + L x)) = _
    simp [inner_add_right, real_inner_smul_right, hq, ho, pq, pl]
  have dim : finrank ℝ K = n := by
    have h := H.finrank_range_add_finrank_ker
    rw [hh, finrank_top, finrank_prod, finrank_self, he, hf] at h
    unfold K
    omega
  let G : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - (innerSL ℝ q).smulRight q - L.comp P
  have ge : ∀ y, G y = y - ⟪q, y⟫_ℝ • q - L (P y) := fun _ => rfl
  have gk : ∀ y, G y ∈ K := by
    intro y
    rw [hk, ge]
    simp [inner_sub_right, real_inner_smul_right, hq, ho, pq, pl]
  let D := G.codRestrict K gk
  refine ⟨K, P, D, dim, fun x => ⟨pl x, ?_⟩, ?_, ?_⟩
  · apply Subtype.ext
    change G (L x) = 0
    simp [ge, ho, pl]
  · intro y hy hxy
    have py : P y = 0 := ext_inner_left ℝ fun x => by rw [pe, hxy, inner_zero_right]
    refine ⟨(hk y).mpr ⟨hy, py⟩, py, ?_⟩
    change G y = y
    simp [ge, hy, py]
  intro y hy
  change ‖P y‖ ^ 2 + ‖G y‖ ^ 2 = _
  have k : ⟪y, L (P y)⟫_ℝ = ‖P y‖ ^ 2 := by
    rw [real_inner_comm (L (P y)), ← pe, real_inner_self_eq_norm_sq]
  rw [ge, hy, zero_smul, sub_zero, norm_sub_sq_real, k, hl]
  ring

lemma scaledFrame [FiniteDimensional ℝ E] {n : ℕ} (he : finrank ℝ E = n)
    (e : Basis (Fin n) ℝ E) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ T : E ≃L[ℝ] EuclideanSpace ℝ (Fin n), ∀ v i, T v i = a i * e.repr v i := by
  let f : E →ₗ[ℝ] Fin n → ℝ := LinearMap.pi (fun i => a i • e.coord i)
  have fe : ∀ v i, f v i = a i * e.repr v i := fun _ _ => rfl
  have hinj : Function.Injective f := by
    intro v w heq
    apply e.repr.injective
    ext i
    have h := congrFun heq i
    rw [fe, fe] at h
    exact mul_left_cancel₀ (ha i).ne' h
  let M := f.linearEquivOfInjective hinj (by simp [he])
  exact ⟨M.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin n) ℝ).symm, fe⟩

lemma normalizedFrame [FiniteDimensional ℝ E] {n : ℕ} [NeZero n]
    (he : finrank ℝ E = n)
    (v : Fin n → E) (hv : ∀ i, v i ≠ 0)
    (ho : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0) :
    ∃ b : OrthonormalBasis (Fin n) ℝ E, ∀ i, b i = ‖v i‖⁻¹ • v i := by
  classical
  let u := fun i => ‖v i‖⁻¹ • v i
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, real_inner_self_eq_norm_sq]
      simp only [u, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv i)), one_pow]
    · simp [u, h, real_inner_smul_left, real_inner_smul_right, ho i j h]
  have hsp := hu.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [he])
  exact ⟨OrthonormalBasis.mk hu hsp.ge, fun i => congrFun (OrthonormalBasis.coe_mk hu hsp.ge) i⟩

lemma diagApply {n : ℕ} (B : E →L[ℝ] E →L[ℝ] F) (e : Basis (Fin n) ℝ E)
    (hd : ∀ i j, i ≠ j → B (e i) (e j) = 0) (i : Fin n) (v : E) :
    B (e i) v = e.repr v i • B (e i) (e i) := by
  calc
    B (e i) v = B (e i) (∑ j, e.repr v j • e j) := by rw [e.sum_repr]
    _ = _ := by
      rw [map_sum, Finset.sum_eq_single i]
      · rw [map_smul]
      · intro j _ hji
        rw [map_smul, hd i j (Ne.symm hji), smul_zero]
      · simp

set_option maxHeartbeats 1200000 in
lemma splitNormalForm (n : ℕ) [NeZero n] :
    let V := EuclideanSpace ℝ (Fin n)
    let F := EuclideanSpace ℝ (Fin (2 * n + 1))
    ∀ (q a : F) (L : V →L[ℝ] F) (B : V →L[ℝ] V →L[ℝ] F),
      ‖q‖ = 1 → (∀ v, ‖L v‖ = ‖v‖) → (∀ v, ⟪q, L v⟫_ℝ = 0) →
      (∀ v w, B v w = B w v) →
      (∀ v w, ⟪q, B v w⟫_ℝ = 0 ∧ ∀ x, ⟪L x, B v w⟫_ℝ = 0) →
      (∀ v w, ⟪B v v, B w w⟫_ℝ = ‖B v w‖ ^ 2) →
      (∀ v, v ≠ 0 → 0 < ⟪a, B v v⟫_ℝ) →
      ∃ (P N : F →L[ℝ] V) (T : V ≃L[ℝ] V),
        (∀ y, ⟪q, y⟫_ℝ = 0 → ‖P y‖ ^ 2 + ‖N y‖ ^ 2 = ‖y‖ ^ 2) ∧
        (∀ v, P (L v) = v ∧ N (L v) = 0) ∧
        (∀ v, P (B v v) = 0 ∧ ∀ i, N (B v v) i = (T v i) ^ 2) := by
  intro V G q a L B hq hl ho hs hb hg ha
  have hn : ∀ v, v ≠ 0 → B v v ≠ 0 := by
    intro v hv h0
    have e := ha v hv
    rw [h0, inner_zero_right] at e
    exact lt_irrefl _ e
  have dv : finrank ℝ V = n := finrank_euclideanSpace_fin
  have dg : finrank ℝ G = 2 * n + 1 := finrank_euclideanSpace_fin
  obtain ⟨K, P, D, hk, pl, pn, dec⟩ := normalMaps dv dg q L hq hl ho
  have bp := fun u v => pn (B u v) (hb u v).1 (hb u v).2
  obtain ⟨e, diag⟩ := diagonalBasis dv B hs hg hn K hk (fun u v => (bp u v).1)
  let b : Fin n → K := fun i => D (B (e i) (e i))
  have be : ∀ i, (b i : G) = B (e i) (e i) := fun i => (bp _ _).2.2
  have bn : ∀ i, b i ≠ 0 := by
    intro i h
    apply hn (e i) (e.ne_zero i)
    rw [← be, h]
    rfl
  have bo : ∀ i j, i ≠ j → ⟪b i, b j⟫_ℝ = 0 := by
    intro i j h
    change ⟪(b i : G), (b j : G)⟫_ℝ = 0
    rw [be, be, hg, diag _ _ h, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  obtain ⟨U, hu⟩ := normalizedFrame hk b bn bo
  obtain ⟨T, ht⟩ := scaledFrame dv e (fun i => Real.sqrt ‖b i‖)
    (fun i => Real.sqrt_pos.mpr (norm_pos_iff.mpr (bn i)))
  let N := U.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp D
  refine ⟨P, N, T, ?_, ?_, ?_⟩
  · intro y hy
    change ‖P y‖ ^ 2 + ‖U.repr (D y)‖ ^ 2 = _
    rw [U.repr.norm_map, dec y hy]
  · intro v
    refine ⟨(pl v).1, ?_⟩
    change U.repr (D (L v)) = 0
    rw [(pl v).2, map_zero]
  intro v
  refine ⟨(bp v v).2.1, ?_⟩
  intro i
  change U.repr (D (B v v)) i = (T v i) ^ 2
  rw [U.repr_apply_apply, hu, real_inner_smul_left, ht, mul_pow, Real.sq_sqrt (norm_nonneg _)]
  have eq : ⟪b i, D (B v v)⟫_ℝ = ‖e.repr v i‖ ^ 2 * ‖b i‖ ^ 2 := by
    change ⟪(b i : G), (D (B v v) : G)⟫_ℝ = ‖e.repr v i‖ ^ 2 * ‖(b i : G)‖ ^ 2
    rw [be, (bp v v).2.2, hg, diagApply B e diag, norm_smul, mul_pow]
  rw [eq, Real.norm_eq_abs, sq_abs]
  have hbi : ‖b i‖ ≠ 0 := norm_ne_zero_iff.mpr (bn i)
  field_simp

set_option maxHeartbeats 1600000 in
lemma noFlatChart (h1 : H1) (h2 : H2)
    {n : ℕ} (hn3 : 3 ≤ n)
    (g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (2 * n + 1)))
    (hn : ∀ x, ‖g x‖ = ‖x‖)
    (hhom : ∀ x, g x = ‖x‖ • g (‖x‖⁻¹ • x))
    (hd : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ g x ∧ ∀ v, ‖fderiv ℝ g x v‖ = ‖v‖)
    (ha : ∀ x, ‖x‖ = 1 → g x + g (-x) ≠ 0) : False := by
  obtain ⟨p, a, hp, hpos, hmin, hstrict⟩ := poleOfCone hn hhom hd ha
  have hneg : -p ≠ p := by
    intro e
    have k := congrArg (fun y => ⟪p, y⟫_ℝ) e
    simp only [inner_neg_right, real_inner_self_eq_norm_sq, hp] at k
    norm_num at k
  have hgap := hstrict (-p) (by rw [norm_neg, hp]) hneg
  rw [inner_neg_right, real_inner_self_eq_norm_sq, hp, one_pow] at hgap
  obtain ⟨A, hA, hi⟩ := tangentFrame finrank_euclideanSpace_fin hp
  obtain ⟨t, ht, he⟩ := coneCoordinate hp hn hhom hd hgap A hA
  obtain ⟨Y, hY, dy, yt, yi⟩ := flatChart hp hn hd A hA hi t ht he
  let u := fun v => g (p + A v)
  have hu : u 0 = g p := by simp [u]
  obtain ⟨du, un, ui, um⟩ := sliceData hp hn hhom hd a hmin A hA hi u (fun _ => rfl)
  let L := fderiv ℝ u 0
  have hpos' : 0 < ⟪a, u 0⟫_ℝ := by rwa [hu]
  obtain ⟨B, ort, sym, nor, gauss, pos, profile⟩ :=
    h1 n u a du hpos' (Eventually.of_forall fun x =>
      ⟨un x, ui x, by rw [hu]; exact um x⟩)
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨P, N, T, dec, pl, pb⟩ :=
    splitNormalForm n (u 0) a L B (by rw [hu, hn, hp]) (ui 0) ort sym nor gauss pos
  refine h2 n hn3 (P ∘ Y) (N ∘ Y) T (P.contDiff.comp dy) (N.contDiff.comp dy) ?_ ?_
  · intro x v
    have dY := (dy.differentiable (by simp) x).hasFDerivAt
    have hh := ((hasFDerivAt_const (g p) x).inner ℝ dY).unique
      ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq (Eventually.of_forall yt))
    have ho : ⟪g p, fderiv ℝ Y x v⟫_ℝ = 0 := by
      simpa [fderivInnerCLM_apply] using DFunLike.congr_fun hh v
    rw [(P.hasFDerivAt.comp x dY).fderiv, (N.hasFDerivAt.comp x dY).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      dec _ (by rw [hu]; exact ho), yi]
  intro v hv
  obtain ⟨c, R, hc, ce, re, rd, hr⟩ := profile v hv
  refine ⟨c, P ∘ R, N ∘ R, hc, ?_, ?_, ?_, P.contDiff.contDiffAt.comp _ rd,
    N.contDiff.contDiffAt.comp _ rd, ?_⟩
  · have hnorm := dec (B v v) (nor v v).1
    rw [(pb v).1, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at hnorm
    rw [Function.comp_apply, re, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      mul_pow, hnorm]
    linarith
  · rw [Function.comp_apply, re, map_smul, (pb v).1, smul_zero]
  · intro i
    rw [Function.comp_apply, re, map_smul]
    change c * (N (B v v)) i = _
    rw [(pb v).2]
  filter_upwards [hr] with z hz
  intro hs
  obtain ⟨r, hr', eq, er⟩ := hz hs
  have es := chartRescale hp hn hhom hd A hA t he Y hY u (fun _ => rfl) L z.2 hs hr' eq
  have ez : R z = z.1 ^ 2 • (Y ((z.1 ^ 3)⁻¹ • z.2) - (z.1 ^ 3)⁻¹ • L z.2) :=
    er.trans es.symm
  simp only [Function.comp_apply, ez, map_smul, map_sub, (pl z.2).1, (pl z.2).2,
    smul_zero, sub_zero, and_self]

theorem main : H1 → H2 → type_of% @OMA.S_mo_364807.main := by
  intro h1 h2 n hn f hf hu hi
  obtain ⟨U, ho, hsub, hs⟩ := hf
  obtain ⟨g, eq, gn, gh, gd⟩ := coneExtension (f := f)
    (fun x hx => hs.contDiffAt (ho.mem_nhds (hsub (mem_sphere_zero_iff_norm.mpr hx))))
    (fun x hx => hu x (mem_sphere_zero_iff_norm.mpr hx))
    (fun x hx => hi x (mem_sphere_zero_iff_norm.mpr hx))
  by_cases hex : ∃ x, ‖x‖ = 1 ∧ g x + g (-x) = 0
  · obtain ⟨x, hx, hx'⟩ := hex
    have hx0 : x ≠ 0 := by intro e; simp [e] at hx
    have rigid := antipodalRigid gn
      (fun y hy => ⟨(gd _ hy).1.differentiableAt (by simp), (gd _ hy).2⟩) hx0 hx'
    refine ⟨LinearMap.range (fderiv ℝ g x).toLinearMap, ?_, ?_⟩
    · exact (LinearMap.finrank_range_le _).trans (le_of_eq finrank_euclideanSpace_fin)
    · intro y hy
      exact ⟨y, (rigid y).trans (eq _ (mem_sphere_zero_iff_norm.mp hy))⟩
  exact (noFlatChart h1 h2 hn g gn gh gd
    (fun x hx he => hex ⟨x, hx, he⟩)).elim

end OMA.R_mo_364807_R1
