import OMAStatements.S_mo_283568

-- Problem: Intrinsic vs Extrinsic geometry of convex surfaces

namespace M283568
open OMA.S_mo_283568 Bundle MeasureTheory Filter Topology
open scoped Bundle ContDiff Manifold

/-! ### Pointwise algebra of two positive semidefinite forms with equal determinant -/

/-- `det (B' - B) ≤ 0` for symmetric positive semidefinite `2 × 2` matrices with equal determinant. -/
lemma det_sub_nonpos {a b c a' b' c' : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (ha' : 0 ≤ a') (hc' : 0 ≤ c')
    (hd : 0 ≤ a * c - b ^ 2) (h : a' * c' - b' ^ 2 = a * c - b ^ 2) :
    (a' - a) * (c' - c) - (b' - b) ^ 2 ≤ 0 := by
  have h1 : 0 ≤ a * c' := mul_nonneg ha hc'
  have h2 : 0 ≤ a' * c := mul_nonneg ha' hc
  set k := a * c - b ^ 2
  have e1 : a * c = k + b ^ 2 := by simp [k]
  have e2 : a' * c' = k + b' ^ 2 := by linarith
  have h3 : (a * c') * (a' * c) = (k + b ^ 2) * (k + b' ^ 2) := by rw [← e1, ← e2]; ring
  have h4 : (k + b * b') ^ 2 ≤ (k + b ^ 2) * (k + b' ^ 2) := by
    nlinarith [mul_nonneg hd (sq_nonneg (b - b'))]
  have h5 : (2 * (k + b * b')) ^ 2 ≤ (a * c' + a' * c) ^ 2 := by
    nlinarith [sq_nonneg (a * c' - a' * c)]
  have h6 : 2 * (k + b * b') ≤ a * c' + a' * c := by
    exact le_of_abs_le (abs_le_of_sq_le_sq h5 (add_nonneg h1 h2))
  nlinarith

/-- If moreover the common determinant is positive and `det (B' - B) = 0`, then `B' = B`. -/
lemma eq_of_det_sub_eq_zero {a b c a' b' c' : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (hd : 0 < a * c - b ^ 2) (h : a' * c' - b' ^ 2 = a * c - b ^ 2)
    (h0 : (a' - a) * (c' - c) - (b' - b) ^ 2 = 0) : a' = a ∧ b' = b ∧ c' = c := by
  have hc : c = (a * c - b ^ 2 + b ^ 2) / a := by field_simp; ring
  have hc' : c' = (a * c - b ^ 2 + b' ^ 2) / a' := by rw [← h]; field_simp; ring
  set k := a * c - b ^ 2 with hk
  -- a a' * (mixed determinant defect) is a sum of squares
  have e : k * (a - a') ^ 2 + (a * b' - a' * b) ^ 2 = 0 := by
    have e1 : a * c = k + b ^ 2 := by rw [hk]; ring
    have e2 : a' * c' = k + b' ^ 2 := by linarith
    have e3 : a * c' + a' * c = 2 * k + 2 * b * b' := by nlinarith
    have : a * a' * (a * c' + a' * c) = a ^ 2 * (k + b' ^ 2) + a' ^ 2 * (k + b ^ 2) := by
      rw [← e1, ← e2]; ring
    rw [e3] at this
    nlinarith
  have s1 : k * (a - a') ^ 2 = 0 := by nlinarith [mul_nonneg hd.le (sq_nonneg (a - a')), sq_nonneg (a * b' - a' * b)]
  have s2 : (a * b' - a' * b) ^ 2 = 0 := by nlinarith [mul_nonneg hd.le (sq_nonneg (a - a'))]
  have haa : a' = a := by
    rcases mul_eq_zero.mp s1 with h | h
    · exact absurd h hd.ne'
    · have := pow_eq_zero_iff (two_ne_zero) |>.mp h; linarith
  have hbb : b' = b := by
    have h1 := pow_eq_zero_iff (two_ne_zero) |>.mp s2
    rw [haa] at h1
    have : a * (b' - b) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h ha.ne'
    · linarith
  refine ⟨haa, hbb, ?_⟩
  rw [haa, hbb] at h
  have : a * (c' - c) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h ha.ne'
  · linarith

/-! ### Easy endgame: consequences of uniform convergence on a compact space -/

section Endgame
variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- Approximate minimisers of `fₙ → f ≥ 0` uniformly approach the zero set of `f`. -/
lemma tendsto_infDist_zeroSet {f : X → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    {Z : Set X} (hZ : ∀ x, x ∈ Z ↔ f x = 0) (hne : Z.Nonempty)
    {g : ℕ → X → ℝ} (hg0 : ∀ n x, 0 ≤ g n x)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → ∀ p, |g n p - f p| < ε)
    (x : ℕ → X) (hx : ∀ n : ℕ, g n (x n) ≤ sInf (Set.range (g n)) + (n + 1 : ℝ)⁻¹) :
    Tendsto (fun n => Metric.infDist (x n) Z) atTop (𝓝 0) := by
  have hfx : Tendsto (fun n => f (x n)) atTop (𝓝 0) := by
    obtain ⟨z, hz⟩ := hne
    have hz0 := (hZ z).1 hz
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / 3) (by positivity)
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 3 by positivity)
    refine ⟨max N M, fun n hn => ?_⟩
    have h1 := abs_lt.1 (hN n (le_of_max_le_left hn) (x n))
    have h2 := abs_lt.1 (hN n (le_of_max_le_left hn) z)
    have h3 : sInf (Set.range (g n)) ≤ g n z :=
      csInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact hg0 n p⟩ ⟨z, rfl⟩
    have h4 : (n + 1 : ℝ)⁻¹ ≤ 1 / ((M : ℝ) + 1) := by
      rw [one_div]
      have : (M : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
      gcongr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf0 _)]
    linarith [hx n]
  have hZc : IsCompact Z := by
    have : Z = f ⁻¹' {0} := by ext y; simp [hZ y]
    rw [this]; exact (isClosed_singleton.preimage hf).isCompact
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcl : IsCompact {y : X | ε ≤ Metric.infDist y Z} :=
    (isClosed_le continuous_const (Metric.continuous_infDist_pt Z)).isCompact
  rcases Set.eq_empty_or_nonempty {y : X | ε ≤ Metric.infDist y Z} with he | hne'
  · refine ⟨0, fun n _ => ?_⟩
    have : x n ∉ {y : X | ε ≤ Metric.infDist y Z} := by rw [he]; exact Set.notMem_empty _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    exact not_le.1 this
  · obtain ⟨y, hy, hmin⟩ := hcl.exists_isMinOn hne' hf.continuousOn
    have hy0 : 0 < f y := by
      refine lt_of_le_of_ne (hf0 y) fun h => ?_
      have := Metric.infDist_zero_of_mem ((hZ y).2 h.symm)
      have hy' : ε ≤ Metric.infDist y Z := hy
      linarith
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hfx) (f y) hy0
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    by_contra hcon
    have h1 : f y ≤ f (x n) := hmin (not_lt.1 hcon)
    have h2 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf0 _)] at h2
    linarith

omit [PseudoMetricSpace X] [CompactSpace X] in
/-- Sublevel sets of `fₙ` bracket the zero set of `f`. -/
lemma sublevel_bracket {f : X → ℝ} {Z : Set X} (hZ : ∀ x, x ∈ Z ↔ f x = 0) {g : ℕ → X → ℝ}
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → ∀ p, |g n p - f p| < ε) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n, N ≤ n → Z ⊆ {p | g n p ≤ ε} ∧ {p | g n p ≤ ε} ⊆ {p | f p ≤ 2 * ε} := by
  obtain ⟨N, hN⟩ := hu ε hε
  refine ⟨N, fun n hn => ⟨fun p hp => ?_, fun p hp => ?_⟩⟩
  · have := abs_lt.1 (hN n hn p); rw [(hZ p).1 hp] at this
    simp only [Set.mem_ofPred_eq]; linarith
  · have := abs_lt.1 (hN n hn p); simp only [Set.mem_ofPred_eq] at hp ⊢; linarith

end Endgame

/-! ### Existence of approximate minimisers -/

lemma sphereH4NormSq_nonneg (φ : S2 → ℝ) : 0 ≤ sphereH4NormSq φ :=
  integral_nonneg fun _ => by positivity

lemma tensorH4NormSq_nonneg (A) : 0 ≤ tensorH4NormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sphereH4NormSq_nonneg _

section
variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]

/-- Approximate minimisers exist as soon as the residual is bounded below by `0`. -/
lemma exists_approxMinimizer (hR : ∀ A, 0 ≤ residualObj A) (n : ℕ) :
    ∃ A₀, IsApproxMinimizer n A₀ := by
  have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
  have hne : {r : ℝ | ∃ A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ),
      IsPolySym3 n A ∧ r = regularizedObj n A}.Nonempty :=
    ⟨_, 0, ⟨Matrix.isSymm_zero, fun i j => by simp⟩, rfl⟩
  obtain ⟨r, ⟨A, hA, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne
    (lt_add_of_pos_right (regularizedInf n) hpos)
  exact ⟨A, hA, hr.le⟩

end
end M283568

namespace M283568
open OMA.S_mo_283568 MeasureTheory Metric Set Filter Topology
open scoped ContDiff Pointwise

/-! ### Stokes on the round sphere from rotation invariance -/

-- Source: https://github.com/google-deepmind/formal-papers-2025/blob/main/arxiv/2506.04809/Papers/arxiv_2506_04809/SurfaceIntegralReduction.lean#L118
/-- The homeomorphism of `S²` induced by a linear isometry. -/
noncomputable def sphMeasEquiv (L : E3 ≃ₗᵢ[ℝ] E3) : S2 ≃ᵐ S2 where
  toFun u := ⟨L (u : E3), mem_sphere_zero_iff_norm.mpr (by
    rw [L.norm_map, mem_sphere_zero_iff_norm.mp u.2])⟩
  invFun u := ⟨L.symm (u : E3), mem_sphere_zero_iff_norm.mpr (by
    rw [L.symm.norm_map, mem_sphere_zero_iff_norm.mp u.2])⟩
  left_inv u := Subtype.ext (L.symm_apply_apply u.1)
  right_inv u := Subtype.ext (L.apply_symm_apply u.1)
  measurable_toFun := (L.continuous.comp continuous_subtype_val).measurable.subtype_mk
  measurable_invFun := (L.symm.continuous.comp continuous_subtype_val).measurable.subtype_mk

-- Source: https://github.com/google-deepmind/formal-papers-2025/blob/main/arxiv/2506.04809/Papers/arxiv_2506_04809/SurfaceIntegralReduction.lean#L130
theorem measurePreserving_sph (L : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (sphMeasEquiv L)
      (volume : Measure E3).toSphere (volume : Measure E3).toSphere := by
  have hmeas : Measurable (sphMeasEquiv L) := (sphMeasEquiv L).measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.toSphere_apply' (volume : Measure E3) (hmeas hs),
    Measure.toSphere_apply' (volume : Measure E3) hs]
  congr 1
  have hpre : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (sphMeasEquiv L ⁻¹' s)) =
      L ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext y; constructor
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨r, hr, L (u : E3), ⟨sphMeasEquiv L u, hu, rfl⟩, by simp [map_smul]⟩
    · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, hy⟩
      refine ⟨r, hr, L.symm (v : E3), ⟨(sphMeasEquiv L).symm v, by simpa using hv, rfl⟩,
        L.injective (by simp [map_smul, hy])⟩
  rw [hpre]
  exact L.measurePreserving.measure_preimage_emb
    L.toHomeomorph.toMeasurableEquiv.measurableEmbedding _

theorem integral_sph_comp (L : E3 ≃ₗᵢ[ℝ] E3) (g : E3 → ℝ) :
    ∫ u : S2, g (L (u : E3)) ∂(volume : Measure E3).toSphere =
      ∫ u : S2, g (u : E3) ∂(volume : Measure E3).toSphere :=
  (measurePreserving_sph L).integral_comp' (fun u : S2 ↦ g (u : E3))

/-- Infinitesimal rotation in the `(i, j)` plane. -/
noncomputable def Jrot (i j : Fin 3) : E3 →L[ℝ] E3 :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).smulRight (basisVec3 j) -
    (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).smulRight (basisVec3 i)

lemma Jrot_apply (i j : Fin 3) (x : E3) : Jrot i j x = x i • basisVec3 j - x j • basisVec3 i := rfl

/-- Rotation by angle `t` in the `(i, j)` plane, as a linear map. -/
noncomputable def rotC (i j : Fin 3) (t : ℝ) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 + Real.sin t • Jrot i j + (1 - Real.cos t) • (Jrot i j).comp (Jrot i j)

lemma rotC_apply (i j k : Fin 3) (t : ℝ) (x : E3) : rotC i j t x k =
    x k + Real.sin t * Jrot i j x k + (1 - Real.cos t) * Jrot i j (Jrot i j x) k := by
  simp [rotC]

lemma Jrot_coord (i j k : Fin 3) (x : E3) :
    Jrot i j x k = x i * (if k = j then 1 else 0) - x j * (if k = i then 1 else 0) := by
  simp [Jrot_apply, basisVec3]

lemma norm_rotC {i j : Fin 3} (hij : i ≠ j) (t : ℝ) (x : E3) : ‖rotC i j t x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  have h := Real.sin_sq_add_cos_sq t
  have hs : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, rotC_apply, Jrot_coord]
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> ring_nf <;> simp only [hs] <;> ring

/-- Rotation by angle `t` in the `(i, j)` plane. -/
noncomputable def rotE {i j : Fin 3} (hij : i ≠ j) (t : ℝ) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometry.toLinearIsometryEquiv ⟨(rotC i j t : E3 →ₗ[ℝ] E3), norm_rotC hij t⟩ rfl

lemma rotE_apply {i j : Fin 3} (hij : i ≠ j) (t : ℝ) (x : E3) : rotE hij t x = rotC i j t x := rfl

lemma hasDerivAt_rotC {i j : Fin 3} (hij : i ≠ j) (x : E3) (t : ℝ) :
    HasDerivAt (fun s => rotC i j s x) (Jrot i j (rotC i j t x)) t := by
  have h1 : HasDerivAt (fun s => x + Real.sin s • Jrot i j x +
      (1 - Real.cos s) • Jrot i j (Jrot i j x))
      (Real.cos t • Jrot i j x + Real.sin t • Jrot i j (Jrot i j x)) t := by
    have a := ((Real.hasDerivAt_sin t).smul_const (Jrot i j x)).const_add x
    have b := (((Real.hasDerivAt_cos t).const_sub 1)).smul_const (Jrot i j (Jrot i j x))
    have c := a.add b
    simp only [neg_neg, sub_neg_eq_add, zero_sub] at c
    exact c
  have h2 : Jrot i j (rotC i j t x) =
      Real.cos t • Jrot i j x + Real.sin t • Jrot i j (Jrot i j x) := by
    have h3 : Jrot i j (Jrot i j (Jrot i j x)) = - Jrot i j x := by
      ext k
      simp only [PiLp.neg_apply, Jrot_coord]
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij ⊢
    have : rotC i j t x = x + Real.sin t • Jrot i j x +
      (1 - Real.cos t) • Jrot i j (Jrot i j x) := rfl
    rw [this, map_add, map_add, map_smul, map_smul, h3]
    module
  rw [h2]; exact h1

/-- The integral over `S²` of a rotation derivative vanishes. -/
lemma integral_rot_eq_zero {i j : Fin 3} (hij : i ≠ j) {f : E3 → ℝ}
    (hf : ∀ x : E3, x ≠ 0 → ContDiffAt ℝ 1 f x) :
    ∫ x : S2, fderiv ℝ f x (Jrot i j (x : E3)) ∂(volume : Measure E3).toSphere = 0 := by
  have hne : ∀ x : S2, (x : E3) ≠ 0 := fun x h => by
    have := mem_sphere_zero_iff_norm.mp x.2; rw [h, norm_zero] at this; exact zero_ne_one this
  have hfc : Continuous fun x : S2 => f x := continuous_iff_continuousAt.2 fun x =>
    (hf x (hne x)).continuousAt.comp continuous_subtype_val.continuousAt
  have hgc : Continuous fun x : S2 => fderiv ℝ f x (Jrot i j (x : E3)) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have h1 : ContinuousAt (fderiv ℝ f) (x : E3) :=
      ((hf x (hne x)).fderiv_right (m := 0) (by norm_num)).continuousAt
    exact (h1.comp continuous_subtype_val.continuousAt).clm_apply
      ((Jrot i j).continuous.comp continuous_subtype_val).continuousAt
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hgc.continuousOn
  let R : ℝ → S2 → S2 := fun t => sphMeasEquiv (rotE hij t)
  have hR : ∀ t x, ((R t x : S2) : E3) = rotC i j t x := fun t x => rfl
  have hRc : ∀ t, Continuous (R t) := fun t =>
    Continuous.subtype_mk ((rotE hij t).continuous.comp continuous_subtype_val) _
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure E3).toSphere) (F := fun t (x : S2) => f (rotC i j t x))
    (F' := fun t (x : S2) => fderiv ℝ f (rotC i j t x) (Jrot i j (rotC i j t x)))
    (x₀ := (0 : ℝ)) (s := univ) (bound := fun _ => C) univ_mem
    (Eventually.of_forall fun t => ((hfc.comp (hRc t)).aestronglyMeasurable))
    ((hfc.comp (hRc 0)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hgc.comp (hRc 0)).aestronglyMeasurable)
    (Eventually.of_forall fun x t _ => hC (R t x) (mem_univ _))
    (integrable_const C)
    (Eventually.of_forall fun x t _ => by
      have h1 := ((hf (R t x) (hne _)).differentiableAt (by norm_num)).hasFDerivAt
      exact h1.comp_hasDerivAt t (hasDerivAt_rotC hij (x : E3) t))).2
  have hconst : (fun t => ∫ x : S2, f (rotC i j t x) ∂(volume : Measure E3).toSphere) =
      fun _ => ∫ x : S2, f x ∂(volume : Measure E3).toSphere :=
    funext fun t => integral_sph_comp (rotE hij t) f
  rw [hconst] at key
  have := key.unique (hasDerivAt_const (0 : ℝ) _)
  have h0 : ∀ x : E3, rotC i j 0 x = x := fun x => by simp [rotC]
  simpa only [h0] using this

/-- Scalar curl on `S²` of (the tangential part of) the ambient one-form `α`:
`∑ₖ dαₖ(x × eₖ)`. -/
noncomputable def curlS (α : E3 → E3) (x : E3) : ℝ :=
  fderiv ℝ (fun y => α y 0) x (Jrot 2 1 x) + fderiv ℝ (fun y => α y 1) x (Jrot 0 2 x) +
    fderiv ℝ (fun y => α y 2) x (Jrot 1 0 x)

/-- Stokes' theorem on the closed surface `S²`. -/
theorem integral_curlS_eq_zero {α : E3 → E3} (hα : ∀ x : E3, x ≠ 0 → ContDiffAt ℝ 1 α x) :
    ∫ x : S2, curlS α x ∂(volume : Measure E3).toSphere = 0 := by
  have hne : ∀ x : S2, (x : E3) ≠ 0 := fun x h => by
    have := mem_sphere_zero_iff_norm.mp x.2; rw [h, norm_zero] at this; exact zero_ne_one this
  have hc : ∀ k, ∀ x : E3, x ≠ 0 → ContDiffAt ℝ 1 (fun y => α y k) x := fun k x hx =>
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x (hα x hx)
  have hi : ∀ (k i j : Fin 3), Integrable (fun x : S2 =>
      fderiv ℝ (fun y => α y k) x (Jrot i j (x : E3))) (volume : Measure E3).toSphere := by
    intro k i j
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine continuous_iff_continuousAt.2 fun x => ?_
    have h1 : ContinuousAt (fderiv ℝ (fun y => α y k)) (x : E3) :=
      ((hc k x (hne x)).fderiv_right (m := 0) (by norm_num)).continuousAt
    exact (h1.comp continuous_subtype_val.continuousAt).clm_apply
      ((Jrot i j).continuous.comp continuous_subtype_val).continuousAt
  unfold curlS
  have h01 : Integrable (fun x : S2 => fderiv ℝ (fun y => α y 0) x (Jrot 2 1 (x : E3)) +
      fderiv ℝ (fun y => α y 1) x (Jrot 0 2 (x : E3))) (volume : Measure E3).toSphere :=
    (hi 0 2 1).add (hi 1 0 2)
  rw [integral_add h01 (hi 2 1 0), integral_add (hi 0 2 1) (hi 1 0 2),
    integral_rot_eq_zero (by decide) (hc 0), integral_rot_eq_zero (by decide) (hc 1),
    integral_rot_eq_zero (by decide) (hc 2)]
  simp

end M283568

namespace M283568
open OMA.S_mo_283568 Filter Topology
open scoped ContDiff

/-! ### Gauss and Codazzi equations of a coordinate patch `f : ℝ² → ℝ³` -/

section Patch
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Coordinate derivative of a vector valued map. -/
noncomputable def pd (i : Fin 2) (φ : E2 → V) (y : E2) : V := fderiv ℝ φ y (basisVec2 i)

lemma partialDeriv2_eq (φ : E2 → ℝ) (i : Fin 2) (y : E2) : partialDeriv2 φ i y = pd i φ y := rfl

lemma pd_contDiff {φ : E2 → V} {n m : WithTop ℕ∞} (h : ContDiff ℝ n φ) (hm : m + 1 ≤ n)
    (i : Fin 2) : ContDiff ℝ m (pd i φ) :=
  (h.fderiv_right hm).clm_apply contDiff_const

lemma pd_comm {φ : E2 → V} (h : ContDiff ℝ 2 φ) (i j : Fin 2) (y : E2) :
    pd i (pd j φ) y = pd j (pd i φ) y := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) y :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) y
  have key : ∀ a b : Fin 2, pd a (pd b φ) y = fderiv ℝ (fderiv ℝ φ) y (basisVec2 a) (basisVec2 b) := by
    intro a b
    have := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (basisVec2 b) y)).fderiv
    unfold pd
    rw [this]; simp
  rw [key, key]
  exact (h.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

lemma pd_add {φ ψ : E2 → V} {y : E2} (h : DifferentiableAt ℝ φ y) (h' : DifferentiableAt ℝ ψ y)
    (i : Fin 2) : pd i (fun z => φ z + ψ z) y = pd i φ y + pd i ψ y := by
  unfold pd; rw [fderiv_fun_add h h']; rfl

lemma pd_smul {a : E2 → ℝ} {φ : E2 → V} {y : E2} (h : DifferentiableAt ℝ a y)
    (h' : DifferentiableAt ℝ φ y) (i : Fin 2) :
    pd i (fun z => a z • φ z) y = a y • pd i φ y + pd i a y • φ y := by
  unfold pd; rw [fderiv_fun_smul h h']; simp

lemma pd_inner {φ ψ : E2 → E3} {y : E2} (h : DifferentiableAt ℝ φ y)
    (h' : DifferentiableAt ℝ ψ y) (i : Fin 2) :
    pd i (fun z => (inner ℝ (φ z) (ψ z) : ℝ)) y =
      inner ℝ (φ y) (pd i ψ y) + inner ℝ (pd i φ y) (ψ y) := by
  unfold pd; rw [fderiv_inner_apply ℝ h h']

/-- Christoffel symbols of a matrix field, as in the statement. -/
noncomputable def chr (G : E2 → Matrix (Fin 2) (Fin 2) ℝ) (k i j : Fin 2) (y : E2) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin 2, (G y)⁻¹ k l *
    (partialDeriv2 (fun z => G z j l) i y + partialDeriv2 (fun z => G z i l) j y -
     partialDeriv2 (fun z => G z i j) l y)

/-- Ricci components of a matrix field, as in the statement. -/
noncomputable def ric (G : E2 → Matrix (Fin 2) (Fin 2) ℝ) (j k : Fin 2) (y : E2) : ℝ :=
  ∑ i : Fin 2, (partialDeriv2 (chr G i j k) i y - partialDeriv2 (chr G i i k) j y +
     ∑ m : Fin 2, (chr G i i m y * chr G m j k y - chr G i j m y * chr G m i k y))

/-- An immersed patch with unit normal `N`, first fundamental form `G` and shape operator `b`
(`∂ⱼN = ∑ₖ bᵏⱼ ∂ₖf`). -/
structure Patch (f N : E2 → E3) (G b : E2 → Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  hf : ContDiff ℝ 3 f
  hN : ContDiff ℝ 2 N
  hG : ∀ y i j, G y i j = inner ℝ (pd i f y) (pd j f y)
  hdet : ∀ y, (G y).det ≠ 0
  hNf : ∀ y i, inner ℝ (N y) (pd i f y) = (0 : ℝ)
  hNN : ∀ y, inner ℝ (N y) (N y) = (1 : ℝ)
  hb : ∀ y j, pd j N y = ∑ k, b y k j • pd k f y

variable {f N : E2 → E3} {G b : E2 → Matrix (Fin 2) (Fin 2) ℝ}

lemma Patch.symm (P : Patch f N G b) (y : E2) (i j : Fin 2) : G y i j = G y j i := by
  rw [P.hG, P.hG, real_inner_comm]

lemma Patch.inv_symm (P : Patch f N G b) (y : E2) (i j : Fin 2) :
    (G y)⁻¹ i j = (G y)⁻¹ j i := by
  have h : (G y).transpose = G y := by ext a c; exact P.symm y c a
  have := congrFun (congrFun (Matrix.transpose_nonsing_inv (G y)) j) i
  rw [h] at this; exact this

/-- Dual tangent frame. -/
noncomputable def dual (f : E2 → E3) (G : E2 → Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 2) (y : E2) : E3 :=
  ∑ l, (G y)⁻¹ k l • pd l f y

lemma Patch.dual_pd (P : Patch f N G b) (y : E2) (k m : Fin 2) :
    inner ℝ (dual f G k y) (pd m f y) = if k = m then (1 : ℝ) else 0 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul (G y) (P.hdet y).isUnit) k) m
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]; unfold dual
  rw [sum_inner]
  exact Finset.sum_congr rfl fun l _ => by rw [real_inner_smul_left, P.hG]

lemma Patch.dual_N (P : Patch f N G b) (y : E2) (k : Fin 2) :
    inner ℝ (dual f G k y) (N y) = (0 : ℝ) := by
  unfold dual
  rw [sum_inner]
  exact Finset.sum_eq_zero fun l _ => by
    rw [real_inner_smul_left, real_inner_comm, P.hNf, mul_zero]

/-- A vector orthogonal to the tangent plane and to the normal is zero. -/
lemma Patch.eq_zero (P : Patch f N G b) (y : E2) {w : E3}
    (h : ∀ i, inner ℝ (pd i f y) w = (0 : ℝ)) (hw : inner ℝ (N y) w = (0 : ℝ)) : w = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![pd 0 f y 0, pd 0 f y 1, pd 0 f y 2;
    pd 1 f y 0, pd 1 f y 1, pd 1 f y 2; N y 0, N y 1, N y 2]
  have in3 : ∀ a c : E3, inner ℝ a c = a 0 * c 0 + a 1 * c 1 + a 2 * c 2 := fun a c => by
    simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hM : M.det ≠ 0 := by
    intro h0
    have h1 : (M * M.transpose).det = 0 := by rw [Matrix.det_mul, h0, zero_mul]
    apply P.hdet y
    have g00 := P.hG y 0 0
    have g01 := P.hG y 0 1
    have g10 := P.hG y 1 0
    have g11 := P.hG y 1 1
    have n0 := P.hNf y 0
    have n1 := P.hNf y 1
    have nn := P.hNN y
    rw [in3] at g00 g01 g10 g11 n0 n1 nn
    have e : M * M.transpose = !![G y 0 0, G y 0 1, 0; G y 1 0, G y 1 1, 0; 0, 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
    rw [e, Matrix.det_fin_three] at h1
    rw [Matrix.det_fin_two]
    simpa using h1
  have h2 : M.mulVec (fun i => w i) = 0 := by
    have a0 := h 0
    have a1 := h 1
    rw [in3] at a0 a1 hw
    ext i
    fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
  have h3 := Matrix.eq_zero_of_mulVec_eq_zero hM h2
  ext i; exact congrFun h3 i

/-- Two vectors with the same components along the dual frame and the normal agree. -/
lemma Patch.expand (P : Patch f N G b) (y : E2) (v : E3) :
    v = ∑ k, (inner ℝ (dual f G k y) v : ℝ) • pd k f y + (inner ℝ (N y) v : ℝ) • N y := by
  rw [← sub_eq_zero]
  have hdu : ∀ l, inner ℝ (dual f G l y) (v - (∑ k, (inner ℝ (dual f G k y) v : ℝ) • pd k f y +
      (inner ℝ (N y) v : ℝ) • N y)) = (0 : ℝ) := by
    intro l
    rw [inner_sub_right, inner_add_right, inner_sum, real_inner_smul_right, P.dual_N]
    simp [real_inner_smul_right, P.dual_pd]
  refine P.eq_zero y (fun i => ?_) ?_
  · have hi : pd i f y = ∑ l, G y i l • dual f G l y := by
      unfold dual
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← Matrix.mul_apply,
        Matrix.mul_nonsing_inv (G y) (P.hdet y).isUnit, Matrix.one_apply]
      simp
    rw [hi, sum_inner]
    exact Finset.sum_eq_zero fun l _ => by rw [real_inner_smul_left, hdu, mul_zero]
  · rw [inner_sub_right, inner_add_right, inner_sum, real_inner_smul_right, P.hNN]
    simp [real_inner_smul_right, P.hNf]

lemma Patch.dpd (P : Patch f N G b) (i : Fin 2) : Differentiable ℝ (pd i f) :=
  (pd_contDiff P.hf (m := 2) (by norm_num) i).differentiable (by norm_num)

/-- The Christoffel symbols are the tangential components of the second derivatives. -/
lemma Patch.chr_eq (P : Patch f N G b) (y : E2) (k i j : Fin 2) :
    chr G k i j y = inner ℝ (dual f G k y) (pd i (pd j f) y) := by
  have hc : ∀ a c : Fin 2, pd a (pd c f) y = pd c (pd a f) y :=
    fun a c => pd_comm (P.hf.of_le (by norm_num)) a c y
  have hd : ∀ a c l : Fin 2, partialDeriv2 (fun z => G z a c) l y =
      inner ℝ (pd a f y) (pd l (pd c f) y) + inner ℝ (pd l (pd a f) y) (pd c f y) := by
    intro a c l
    have : (fun z => G z a c) = fun z => (inner ℝ (pd a f z) (pd c f z) : ℝ) :=
      funext fun z => P.hG z a c
    rw [partialDeriv2_eq, this, pd_inner (P.dpd a y) (P.dpd c y)]
  unfold chr dual
  rw [sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [real_inner_smul_left, hd, hd, hd, hc l i, hc l j, hc j i,
    real_inner_comm (pd i (pd j f) y) (pd l f y), real_inner_comm (pd i (pd l f) y) (pd j f y),
    real_inner_comm (pd j (pd l f) y) (pd i f y)]
  ring

/-- Gauss formula. -/
lemma Patch.gaussFormula (P : Patch f N G b) (y : E2) (i j : Fin 2) :
    pd i (pd j f) y = ∑ k, chr G k i j y • pd k f y +
      (inner ℝ (N y) (pd i (pd j f) y) : ℝ) • N y := by
  simp only [P.chr_eq]
  exact P.expand y _

end Patch
end M283568

namespace M283568
open OMA.S_mo_283568 Filter Topology
open scoped ContDiff

section Patch2
variable {f N : E2 → E3} {G b : E2 → Matrix (Fin 2) (Fin 2) ℝ}

/-- Codazzi defect of a matrix field, as in the statement. -/
noncomputable def cod (G b : E2 → Matrix (Fin 2) (Fin 2) ℝ) (k i j : Fin 2) (y : E2) : ℝ :=
  (partialDeriv2 (fun z => b z k j) i y + ∑ l : Fin 2, chr G k i l y * b y l j -
      ∑ l : Fin 2, chr G l i j y * b y k l) -
    (partialDeriv2 (fun z => b z k i) j y + ∑ l : Fin 2, chr G k j l y * b y l i -
      ∑ l : Fin 2, chr G l j i y * b y k l)

/-- Gauss curvature of a matrix field, as in the statement. -/
noncomputable def gaussK (G : E2 → Matrix (Fin 2) (Fin 2) ℝ) (y : E2) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin 2, ∑ k : Fin 2, (G y)⁻¹ j k * ric G j k y

lemma pd_sum2 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : Fin 2 → E2 → V} {y : E2}
    (h : ∀ k, DifferentiableAt ℝ (φ k) y) (i : Fin 2) :
    pd i (fun z => ∑ k, φ k z) y = ∑ k, pd i (φ k) y := by
  simp only [Fin.sum_univ_two]; exact pd_add (h 0) (h 1) i

lemma Patch.G_contDiff (P : Patch f N G b) (i j : Fin 2) : ContDiff ℝ 2 (fun y => G y i j) := by
  have : (fun y => G y i j) = fun y => (inner ℝ (pd i f y) (pd j f y) : ℝ) :=
    funext fun y => P.hG y i j
  rw [this]
  exact (pd_contDiff P.hf (by norm_num) i).inner ℝ (pd_contDiff P.hf (by norm_num) j)

lemma Patch.Ginv_contDiff (P : Patch f N G b) (i j : Fin 2) :
    ContDiff ℝ 2 (fun y => (G y)⁻¹ i j) := by
  have hd : ContDiff ℝ 2 (fun y => (G y).det) := by
    simp only [Matrix.det_fin_two]
    exact ((P.G_contDiff 0 0).mul (P.G_contDiff 1 1)).sub ((P.G_contDiff 0 1).mul (P.G_contDiff 1 0))
  have ha : ContDiff ℝ 2 (fun y => (G y).adjugate i j) := by
    simp only [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact P.G_contDiff 1 1
    · exact (P.G_contDiff 0 1).neg
    · exact (P.G_contDiff 1 0).neg
    · exact P.G_contDiff 0 0
  have : (fun y => (G y)⁻¹ i j) = fun y => ((G y).det)⁻¹ * (G y).adjugate i j := by
    funext y; rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [this]
  exact (hd.inv P.hdet).mul ha

lemma Patch.dual_contDiff (P : Patch f N G b) (k : Fin 2) : ContDiff ℝ 2 (dual f G k) := by
  unfold dual
  exact ContDiff.sum fun l _ => (P.Ginv_contDiff k l).smul (pd_contDiff P.hf (by norm_num) l)

lemma Patch.chr_contDiff (P : Patch f N G b) (k i j : Fin 2) : ContDiff ℝ 1 (chr G k i j) := by
  have : chr G k i j = fun y => (inner ℝ (dual f G k y) (pd i (pd j f) y) : ℝ) :=
    funext fun y => P.chr_eq y k i j
  rw [this]
  exact ((P.dual_contDiff k).of_le (by norm_num)).inner ℝ
    (pd_contDiff (pd_contDiff P.hf (m := 2) (by norm_num) j) (by norm_num) i)

lemma Patch.b_eq (P : Patch f N G b) (y : E2) (k j : Fin 2) :
    b y k j = inner ℝ (dual f G k y) (pd j N y) := by
  rw [P.hb, inner_sum]; simp [real_inner_smul_right, P.dual_pd]

lemma Patch.b_contDiff (P : Patch f N G b) (k j : Fin 2) : ContDiff ℝ 1 (fun y => b y k j) := by
  have : (fun y => b y k j) = fun y => (inner ℝ (dual f G k y) (pd j N y) : ℝ) :=
    funext fun y => P.b_eq y k j
  rw [this]
  exact ((P.dual_contDiff k).of_le (by norm_num)).inner ℝ (pd_contDiff P.hN (by norm_num) j)

lemma Patch.chr_symm (P : Patch f N G b) (y : E2) (k i j : Fin 2) :
    chr G k i j y = chr G k j i y := by
  rw [P.chr_eq, P.chr_eq, pd_comm (P.hf.of_le (by norm_num)) i j y]

/-- Codazzi equation of a patch. -/
theorem Patch.codazzi (P : Patch f N G b) (y : E2) (k i j : Fin 2) : cod G b k i j y = 0 := by
  have key : ∀ i j : Fin 2, inner ℝ (dual f G k y) (pd i (pd j N) y) =
      partialDeriv2 (fun z => b z k j) i y + ∑ l : Fin 2, chr G k i l y * b y l j := by
    intro i j
    have h1 : pd j N = fun z => ∑ m, b z m j • pd m f z := funext fun z => P.hb z j
    have hbd : ∀ m, DifferentiableAt ℝ (fun z => b z m j) y := fun m =>
      (P.b_contDiff m j).differentiable (by norm_num) y
    have hs : ∀ m, DifferentiableAt ℝ (fun z => b z m j • pd m f z) y := fun m =>
      (hbd m).smul (P.dpd m y)
    rw [h1, pd_sum2 hs, inner_sum]
    have h2 : ∀ m, inner ℝ (dual f G k y) (pd i (fun z => b z m j • pd m f z) y) =
        chr G k i m y * b y m j + pd i (fun z => b z m j) y * (if k = m then (1 : ℝ) else 0) := by
      intro m
      rw [pd_smul (hbd m) (P.dpd m y), inner_add_right, real_inner_smul_right,
        real_inner_smul_right, P.dual_pd, P.chr_eq, mul_comm (b y m j)]
    simp only [h2, Finset.sum_add_distrib, partialDeriv2_eq]
    simp [add_comm]
  have h3 := key i j
  rw [pd_comm P.hN i j y, key j i] at h3
  have h4 : ∑ l : Fin 2, chr G l i j y * b y k l = ∑ l : Fin 2, chr G l j i y * b y k l :=
    Finset.sum_congr rfl fun l _ => by rw [P.chr_symm]
  unfold cod
  rw [h4]; linarith

/-- The second fundamental form in terms of the shape operator. -/
lemma Patch.sff (P : Patch f N G b) (y : E2) (i k : Fin 2) :
    inner ℝ (N y) (pd i (pd k f) y) = -∑ m, b y m i * G y m k := by
  have h0 : (fun z => (inner ℝ (N z) (pd k f z) : ℝ)) = fun _ => 0 := funext fun z => P.hNf z k
  have h1 := pd_inner (P.hN.differentiable (by norm_num) y) (P.dpd k y) i
  rw [h0] at h1
  have h2 : pd i (fun _ : E2 => (0 : ℝ)) y = 0 := by simp [pd]
  rw [h2, P.hb, sum_inner] at h1
  have h3 : ∑ m, inner ℝ (b y m i • pd m f y) (pd k f y) = ∑ m, b y m i * G y m k :=
    Finset.sum_congr rfl fun m _ => by rw [real_inner_smul_left, P.hG]
  linarith

/-- Gauss equation of a patch, in the curvature convention of the statement. -/
theorem Patch.gauss (P : Patch f N G b) (y : E2) : gaussK G y = (b y).det := by
  set h : Fin 2 → Fin 2 → E2 → ℝ := fun j k z => inner ℝ (N z) (pd j (pd k f) z) with hh
  have hcd : ∀ m i j, DifferentiableAt ℝ (chr G m i j) y := fun m i j =>
    (P.chr_contDiff m i j).differentiable (by norm_num) y
  have hNd : DifferentiableAt ℝ N y := P.hN.differentiable (by norm_num) y
  have hhd : ∀ j k, DifferentiableAt ℝ (h j k) y := fun j k =>
    ((P.hN.of_le (by norm_num)).inner ℝ
      (pd_contDiff (pd_contDiff P.hf (m := 2) (by norm_num) k) (m := 1) (by norm_num) j)).differentiable
      (by norm_num) y
  have key : ∀ l i j k : Fin 2, inner ℝ (dual f G l y) (pd i (pd j (pd k f)) y) =
      pd i (chr G l j k) y + ∑ m, chr G m j k y * chr G l i m y + h j k y * b y l i := by
    intro l i j k
    have h1 : pd j (pd k f) = fun z => ∑ m, chr G m j k z • pd m f z + h j k z • N z :=
      funext fun z => P.gaussFormula z j k
    have hs : ∀ m, DifferentiableAt ℝ (fun z => chr G m j k z • pd m f z) y := fun m =>
      (hcd m j k).smul (P.dpd m y)
    have hsum : DifferentiableAt ℝ (fun z => ∑ m, chr G m j k z • pd m f z) y := by
      simp only [Fin.sum_univ_two]; exact (hs 0).add (hs 1)
    have hlast : DifferentiableAt ℝ (fun z => h j k z • N z) y := (hhd j k).smul hNd
    rw [h1, pd_add hsum hlast, pd_sum2 hs, inner_add_right, inner_sum,
      pd_smul (hhd j k) hNd, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      P.dual_N, ← P.b_eq]
    have h2 : ∀ m, inner ℝ (dual f G l y) (pd i (fun z => chr G m j k z • pd m f z) y) =
        chr G m j k y * chr G l i m y + pd i (chr G m j k) y * (if l = m then (1 : ℝ) else 0) := by
      intro m
      rw [pd_smul (hcd m j k) (P.dpd m y), inner_add_right, real_inner_smul_right,
        real_inner_smul_right, P.dual_pd, P.chr_eq y l i m]
    simp only [h2, Finset.sum_add_distrib]
    simp [add_comm]
  have hric : ∀ j k, ric G j k y = ∑ i, (h i k y * b y i j - h j k y * b y i i) := by
    intro j k
    unfold ric
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 := key i i j k
    rw [pd_comm (pd_contDiff P.hf (by norm_num) k) i j y, key i j i k] at e1
    simp only [partialDeriv2_eq, Finset.sum_sub_distrib]
    have e2 : ∑ m, chr G i i m y * chr G m j k y = ∑ m, chr G m j k y * chr G i i m y :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have e3 : ∑ m, chr G i j m y * chr G m i k y = ∑ m, chr G m i k y * chr G i j m y :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e2, e3]; linarith
  have hinv : ∀ j m, ∑ k, (G y)⁻¹ j k * G y m k = if j = m then (1 : ℝ) else 0 := by
    intro j m
    have := congrFun (congrFun (Matrix.nonsing_inv_mul (G y) (P.hdet y).isUnit) j) m
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by rw [P.symm y m k]
  have hsff : ∀ i k, h i k y = -∑ m, b y m i * G y m k := fun i k => P.sff y i k
  have e00 := hinv 0 0
  have e01 := hinv 0 1
  have e10 := hinv 1 0
  have e11 := hinv 1 1
  unfold gaussK
  simp only [hric, hsff, Matrix.det_fin_two]
  simp only [Fin.sum_univ_two] at e00 e01 e10 e11 ⊢
  simp at e00 e01 e10 e11
  set β := b y
  linear_combination
    (1 / 2) * (β 0 0 * (β 0 0 + β 1 1) - (β 0 0 * β 0 0 + β 0 1 * β 1 0)) * e00 +
    (1 / 2) * (β 1 0 * (β 0 0 + β 1 1) - (β 1 0 * β 0 0 + β 1 1 * β 1 0)) * e01 +
    (1 / 2) * (β 0 1 * (β 0 0 + β 1 1) - (β 0 0 * β 0 1 + β 0 1 * β 1 1)) * e10 +
    (1 / 2) * (β 1 1 * (β 0 0 + β 1 1) - (β 1 0 * β 0 1 + β 1 1 * β 1 1)) * e11

end Patch2
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology
open scoped Bundle ContDiff Manifold

/-! ### From the sphere to coordinate patches -/

section Charts

lemma le_infty3 : (3 : WithTop ℕ∞) ≤ ∞ := by
  first
  | exact WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤)
  | exact ENat.LEInfty.out
  | simp

lemma le_infty2 : (2 : WithTop ℕ∞) ≤ ∞ := le_trans (by norm_num) le_infty3

lemma le_infty1 : (1 : WithTop ℕ∞) ≤ ∞ := le_trans (by norm_num) le_infty3

lemma ch_target (p : S2) : (extChartAt (𝓡 2) p).target = Set.univ := by
  rw [extChartAt_target]
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨by simp⟩
  have : (chartAt E2 p).target = Set.univ := stereographic'_target _
  rw [this]; simp

lemma ch_symm_smooth (p : S2) : ContMDiff (𝓡 2) (𝓡 2) ∞ (extChartAt (𝓡 2) p).symm := by
  have h := contMDiffOn_extChartAt_symm (I := 𝓡 2) (n := ∞) p
  rw [ch_target] at h
  exact contMDiffOn_univ.1 h

lemma ch_symm_mem (p : S2) (y : E2) : (extChartAt (𝓡 2) p).symm y ∈ (extChartAt (𝓡 2) p).source :=
  (extChartAt (𝓡 2) p).map_target (by rw [ch_target]; trivial)

lemma ch_right_inv (p : S2) (y : E2) : extChartAt (𝓡 2) p ((extChartAt (𝓡 2) p).symm y) = y :=
  (extChartAt (𝓡 2) p).right_inv (by rw [ch_target]; trivial)

lemma ch_mdiffAt (p : S2) (y : E2) :
    MDifferentiableAt (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y) :=
  mdifferentiableAt_extChartAt (by simpa using ch_symm_mem p y)

/-- Derivative of the inverse chart, as an endomorphism of the model space. -/
noncomputable def dInv (p : S2) (y : E2) : E2 →L[ℝ] E2 :=
  mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y

/-- Derivative of the chart, as an endomorphism of the model space. -/
noncomputable def dFwd (p : S2) (y : E2) : E2 →L[ℝ] E2 :=
  mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)

lemma dFwd_dInv (p : S2) (y : E2) (v : E2) : dFwd p y (dInv p y v) = v := by
  have h := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓡 2) y (ch_mdiffAt p y)
    ((ch_symm_smooth p).mdifferentiable (by simp) y)
  have h2 : (extChartAt (𝓡 2) p) ∘ (extChartAt (𝓡 2) p).symm = id := funext (ch_right_inv p)
  rw [h2, mfderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

lemma dInv_dFwd (p : S2) (y : E2) (v : E2) : dInv p y (dFwd p y v) = v := by
  have hinj : Function.Injective (dInv p y) :=
    Function.LeftInverse.injective (g := dFwd p y) (dFwd_dInv p y)
  have hsurj : Function.Surjective (dInv p y) :=
    (LinearMap.injective_iff_surjective (f := (dInv p y : E2 →ₗ[ℝ] E2))).1 hinj
  obtain ⟨w, rfl⟩ := hsurj v
  rw [dFwd_dInv]

lemma pd_comp {F : S2 → E3} (hF : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F) (p : S2) (y : E2) (i : Fin 2) :
    pd i (F ∘ (extChartAt (𝓡 2) p).symm) y =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) F ((extChartAt (𝓡 2) p).symm y) (dInv p y (basisVec2 i)) := by
  have h := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓘(ℝ, E3)) y
    (hF.mdifferentiable (by simp) _) ((ch_symm_smooth p).mdifferentiable (by simp) y)
  unfold pd
  rw [← mfderiv_eq_fderiv, h]; rfl

lemma comp_contDiff {F : S2 → E3} {n : WithTop ℕ∞} (hn : n ≤ ∞) (hF : ContMDiff (𝓡 2) 𝓘(ℝ, E3) n F)
    (p : S2) : ContDiff ℝ n (F ∘ (extChartAt (𝓡 2) p).symm) :=
  contMDiff_iff_contDiff.1 (hF.comp ((ch_symm_smooth p).of_le hn))

lemma e2_expand (v : E2) : v = ∑ k, v k • basisVec2 k := by
  ext i; fin_cases i <;> simp [basisVec2, Fin.sum_univ_two]

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]

/-- A closed surface realisation of `(S², g)` with shape operator `B`: `F` is isometric with unit
normal `N` and `dN = dF ∘ B`. No convexity and only the regularity needed later. -/
structure Realizes (F N : S2 → E3)
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) : Prop where
  hF : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F
  hN : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N
  iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
    inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v
  unit : ∀ p, ‖N p‖ = 1
  orth : ∀ (p : S2) (v : TangentSpace (𝓡 2) p), inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = (0 : ℝ)
  shape : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
    mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v)

variable {F N : S2 → E3} {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

lemma metric_apply (p : S2) (y : E2) (i j : Fin 2) : metricInChart p y i j =
    inner ℝ (show TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y) from dInv p y (basisVec2 i))
      (show TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y) from dInv p y (basisVec2 j)) := rfl

omit [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] in
lemma endom_apply (p : S2) (y : E2) (k j : Fin 2) : endomInChart B p y k j =
    dFwd p y (B ((extChartAt (𝓡 2) p).symm y) (dInv p y (basisVec2 j))) k := rfl

lemma metric_det_pos (p : S2) (y : E2) : 0 < (metricInChart p y).det := by
  rw [Matrix.det_fin_two, metric_apply, metric_apply, metric_apply, metric_apply]
  set u : TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y) := dInv p y (basisVec2 0) with hu
  set v : TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y) := dInv p y (basisVec2 1) with hv
  -- `w = ⟨v,v⟩ u - ⟨u,v⟩ v` is nonzero
  have hne : ∀ a c : ℝ, a • u + c • v = 0 → a = 0 ∧ c = 0 := by
    intro a c h
    have h1 : dInv p y (a • basisVec2 0 + c • basisVec2 1) = 0 := by
      rw [map_add, map_smul, map_smul]; exact h
    have h2 := dFwd_dInv p y (a • basisVec2 0 + c • basisVec2 1)
    rw [h1, map_zero] at h2
    have h3 := congrArg (fun w : E2 => w 0) h2
    have h4 := congrArg (fun w : E2 => w 1) h2
    simp [basisVec2] at h3 h4
    exact ⟨h3.symm, h4.symm⟩
  have hv0 : 0 < (inner ℝ v v : ℝ) := by
    rw [real_inner_self_eq_norm_sq]
    have : v ≠ 0 := fun h => one_ne_zero (hne 0 1 (by rw [h, zero_smul, smul_zero, add_zero])).2
    exact pow_pos (norm_pos_iff.2 this) 2
  have hw : 0 < (inner ℝ ((inner ℝ v v : ℝ) • u + (-(inner ℝ u v : ℝ)) • v)
      ((inner ℝ v v : ℝ) • u + (-(inner ℝ u v : ℝ)) • v) : ℝ) := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 fun h => hv0.ne' (hne _ _ h).1) 2
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at hw
  rw [real_inner_comm u v] at hw ⊢
  have : 0 < (inner ℝ v v : ℝ) * ((inner ℝ u u : ℝ) * inner ℝ v v - inner ℝ u v * inner ℝ u v) := by
    nlinarith
  exact (pos_iff_pos_of_mul_pos this).1 hv0

/-- A realisation is a coordinate patch in every chart. -/
lemma Realizes.patch (R : Realizes F N B) (p : S2) :
    Patch (F ∘ (extChartAt (𝓡 2) p).symm) (N ∘ (extChartAt (𝓡 2) p).symm)
      (metricInChart p) (endomInChart B p) where
  hf := comp_contDiff le_infty3 R.hF p
  hN := comp_contDiff le_infty2 R.hN p
  hG y i j := by
    rw [pd_comp (R.hF.of_le (by norm_num)), pd_comp (R.hF.of_le (by norm_num)), metric_apply]
    exact (R.iso _ _ _).symm
  hdet y := (metric_det_pos p y).ne'
  hNf y i := by
    rw [pd_comp (R.hF.of_le (by norm_num))]; exact R.orth _ _
  hNN y := by
    rw [real_inner_self_eq_norm_sq]
    have := R.unit ((extChartAt (𝓡 2) p).symm y)
    simp only [Function.comp_apply, this]; norm_num
  hb y j := by
    rw [pd_comp (R.hN.of_le (by norm_num))]
    have h1 : ∀ k, pd k (F ∘ (extChartAt (𝓡 2) p).symm) y = _ := fun k =>
      pd_comp (R.hF.of_le (by norm_num)) p y k
    simp only [h1, endom_apply]
    refine (R.shape _ _).trans ?_
    set w : E2 := B ((extChartAt (𝓡 2) p).symm y) (dInv p y (basisVec2 j)) with hw
    have h2 : w = ∑ k, (dFwd p y w) k • dInv p y (basisVec2 k) := by
      conv_lhs => rw [← dInv_dFwd p y w, e2_expand (dFwd p y w), map_sum]
      simp only [map_smul]
    let L : E2 →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F ((extChartAt (𝓡 2) p).symm y)
    change L w = ∑ k, (dFwd p y w) k • L (dInv p y (basisVec2 k))
    conv_lhs => rw [h2, map_sum]
    simp only [map_smul]

/-- Gauss equation for a realisation. -/
theorem Realizes.gauss (R : Realizes F N B) (p : S2) :
    (endomInChart B p (extChartAt (𝓡 2) p p)).det = gaussCurvature p :=
  ((R.patch p).gauss _).symm

/-- Codazzi equation for a realisation. -/
theorem Realizes.codazzi (R : Realizes F N B) (p : S2) (k i j : Fin 2) (y : E2) :
    codazziInChart B p k i j y = 0 := (R.patch p).codazzi y k i j

/-- Self-adjointness of the shape operator of a realisation. -/
theorem Realizes.selfAdjoint (R : Realizes F N B) : IsSelfAdjointEndom B := by
  intro p u v
  let e := extChartAt (𝓡 2) p
  have hp : e.symm (e p) = p := extChartAt_to_inv p
  have P := R.patch p
  have key : ∀ i j, (inner ℝ (pd j (N ∘ e.symm) (e p)) (pd i (F ∘ e.symm) (e p)) : ℝ) =
      inner ℝ (pd i (N ∘ e.symm) (e p)) (pd j (F ∘ e.symm) (e p)) := by
    intro i j
    have h : ∀ i k, (inner ℝ (pd i (N ∘ e.symm) (e p)) (pd k (F ∘ e.symm) (e p)) : ℝ) =
        - inner ℝ ((N ∘ e.symm) (e p)) (pd i (pd k (F ∘ e.symm)) (e p)) := by
      intro i k
      have h0 : (fun z => (inner ℝ ((N ∘ e.symm) z) (pd k (F ∘ e.symm) z) : ℝ)) = fun _ => 0 :=
        funext fun z => P.hNf z k
      have h1 := pd_inner (P.hN.differentiable (by norm_num) (e p)) (P.dpd k (e p)) i
      rw [h0] at h1
      have h2 : pd i (fun _ : E2 => (0 : ℝ)) (e p) = 0 := by simp [pd]
      rw [h2] at h1; linarith
    rw [h, h, pd_comm (P.hf.of_le (by norm_num)) i j]
  have key2 : ∀ a c : E2, (inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) N (e.symm (e p)) (dInv p (e p) a))
      (mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm (e p)) (dInv p (e p) c)) : ℝ) =
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) N (e.symm (e p)) (dInv p (e p) c))
      (mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm (e p)) (dInv p (e p) a)) := by
    intro a c
    let LN : E2 →L[ℝ] E3 := (mfderiv (𝓡 2) 𝓘(ℝ, E3) N (e.symm (e p)) : E2 →L[ℝ] E3).comp (dInv p (e p))
    let LF : E2 →L[ℝ] E3 := (mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm (e p)) : E2 →L[ℝ] E3).comp (dInv p (e p))
    have k1 : ∀ i j, (inner ℝ (LN (basisVec2 j)) (LF (basisVec2 i)) : ℝ) =
        inner ℝ (LN (basisVec2 i)) (LF (basisVec2 j)) := by
      intro i j
      have := key i j
      rw [pd_comp (R.hN.of_le (by norm_num)), pd_comp (R.hN.of_le (by norm_num)),
        pd_comp (R.hF.of_le (by norm_num)), pd_comp (R.hF.of_le (by norm_num))] at this
      exact this
    change (inner ℝ (LN a) (LF c) : ℝ) = inner ℝ (LN c) (LF a)
    rw [e2_expand a, e2_expand c]
    simp only [Fin.sum_univ_two, map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    linear_combination (a 1 * c 0 - a 0 * c 1) * k1 0 1
  have key4 : ∀ a c : E2, (inner ℝ ((mfderiv (𝓡 2) 𝓘(ℝ, E3) N (e.symm (e p)) : E2 →L[ℝ] E3) a)
      ((mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm (e p)) : E2 →L[ℝ] E3) c) : ℝ) =
      inner ℝ ((mfderiv (𝓡 2) 𝓘(ℝ, E3) N (e.symm (e p)) : E2 →L[ℝ] E3) c)
      ((mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm (e p)) : E2 →L[ℝ] E3) a) := by
    intro a c
    have h := key2 (dFwd p (e p) a) (dFwd p (e p) c)
    have ha : dInv p (e p) (dFwd p (e p) a) = a := dInv_dFwd p (e p) a
    have hc : dInv p (e p) (dFwd p (e p) c) = c := dInv_dFwd p (e p) c
    have h' : ∀ a₁ c₁ : E2, a₁ = a → c₁ = c →
        (inner ℝ ((mfderiv (𝓡 2) 𝓘(ℝ, E3) N (e.symm (e p)) : E2 →L[ℝ] E3) a₁)
          ((mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm (e p)) : E2 →L[ℝ] E3) c₁) : ℝ) =
        inner ℝ ((mfderiv (𝓡 2) 𝓘(ℝ, E3) N (e.symm (e p)) : E2 →L[ℝ] E3) c₁)
          ((mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm (e p)) : E2 →L[ℝ] E3) a₁) →
        (inner ℝ ((mfderiv (𝓡 2) 𝓘(ℝ, E3) N (e.symm (e p)) : E2 →L[ℝ] E3) a)
          ((mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm (e p)) : E2 →L[ℝ] E3) c) : ℝ) =
        inner ℝ ((mfderiv (𝓡 2) 𝓘(ℝ, E3) N (e.symm (e p)) : E2 →L[ℝ] E3) c)
          ((mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm (e p)) : E2 →L[ℝ] E3) a) := by
      rintro _ _ rfl rfl h; exact h
    exact h' _ _ ha hc h
  rw [hp] at key4
  let LN : E2 →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) N p
  let LF : E2 →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F p
  have h1 : LN u = LF (B p u) := R.shape p u
  have h2 : LN v = LF (B p v) := R.shape p v
  have h3 : (inner ℝ (LF (B p u)) (LF v) : ℝ) = inner ℝ (B p u) v := R.iso p (B p u) v
  have h4 : (inner ℝ (LF u) (LF (B p v)) : ℝ) = inner ℝ u (B p v) := R.iso p u (B p v)
  have h5 : (inner ℝ (LN u) (LF v) : ℝ) = inner ℝ (LN v) (LF u) := key4 u v
  rw [← h3, ← h4, ← h1, ← h2, h5, real_inner_comm]

end Charts
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology
open scoped Bundle ContDiff Manifold

/-! ### The outward normal of a smooth convex embedding -/

section Normal

/-- Cross product on `ℝ³`. -/
noncomputable def cr (a b : E3) : E3 :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma in3 (a c : E3) : (inner ℝ a c : ℝ) = a 0 * c 0 + a 1 * c 1 + a 2 * c 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma cr_eq_smul {a b n : E3} (hn : ‖n‖ = 1) (ha : inner ℝ n a = (0 : ℝ))
    (hb : inner ℝ n b = (0 : ℝ)) : cr a b = (inner ℝ (cr a b) n : ℝ) • n := by
  have h1 : (inner ℝ n n : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  rw [in3] at h1 ha hb
  have c0 : cr a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
  have c1 : cr a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
  have c2 : cr a b 2 = a 0 * b 1 - a 1 * b 0 := rfl
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, in3, c0, c1, c2]
  fin_cases i
  · change a 1 * b 2 - a 2 * b 1 = _ * n 0
    linear_combination (-(a 1 * b 2 - a 2 * b 1)) * h1 + (n 1 * b 2 - n 2 * b 1) * ha
      + (n 2 * a 1 - n 1 * a 2) * hb
  · change a 2 * b 0 - a 0 * b 2 = _ * n 1
    linear_combination (-(a 2 * b 0 - a 0 * b 2)) * h1 + (n 2 * b 0 - n 0 * b 2) * ha
      + (n 0 * a 2 - n 2 * a 0) * hb
  · change a 0 * b 1 - a 1 * b 0 = _ * n 2
    linear_combination (-(a 0 * b 1 - a 1 * b 0)) * h1 + (n 0 * b 1 - n 1 * b 0) * ha
      + (n 1 * a 0 - n 0 * a 1) * hb

lemma norm_sq_cr (a b : E3) : ‖cr a b‖ ^ 2 =
    (inner ℝ a a : ℝ) * inner ℝ b b - (inner ℝ a b : ℝ) * inner ℝ a b := by
  rw [← real_inner_self_eq_norm_sq, in3, in3, in3, in3]
  change (a 1 * b 2 - a 2 * b 1) * (a 1 * b 2 - a 2 * b 1) +
    (a 2 * b 0 - a 0 * b 2) * (a 2 * b 0 - a 0 * b 2) +
    (a 0 * b 1 - a 1 * b 0) * (a 0 * b 1 - a 1 * b 0) = _
  ring

lemma cr_contDiff {f g : E2 → E3} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun y => cr (f y) (g y)) := by
  have hc : ∀ {h : E2 → E3}, ContDiff ℝ n h → ∀ k, ContDiff ℝ n (fun y => h y k) := fun hh k =>
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff.comp hh
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ((hc hf 1).mul (hc hg 2)).sub ((hc hf 2).mul (hc hg 1))
  · exact ((hc hf 2).mul (hc hg 0)).sub ((hc hf 0).mul (hc hg 2))
  · exact ((hc hf 0).mul (hc hg 1)).sub ((hc hf 1).mul (hc hg 0))

/-- The derivative of a map on `S²` through the chart at the point. -/
lemma mf_eq {F : S2 → E3} (hF : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F) (p : S2) :
    (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p : E2 →L[ℝ] E3) =
      (fderiv ℝ (F ∘ (extChartAt (𝓡 2) p).symm) (extChartAt (𝓡 2) p p)).comp
        (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) p : E2 →L[ℝ] E2) := by
  set e := extChartAt (𝓡 2) p
  have hev : F =ᶠ[𝓝 p] (F ∘ e.symm) ∘ e := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 2) p] with q hq
    simp only [Function.comp_apply]; rw [e.left_inv hq]
  have hc : ContDiff ℝ 1 (F ∘ e.symm) := comp_contDiff le_infty1 hF p
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (F ∘ e.symm) (e p) :=
    (hc.differentiable (by norm_num) _).mdifferentiableAt
  have he : MDifferentiableAt (𝓡 2) (𝓡 2) e p := mdifferentiableAt_extChartAt (mem_chart_source _ p)
  have h1 := hev.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ, E3))
  have h2 := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓘(ℝ, E3)) p hd he
  rw [mfderiv_eq_fderiv] at h2
  exact h1.trans h2

lemma contMDiff_of_charts {N : S2 → E3} {n : WithTop ℕ∞} (hn : n ≤ ∞)
    (h : ∀ p : S2, ContDiff ℝ n (N ∘ (extChartAt (𝓡 2) p).symm)) :
    ContMDiff (𝓡 2) 𝓘(ℝ, E3) n N := by
  intro p
  set e := extChartAt (𝓡 2) p
  have hev : N =ᶠ[𝓝 p] (N ∘ e.symm) ∘ e := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 2) p] with q hq
    simp only [Function.comp_apply]; rw [e.left_inv hq]
  have he : ContMDiffAt (𝓡 2) (𝓡 2) n e p := (contMDiffAt_extChartAt (n := ∞)).of_le hn
  exact ((h p).contMDiff.contMDiffAt.comp p he).congr_of_eventuallyEq hev

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]

/-- Supporting unit normals exist, with strict inequality on the interior. -/
lemma exists_support {K : Set E3} {F : S2 → E3} (h : IsSmoothConvexEmbedding K F) (p : S2) :
    ∃ n : E3, ‖n‖ = 1 ∧ (∀ x ∈ K, (inner ℝ (x - F p) n : ℝ) ≤ 0) ∧
      ∀ x ∈ interior K, (inner ℝ (x - F p) n : ℝ) < 0 := by
  obtain ⟨hK, hconv, hint, -, -, hran, -⟩ := h
  have hp : F p ∉ interior K := by
    have : F p ∈ frontier K := hran ▸ Set.mem_range_self p
    exact this.2
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hp
  set n := (InnerProductSpace.toDual ℝ E3).symm φ with hn
  have hna : ∀ x, (inner ℝ n x : ℝ) = φ x := fun x => InnerProductSpace.toDual_symm_apply
  obtain ⟨c, hc⟩ := hint
  have hn0 : n ≠ 0 := by
    intro h0
    have := hφ c hc
    rw [← hna, ← hna, h0, inner_zero_left, inner_zero_left] at this
    exact lt_irrefl _ this
  have hpos : 0 < ‖n‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hn0)
  have hle : ∀ x ∈ K, φ x ≤ φ (F p) := by
    have hcl : closure (interior K) = K := by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior ⟨c, hc⟩, hK.isClosed.closure_eq]
    intro x hx
    rw [← hcl] at hx
    exact closure_minimal (fun a ha => (hφ a ha).le) (isClosed_le φ.continuous continuous_const) hx
  have hval : ∀ x, (inner ℝ (x - F p) (‖n‖⁻¹ • n) : ℝ) = ‖n‖⁻¹ * (φ x - φ (F p)) := fun x => by
    rw [real_inner_smul_right, real_inner_comm, hna, map_sub]
  refine ⟨‖n‖⁻¹ • n, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hn0)]
  · rw [hval]; exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith [hle x hx])
  · rw [hval]; exact mul_neg_of_pos_of_neg hpos (by linarith [hφ x hx])

/-- The outward unit normal field exists and is smooth. -/
theorem exists_outwardNormal {K : Set E3} {F : S2 → E3} (h : IsSmoothConvexEmbedding K F) :
    ∃ N : S2 → E3, IsOutwardUnitNormal K F N ∧
      ∀ p, ∀ x ∈ interior K, (inner ℝ (x - F p) (N p) : ℝ) < 0 := by
  choose N hN1 hNK hNi using exists_support h
  obtain ⟨hK, hconv, ⟨c, hc⟩, hF, hinj, hran, hiso⟩ := h
  have hmem : ∀ q, F q ∈ K := fun q => by
    have : F q ∈ frontier K := hran ▸ Set.mem_range_self q
    exact hK.isClosed.frontier_subset this
  have hF1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F := hF.of_le (by simp)
  -- orthogonality in charts
  have horth : ∀ (p : S2) (y w : E2), (inner ℝ (N ((extChartAt (𝓡 2) p).symm y))
      (fderiv ℝ (F ∘ (extChartAt (𝓡 2) p).symm) y w) : ℝ) = 0 := by
    intro p y w
    set f := F ∘ (extChartAt (𝓡 2) p).symm with hf
    have hfd : DifferentiableAt ℝ f y :=
      (comp_contDiff le_infty1 hF1 p).differentiable (by norm_num) y
    set n := N ((extChartAt (𝓡 2) p).symm y) with hn
    have hmax : IsLocalMax (fun z => (inner ℝ n (f z) : ℝ)) y := by
      refine Eventually.of_forall fun z => ?_
      have := hNK ((extChartAt (𝓡 2) p).symm y) (f z) (hmem _)
      rw [inner_sub_left, real_inner_comm, real_inner_comm n (F _)] at this
      change (inner ℝ n (f z) : ℝ) ≤ inner ℝ n (f y)
      have e1 : f y = F ((extChartAt (𝓡 2) p).symm y) := rfl
      rw [e1]; linarith
    have h1 := hmax.fderiv_eq_zero
    have h2 := ((innerSL ℝ n).hasFDerivAt.comp y hfd.hasFDerivAt).fderiv
    have h3 : (fun z => (inner ℝ n (f z) : ℝ)) = (innerSL ℝ n) ∘ f := rfl
    rw [h3, h2] at h1
    exact DFunLike.congr_fun h1 w
  refine ⟨N, ⟨?_, fun p => ⟨hN1 p, fun v => ?_, hNK p⟩⟩, hNi⟩
  · refine contMDiff_of_charts le_rfl fun p => ?_
    set f := F ∘ (extChartAt (𝓡 2) p).symm with hf
    have hfs : ContDiff ℝ ∞ f := comp_contDiff le_rfl hF p
    let w : E2 → E3 := fun y => cr (pd 0 f y) (pd 1 f y)
    have hws : ContDiff ℝ ∞ w :=
      cr_contDiff (pd_contDiff hfs (by simp) 0) (pd_contDiff hfs (by simp) 1)
    have hw0 : ∀ y, w y ≠ 0 := by
      intro y h0
      have h1 := norm_sq_cr (pd 0 f y) (pd 1 f y)
      have h2 : cr (pd 0 f y) (pd 1 f y) = 0 := h0
      rw [h2, norm_zero] at h1
      have h3 := metric_det_pos p y
      have h4 : ∀ i j, metricInChart p y i j = (inner ℝ (pd i f y) (pd j f y) : ℝ) := by
        intro i j
        rw [hf, pd_comp hF1, pd_comp hF1, metric_apply]; exact (hiso _ _ _).symm
      rw [Matrix.det_fin_two, h4, h4, h4, h4, real_inner_comm (pd 0 f y) (pd 1 f y)] at h3
      nlinarith
    have hwN : ∀ y, w y = (inner ℝ (w y) ((N ∘ (extChartAt (𝓡 2) p).symm) y) : ℝ) •
        (N ∘ (extChartAt (𝓡 2) p).symm) y := fun y =>
      cr_eq_smul (hN1 _) (horth p y _) (horth p y _)
    let s : E2 → ℝ := fun y => inner ℝ (c - f y) (w y)
    have hss : ContDiff ℝ ∞ s := (contDiff_const.sub hfs).inner ℝ hws
    have hsval : ∀ y, s y = (inner ℝ (w y) ((N ∘ (extChartAt (𝓡 2) p).symm) y) : ℝ) *
        inner ℝ (c - f y) ((N ∘ (extChartAt (𝓡 2) p).symm) y) := fun y => by
      change (inner ℝ (c - f y) (w y) : ℝ) = _
      conv_lhs => rw [hwN y, real_inner_smul_right]
    have hs0 : ∀ y, s y ≠ 0 := by
      intro y h0
      rw [hsval] at h0
      rcases mul_eq_zero.1 h0 with h1 | h1
      · apply hw0 y; rw [hwN y, h1, zero_smul]
      · exact (hNi _ c hc).ne h1
    have hform : (N ∘ (extChartAt (𝓡 2) p).symm) = fun y => (-(|s y| * (s y)⁻¹ * ‖w y‖⁻¹)) • w y := by
      funext y
      set n := (N ∘ (extChartAt (𝓡 2) p).symm) y with hn
      set a : ℝ := inner ℝ (w y) n with ha
      have hwy : w y = a • n := hwN y
      have hn1 : ‖n‖ = 1 := hN1 _
      have hneg : (inner ℝ (c - f y) n : ℝ) < 0 := hNi _ c hc
      have hsy : s y = a * inner ℝ (c - f y) n := hsval y
      have ha0 : a ≠ 0 := fun h => hs0 y (by rw [hsy, h, zero_mul])
      have hnw : ‖w y‖ = |a| := by rw [hwy, norm_smul, hn1, mul_one, Real.norm_eq_abs]
      rw [hnw, hsy, hwy, smul_smul, abs_mul, abs_of_neg hneg]
      have hcoef : -(|a| * -inner ℝ (c - f y) n * (a * inner ℝ (c - f y) n)⁻¹ * |a|⁻¹) * a = (1 : ℝ) := by
        have h1 : |a| ≠ 0 := abs_ne_zero.2 ha0
        have h2 := hneg.ne
        field_simp
      rw [hcoef, one_smul]
    rw [hform]
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    have ha : ContDiffAt ℝ ∞ (fun y => |s y|) y := (contDiffAt_abs (hs0 y)).comp y hss.contDiffAt
    have hb : ContDiffAt ℝ ∞ (fun y => ‖w y‖) y := hws.contDiffAt.norm ℝ (hw0 y)
    exact (((ha.mul (hss.contDiffAt.inv (hs0 y))).mul
      (hb.inv (norm_ne_zero_iff.2 (hw0 y)))).neg).smul hws.contDiffAt
  · have h1 := horth p (extChartAt (𝓡 2) p p) (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) p v)
    rw [extChartAt_to_inv] at h1
    have h2 := DFunLike.congr_fun (mf_eq hF1 p) v
    change (inner ℝ (N p) ((mfderiv (𝓡 2) 𝓘(ℝ, E3) F p : E2 →L[ℝ] E3) v) : ℝ) = 0
    rw [h2]; exact h1

end Normal
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology
open scoped Bundle ContDiff Manifold

/-! ### The extrinsic shape operator and its intrinsic equations -/

section Shape
variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]

/-- Existence of the shape operator of a smooth convex embedding, as a realisation of `(S², g)`
that is positive semidefinite and of class `C²`. -/
theorem exists_shape {K : Set E3} {F : S2 → E3} (h : IsSmoothConvexEmbedding K F) :
    ∃ (N : S2 → E3) (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p),
      IsOutwardUnitNormal K F N ∧ (∀ p, ∀ x ∈ interior K, (inner ℝ (x - F p) (N p) : ℝ) < 0) ∧
      Realizes F N B ∧ IsPosSemidefEndom B ∧ IsC2Endom B := by
  obtain ⟨N, hN, hNi⟩ := exists_outwardNormal h
  obtain ⟨hK, hconv, hint, hF, hinj, hran, hiso⟩ := h
  have hF1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F := hF.of_le le_infty1
  have hN1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N := hN.1.of_le le_infty1
  let LF : S2 → E2 →L[ℝ] E3 := fun p => mfderiv (𝓡 2) 𝓘(ℝ, E3) F p
  let LN : S2 → E2 →L[ℝ] E3 := fun p => mfderiv (𝓡 2) 𝓘(ℝ, E3) N p
  have hLFinj : ∀ p, Function.Injective (LF p) := by
    intro p
    refine (injective_iff_map_eq_zero (LF p)).2 fun v hv => ?_
    have h1 : (inner ℝ (LF p v) (LF p v) : ℝ) =
      inner ℝ (show TangentSpace (𝓡 2) p from v) (show TangentSpace (𝓡 2) p from v) := hiso p v v
    rw [hv, inner_zero_left] at h1
    exact (inner_self_eq_zero (𝕜 := ℝ) (E := TangentSpace (𝓡 2) p) (x := v)).1 h1.symm
  have hLFo : ∀ p v, (inner ℝ (N p) (LF p v) : ℝ) = 0 := fun p v => (hN.2 p).2.1 v
  have hLNo : ∀ p v, (inner ℝ (N p) (LN p v) : ℝ) = 0 := by
    intro p v
    set n := N ∘ (extChartAt (𝓡 2) p).symm with hn
    set y := extChartAt (𝓡 2) p p with hy
    have hnd : DifferentiableAt ℝ n y := (comp_contDiff le_infty1 hN1 p).differentiable (by norm_num) y
    have h0 : (fun z => (inner ℝ (n z) (n z) : ℝ)) = fun _ => 1 := funext fun z => by
      rw [real_inner_self_eq_norm_sq]
      have : ‖n z‖ = 1 := (hN.2 _).1
      rw [this]; norm_num
    have hny : n y = N p := congrArg N (extChartAt_to_inv (I := 𝓡 2) p)
    set w : E2 := (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) p : E2 →L[ℝ] E2) v with hw
    have h2 : LN p v = fderiv ℝ n y w := DFunLike.congr_fun (mf_eq hN1 p) v
    have h1 := fderiv_inner_apply ℝ hnd hnd w
    have h3 : fderiv ℝ (fun _ : E2 => (1 : ℝ)) y w = 0 := by simp
    rw [h0, h3, ← h2, hny, real_inner_comm (N p) (LN p v)] at h1
    linarith
  have hrange : ∀ p v, ∃ u, LF p u = LN p v := by
    intro p v
    have hN0 : N p ≠ 0 := fun h0 => by have := (hN.2 p).1; rw [h0, norm_zero] at this; norm_num at this
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
    have hle : LinearMap.range (LF p : E2 →ₗ[ℝ] E3) ≤ (Submodule.span ℝ {N p})ᗮ := by
      rintro _ ⟨u, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hLFo p u)
    have hfr : Module.finrank ℝ (LinearMap.range (LF p : E2 →ₗ[ℝ] E3)) =
        Module.finrank ℝ (Submodule.span ℝ {N p})ᗮ := by
      rw [LinearMap.finrank_range_of_inj (hLFinj p), Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 2) hN0]
      simp
    have heq := Submodule.eq_of_le_of_finrank_eq hle hfr
    have hmem : LN p v ∈ (Submodule.span ℝ {N p})ᗮ :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hLNo p v)
    rw [← heq] at hmem
    exact hmem
  have hBex : ∀ p, ∃ Bp : E2 →L[ℝ] E2, ∀ v, LN p v = LF p (Bp v) := by
    intro p
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (LF p : E2 →ₗ[ℝ] E3)
      (LinearMap.ker_eq_bot.2 (hLFinj p))
    refine ⟨LinearMap.toContinuousLinearMap (g.comp (LN p : E2 →ₗ[ℝ] E3)), fun v => ?_⟩
    obtain ⟨u, hu⟩ := hrange p v
    have h1 : g (LF p u) = u := DFunLike.congr_fun hg u
    change LN p v = LF p (g (LN p v))
    rw [← hu, h1]
  choose B0 hB0 using hBex
  let B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p := fun p => B0 p
  have R : Realizes F N B :=
    { hF := hF.of_le le_infty3
      hN := hN.1.of_le le_infty2
      iso := hiso
      unit := fun p => (hN.2 p).1
      orth := fun p v => (hN.2 p).2.1 v
      shape := fun p v => hB0 p v }
  refine ⟨N, B, hN, hNi, R, ?_, ?_⟩
  · -- positivity from monotonicity of the normal map of a convex body
    have hmem : ∀ q, F q ∈ K := fun q => by
      have : F q ∈ frontier K := hran ▸ Set.mem_range_self q
      exact hK.isClosed.frontier_subset this
    have hmono : ∀ p q, 0 ≤ (inner ℝ (F q - F p) (N q - N p) : ℝ) := by
      intro p q
      have h1 := (hN.2 p).2.2 (F q) (hmem q)
      have h2 := (hN.2 q).2.2 (F p) (hmem p)
      rw [← neg_sub, inner_neg_left] at h2
      rw [inner_sub_right]; linarith
    intro p v
    have h1 : (inner ℝ (LN p v) (LF p v) : ℝ) = inner ℝ (B p v) v :=
      (congrArg (fun z : E3 => (inner ℝ z (LF p v) : ℝ)) (hB0 p v)).trans (hiso p (B p v) v)
    rw [← h1]
    set e := extChartAt (𝓡 2) p with he
    set y := e p with hy
    set w : E2 := mfderiv (𝓡 2) (𝓡 2) e p v with hw
    have hc : ∀ {H : S2 → E3}, ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 H →
        Tendsto (fun t : ℝ => t⁻¹ • ((H ∘ e.symm) (y + t • w) - (H ∘ e.symm) y)) (𝓝[≠] 0)
          (𝓝 ((mfderiv (𝓡 2) 𝓘(ℝ, E3) H p : E2 →L[ℝ] E3) v)) := by
      intro H hH
      have hd : HasFDerivAt (H ∘ e.symm) (fderiv ℝ (H ∘ e.symm) y) y :=
        ((comp_contDiff le_infty1 hH p).differentiable (by norm_num) y).hasFDerivAt
      have h2 : (mfderiv (𝓡 2) 𝓘(ℝ, E3) H p : E2 →L[ℝ] E3) v = fderiv ℝ (H ∘ e.symm) y w :=
        DFunLike.congr_fun (mf_eq hH p) v
      have h3 : HasDerivAt (fun t : ℝ => (H ∘ e.symm) (y + t • w)) (fderiv ℝ (H ∘ e.symm) y w) 0 := by
        have hl : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
        have hd' : HasFDerivAt (H ∘ e.symm) (fderiv ℝ (H ∘ e.symm) y) (y + (0 : ℝ) • w) := by
          rw [zero_smul, add_zero]; exact hd
        exact hd'.comp_hasDerivAt (0 : ℝ) hl
      have h4 := hasDerivAt_iff_tendsto_slope_zero.1 h3
      rw [h2]
      simpa using h4
    have hlim := (hc hN1).inner (𝕜 := ℝ) (hc hF1)
    refine ge_of_tendsto' hlim fun t => ?_
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
    refine mul_nonneg (mul_self_nonneg _) ?_
    rw [real_inner_comm]
    have hpe : e.symm y = p := extChartAt_to_inv (I := 𝓡 2) p
    simp only [Function.comp_apply, hpe]
    exact hmono p _
  · intro p k j
    have P := R.patch p
    have h1 : (fun y => endomInChart B p y k j) = fun y =>
        (inner ℝ (dual (F ∘ (extChartAt (𝓡 2) p).symm) (metricInChart p) k y)
          (pd j (N ∘ (extChartAt (𝓡 2) p).symm) y) : ℝ) := funext fun y => P.b_eq y k j
    rw [h1]
    exact ((P.dual_contDiff k).inner ℝ
      (pd_contDiff (comp_contDiff le_infty3 (hN.1.of_le le_infty3) p) (by norm_num) j)).contDiffOn

/-- The first two clauses of the statement: the extrinsic shape operator exists and satisfies the
intrinsic Gauss-Codazzi characterisation. -/
theorem exists_extrinsic_intrinsic {K : Set E3} {F : S2 → E3} (h : IsSmoothConvexEmbedding K F) :
    ∃ (N : S2 → E3) (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p),
      IsOutwardUnitNormal K F N ∧ (∀ p, ∀ x ∈ interior K, (inner ℝ (x - F p) (N p) : ℝ) < 0) ∧
      Realizes F N B ∧ IsExtrinsicShapeOperator K F B ∧ IsIntrinsicShapeOperator B := by
  obtain ⟨N, B, hN, hNi, R, hpos, hC2⟩ := exists_shape h
  exact ⟨N, B, hN, hNi, R, ⟨N, hN, R.shape⟩, hC2, R.selfAdjoint, hpos, fun p => R.gauss p,
    fun p k i j => R.codazzi p k i j _⟩

end Shape
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold

/-! ### Smooth radial extension and Stokes' theorem in charts -/

section Radial

lemma s2_ne (x : S2) : (x : E3) ≠ 0 := fun h => by
  have := mem_sphere_zero_iff_norm.mp x.2; rw [h, norm_zero] at this; exact zero_ne_one this

lemma s2_norm (x : S2) : ‖(x : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2

/-- Normalisation of a nonzero vector. -/
noncomputable def nrm (y : E3) (hy : y ≠ 0) : S2 := ⟨‖y‖⁻¹ • y, by
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)⟩

lemma radialExtend_ne (φ : S2 → ℝ) {y : E3} (hy : y ≠ 0) :
    radialExtend φ y = φ (nrm y hy) := by
  unfold radialExtend nrm; rw [dif_neg hy]

lemma nrm_coe (x : S2) : nrm x (s2_ne x) = x := by
  apply Subtype.ext; change ‖(x : E3)‖⁻¹ • (x : E3) = x; rw [s2_norm, inv_one, one_smul]

lemma radialExtend_coe (φ : S2 → ℝ) (x : S2) : radialExtend φ x = φ x := by
  rw [radialExtend_ne φ (s2_ne x), nrm_coe]

/-- Ambient formula for the chart of `S²`: it extends smoothly off the pole. -/
lemma exists_chart_ext (p : S2) : ∃ c : E3 → E2, (∀ q : S2, extChartAt (𝓡 2) p q = c q) ∧
    ∀ n : WithTop ℕ∞, ∀ z : E3, (inner ℝ (-p : E3) z : ℝ) ≠ 1 → ContDiffAt ℝ n c z := by
  have hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨by simp⟩
  refine ⟨fun z => (OrthonormalBasis.fromOrthogonalSpanSingleton 2
    (ne_zero_of_mem_unit_sphere (-p))).repr (stereoToFun ((-p : S2) : E3) z), fun q => ?_, ?_⟩
  · simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans]
    rfl
  · intro n z hz
    have h1 : ContDiffAt ℝ n (stereoToFun ((-p : S2) : E3)) z := by
      refine contDiffOn_stereoToFun.contDiffAt (IsOpen.mem_nhds ?_ ?_)
      · exact isOpen_ne_fun (innerSL ℝ ((-p : S2) : E3)).continuous continuous_const
      · simpa using hz
    exact (LinearIsometryEquiv.contDiff _).contDiffAt.comp z h1

/-- The degree-zero homogeneous extension of a `Cⁿ` function on `S²` is `Cⁿ` off the origin. -/
lemma radialExtend_contDiffAt {φ : S2 → ℝ} {n : WithTop ℕ∞}
    (hφ : ∀ p : S2, ContDiff ℝ n (φ ∘ (extChartAt (𝓡 2) p).symm)) {y : E3} (hy : y ≠ 0) :
    ContDiffAt ℝ n (radialExtend φ) y := by
  set p := nrm y hy with hp
  obtain ⟨c, hc, hcs⟩ := exists_chart_ext p
  have hpy : ‖y‖⁻¹ • y = (p : E3) := rfl
  have hr : ContDiffAt ℝ n (fun z : E3 => ‖z‖⁻¹ • z) y :=
    ((contDiffAt_id.norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id
  have hin : (inner ℝ (-p : E3) (p : E3) : ℝ) = -1 := by
    rw [inner_neg_left, real_inner_self_eq_norm_sq, s2_norm]; norm_num
  have hcomp : ContDiffAt ℝ n (fun z : E3 => (φ ∘ (extChartAt (𝓡 2) p).symm) (c (‖z‖⁻¹ • z))) y := by
    refine (hφ p).contDiffAt.comp y (ContDiffAt.comp y ?_ hr)
    refine hcs n _ ?_
    rw [hpy, hin]; norm_num
  refine hcomp.congr_of_eventuallyEq ?_
  have hsrc : ∀ᶠ z in 𝓝 y, (inner ℝ (-p : E3) (‖z‖⁻¹ • z) : ℝ) < 1 := by
    have : ContinuousAt (fun z : E3 => (inner ℝ (-p : E3) (‖z‖⁻¹ • z) : ℝ)) y :=
      (continuousAt_const).inner hr.continuousAt
    refine this.eventually (Iio_mem_nhds ?_)
    change (inner ℝ (-p : E3) (‖y‖⁻¹ • y) : ℝ) < 1
    rw [hpy, hin]; norm_num
  filter_upwards [hsrc, isOpen_ne.mem_nhds hy] with z hz hz0
  rw [radialExtend_ne φ hz0]
  have h1 : c (‖z‖⁻¹ • z) = extChartAt (𝓡 2) p (nrm z hz0) := (hc (nrm z hz0)).symm
  have h2 : nrm z hz0 ∈ (extChartAt (𝓡 2) p).source := by
    have hs : (chartAt E2 p).source = {-p}ᶜ := by
      have hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨by simp⟩
      exact stereographic'_source (-p)
    rw [extChartAt_source, hs]
    intro h3
    have h4 : (‖z‖⁻¹ • z : E3) = -(p : E3) := congrArg Subtype.val (Set.mem_singleton_iff.1 h3)
    rw [h4, inner_neg_neg, real_inner_self_eq_norm_sq, s2_norm] at hz
    norm_num at hz
  simp only [Function.comp_apply]
  rw [h1, (extChartAt (𝓡 2) p).left_inv h2]

/-- Radial extension of a vector valued function on `S²`. -/
noncomputable def radV (a : S2 → E3) (y : E3) : E3 :=
  WithLp.toLp 2 fun k => radialExtend (fun x => a x k) y

lemma radV_coe (a : S2 → E3) (x : S2) : radV a x = a x := by
  ext k; exact radialExtend_coe (fun x => a x k) x

lemma radV_contDiffAt {a : S2 → E3}
    (ha : ∀ p : S2, ContDiff ℝ 1 (a ∘ (extChartAt (𝓡 2) p).symm)) {y : E3} (hy : y ≠ 0) :
    ContDiffAt ℝ 1 (radV a) y := by
  rw [contDiffAt_euclidean]
  intro k
  exact radialExtend_contDiffAt (φ := fun x => a x k)
    (fun p => (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff.comp (ha p)) hy

/-- The inverse chart as a map into `ℝ³`. -/
noncomputable def emb (p : S2) : E2 → E3 := (Subtype.val : S2 → E3) ∘ (extChartAt (𝓡 2) p).symm

lemma emb_contDiff (p : S2) : ContDiff ℝ ∞ (emb p) := by
  have hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨by simp⟩
  exact comp_contDiff (F := (Subtype.val : S2 → E3)) le_rfl (contMDiff_coe_sphere (n := 2)) p

lemma emb_self (p : S2) : emb p (extChartAt (𝓡 2) p p) = p :=
  congrArg Subtype.val (extChartAt_to_inv (I := 𝓡 2) p)

/-- Curl in a chart of the one-form with coefficients `⟨a, ∂ⱼφ⟩`. -/
noncomputable def curlC (a : S2 → E3) (p : S2) (y : E2) : ℝ :=
  pd 0 (fun z => (inner ℝ ((a ∘ (extChartAt (𝓡 2) p).symm) z) (pd 1 (emb p) z) : ℝ)) y -
    pd 1 (fun z => (inner ℝ ((a ∘ (extChartAt (𝓡 2) p).symm) z) (pd 0 (emb p) z) : ℝ)) y

/-- Oriented area factor of the chart at `p`. -/
noncomputable def jac (p : S2) : ℝ :=
  inner ℝ (cr (pd 0 (emb p) (extChartAt (𝓡 2) p p)) (pd 1 (emb p) (extChartAt (𝓡 2) p p))) (p : E3)

lemma curlC_eq {a : S2 → E3} (ha : ∀ p : S2, ContDiff ℝ 1 (a ∘ (extChartAt (𝓡 2) p).symm))
    (p : S2) : curlC a p (extChartAt (𝓡 2) p p) = -(jac p * curlS (radV a) p) := by
  set y := extChartAt (𝓡 2) p p with hy
  set φ := emb p with hφ
  have hφs : ContDiff ℝ ∞ φ := emb_contDiff p
  have hφy : φ y = p := emb_self p
  have had : DifferentiableAt ℝ (radV a) (φ y) := by
    rw [hφy]; exact (radV_contDiffAt ha (s2_ne p)).differentiableAt (by norm_num)
  have hφd : DifferentiableAt ℝ φ y := hφs.differentiable (by simp) y
  have hcomp : a ∘ (extChartAt (𝓡 2) p).symm = radV a ∘ φ := funext fun z => (radV_coe a _).symm
  have h1 : ∀ i, pd i (radV a ∘ φ) y = fderiv ℝ (radV a) p (pd i φ y) := by
    intro i
    unfold pd
    rw [fderiv_comp y had hφd, hφy]; rfl
  have h2 : DifferentiableAt ℝ (radV a ∘ φ) y := had.comp y hφd
  have h3 : ∀ j, DifferentiableAt ℝ (pd j φ) y := fun j =>
    (pd_contDiff hφs (m := ∞) (by simp) j).differentiable (by simp) y
  unfold curlC
  rw [hcomp, pd_inner h2 (h3 1), pd_inner h2 (h3 0), pd_comm (hφs.of_le le_infty2) 0 1 y, h1, h1]
  -- the cross product of the coordinate vectors is `jac p • p`
  have horth : ∀ i, (inner ℝ (p : E3) (pd i φ y) : ℝ) = 0 := by
    intro i
    have e0 : (fun z => (inner ℝ (φ z) (φ z) : ℝ)) = fun _ => 1 := funext fun z => by
      rw [real_inner_self_eq_norm_sq]
      have : ‖φ z‖ = 1 := s2_norm _
      rw [this]; norm_num
    have e1 := pd_inner hφd hφd i
    have e2 : pd i (fun _ : E2 => (1 : ℝ)) y = 0 := by simp [pd]
    rw [e0, e2, hφy, real_inner_comm (p : E3) (pd i φ y)] at e1
    linarith
  have hcr := cr_eq_smul (s2_norm p) (horth 0) (horth 1)
  set u := pd 0 φ y with hu
  set v := pd 1 φ y with hv
  have hj : jac p = inner ℝ (cr u v) (p : E3) := rfl
  rw [← hj] at hcr
  have c0 : u 1 * v 2 - u 2 * v 1 = jac p * (p : E3) 0 := congrArg (fun w : E3 => w 0) hcr
  have c1 : u 2 * v 0 - u 0 * v 2 = jac p * (p : E3) 1 := congrArg (fun w : E3 => w 1) hcr
  have c2 : u 0 * v 1 - u 1 * v 0 = jac p * (p : E3) 2 := congrArg (fun w : E3 => w 2) hcr
  -- components of the derivative
  have hD : ∀ k, fderiv ℝ (fun z => radV a z k) (p : E3) =
      (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).comp (fderiv ℝ (radV a) (p : E3)) := by
    intro k
    rw [hφy] at had
    exact ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt.comp (p : E3) had.hasFDerivAt).fderiv
  set L := fderiv ℝ (radV a) (p : E3) with hL
  have hbas : ∀ w : E3, w = w 0 • basisVec3 0 + w 1 • basisVec3 1 + w 2 • basisVec3 2 := by
    intro w; ext i; fin_cases i <;> simp [basisVec3]
  have hLw : ∀ (w : E3) (k : Fin 3), L w k = w 0 * L (basisVec3 0) k + w 1 * L (basisVec3 1) k +
      w 2 * L (basisVec3 2) k := by
    intro w k
    conv_lhs => rw [hbas w, map_add, map_add, map_smul, map_smul, map_smul]
    simp
  have hproj : ∀ (k : Fin 3) (w : E3), (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) w = w k :=
    fun _ _ => rfl
  unfold curlS
  simp only [hD, ContinuousLinearMap.comp_apply, Jrot_apply, map_sub, map_smul, smul_eq_mul, hproj]
  rw [in3 (L u) v, in3 (L v) u, hLw u 0, hLw u 1, hLw u 2, hLw v 0, hLw v 1, hLw v 2]
  linear_combination (L (basisVec3 1) 2 - L (basisVec3 2) 1) * c0 +
    (L (basisVec3 2) 0 - L (basisVec3 0) 2) * c1 + (L (basisVec3 0) 1 - L (basisVec3 1) 0) * c2

lemma curlS_continuous {a : S2 → E3} (ha : ∀ p : S2, ContDiff ℝ 1 (a ∘ (extChartAt (𝓡 2) p).symm)) :
    Continuous fun p : S2 => curlS (radV a) p := by
  have hi : ∀ (k i j : Fin 3), Continuous (fun x : S2 =>
      fderiv ℝ (fun y => radV a y k) x (Jrot i j (x : E3))) := by
    intro k i j
    refine continuous_iff_continuousAt.2 fun x => ?_
    have hc : ContDiffAt ℝ 1 (fun y => radV a y k) (x : E3) :=
      (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp (x : E3)
        (radV_contDiffAt ha (s2_ne x))
    have h1 : ContinuousAt (fderiv ℝ (fun y => radV a y k)) (x : E3) :=
      (hc.fderiv_right (m := 0) (by norm_num)).continuousAt
    exact (h1.comp continuous_subtype_val.continuousAt).clm_apply
      ((Jrot i j).continuous.comp continuous_subtype_val).continuousAt
  exact ((hi 0 2 1).add (hi 1 0 2)).add (hi 2 1 0)

/-- Stokes' theorem on `S²`, with the curl computed in the chart at each point. -/
theorem stokes_chart {a : S2 → E3} (ha : ∀ p : S2, ContDiff ℝ 1 (a ∘ (extChartAt (𝓡 2) p).symm)) :
    ∃ c : S2 → ℝ, (∀ p, curlC a p (extChartAt (𝓡 2) p p) = -(jac p * c p)) ∧ Continuous c ∧
      ∫ p : S2, c p ∂(volume : Measure E3).toSphere = 0 :=
  ⟨fun p => curlS (radV a) p, curlC_eq ha, curlS_continuous ha,
    integral_curlS_eq_zero fun _ hx => radV_contDiffAt ha hx⟩

end Radial
end M283568

namespace M283568
open OMA.S_mo_283568 Filter Topology
open scoped ContDiff

/-! ### The pointwise Herglotz identity in a patch -/

section Herglotz
variable {f N : E2 → E3} {G b c : E2 → Matrix (Fin 2) (Fin 2) ℝ}

lemma cr_differentiableAt {u v : E2 → E3} {y : E2} (hu : DifferentiableAt ℝ u y)
    (hv : DifferentiableAt ℝ v y) : DifferentiableAt ℝ (fun z => cr (u z) (v z)) y := by
  have hc : ∀ {h : E2 → E3}, DifferentiableAt ℝ h y → ∀ k, DifferentiableAt ℝ (fun y => h y k) y :=
    fun hh k => (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).differentiableAt.comp y hh
  rw [differentiableAt_euclidean]
  intro i
  fin_cases i
  · exact ((hc hu 1).mul (hc hv 2)).sub ((hc hu 2).mul (hc hv 1))
  · exact ((hc hu 2).mul (hc hv 0)).sub ((hc hu 0).mul (hc hv 2))
  · exact ((hc hu 0).mul (hc hv 1)).sub ((hc hu 1).mul (hc hv 0))

lemma pd_coord {u : E2 → E3} {y : E2} (hu : DifferentiableAt ℝ u y) (i : Fin 2) (k : Fin 3) :
    pd i (fun z => u z k) y = pd i u y k := by
  unfold pd
  have := ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt.comp y hu.hasFDerivAt).fderiv
  have h2 : (fun z => u z k) = (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) ∘ u := rfl
  rw [h2, this]; rfl

lemma pd_mul {φ ψ : E2 → ℝ} {y : E2} (h : DifferentiableAt ℝ φ y) (h' : DifferentiableAt ℝ ψ y)
    (i : Fin 2) : pd i (fun z => φ z * ψ z) y = φ y * pd i ψ y + pd i φ y * ψ y := by
  have := pd_smul h h' i; simpa [smul_eq_mul] using this

lemma pd_sub {φ ψ : E2 → ℝ} {y : E2} (h : DifferentiableAt ℝ φ y) (h' : DifferentiableAt ℝ ψ y)
    (i : Fin 2) : pd i (fun z => φ z - ψ z) y = pd i φ y - pd i ψ y := by
  unfold pd; rw [fderiv_fun_sub h h']; rfl

lemma pd_cr {u v : E2 → E3} {y : E2} (hu : DifferentiableAt ℝ u y)
    (hv : DifferentiableAt ℝ v y) (i : Fin 2) :
    pd i (fun z => cr (u z) (v z)) y = cr (pd i u y) (v y) + cr (u y) (pd i v y) := by
  have hc : ∀ {h : E2 → E3}, DifferentiableAt ℝ h y → ∀ k, DifferentiableAt ℝ (fun y => h y k) y :=
    fun hh k => (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).differentiableAt.comp y hh
  have key : ∀ a a' : Fin 3, pd i (fun z => u z a * v z a' - u z a' * v z a) y =
      (pd i u y a * v y a' - pd i u y a' * v y a) + (u y a * pd i v y a' - u y a' * pd i v y a) := by
    intro a a'
    have m1 : DifferentiableAt ℝ (fun z => u z a * v z a') y := (hc hu a).mul (hc hv a')
    have m2 : DifferentiableAt ℝ (fun z => u z a' * v z a) y := (hc hu a').mul (hc hv a)
    rw [pd_sub m1 m2, pd_mul (hc hu a) (hc hv a'),
      pd_mul (hc hu a') (hc hv a), pd_coord hu, pd_coord hu, pd_coord hv, pd_coord hv]
    ring
  ext k
  rw [← pd_coord (cr_differentiableAt hu hv) i k]
  fin_cases k
  · exact key 1 2
  · exact key 2 0
  · exact key 0 1

/-- Mixed determinant of two `2 × 2` matrices: `det (c - b) = det c + det b - mix b c`. -/
def mix (b c : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  b 0 0 * c 1 1 + b 1 1 * c 0 0 - b 1 0 * c 0 1 - b 0 1 * c 1 0

lemma det_sub_mix (b c : Matrix (Fin 2) (Fin 2) ℝ) :
    (c - b).det = c.det + b.det - mix b c := by
  simp only [Matrix.det_fin_two, mix, Matrix.sub_apply]; ring

/-- The one-form `⟨f × N, df ∘ c⟩` has exterior derivative
`⟨f₀ × f₁, N⟩ (⟨f, N⟩ mix b c - tr c)` whenever `c` is a Codazzi field. -/
theorem Patch.herglotz (P : Patch f N G b) (hc : ∀ k j, Differentiable ℝ (fun y => c y k j))
    (y : E2) (hcod : ∀ k, cod G c k 0 1 y = 0) :
    pd 0 (fun z => (inner ℝ (cr (f z) (N z)) (∑ k, c z k 1 • pd k f z) : ℝ)) y -
      pd 1 (fun z => (inner ℝ (cr (f z) (N z)) (∑ k, c z k 0 • pd k f z) : ℝ)) y =
    (inner ℝ (cr (pd 0 f y) (pd 1 f y)) (N y) : ℝ) *
      ((inner ℝ (f y) (N y) : ℝ) * mix (b y) (c y) - (c y).trace) := by
  have hfd : DifferentiableAt ℝ f y := P.hf.differentiable (by norm_num) y
  have hNd : DifferentiableAt ℝ N y := P.hN.differentiable (by norm_num) y
  have hcrd : DifferentiableAt ℝ (fun z => cr (f z) (N z)) y := cr_differentiableAt hfd hNd
  have hs : ∀ j m, DifferentiableAt ℝ (fun z => c z m j • pd m f z) y := fun j m =>
    (hc m j y).smul (P.dpd m y)
  have hw : ∀ j, DifferentiableAt ℝ (fun z => ∑ k, c z k j • pd k f z) y := fun j => by
    simp only [Fin.sum_univ_two]; exact (hs j 0).add (hs j 1)
  -- derivative of `df ∘ c`
  have hdw : ∀ i j, pd i (fun z => ∑ k, c z k j • pd k f z) y =
      ∑ m, (pd i (fun z => c z m j) y + ∑ k, chr G m i k y * c y k j) • pd m f y +
        (∑ k, c y k j * (inner ℝ (N y) (pd i (pd k f) y) : ℝ)) • N y := by
    intro i j
    rw [pd_sum2 (hs j)]
    have h1 : ∀ k, pd i (fun z => c z k j • pd k f z) y =
        c y k j • (∑ m, chr G m i k y • pd m f y + (inner ℝ (N y) (pd i (pd k f) y) : ℝ) • N y) +
          pd i (fun z => c z k j) y • pd k f y := fun k => by
      rw [pd_smul (hc k j y) (P.dpd k y), ← P.gaussFormula y i k]
    simp only [h1, Fin.sum_univ_two]
    module
  have hcN : (inner ℝ (cr (f y) (N y)) (N y) : ℝ) = 0 := by
    rw [in3]
    change (f y 1 * N y 2 - f y 2 * N y 1) * N y 0 + (f y 2 * N y 0 - f y 0 * N y 2) * N y 1 +
      (f y 0 * N y 1 - f y 1 * N y 0) * N y 2 = 0
    ring
  have hcod' : ∀ m, pd 0 (fun z => c z m 1) y + ∑ k, chr G m 0 k y * c y k 1 =
      pd 1 (fun z => c z m 0) y + ∑ k, chr G m 1 k y * c y k 0 := by
    intro m
    have h := hcod m
    unfold cod at h
    have h4 : ∑ l : Fin 2, chr G l 0 1 y * c y m l = ∑ l : Fin 2, chr G l 1 0 y * c y m l :=
      Finset.sum_congr rfl fun l _ => by rw [P.chr_symm]
    rw [h4] at h
    simp only [partialDeriv2_eq] at h
    linarith
  have hT : (inner ℝ (cr (f y) (N y)) (pd 0 (fun z => ∑ k, c z k 1 • pd k f z) y) : ℝ) =
      inner ℝ (cr (f y) (N y)) (pd 1 (fun z => ∑ k, c z k 0 • pd k f z) y) := by
    rw [hdw, hdw, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hcN, mul_zero, mul_zero]
    simp only [hcod']
  rw [pd_inner hcrd (hw 1), pd_inner hcrd (hw 0), hT, pd_cr hfd hNd, pd_cr hfd hNd, P.hb, P.hb]
  -- the normal is orthogonal to the tangent vectors, so `f₀ × f₁ = A N`
  have hNN := P.hNN y
  have hn1 : ‖N y‖ = 1 := by
    have h := hNN; rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (N y)]
  have hcr := cr_eq_smul hn1 (P.hNf y 0) (P.hNf y 1)
  set A : ℝ := inner ℝ (cr (pd 0 f y) (pd 1 f y)) (N y) with hA
  set u := pd 0 f y with hu
  set v := pd 1 f y with hv
  have c0 : u 1 * v 2 - u 2 * v 1 = A * N y 0 := congrArg (fun w : E3 => w 0) hcr
  have c1 : u 2 * v 0 - u 0 * v 2 = A * N y 1 := congrArg (fun w : E3 => w 1) hcr
  have c2 : u 0 * v 1 - u 1 * v 0 = A * N y 2 := congrArg (fun w : E3 => w 2) hcr
  rw [in3] at hNN
  have cr0 : ∀ a d : E3, cr a d 0 = a 1 * d 2 - a 2 * d 1 := fun _ _ => rfl
  have cr1 : ∀ a d : E3, cr a d 1 = a 2 * d 0 - a 0 * d 2 := fun _ _ => rfl
  have cr2 : ∀ a d : E3, cr a d 2 = a 0 * d 1 - a 1 * d 0 := fun _ _ => rfl
  simp only [Fin.sum_univ_two, in3, cr0, cr1, cr2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.trace_fin_two, mix, ← hu, ← hv]
  linear_combination
    ((b y 0 0 * c y 1 1 + b y 1 1 * c y 0 0 - b y 1 0 * c y 0 1 - b y 0 1 * c y 1 0) * f y 0
      - (c y 0 0 + c y 1 1) * N y 0) * c0 +
    ((b y 0 0 * c y 1 1 + b y 1 1 * c y 0 0 - b y 1 0 * c y 0 1 - b y 0 1 * c y 1 0) * f y 1
      - (c y 0 0 + c y 1 1) * N y 1) * c1 +
    ((b y 0 0 * c y 1 1 + b y 1 1 * c y 0 0 - b y 1 0 * c y 0 1 - b y 0 1 * c y 1 0) * f y 2
      - (c y 0 0 + c y 1 1) * N y 2) * c2 - A * (c y 0 0 + c y 1 1) * hNN

end Herglotz
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold

/-! ### The integrated Herglotz formula on `(S², g)` -/

section HerglotzS2

lemma gram_pos {u v : E3} (hne : ∀ a c : ℝ, a • u + c • v = 0 → a = 0 ∧ c = 0) :
    0 < (inner ℝ u u : ℝ) * inner ℝ v v - (inner ℝ u v : ℝ) * inner ℝ u v := by
  have hv0 : 0 < (inner ℝ v v : ℝ) := by
    rw [real_inner_self_eq_norm_sq]
    have : v ≠ 0 := fun h => one_ne_zero (hne 0 1 (by rw [h, zero_smul, smul_zero, add_zero])).2
    exact pow_pos (norm_pos_iff.2 this) 2
  have hw : 0 < (inner ℝ ((inner ℝ v v : ℝ) • u + (-(inner ℝ u v : ℝ)) • v)
      ((inner ℝ v v : ℝ) • u + (-(inner ℝ u v : ℝ)) • v) : ℝ) := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 fun h => hv0.ne' (hne _ _ h).1) 2
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at hw
  rw [real_inner_comm u v] at hw
  have : 0 < (inner ℝ v v : ℝ) * ((inner ℝ u u : ℝ) * inner ℝ v v - inner ℝ u v * inner ℝ u v) := by
    nlinarith
  exact (pos_iff_pos_of_mul_pos this).1 hv0

lemma coe_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ (Subtype.val : S2 → E3) := by
  have hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨by simp⟩
  exact contMDiff_coe_sphere (n := 2)

/-- Derivative of the inclusion `S² → ℝ³`. -/
noncomputable def dι (q : S2) : E2 →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) q

lemma dι_injective (q : S2) : Function.Injective (dι q) := by
  have hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨by simp⟩
  exact mfderiv_coe_sphere_injective (n := 2) q

lemma pd_emb (p : S2) (y : E2) (i : Fin 2) :
    pd i (emb p) y = dι ((extChartAt (𝓡 2) p).symm y) (dInv p y (basisVec2 i)) :=
  pd_comp (coe_smooth.of_le le_infty1) p y i

/-- Round metric in the chart at `p`. -/
noncomputable def G0 (p : S2) (y : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => inner ℝ (pd i (emb p) y) (pd j (emb p) y)

lemma indep_emb (p : S2) (y : E2) (a c : ℝ)
    (h : a • pd 0 (emb p) y + c • pd 1 (emb p) y = 0) : a = 0 ∧ c = 0 := by
  rw [pd_emb, pd_emb] at h
  have h' : dι ((extChartAt (𝓡 2) p).symm y) (dInv p y (a • basisVec2 0 + c • basisVec2 1)) = 0 := by
    simp only [map_add, map_smul]; exact h
  have h1 := (injective_iff_map_eq_zero (dι _)).1 (dι_injective _) _ h'
  have h2 := dFwd_dInv p y (a • basisVec2 0 + c • basisVec2 1)
  rw [h1, map_zero] at h2
  have h3 := congrArg (fun w : E2 => w 0) h2
  have h4 := congrArg (fun w : E2 => w 1) h2
  simp [basisVec2] at h3 h4
  exact ⟨h3.symm, h4.symm⟩

/-- The round sphere is a patch with `N = f` and shape operator the identity. -/
lemma patch_round (p : S2) : Patch (emb p) (emb p) (G0 p) (fun _ => 1) where
  hf := (emb_contDiff p).of_le le_infty3
  hN := (emb_contDiff p).of_le le_infty2
  hG _ _ _ := rfl
  hdet y := by
    have := gram_pos (indep_emb p y)
    rw [Matrix.det_fin_two]
    change (inner ℝ (pd 0 (emb p) y) (pd 0 (emb p) y) : ℝ) * inner ℝ (pd 1 (emb p) y) (pd 1 (emb p) y) -
      inner ℝ (pd 0 (emb p) y) (pd 1 (emb p) y) * inner ℝ (pd 1 (emb p) y) (pd 0 (emb p) y) ≠ 0
    rw [real_inner_comm (pd 0 (emb p) y) (pd 1 (emb p) y)]
    exact this.ne'
  hNf y i := by
    have hφd : DifferentiableAt ℝ (emb p) y := (emb_contDiff p).differentiable (by simp) y
    have e0 : (fun z => (inner ℝ (emb p z) (emb p z) : ℝ)) = fun _ => 1 := funext fun z => by
      rw [real_inner_self_eq_norm_sq]
      have : ‖emb p z‖ = 1 := s2_norm _
      rw [this]; norm_num
    have e1 := pd_inner hφd hφd i
    have e2 : pd i (fun _ : E2 => (1 : ℝ)) y = 0 := by simp [pd]
    rw [e0, e2, real_inner_comm (emb p y) (pd i (emb p) y)] at e1
    linarith
  hNN y := by
    rw [real_inner_self_eq_norm_sq]
    have : ‖emb p y‖ = 1 := s2_norm _
    rw [this]; norm_num
  hb y j := by simp [Matrix.one_apply]

lemma jac_ne_zero (p : S2) : jac p ≠ 0 := by
  intro h0
  set y := extChartAt (𝓡 2) p p with hy
  have P := patch_round p
  have hn : ‖emb p y‖ = 1 := s2_norm _
  have hcr := cr_eq_smul hn (P.hNf y 0) (P.hNf y 1)
  have hj : (inner ℝ (cr (pd 0 (emb p) y) (pd 1 (emb p) y)) (emb p y) : ℝ) = jac p := by
    rw [emb_self]; rfl
  rw [hj, h0, zero_smul] at hcr
  have h1 := norm_sq_cr (pd 0 (emb p) y) (pd 1 (emb p) y)
  rw [hcr, norm_zero] at h1
  have h2 := gram_pos (indep_emb p y)
  nlinarith

/-- A `C¹` field of covectors on `S²` is represented by a `C¹` ambient field. -/
lemma exists_covector (ℓ : S2 → E2 →L[ℝ] ℝ)
    (hℓ : ∀ p j, ContDiff ℝ 1 (fun y => ℓ ((extChartAt (𝓡 2) p).symm y) (dInv p y (basisVec2 j)))) :
    ∃ a : S2 → E3, (∀ p, ContDiff ℝ 1 (a ∘ (extChartAt (𝓡 2) p).symm)) ∧
      ∀ p y j, (inner ℝ ((a ∘ (extChartAt (𝓡 2) p).symm) y) (pd j (emb p) y) : ℝ) =
        ℓ ((extChartAt (𝓡 2) p).symm y) (dInv p y (basisVec2 j)) := by
  let V : S2 → E2 → E3 := fun p y =>
    ∑ j, ℓ ((extChartAt (𝓡 2) p).symm y) (dInv p y (basisVec2 j)) • dual (emb p) (G0 p) j y
  have hV1 : ∀ p y j, (inner ℝ (V p y) (pd j (emb p) y) : ℝ) =
      ℓ ((extChartAt (𝓡 2) p).symm y) (dInv p y (basisVec2 j)) := by
    intro p y j
    simp only [V]
    rw [sum_inner]
    simp [real_inner_smul_left, (patch_round p).dual_pd]
  have hV0 : ∀ p y, (inner ℝ (V p y) (emb p y) : ℝ) = 0 := by
    intro p y
    simp only [V]
    rw [sum_inner]
    exact Finset.sum_eq_zero fun j _ => by
      rw [real_inner_smul_left, (patch_round p).dual_N, mul_zero]
  have hlin : ∀ p y (w : E2), (inner ℝ (V p y) (dι ((extChartAt (𝓡 2) p).symm y) w) : ℝ) =
      ℓ ((extChartAt (𝓡 2) p).symm y) w := by
    intro p y w
    have h1 := hV1 p y
    simp only [pd_emb] at h1
    have h2 : w = ∑ k, (dFwd p y w) k • dInv p y (basisVec2 k) := by
      conv_lhs => rw [← dInv_dFwd p y w, e2_expand (dFwd p y w), map_sum]
      simp only [map_smul]
    rw [h2]
    simp only [Fin.sum_univ_two, map_add, map_smul, inner_add_right, real_inner_smul_right, h1,
      smul_eq_mul]
  have hex : ∀ q : S2, ∃ v : E3, (inner ℝ v (q : E3) : ℝ) = 0 ∧
      ∀ w : E2, (inner ℝ v (dι q w) : ℝ) = ℓ q w := by
    intro q
    have h : ∃ v : E3, (inner ℝ v (((extChartAt (𝓡 2) q).symm (extChartAt (𝓡 2) q q) : S2) : E3) : ℝ) = 0 ∧
      ∀ w : E2, (inner ℝ v (dι ((extChartAt (𝓡 2) q).symm (extChartAt (𝓡 2) q q)) w) : ℝ) =
        ℓ ((extChartAt (𝓡 2) q).symm (extChartAt (𝓡 2) q q)) w :=
      ⟨V q (extChartAt (𝓡 2) q q), hV0 q _, hlin q _⟩
    rwa [extChartAt_to_inv] at h
  choose a ha0 ha1 using hex
  have haV : ∀ p y, (a ∘ (extChartAt (𝓡 2) p).symm) y = V p y := by
    intro p y
    rw [← sub_eq_zero]
    refine (patch_round p).eq_zero y (fun i => ?_) ?_
    · rw [real_inner_comm, inner_sub_left, hV1, pd_emb]
      exact sub_eq_zero.2 (ha1 _ _)
    · rw [real_inner_comm, inner_sub_left, hV0, sub_zero]; exact ha0 _
  refine ⟨a, fun p => ?_, fun p y j => by rw [haV, hV1]⟩
  have : (a ∘ (extChartAt (𝓡 2) p).symm) = V p := funext (haV p)
  rw [this]
  exact ContDiff.sum fun j _ => (hℓ p j).smul (((patch_round p).dual_contDiff j).of_le (by norm_num))

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {F N : S2 → E3} {B C : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

omit [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] in
/-- `dF ∘ C` in a chart. -/
lemma push_endom (hF : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F) (p : S2) (y : E2) (j : Fin 2) :
    (mfderiv (𝓡 2) 𝓘(ℝ, E3) F ((extChartAt (𝓡 2) p).symm y) : E2 →L[ℝ] E3)
      ((C ((extChartAt (𝓡 2) p).symm y) : E2 →L[ℝ] E2) (dInv p y (basisVec2 j))) =
      ∑ k, endomInChart C p y k j • pd k (F ∘ (extChartAt (𝓡 2) p).symm) y := by
  have h1 : ∀ k, pd k (F ∘ (extChartAt (𝓡 2) p).symm) y = _ := fun k => pd_comp hF p y k
  simp only [h1, endom_apply]
  set w : E2 := (C ((extChartAt (𝓡 2) p).symm y) : E2 →L[ℝ] E2) (dInv p y (basisVec2 j)) with hw
  have h2 : w = ∑ k, (dFwd p y w) k • dInv p y (basisVec2 k) := by
    conv_lhs => rw [← dInv_dFwd p y w, e2_expand (dFwd p y w), map_sum]
    simp only [map_smul]
  let L : E2 →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F ((extChartAt (𝓡 2) p).symm y)
  change L w = ∑ k, (dFwd p y w) k • L (dInv p y (basisVec2 k))
  conv_lhs => rw [h2, map_sum]
  simp only [map_smul]

/-- Oriented area ratio of a realisation with respect to the round sphere. -/
noncomputable def ratio (F N : S2 → E3) (p : S2) : ℝ :=
  (inner ℝ (cr (pd 0 (F ∘ (extChartAt (𝓡 2) p).symm) (extChartAt (𝓡 2) p p))
    (pd 1 (F ∘ (extChartAt (𝓡 2) p).symm) (extChartAt (𝓡 2) p p))) (N p) : ℝ) / jac p

/-- Matrix of an endomorphism field at the centre of its own chart. -/
noncomputable def matAt (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (p : S2) :
    Matrix (Fin 2) (Fin 2) ℝ := endomInChart B p (extChartAt (𝓡 2) p p)

/-- Herglotz' integral formula: for a realisation `(F, N, B)` and any `C¹` Codazzi field `C`,
`∫ (⟨F, N⟩ mix(B, C) - tr C) dA = 0`. -/
theorem Realizes.herglotz (R : Realizes F N B)
    (hC : ∀ p k j, ContDiff ℝ 1 (fun y => endomInChart C p y k j))
    (hcod : ∀ p k, codazziInChart C p k 0 1 (extChartAt (𝓡 2) p p) = 0) :
    Continuous (fun p : S2 => ratio F N p * ((inner ℝ (F p) (N p) : ℝ) *
      mix (matAt B p) (matAt C p) - (matAt C p).trace)) ∧
    ∫ p : S2, ratio F N p * ((inner ℝ (F p) (N p) : ℝ) * mix (matAt B p) (matAt C p) -
      (matAt C p).trace) ∂(volume : Measure E3).toSphere = 0 := by
  have hF1 := R.hF.of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  let ℓ : S2 → E2 →L[ℝ] ℝ := fun q => (innerSL ℝ (cr (F q) (N q))).comp
    ((mfderiv (𝓡 2) 𝓘(ℝ, E3) F q : E2 →L[ℝ] E3).comp (C q : E2 →L[ℝ] E2))
  have hℓ : ∀ p y j, ℓ ((extChartAt (𝓡 2) p).symm y) (dInv p y (basisVec2 j)) =
      (inner ℝ (cr ((F ∘ (extChartAt (𝓡 2) p).symm) y) ((N ∘ (extChartAt (𝓡 2) p).symm) y))
        (∑ k, endomInChart C p y k j • pd k (F ∘ (extChartAt (𝓡 2) p).symm) y) : ℝ) := by
    intro p y j
    rw [← push_endom hF1 p y j]; rfl
  obtain ⟨a, ha, haℓ⟩ := exists_covector ℓ (fun p j => by
    have P := R.patch p
    simp only [hℓ]
    exact (cr_contDiff (P.hf.of_le (by norm_num)) (P.hN.of_le (by norm_num))).inner ℝ
      (ContDiff.sum fun k _ => (hC p k j).smul (pd_contDiff P.hf (by norm_num) k)))
  obtain ⟨c, hc, hcc, hint⟩ := stokes_chart ha
  have key : (fun p : S2 => ratio F N p * ((inner ℝ (F p) (N p) : ℝ) *
      mix (matAt B p) (matAt C p) - (matAt C p).trace)) = fun p => -c p := by
    funext p
    have h1 := hc p
    have h2 := (R.patch p).herglotz (fun k j => (hC p k j).differentiable (by norm_num))
      (extChartAt (𝓡 2) p p) (fun k => hcod p k)
    unfold curlC at h1
    simp only [haℓ, hℓ] at h1
    rw [h2] at h1
    have e1 : (F ∘ (extChartAt (𝓡 2) p).symm) (extChartAt (𝓡 2) p p) = F p :=
      congrArg F (extChartAt_to_inv (I := 𝓡 2) p)
    have e2 : (N ∘ (extChartAt (𝓡 2) p).symm) (extChartAt (𝓡 2) p p) = N p :=
      congrArg N (extChartAt_to_inv (I := 𝓡 2) p)
    rw [e1, e2] at h1
    have hj := jac_ne_zero p
    unfold ratio matAt
    rw [div_mul_eq_mul_div, h1]
    field_simp
  rw [key]
  exact ⟨hcc.neg, by rw [integral_neg, hint, neg_zero]⟩

end HerglotzS2
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold

/-! ### The symmetric Herglotz formula for two realisations of the same metric -/

section Pair

lemma integral_four {u₁ u₂ u₃ u₄ : S2 → ℝ} (h₁ : Continuous u₁) (h₂ : Continuous u₂)
    (h₃ : Continuous u₃) (h₄ : Continuous u₄)
    (i₁ : ∫ p, u₁ p ∂(volume : Measure E3).toSphere = 0)
    (i₂ : ∫ p, u₂ p ∂(volume : Measure E3).toSphere = 0)
    (i₃ : ∫ p, u₃ p ∂(volume : Measure E3).toSphere = 0)
    (i₄ : ∫ p, u₄ p ∂(volume : Measure E3).toSphere = 0) (s s' : ℝ) :
    ∫ p, (s * u₁ p - s * u₂ p + (s' * u₃ p - s' * u₄ p)) ∂(volume : Measure E3).toSphere = 0 := by
  have hint : ∀ {φ : S2 → ℝ}, Continuous φ → Integrable φ (volume : Measure E3).toSphere :=
    fun h => h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have j₁ : Integrable (fun p => s * u₁ p) (volume : Measure E3).toSphere := (hint h₁).const_mul s
  have j₂ : Integrable (fun p => s * u₂ p) (volume : Measure E3).toSphere := (hint h₂).const_mul s
  have j₃ : Integrable (fun p => s' * u₃ p) (volume : Measure E3).toSphere := (hint h₃).const_mul s'
  have j₄ : Integrable (fun p => s' * u₄ p) (volume : Measure E3).toSphere := (hint h₄).const_mul s'
  have k₁ : Integrable (fun p => s * u₁ p - s * u₂ p) (volume : Measure E3).toSphere := j₁.sub j₂
  have k₂ : Integrable (fun p => s' * u₃ p - s' * u₄ p) (volume : Measure E3).toSphere := j₃.sub j₄
  rw [integral_add k₁ k₂, integral_sub j₁ j₂, integral_sub j₃ j₄]
  simp only [integral_const_mul, i₁, i₂, i₃, i₄, mul_zero, sub_zero, add_zero]

lemma s2_preconnected : IsPreconnected (Set.univ : Set S2) := by
  have h : IsConnected (Metric.sphere (0 : E3) 1) := isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) (0 : E3) zero_le_one
  exact (isConnected_iff_connectedSpace.1 h).toPreconnectedSpace.isPreconnected_univ

lemma cr_inner_cyc (e u v : E3) : (inner ℝ (cr e u) v : ℝ) = inner ℝ e (cr u v) := by
  rw [in3, in3]
  change (e 1 * u 2 - e 2 * u 1) * v 0 + (e 2 * u 0 - e 0 * u 2) * v 1 +
    (e 0 * u 1 - e 1 * u 0) * v 2 = e 0 * (u 1 * v 2 - u 2 * v 1) + e 1 * (u 2 * v 0 - u 0 * v 2) +
    e 2 * (u 0 * v 1 - u 1 * v 0)
  ring

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {F N F' N' : S2 → E3}
variable {B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

/-- The area ratio squared only depends on the metric. -/
lemma Realizes.ratio_sq (R : Realizes F N B) (p : S2) :
    ratio F N p ^ 2 = (metricInChart p (extChartAt (𝓡 2) p p)).det / jac p ^ 2 := by
  set y := extChartAt (𝓡 2) p p with hy
  have P := R.patch p
  have hNy : (N ∘ (extChartAt (𝓡 2) p).symm) y = N p := congrArg N (extChartAt_to_inv (I := 𝓡 2) p)
  have h0 := P.hNf y 0
  have h1 := P.hNf y 1
  rw [hNy] at h0 h1
  have hcr := cr_eq_smul (R.unit p) h0 h1
  have hn := norm_sq_cr (pd 0 (F ∘ (extChartAt (𝓡 2) p).symm) y) (pd 1 (F ∘ (extChartAt (𝓡 2) p).symm) y)
  rw [hcr, norm_smul, R.unit p, mul_one, Real.norm_eq_abs, sq_abs] at hn
  unfold ratio
  rw [div_pow, hn, Matrix.det_fin_two, P.hG, P.hG, P.hG, P.hG,
    real_inner_comm (pd 0 (F ∘ (extChartAt (𝓡 2) p).symm) y) (pd 1 (F ∘ (extChartAt (𝓡 2) p).symm) y)]

lemma Realizes.ratio_ne (R : Realizes F N B) (p : S2) : ratio F N p ≠ 0 := by
  intro h
  have h1 := R.ratio_sq p
  rw [h] at h1
  have h2 : 0 < (metricInChart p (extChartAt (𝓡 2) p p)).det / jac p ^ 2 :=
    div_pos (metric_det_pos p _) (pow_pos (abs_pos.2 (jac_ne_zero p)) 2 |>.trans_eq (sq_abs _))
  rw [← h1] at h2; norm_num at h2

/-- The oriented area ratio is continuous. -/
lemma Realizes.ratio_continuous (R : Realizes F N B) : Continuous (ratio F N) := by
  have hF1 := R.hF.of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  -- `ratio * ⟨e, N⟩` is minus half the curl of the one-form `⟨e × F, dF⟩`
  have key : ∀ e : E3, Continuous fun p => ratio F N p * (inner ℝ e (N p) : ℝ) := by
    intro e
    let ℓ : S2 → E2 →L[ℝ] ℝ := fun q => (innerSL ℝ (cr e (F q))).comp
      (mfderiv (𝓡 2) 𝓘(ℝ, E3) F q : E2 →L[ℝ] E3)
    have hℓ : ∀ p y j, ℓ ((extChartAt (𝓡 2) p).symm y) (dInv p y (basisVec2 j)) =
        (inner ℝ (cr e ((F ∘ (extChartAt (𝓡 2) p).symm) y))
          (pd j (F ∘ (extChartAt (𝓡 2) p).symm) y) : ℝ) := by
      intro p y j
      rw [pd_comp hF1 p y j]; rfl
    obtain ⟨a, ha, haℓ⟩ := exists_covector ℓ (fun p j => by
      have P := R.patch p
      simp only [hℓ]
      exact (cr_contDiff contDiff_const (P.hf.of_le (by norm_num))).inner ℝ
        (pd_contDiff P.hf (by norm_num) j))
    obtain ⟨c, hc, hcc, -⟩ := stokes_chart ha
    have h : (fun p => ratio F N p * (inner ℝ e (N p) : ℝ)) = fun p => -(1 / 2 : ℝ) * c p := by
      funext p
      set y := extChartAt (𝓡 2) p p with hy
      set f := F ∘ (extChartAt (𝓡 2) p).symm with hf
      have P : Patch f (N ∘ (extChartAt (𝓡 2) p).symm) (metricInChart p) (endomInChart B p) :=
        R.patch p
      have h1 := hc p
      unfold curlC at h1
      simp only [haℓ, hℓ, ← hf] at h1
      have hfd : DifferentiableAt ℝ f y := P.hf.differentiable (by norm_num) y
      have hcd : DifferentiableAt ℝ (fun z => cr e (f z)) y :=
        cr_differentiableAt (differentiableAt_const e) hfd
      have h0 : ∀ i, pd i (fun z => cr e (f z)) y = cr e (pd i f y) := by
        intro i
        rw [pd_cr (differentiableAt_const e) hfd]
        have : pd i (fun _ : E2 => e) y = 0 := by simp [pd]
        rw [this]
        have : cr 0 (f y) = 0 := by ext k; fin_cases k <;> simp [cr]
        rw [this, zero_add]
      rw [pd_inner hcd (P.dpd 1 y), pd_inner hcd (P.dpd 0 y), h0, h0,
        pd_comm (P.hf.of_le (by norm_num)) 0 1 y, cr_inner_cyc, cr_inner_cyc, cr_inner_cyc] at h1
      have hNy : (N ∘ (extChartAt (𝓡 2) p).symm) y = N p :=
        congrArg N (extChartAt_to_inv (I := 𝓡 2) p)
      have o0 := P.hNf y 0
      have o1 := P.hNf y 1
      rw [hNy] at o0 o1
      have hcr := cr_eq_smul (R.unit p) o0 o1
      have hcr' : cr (pd 1 f y) (pd 0 f y) = -cr (pd 0 f y) (pd 1 f y) := by
        ext k; fin_cases k <;> simp [cr] <;> ring
      rw [hcr', inner_neg_right, hcr, real_inner_smul_right] at h1
      have hj := jac_ne_zero p
      unfold ratio
      rw [div_mul_eq_mul_div, div_eq_iff hj]
      linear_combination (1 / 2 : ℝ) * h1
    rw [h]; exact continuous_const.mul hcc
  have hNc : ∀ k, Continuous fun p => N p k := fun k =>
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).continuous.comp R.hN.continuous
  have h : ratio F N = fun p => ∑ k : Fin 3, ratio F N p * (inner ℝ (basisVec3 k) (N p) : ℝ) * N p k := by
    funext p
    have h1 : (inner ℝ (N p) (N p) : ℝ) = 1 := by
      rw [real_inner_self_eq_norm_sq, R.unit]; norm_num
    rw [in3] at h1
    have h2 : ∀ k, (inner ℝ (basisVec3 k) (N p) : ℝ) = N p k := fun k => by
      unfold basisVec3; rw [EuclideanSpace.inner_single_left]; simp
    simp only [h2, Fin.sum_univ_three]
    linear_combination (-ratio F N p) * h1
  rw [h]
  exact continuous_finsetSum _ fun k _ => (key (basisVec3 k)).mul (hNc k)

/-- The oriented area ratio has constant sign. -/
lemma Realizes.ratio_sign (R : Realizes F N B) :
    (∀ p, 0 < ratio F N p) ∨ ∀ p, ratio F N p < 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨p, hp⟩, q, hq⟩ := hcon
  obtain ⟨x, -, hx⟩ := s2_preconnected.intermediate_value (Set.mem_univ p) (Set.mem_univ q)
    R.ratio_continuous.continuousOn ⟨hp, hq⟩
  exact R.ratio_ne x hx

/-- Symmetric Herglotz formula: for two realisations of the same metric,
`∫ (⟨F, N⟩ + ⟨F', N'⟩) det (B' - B) dA = 0`. -/
theorem herglotz_pair (R : Realizes F N B) (R' : Realizes F' N' B') :
    Continuous (fun p : S2 => |ratio F N p| *
      (((inner ℝ (F p) (N p) : ℝ) + inner ℝ (F' p) (N' p)) * (matAt B' p - matAt B p).det)) ∧
    ∫ p : S2, |ratio F N p| *
      (((inner ℝ (F p) (N p) : ℝ) + inner ℝ (F' p) (N' p)) * (matAt B' p - matAt B p).det)
      ∂(volume : Measure E3).toSphere = 0 := by
  have hb := fun p => (R.patch p).b_contDiff
  have hb' := fun p => (R'.patch p).b_contDiff
  obtain ⟨c1, i1⟩ := R.herglotz hb' fun p k => R'.codazzi p k 0 1 _
  obtain ⟨c2, i2⟩ := R.herglotz hb fun p k => R.codazzi p k 0 1 _
  obtain ⟨c3, i3⟩ := R'.herglotz hb fun p k => R.codazzi p k 0 1 _
  obtain ⟨c4, i4⟩ := R'.herglotz hb' fun p k => R'.codazzi p k 0 1 _
  obtain ⟨s, hs, hsF⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ p, |ratio F N p| = s * ratio F N p := by
    rcases R.ratio_sign with h | h
    · exact ⟨1, Or.inl rfl, fun p => by rw [abs_of_pos (h p), one_mul]⟩
    · exact ⟨-1, Or.inr rfl, fun p => by rw [abs_of_neg (h p)]; ring⟩
  obtain ⟨s', hs', hsF'⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ p, |ratio F' N' p| = s * ratio F' N' p := by
    rcases R'.ratio_sign with h | h
    · exact ⟨1, Or.inl rfl, fun p => by rw [abs_of_pos (h p), one_mul]⟩
    · exact ⟨-1, Or.inr rfl, fun p => by rw [abs_of_neg (h p)]; ring⟩
  have habs : ∀ p, |ratio F N p| = |ratio F' N' p| := fun p => by
    rw [← sq_eq_sq_iff_abs_eq_abs, R.ratio_sq, R'.ratio_sq]
  have hdet : ∀ p, (matAt B' p).det = (matAt B p).det := fun p =>
    (R'.gauss p).trans (R.gauss p).symm
  have hform : (fun p : S2 => |ratio F N p| *
      (((inner ℝ (F p) (N p) : ℝ) + inner ℝ (F' p) (N' p)) * (matAt B' p - matAt B p).det)) =
      fun p => s * (ratio F N p * ((inner ℝ (F p) (N p) : ℝ) * mix (matAt B p) (matAt B p) -
          (matAt B p).trace)) - s * (ratio F N p * ((inner ℝ (F p) (N p) : ℝ) *
          mix (matAt B p) (matAt B' p) - (matAt B' p).trace)) +
        (s' * (ratio F' N' p * ((inner ℝ (F' p) (N' p) : ℝ) * mix (matAt B' p) (matAt B' p) -
          (matAt B' p).trace)) - s' * (ratio F' N' p * ((inner ℝ (F' p) (N' p) : ℝ) *
          mix (matAt B' p) (matAt B p) - (matAt B p).trace))) := by
    funext p
    have e1 : ∀ x, s * (ratio F N p * x) = |ratio F N p| * x := fun x => by rw [hsF]; ring
    have e2 : ∀ x, s' * (ratio F' N' p * x) = |ratio F N p| * x := fun x => by
      rw [habs, hsF']; ring
    rw [e1, e1, e2, e2, det_sub_mix]
    have m1 : mix (matAt B p) (matAt B p) = 2 * (matAt B p).det := by
      rw [Matrix.det_fin_two]; unfold mix; ring
    have m2 : mix (matAt B' p) (matAt B' p) = 2 * (matAt B p).det := by
      rw [← hdet, Matrix.det_fin_two]; unfold mix; ring
    have m3 : mix (matAt B' p) (matAt B p) = mix (matAt B p) (matAt B' p) := by
      unfold mix; ring
    rw [m1, m2, m3, hdet]; ring
  rw [hform]
  exact ⟨((c2.const_mul s).sub (c1.const_mul s)).add ((c4.const_mul s').sub (c3.const_mul s')),
    integral_four c2 c1 c4 c3 i2 i1 i4 i3 s s'⟩

end Pair
end M283568

namespace M283568.LineField
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-caratheodory-conjecture.R1.H1.lean#L673

open Set MeasureTheory Filter Topology
open scoped Classical Pointwise

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev S2 : Set E3 := Metric.sphere (0 : E3) 1

private lemma e3_finrank : Module.finrank ℝ E3 = 3 := by
  simp [E3]

private lemma e3_rank_gt_one : (1 : Cardinal) < Module.rank ℝ E3 := by
  rw [← Module.finrank_eq_rank, e3_finrank]
  norm_num

private lemma mem_S2_iff {u : E3} : u ∈ S2 ↔ ‖u‖ = 1 := by
  simp [S2]

private lemma isCompact_S2 : IsCompact S2 := isCompact_sphere (0 : E3) 1

private lemma isConnected_S2 : IsConnected S2 :=
  isConnected_sphere e3_rank_gt_one (0 : E3) zero_le_one

private lemma e3_basis_det (L : E3 →L[ℝ] E3) :
    L.det = (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap).det := by
  change LinearMap.det L.toLinearMap = _
  exact (LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap).symm

/-- Polynomial identity impossibility: no real cubic polynomial satisfies
`P(t)² = V² (1 + t²)³` on an open interval `(-ε, ε)` when `V ≠ 0`. -/
private lemma no_cubic_sq_eq_one_add_sq_cube
    {a₀ a₁ a₂ a₃ V ε : ℝ} (hε : 0 < ε) (hV : V ≠ 0)
    (h : ∀ t : ℝ, |t| < ε →
      (a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3) ^ 2 = V ^ 2 * (1 + t ^ 2) ^ 3) :
    False := by
  open Polynomial in
  let P : ℝ[X] := C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3
  let Q : ℝ[X] := P ^ 2 - C (V ^ 2) * (1 + X ^ 2) ^ 3
  have hinf : (Set.Ioo (-ε) ε).Infinite := Set.Ioo_infinite (by linarith)
  have hroots : Set.Ioo (-ε) ε ⊆ {t : ℝ | Q.IsRoot t} := by
    intro t ht
    have habs : |t| < ε := abs_lt.mpr ht
    have heq := h t habs
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Q, P, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    linarith
  have hQ0 : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q (hinf.mono hroots)
  have hc0 : Q.coeff 0 = 0 := by rw [hQ0]; simp
  have hc1 : Q.coeff 1 = 0 := by rw [hQ0]; simp
  have hc3 : Q.coeff 3 = 0 := by rw [hQ0]; simp
  have hc6 : Q.coeff 6 = 0 := by rw [hQ0]; simp
  have hQ_expand : Q =
      C (a₀ ^ 2 - V ^ 2)
      + C (2 * a₀ * a₁) * X
      + C (2 * a₀ * a₂ + a₁ ^ 2 - 3 * V ^ 2) * X ^ 2
      + C (2 * a₀ * a₃ + 2 * a₁ * a₂) * X ^ 3
      + C (2 * a₁ * a₃ + a₂ ^ 2 - 3 * V ^ 2) * X ^ 4
      + C (2 * a₂ * a₃) * X ^ 5
      + C (a₃ ^ 2 - V ^ 2) * X ^ 6 := by
    dsimp only [Q, P]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hQ_expand] at hc0 hc1 hc3 hc6
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C, Nat.reduceEqDiff, ite_true, ite_false,
    mul_zero, mul_one, add_zero, zero_add] at hc0 hc1 hc3 hc6
  have ha0 : a₀ ≠ 0 := by
    intro h0
    rw [h0] at hc0
    exact hV (by nlinarith)
  have ha1 : a₁ = 0 := by
    have : 2 * a₀ * a₁ = 0 := hc1
    rcases mul_eq_zero.mp this with h2 | h1
    · rcases mul_eq_zero.mp h2 with h2' | h0
      · norm_num at h2'
      · exact (ha0 h0).elim
    · exact h1
  rw [ha1] at hc3
  have ha3 : a₃ = 0 := by
    have : 2 * a₀ * a₃ = 0 := by linarith
    rcases mul_eq_zero.mp this with h2 | h3
    · rcases mul_eq_zero.mp h2 with h2' | h0
      · norm_num at h2'
      · exact (ha0 h0).elim
    · exact h3
  rw [ha3] at hc6
  exact hV (by nlinarith)

/-- Smooth Stone-Weierstrass approximation of a continuous unit tangent field on `S²` by a
`C¹` tangent field `W` on `ℝ³ \ {0}` satisfying `⟨x, W x⟩ = 0` and `‖W x‖ = ‖x‖`. -/
private lemma smooth_tangent_field_of_continuous
    (v : E3 → E3)
    (hv_cont : ContinuousOn v S2)
    (hv_orth : ∀ u ∈ S2, inner ℝ u (v u) = 0)
    (hv_norm : ∀ u ∈ S2, ‖v u‖ = 1) :
    ∃ W : E3 → E3,
      (∀ x : E3, x ≠ 0 → ContDiffAt ℝ 1 W x) ∧
      (∀ x : E3, x ≠ 0 → inner ℝ x (W x) = 0) ∧
      (∀ x : E3, x ≠ 0 → ‖W x‖ = ‖x‖) := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp isCompact_S2
  let SmoothSubalg : Subalgebra ℝ C(S2, ℝ) := {
    carrier := {g : C(S2, ℝ) | ∃ F : E3 → ℝ, ContDiff ℝ ⊤ F ∧ ∀ u : S2, F u.1 = g u}
    mul_mem' := by
      rintro _ _ ⟨F, hF, rfl_F⟩ ⟨G, hG, rfl_G⟩
      exact ⟨fun x => F x * G x, hF.mul hG, fun u => by simp [rfl_F u, rfl_G u]⟩
    one_mem' := ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩
    add_mem' := by
      rintro _ _ ⟨F, hF, rfl_F⟩ ⟨G, hG, rfl_G⟩
      exact ⟨fun x => F x + G x, hF.add hG, fun u => by simp [rfl_F u, rfl_G u]⟩
    zero_mem' := ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩
    algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun _ => rfl⟩
  }
  have hsep : SmoothSubalg.SeparatesPoints := by
    intro x y hxy
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have hex : ∃ i : Fin 3, x.1 i ≠ y.1 i := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      exact hall i
    obtain ⟨i, hi⟩ := hex
    let gi : C(S2, ℝ) := ⟨fun u => u.1 i,
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val⟩
    refine ⟨gi, ⟨gi, ?_, rfl⟩, hi⟩
    exact ⟨fun z => (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) z,
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff, fun _ => rfl⟩
  have hdense : SmoothSubalg.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints SmoothSubalg hsep
  have happrox : ∀ i : Fin 3, ∃ F : E3 → ℝ, ContDiff ℝ ⊤ F ∧
      ∀ u ∈ S2, |F u - (v u) i| < 1 / 6 := by
    intro i
    let vi : C(S2, ℝ) := ⟨fun u : S2 => (v u.1) i,
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp hv_cont.domRestrict⟩
    have hmem : vi ∈ closure (SmoothSubalg : Set C(S2, ℝ)) := by
      change vi ∈ (SmoothSubalg.topologicalClosure : Set C(S2, ℝ))
      rw [hdense]
      trivial
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨g, hg, hdist⟩ := hmem (1 / 6) (by norm_num)
    obtain ⟨F, hF, hFg⟩ := hg
    refine ⟨F, hF, fun u hu => ?_⟩
    have h1 : dist (vi ⟨u, hu⟩) (g ⟨u, hu⟩) ≤ dist vi g :=
      ContinuousMap.dist_apply_le_dist (f := vi) (g := g) (⟨u, hu⟩ : S2)
    have h2 : dist (vi ⟨u, hu⟩) (g ⟨u, hu⟩) < 1 / 6 := lt_of_le_of_lt h1 hdist
    rw [Real.dist_eq, abs_sub_comm] at h2
    have hvi : vi ⟨u, hu⟩ = (v u) i := rfl
    rwa [hvi, ← hFg ⟨u, hu⟩] at h2
  choose F hF_cd hF_close using happrox
  let Fvec : E3 → E3 := fun x => ∑ i : Fin 3, F i x • EuclideanSpace.single i (1 : ℝ)
  have hFvec_cd : ContDiff ℝ ⊤ Fvec := by
    refine ContDiff.sum fun i _ => (hF_cd i).smul contDiff_const
  have hFvec_coord : ∀ x i, (Fvec x) i = F i x := by
    intro x i
    simp [Fvec, Finset.sum_apply, Pi.single_apply]
  have hFvec_close : ∀ u ∈ S2, ‖Fvec u - v u‖ < 1 / 3 := by
    intro u hu
    have hsq : ‖Fvec u - v u‖ ^ 2 < (1 / 3 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin 3, ‖(Fvec u - v u) i‖ ^ 2 < (1 / 6 : ℝ) ^ 2 := by
        intro i
        rw [Real.norm_eq_abs, PiLp.sub_apply, hFvec_coord u i]
        have hlt := hF_close i u hu
        nlinarith [abs_nonneg (F i u - (v u) i)]
      calc ∑ i : Fin 3, ‖(Fvec u - v u) i‖ ^ 2
          < ∑ _i : Fin 3, (1 / 6 : ℝ) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hterm i)
        _ = 3 * (1 / 6 : ℝ) ^ 2 := by simp
        _ < (1 / 3 : ℝ) ^ 2 := by norm_num
    nlinarith [norm_nonneg (Fvec u - v u)]
  let g : E3 → E3 := fun x => Fvec (‖x‖⁻¹ • x)
  let W0 : E3 → E3 := fun x => g x - (inner ℝ (g x) x / ‖x‖ ^ 2) • x
  let W : E3 → E3 := fun x => (‖x‖ / ‖W0 x‖) • W0 x
  have hW0_orth : ∀ x : E3, x ≠ 0 → inner ℝ x (W0 x) = 0 := by
    intro x hx
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hxx : inner ℝ x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
    simp only [W0, inner_sub_right, real_inner_smul_right, hxx]
    rw [real_inner_comm (g x) x]
    field_simp [hnx]
    ring
  have hW0_ge : ∀ x : E3, x ≠ 0 → 2 / 3 ≤ ‖W0 x‖ := by
    intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : E3 := ‖x‖⁻¹ • x
    have hu : u ∈ S2 := by
      rw [mem_S2_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx),
        inv_mul_cancel₀ hnx.ne']
    have hW0_eq : W0 x = Fvec u - inner ℝ (Fvec u) u • u := by
      have hg_u : g x = Fvec u := rfl
      have hx_eq : x = ‖x‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hnx.ne']
      have hcoef : (inner ℝ (Fvec u) x / ‖x‖ ^ 2) • x = inner ℝ (Fvec u) u • u := by
        have h1 : inner ℝ (Fvec u) x = ‖x‖ * inner ℝ (Fvec u) u := by
          conv_lhs => rw [hx_eq]
          rw [real_inner_smul_right]
        calc (inner ℝ (Fvec u) x / ‖x‖ ^ 2) • x
            = (‖x‖ * inner ℝ (Fvec u) u / ‖x‖ ^ 2) • (‖x‖ • u) := by
              rw [h1]; congr 1
          _ = inner ℝ (Fvec u) u • u := by
              rw [smul_smul]
              congr 1
              field_simp [hnx.ne']
      simpa only [W0, hg_u] using congrArg (fun z => Fvec u - z) hcoef
    have hvu : inner ℝ (v u) u = 0 := by rw [real_inner_comm]; exact hv_orth u hu
    have hdiff : W0 x - v u = (Fvec u - v u) - inner ℝ (Fvec u - v u) u • u := by
      rw [hW0_eq, inner_sub_left, hvu, sub_zero]
      abel
    have hnu : ‖u‖ = 1 := mem_S2_iff.mp hu
    have hdiff_le : ‖W0 x - v u‖ ≤ ‖Fvec u - v u‖ := by
      have hsq : ‖W0 x - v u‖ ^ 2 ≤ ‖Fvec u - v u‖ ^ 2 := by
        rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hnu, mul_one,
          sq_abs, real_inner_smul_right]
        nlinarith [sq_nonneg (inner ℝ (Fvec u - v u) u)]
      nlinarith [norm_nonneg (W0 x - v u), norm_nonneg (Fvec u - v u)]
    have hlt : ‖W0 x - v u‖ < 1 / 3 := lt_of_le_of_lt hdiff_le (hFvec_close u hu)
    have htri : ‖v u‖ ≤ ‖W0 x‖ + ‖W0 x - v u‖ := by
      calc ‖v u‖ = ‖W0 x - (W0 x - v u)‖ := by abel_nf
        _ ≤ ‖W0 x‖ + ‖W0 x - v u‖ := norm_sub_le _ _
    rw [hv_norm u hu] at htri
    linarith
  refine ⟨W, ?_, ?_, ?_⟩
  · intro x hx
    have hnorm_cd : ContDiffAt ℝ 1 (fun z : E3 => ‖z‖) x :=
      contDiffAt_id.norm ℝ hx
    have hg_cd : ContDiffAt ℝ 1 g x := by
      have hinv : ContDiffAt ℝ 1 (fun z : E3 => ‖z‖⁻¹ • z) x :=
        (hnorm_cd.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
      exact (hFvec_cd.contDiffAt.of_le (by simp)).comp x hinv
    have hW0_cd : ContDiffAt ℝ 1 W0 x := by
      have hden : (‖x‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
      have hcoef : ContDiffAt ℝ 1 (fun z : E3 => inner ℝ (g z) z / ‖z‖ ^ 2) x :=
        (hg_cd.inner ℝ contDiffAt_id).div (hnorm_cd.pow 2) hden
      exact hg_cd.sub (hcoef.smul contDiffAt_id)
    have hW0_ne : W0 x ≠ 0 := by
      intro h0
      have := hW0_ge x hx
      rw [h0, norm_zero] at this
      linarith
    have hW0_norm_cd : ContDiffAt ℝ 1 (fun z : E3 => ‖W0 z‖) x :=
      hW0_cd.norm ℝ hW0_ne
    exact (hnorm_cd.div hW0_norm_cd (norm_ne_zero_iff.mpr hW0_ne)).smul hW0_cd
  · intro x hx
    simp only [W, real_inner_smul_right, hW0_orth x hx, mul_zero]
  · intro x hx
    have hW0_pos : 0 < ‖W0 x‖ := lt_of_lt_of_le (by norm_num) (hW0_ge x hx)
    simp only [W, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg x) hW0_pos.le)]
    exact div_mul_cancel₀ ‖x‖ hW0_pos.ne'

/-- Connectedness of the open spherical shell `{x : E3 | 1/2 < ‖x‖ ∧ ‖x‖ < 1}`. -/
private lemma isConnected_openShell :
    IsConnected {x : E3 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} := by
  let U : Set E3 := {x : E3 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}
  change IsConnected U
  have hprod : IsConnected (Set.Ioo (1 / 2 : ℝ) 1 ×ˢ S2) :=
    (isConnected_Ioo (by norm_num : (1 / 2 : ℝ) < 1)).prod isConnected_S2
  have himg : (fun p : ℝ × E3 => p.1 • p.2) '' (Set.Ioo (1 / 2 : ℝ) 1 ×ˢ S2) = U := by
    ext x
    simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioo, mem_S2_iff, U, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨r, u⟩, ⟨⟨hr1, hr2⟩, hu⟩, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hu, mul_one]
      exact ⟨hr1, hr2⟩
    · rintro ⟨h1, h2⟩
      have hpos : 0 < ‖x‖ := by linarith
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨⟨h1, h2⟩, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      · simp [smul_smul, mul_inv_cancel₀ hpos.ne']
  rw [← himg]
  exact hprod.image _ (continuous_fst.smul continuous_snd).continuousOn

/-- Shell diffeomorphism properties for Milnor's perturbation `f t x = x + t • W x`. -/
private lemma milnor_shell_props
    {W : E3 → E3}
    (hW_cd : ∀ x : E3, x ≠ 0 → ContDiffAt ℝ 1 W x)
    (hW_orth : ∀ x : E3, x ≠ 0 → inner ℝ x (W x) = 0)
    (hW_norm : ∀ x : E3, x ≠ 0 → ‖W x‖ = ‖x‖) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ t : ℝ, |t| < ε →
        Set.InjOn (fun x => x + t • W x) {x : E3 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} ∧
        (fun x => x + t • W x) '' {x : E3 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} =
          Real.sqrt (1 + t ^ 2) • {x : E3 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} ∧
        ∀ x ∈ {x : E3 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1},
          0 < (ContinuousLinearMap.id ℝ E3 + t • fderiv ℝ W x).det := by
  let A : Set E3 := {x : E3 | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  let A' : Set E3 := {x : E3 | (1 / 4 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  let U : Set E3 := {x : E3 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}
  have hA'_nz : ∀ x ∈ A', x ≠ 0 := fun x hx h0 => by
    have := hx.1; rw [h0, norm_zero] at this; linarith
  have hA_sub_A' : A ⊆ A' := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hU_sub_A : U ⊆ A := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hA_comp : IsCompact A :=
    (isCompact_closedBall (0 : E3) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun x hx => by simp [Metric.mem_closedBall, hx.2])
  have hA'_comp : IsCompact A' :=
    (isCompact_closedBall (0 : E3) 2).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun x hx => by simp [Metric.mem_closedBall, hx.2])
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hW_cont_A : ContinuousOn W A := fun x hx =>
    (hW_cd x (hA'_nz x (hA_sub_A' hx))).continuousAt.continuousWithinAt
  have hDf_cont_nz : ContinuousOn (fun x => fderiv ℝ W x) {x : E3 | x ≠ 0} := by
    have hcdOn : ContDiffOn ℝ 1 W {x : E3 | x ≠ 0} :=
      fun x hx => (hW_cd x hx).contDiffWithinAt
    exact hcdOn.continuousOn_fderiv_of_isOpen isOpen_ne le_rfl
  obtain ⟨M0, hM0⟩ := hA'_comp.exists_bound_of_continuousOn
    (hDf_cont_nz.mono fun x hx => hA'_nz x hx)
  let M : ℝ := max M0 1
  have hDf_le : ∀ x ∈ A', ‖fderiv ℝ W x‖ ≤ M := fun x hx =>
    (hM0 x hx).trans (le_max_left _ _)
  let L : ℝ := max M 8
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hM_le_L : M ≤ L := le_max_left _ _
  have hW_lip : ∀ x ∈ A, ∀ y ∈ A, ‖W x - W y‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy
    by_cases hxy : ‖x - y‖ < 1 / 4
    · have hball_sub : Metric.closedBall x (1 / 4) ⊆ A' := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        have h1 : ‖x‖ - ‖z - x‖ ≤ ‖z‖ := by
          have := norm_sub_norm_le x z
          rw [norm_sub_rev] at this
          linarith
        have h2 : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by
          have := norm_sub_norm_le z x
          linarith
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hconv : Convex ℝ (Metric.closedBall x (1 / 4)) := convex_closedBall x (1 / 4)
      have hbound := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := W) (f' := fderiv ℝ W) (C := M)
        (fun z hz => ((hW_cd z (hA'_nz z (hball_sub hz))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
        (fun z hz => hDf_le z (hball_sub hz))
        (Metric.mem_closedBall_self (by norm_num))
        (by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hxy.le)
      rw [norm_sub_rev, norm_sub_rev y x] at hbound
      exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · push Not at hxy
      have hnx : ‖W x‖ ≤ 1 := by rw [hW_norm x (hA'_nz x (hA_sub_A' hx))]; exact hx.2
      have hny : ‖W y‖ ≤ 1 := by rw [hW_norm y (hA'_nz y (hA_sub_A' hy))]; exact hy.2
      have hle : ‖W x - W y‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
      have h8 : 2 ≤ 8 * ‖x - y‖ := by linarith
      exact hle.trans (h8.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  let ε : ℝ := 1 / (2 * L)
  have hε_pos : 0 < ε := by positivity
  let f : ℝ → E3 → E3 := fun t x => x + t • W x
  let Df : ℝ → E3 → (E3 →L[ℝ] E3) := fun t x =>
    ContinuousLinearMap.id ℝ E3 + t • fderiv ℝ W x
  have hf_norm : ∀ t (x : E3), x ≠ 0 → ‖f t x‖ = Real.sqrt (1 + t ^ 2) * ‖x‖ := by
    intro t x hx
    have hsq : ‖f t x‖ ^ 2 = (Real.sqrt (1 + t ^ 2) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), norm_add_sq_real, real_inner_smul_right,
        hW_orth x hx, mul_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hW_norm x hx]
      ring
    have hnonneg : 0 ≤ Real.sqrt (1 + t ^ 2) * ‖x‖ := by positivity
    nlinarith [norm_nonneg (f t x)]
  have hf_inj : ∀ t, |t| < ε → Set.InjOn (f t) A := by
    intro t ht x hx y hy heq
    have hsum0 : (x - y) + t • (W x - W y) = 0 := by
      rw [smul_sub]
      calc (x - y) + (t • W x - t • W y) = (x + t • W x) - (y + t • W y) := by abel
        _ = 0 := sub_eq_zero.mpr heq
    have hdiff : x - y = -(t • (W x - W y)) := eq_neg_of_add_eq_zero_left hsum0
    have hle : ‖x - y‖ ≤ |t| * L * ‖x - y‖ := by
      calc ‖x - y‖ = ‖-(t • (W x - W y))‖ := congrArg norm hdiff
        _ = |t| * ‖W x - W y‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (hW_lip x hx y hy) (abs_nonneg t)
        _ = |t| * L * ‖x - y‖ := by ring
    have htL : |t| * L < 1 / 2 := by
      have : |t| * L < ε * L := mul_lt_mul_of_pos_right ht hL_pos
      have heL : ε * L = 1 / 2 := by dsimp only [ε]; field_simp [hL_pos.ne']
      linarith
    have h0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hf_strict : ∀ t x, x ≠ 0 → HasStrictFDerivAt (f t) (Df t x) x := by
    intro t x hx
    exact (hasStrictFDerivAt_id x).add
      (((hW_cd x hx).hasStrictFDerivAt (by simp)).const_smul t)
  have hDf_inj : ∀ t, |t| < ε → ∀ x ∈ A', Function.Injective (Df t x).toLinearMap := by
    intro t ht x hx
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h0 : w + t • fderiv ℝ W x w = 0 := hw
    have hw_eq : w = -(t • fderiv ℝ W x w) := eq_neg_of_add_eq_zero_left h0
    have hle : ‖w‖ ≤ |t| * M * ‖w‖ := by
      calc ‖w‖ = ‖-(t • fderiv ℝ W x w)‖ := congrArg norm hw_eq
        _ = |t| * ‖fderiv ℝ W x w‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * (‖fderiv ℝ W x‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg t)
        _ ≤ |t| * (M * ‖w‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hDf_le x hx) (norm_nonneg w)) (abs_nonneg t)
        _ = |t| * M * ‖w‖ := by ring
    have htM : |t| * M < 1 / 2 := by
      have h1 : |t| * M ≤ |t| * L := mul_le_mul_of_nonneg_left hM_le_L (abs_nonneg t)
      have h2 : |t| * L < ε * L := mul_lt_mul_of_pos_right ht hL_pos
      have heL : ε * L = 1 / 2 := by dsimp only [ε]; field_simp [hL_pos.ne']
      linarith
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])
  have hDf_surj : ∀ t, |t| < ε → ∀ x ∈ A', (Df t x).range = ⊤ := fun t ht x hx =>
    LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective (hDf_inj t ht x hx))
  have hDf_det_pos : ∀ t, |t| < ε → ∀ x ∈ A', 0 < (Df t x).det := by
    intro t ht x hx
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let M0mat := LinearMap.toMatrix b b (fderiv ℝ W x).toLinearMap
    have hcont : Continuous (fun s : ℝ => (Df s x).det) := by
      have heq : (fun s : ℝ => (Df s x).det) =
          fun s => (1 + s • M0mat).det := by
        funext s
        rw [e3_basis_det (Df s x)]
        have h1 : LinearMap.toMatrix b b (ContinuousLinearMap.id ℝ E3).toLinearMap = 1 :=
          LinearMap.toMatrix_id b
        change (LinearMap.toMatrix b b ((ContinuousLinearMap.id ℝ E3).toLinearMap +
          s • (fderiv ℝ W x).toLinearMap)).det = (1 + s • M0mat).det
        rw [map_add, map_smul, h1]
      rw [heq]
      refine Continuous.matrix_det ?_
      refine continuous_pi fun i => continuous_pi fun j => ?_
      change Continuous (fun s : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + s * M0mat i j)
      exact continuous_const.add (continuous_id.mul continuous_const)
    have hne : ∀ s, |s| < ε → (Df s x).det ≠ 0 := by
      intro s hs hdet0
      have hinj := hDf_inj s hs x hx
      let e := LinearEquiv.ofBijective (Df s x).toLinearMap
        ⟨hinj, LinearMap.surjective_of_injective hinj⟩
      have h1 : LinearMap.det (e.symm.toLinearMap.comp (Df s x).toLinearMap) = 1 := by
        change LinearMap.det (e.symm.toLinearMap.comp e.toLinearMap) = 1
        rw [e.symm_comp, LinearMap.det_id]
      rw [LinearMap.det_comp] at h1
      change LinearMap.det (Df s x).toLinearMap = 0 at hdet0
      rw [hdet0, mul_zero] at h1
      norm_num at h1
    by_contra hle
    push Not at hle
    have h0 : (Df 0 x).det = 1 := by
      have h1 : (Df 0 x).toLinearMap = LinearMap.id := by simp [Df]
      change LinearMap.det (Df 0 x).toLinearMap = 1
      rw [h1, LinearMap.det_id]
    have hzero : ∃ s ∈ Set.uIcc 0 t, (Df s x).det = 0 := by
      apply intermediate_value_uIcc hcont.continuousOn
      rw [h0]
      exact Set.mem_uIcc.mpr (Or.inr ⟨hle, zero_le_one⟩)
    obtain ⟨s, hs, hdet0⟩ := hzero
    have hs_abs : |s| < ε := by
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1]; exact lt_of_le_of_lt h2 (lt_of_le_of_lt (le_abs_self t) ht)
      · rw [abs_of_nonpos h2]; have := neg_le_neg h1; linarith [neg_le_abs t]
    exact hne s hs_abs hdet0
  refine ⟨ε, hε_pos, fun t ht => ⟨(hf_inj t ht).mono hU_sub_A, ?_, fun x hx =>
    hDf_det_pos t ht x (hA_sub_A' (hU_sub_A hx))⟩⟩
  set r : ℝ := Real.sqrt (1 + t ^ 2) with hr_def
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrU_eq : r • U = {y : E3 | r * (1 / 2) < ‖y‖ ∧ ‖y‖ < r * 1} := by
    ext y
    simp only [Set.mem_smul_set, U, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact ⟨mul_lt_mul_of_pos_left h1 hr_pos, mul_lt_mul_of_pos_left h2 hr_pos⟩
    · rintro ⟨h1, h2⟩
      refine ⟨r⁻¹ • y, ⟨?_, ?_⟩, smul_inv_smul₀ hr_pos.ne' y⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
        exact (lt_inv_mul_iff₀ hr_pos).mpr (by linarith)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
        exact (inv_mul_lt_iff₀ hr_pos).mpr (by linarith)
  have hsub : f t '' U ⊆ r • U := by
    rintro y ⟨x, hx, rfl⟩
    rw [hrU_eq, Set.mem_ofPred_eq, hf_norm t x (hA'_nz x (hA_sub_A' (hU_sub_A hx)))]
    exact ⟨mul_lt_mul_of_pos_left hx.1 hr_pos, mul_lt_mul_of_pos_left hx.2 hr_pos⟩
  have hopen : IsOpen (f t '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hx, rfl⟩
    have hmap := (hf_strict t x (hA'_nz x (hA_sub_A' (hU_sub_A hx)))).map_nhds_eq_of_surj
      (hDf_surj t ht x (hA_sub_A' (hU_sub_A hx)))
    rw [← hmap]
    exact Filter.image_mem_map (hU_open.mem_nhds hx)
  have hclosed_in : f t '' U = (f t '' A) ∩ (r • U) := by
    apply subset_antisymm
    · exact Set.subset_inter (Set.image_mono hU_sub_A) hsub
    · rintro y ⟨⟨x, hxA, rfl⟩, hyrU⟩
      rw [hrU_eq, Set.mem_ofPred_eq, hf_norm t x (hA'_nz x (hA_sub_A' hxA))] at hyrU
      exact ⟨x, ⟨lt_of_mul_lt_mul_left hyrU.1 hr_pos.le,
        lt_of_mul_lt_mul_left hyrU.2 hr_pos.le⟩, rfl⟩
  have hA_img_closed : IsClosed (f t '' A) := by
    have hcont : ContinuousOn (f t) A :=
      continuousOn_id.add (hW_cont_A.const_smul t)
    exact (hA_comp.image_of_continuousOn hcont).isClosed
  have hrU_conn : IsConnected (r • U) :=
    isConnected_openShell.image (fun x => r • x) (continuousOn_id.const_smul r)
  have hne : (f t '' U).Nonempty := by
    let x0 : E3 := (3 / 4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    have hx0 : x0 ∈ U := by
      simp only [U, Set.mem_ofPred_eq, x0, norm_smul, Real.norm_eq_abs,
        PiLp.norm_single]
      norm_num
    exact ⟨f t x0, x0, hx0, rfl⟩
  have hcompl_open : IsOpen ((f t '' A)ᶜ) := hA_img_closed.isOpen_compl
  have hcov : r • U ⊆ (f t '' U) ∪ (f t '' A)ᶜ := by
    intro y hy
    by_cases hmem : y ∈ f t '' A
    · exact Or.inl (hclosed_in ▸ ⟨hmem, hy⟩)
    · exact Or.inr hmem
  have hnot_empty : ((r • U) ∩ (f t '' U)).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, hsub hy, hy⟩
  have hleft : r • U ⊆ f t '' U := by
    intro y hy
    by_contra hy_not
    have hy_compl : y ∈ (f t '' A)ᶜ := (hcov hy).resolve_left hy_not
    obtain ⟨z, _, hzU, hzC⟩ :=
      hrU_conn.isPreconnected (f t '' U) (f t '' A)ᶜ hopen hcompl_open hcov hnot_empty
        ⟨y, hy, hy_compl⟩
    exact hzC (Set.image_mono hU_sub_A hzU)
  exact subset_antisymm hsub hleft

/-- Milnor's analytic proof of the Hairy Ball Theorem on `S²`. -/
private lemma hairy_ball_S2
    (v : E3 → E3)
    (hv_cont : ContinuousOn v S2)
    (hv_orth : ∀ u ∈ S2, inner ℝ u (v u) = 0)
    (hv_norm : ∀ u ∈ S2, ‖v u‖ = 1) :
    False := by
  obtain ⟨W, hW_cd, hW_orth, hW_norm⟩ :=
    smooth_tangent_field_of_continuous v hv_cont hv_orth hv_norm
  obtain ⟨ε, hε_pos, hprops⟩ := milnor_shell_props hW_cd hW_orth hW_norm
  let A : Set E3 := {x : E3 | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  let U : Set E3 := {x : E3 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}
  have hA_nz : ∀ x ∈ A, x ≠ 0 := fun x hx h0 => by
    have := hx.1; rw [h0, norm_zero] at this; linarith
  have hU_sub_A : U ⊆ A := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hA_comp : IsCompact A :=
    (isCompact_closedBall (0 : E3) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun x hx => by simp [Metric.mem_closedBall, hx.2])
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hDf_cont_nz : ContinuousOn (fun x => fderiv ℝ W x) {x : E3 | x ≠ 0} := by
    have hcdOn : ContDiffOn ℝ 1 W {x : E3 | x ≠ 0} :=
      fun x hx => (hW_cd x hx).contDiffWithinAt
    exact hcdOn.continuousOn_fderiv_of_isOpen isOpen_ne le_rfl
  have hU_vol_pos : 0 < volume U := by
    let x0 : E3 := (3 / 4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    have hx0 : x0 ∈ U := by
      simp only [U, Set.mem_ofPred_eq, x0, norm_smul, Real.norm_eq_abs,
        PiLp.norm_single]
      norm_num
    exact hU_open.measure_pos volume ⟨x0, hx0⟩
  have hU_vol_lt_top : volume U < ⊤ :=
    lt_of_le_of_lt (measure_mono fun x hx => by
      show x ∈ Metric.closedBall (0 : E3) 1
      simp [Metric.mem_closedBall, hx.2.le]) measure_closedBall_lt_top
  let V : ℝ := (volume U).toReal
  have hV_pos : 0 < V := ENNReal.toReal_pos hU_vol_pos.ne' hU_vol_lt_top.ne
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let Mmat : E3 → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
    LinearMap.toMatrix b b (fderiv ℝ W x).toLinearMap
  have hMmat_cont : ContinuousOn Mmat A := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    have hproj : Continuous (fun T : E3 →L[ℝ] E3 =>
        LinearMap.toMatrix b b T.toLinearMap i j) := by
      have h1 : ∀ T : E3 →L[ℝ] E3, LinearMap.toMatrix b b T.toLinearMap i j =
          (T (EuclideanSpace.single j (1 : ℝ))) i := by
        intro T
        simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
      simp_rw [h1]
      exact (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp
        (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j (1 : ℝ))).continuous
    exact hproj.comp_continuousOn (hDf_cont_nz.mono hA_nz)
  let c1 : E3 → ℝ := fun x =>
    Mmat x 0 0 + Mmat x 1 1 + Mmat x 2 2
  let c2 : E3 → ℝ := fun x =>
    (Mmat x 0 0 * Mmat x 1 1 - Mmat x 0 1 * Mmat x 1 0) +
    (Mmat x 0 0 * Mmat x 2 2 - Mmat x 0 2 * Mmat x 2 0) +
    (Mmat x 1 1 * Mmat x 2 2 - Mmat x 1 2 * Mmat x 2 1)
  let c3 : E3 → ℝ := fun x => (Mmat x).det
  let Df : ℝ → E3 → (E3 →L[ℝ] E3) := fun t x =>
    ContinuousLinearMap.id ℝ E3 + t • fderiv ℝ W x
  have hdet_poly : ∀ t x, (Df t x).det = 1 + c1 x * t + c2 x * t ^ 2 + c3 x * t ^ 3 := by
    intro t x
    rw [e3_basis_det (Df t x)]
    have hmat : LinearMap.toMatrix b b (Df t x).toLinearMap = 1 + t • Mmat x := by
      have h1 : LinearMap.toMatrix b b (ContinuousLinearMap.id ℝ E3).toLinearMap = 1 :=
        LinearMap.toMatrix_id b
      change LinearMap.toMatrix b b ((ContinuousLinearMap.id ℝ E3).toLinearMap +
        t • (fderiv ℝ W x).toLinearMap) = 1 + t • Mmat x
      rw [map_add, map_smul, h1]
    rw [hmat, Matrix.det_fin_three]
    dsimp only [c1, c2, c3]
    rw [Matrix.det_fin_three]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    ring
  have hint_c : ∀ g : E3 → ℝ, ContinuousOn g A → IntegrableOn g U volume := fun g hg =>
    (hg.integrableOn_compact hA_comp).mono_set hU_sub_A
  have hint0 : IntegrableOn (fun _ : E3 => (1 : ℝ)) U volume :=
    integrableOn_const hU_vol_lt_top.ne
  have hint1 : IntegrableOn c1 U volume := by
    apply hint_c
    have h := fun i j => (continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hMmat_cont)
    exact ((h 0 0).add (h 1 1)).add (h 2 2)
  have hint2 : IntegrableOn c2 U volume := by
    apply hint_c
    have h := fun i j => (continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hMmat_cont)
    exact ((((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))).add
      (((h 0 0).mul (h 2 2)).sub ((h 0 2).mul (h 2 0)))).add
      (((h 1 1).mul (h 2 2)).sub ((h 1 2).mul (h 2 1)))
  have hint3 : IntegrableOn c3 U volume := by
    apply hint_c
    exact (Continuous.matrix_det continuous_id).comp_continuousOn hMmat_cont
  let a0 : ℝ := ∫ _ in U, (1 : ℝ) ∂volume
  let a1 : ℝ := ∫ x in U, c1 x ∂volume
  let a2 : ℝ := ∫ x in U, c2 x ∂volume
  let a3 : ℝ := ∫ x in U, c3 x ∂volume
  have hpoly_eq : ∀ t : ℝ, |t| < ε →
      (a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3) ^ 2 = V ^ 2 * (1 + t ^ 2) ^ 3 := by
    intro t ht
    obtain ⟨hinj, himg, hdet_pos⟩ := hprops t ht
    set r : ℝ := Real.sqrt (1 + t ^ 2) with hr_def
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) hU_meas
      (f := fun x => x + t • W x) (f' := Df t)
      (fun x hx => ((hasStrictFDerivAt_id x).add
        (((hW_cd x (hA_nz x (hU_sub_A hx))).hasStrictFDerivAt (by simp)).const_smul t)).hasFDerivAt.hasFDerivWithinAt)
      hinj
      (fun _ => (1 : ℝ))
    have hLHS : ∫ _ in (fun x => x + t • W x) '' U, (1 : ℝ) ∂volume = r ^ 3 * V := by
      rw [himg, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
        Measure.addHaar_smul_of_nonneg volume hr_pos.le U, e3_finrank,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hRHS : ∫ x in U, |(Df t x).det| • (1 : ℝ) ∂volume =
        a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 := by
      have hcongr : Set.EqOn (fun x => |(Df t x).det| • (1 : ℝ))
          (fun x => (1 : ℝ) + c1 x * t + c2 x * t ^ 2 + c3 x * t ^ 3) U := by
        intro x hx
        dsimp only
        rw [smul_eq_mul, mul_one, abs_of_pos (hdet_pos x hx), hdet_poly t x]
      rw [setIntegral_congr_fun hU_meas hcongr]
      have h12 : IntegrableOn (fun x => (1 : ℝ) + c1 x * t) U volume :=
        hint0.add (hint1.mul_const t)
      have h123 : IntegrableOn (fun x => (1 : ℝ) + c1 x * t + c2 x * t ^ 2) U volume :=
        h12.add (hint2.mul_const (t ^ 2))
      rw [integral_add h123 (hint3.mul_const (t ^ 3)),
        integral_add h12 (hint2.mul_const (t ^ 2)),
        integral_add hint0 (hint1.mul_const t),
        integral_mul_const, integral_mul_const, integral_mul_const]
    have heq : a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 = r ^ 3 * V := by
      linarith [hcov, hLHS, hRHS]
    rw [heq, mul_pow, ← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt (by positivity)]
    ring
  exact no_cubic_sq_eq_one_add_sq_cube hε_pos hV_pos.ne' hpoly_eq

/-- Elementary meridian lifting: no continuous rank-1 tangent line field exists on `S²`. -/
lemma line_field_lift_S2
    (Q : E3 → (E3 →L[ℝ] E3))
    (hQ_cont : ContinuousOn Q S2)
    (hQ_proj : ∀ u ∈ S2, ∃ e : E3, ‖e‖ = 1 ∧ inner ℝ u e = 0 ∧
      ∀ x : E3, Q u x = inner ℝ e x • e) :
    False := by
  have hQ_idem : ∀ u ∈ S2, ∀ x : E3, Q u (Q u x) = Q u x := by
    intro u hu x
    obtain ⟨e, he, _, hQ⟩ := hQ_proj u hu
    rw [hQ, hQ, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    simp
  have hQ_orth : ∀ u ∈ S2, ∀ x : E3, inner ℝ u (Q u x) = 0 := by
    intro u hu x
    obtain ⟨e, _, hue, hQ⟩ := hQ_proj u hu
    rw [hQ, real_inner_smul_right, hue, mul_zero]
  have hunif : UniformContinuousOn Q S2 :=
    isCompact_S2.uniformContinuousOn_of_continuous hQ_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (1 / 2) (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / δ)
  have hM_pos : 0 < (M : ℝ) := lt_trans (by positivity) hM
  have hM_step : 8 / (M : ℝ) < δ :=
    (div_lt_iff₀ hM_pos).mpr ((div_lt_iff₀ hδ_pos).mp hM |>.trans_eq (mul_comm _ _))
  have hhemi : ∀ (p0 : E3), p0 ∈ S2 →
      ∃ w : E3 → E3,
        ContinuousOn w {u ∈ S2 | 0 ≤ inner ℝ u p0} ∧
        (∀ u ∈ S2, 0 ≤ inner ℝ u p0 → ‖w u‖ = 1) ∧
        (∀ u ∈ S2, 0 ≤ inner ℝ u p0 → Q u (w u) = w u) := by
    intro p0 hp0
    let H : Set E3 := {u ∈ S2 | 0 ≤ inner ℝ u p0}
    let raw : ℝ → E3 → E3 := fun t u => (1 - t) • p0 + t • u
    let γ : ℝ → E3 → E3 := fun t u => ‖raw t u‖⁻¹ • raw t u
    have hraw_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ H, 1 / 2 ≤ ‖raw t u‖ := by
      intro t ht u hu
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖raw t u‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1,
          mem_S2_iff.mp hp0, mem_S2_iff.mp hu.1, mul_one, mul_one]
        have hinner : inner ℝ ((1 - t) • p0) (t • u) = (1 - t) * t * inner ℝ u p0 := by
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm p0 u]
          ring
        rw [hinner]
        have h1 : 0 ≤ (1 - t) * t * inner ℝ u p0 := by
          have := hu.2; have := ht.1; have := ht.2; positivity
        nlinarith
      nlinarith [norm_nonneg (raw t u)]
    have hγ_S2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ H, γ t u ∈ S2 := by
      intro t ht u hu
      have hpos : 0 < ‖raw t u‖ := lt_of_lt_of_le (by norm_num) (hraw_norm t ht u hu)
      rw [mem_S2_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    have hγ_cont : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (γ t) H := by
      intro t ht
      have hrc : ContinuousOn (raw t) H :=
        continuousOn_const.add (continuousOn_id.const_smul t)
      exact ((continuous_norm.comp_continuousOn hrc).inv₀ fun u hu =>
        ne_of_gt (lt_of_lt_of_le (by norm_num) (hraw_norm t ht u hu))).smul hrc
    have hγ_step : ∀ j : ℕ, j < M → ∀ u ∈ H,
        dist (γ (((j + 1 : ℕ) : ℝ) / M) u) (γ ((j : ℝ) / M) u) < δ := by
      intro j hj u hu
      set t1 : ℝ := ((j + 1 : ℕ) : ℝ) / M
      set t0 : ℝ := (j : ℝ) / M
      have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hj.le)⟩
      have ht1 : t1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hj)⟩
      set a := raw t1 u
      set b := raw t0 u
      have ha : 1 / 2 ≤ ‖a‖ := hraw_norm t1 ht1 u hu
      have hb : 1 / 2 ≤ ‖b‖ := hraw_norm t0 ht0 u hu
      have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le (by norm_num) ha
      have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le (by norm_num) hb
      have hab : ‖a - b‖ ≤ 2 / (M : ℝ) := by
        have hdiff : a - b = (t1 - t0) • (u - p0) := by
          dsimp only [a, b, raw]; module
        have ht_diff : t1 - t0 = 1 / (M : ℝ) := by
          dsimp only [t1, t0]; push_cast; ring
        rw [hdiff, ht_diff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hM_pos)]
        have hup : ‖u - p0‖ ≤ 2 := (norm_sub_le u p0).trans
          (by rw [mem_S2_iff.mp hu.1, mem_S2_iff.mp hp0]; norm_num)
        calc (1 / (M : ℝ)) * ‖u - p0‖ ≤ (1 / (M : ℝ)) * 2 :=
              mul_le_mul_of_nonneg_left hup (by positivity)
          _ = 2 / (M : ℝ) := by ring
      have hnorm_diff : ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 4 * ‖a - b‖ := by
        have hsplit : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b =
            ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by module
        rw [hsplit]
        have h1 : ‖‖a‖⁻¹ • (a - b)‖ ≤ 2 * ‖a - b‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos)]
          have : ‖a‖⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ ha_pos (by norm_num)]; linarith
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
        have h2 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ ≤ 2 * ‖a - b‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          have hsub : ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) := by
            field_simp [ha_pos.ne', hb_pos.ne']
          rw [hsub, abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
          have hcancel : |‖b‖ - ‖a‖| / (‖a‖ * ‖b‖) * ‖b‖ = |‖b‖ - ‖a‖| / ‖a‖ := by
            field_simp [ha_pos.ne', hb_pos.ne']
          rw [hcancel]
          have htri : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
            rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
          have hinv : 1 / ‖a‖ ≤ 2 := by
            rw [div_le_iff₀ ha_pos]; linarith
          calc |‖b‖ - ‖a‖| / ‖a‖ = (1 / ‖a‖) * |‖b‖ - ‖a‖| := by ring
            _ ≤ 2 * ‖a - b‖ := mul_le_mul hinv htri (abs_nonneg _) (by norm_num)
        exact (norm_add_le _ _).trans (by linarith)
      rw [dist_eq_norm]
      calc ‖γ t1 u - γ t0 u‖ ≤ 4 * ‖a - b‖ := hnorm_diff
        _ ≤ 4 * (2 / (M : ℝ)) := mul_le_mul_of_nonneg_left hab (by norm_num)
        _ = 8 / (M : ℝ) := by ring
        _ < δ := hM_step
    obtain ⟨e0, he0_norm, _, he0_Q⟩ := hQ_proj p0 hp0
    have hstep : ∀ j : ℕ, j ≤ M →
        ∃ w : E3 → E3,
          ContinuousOn w H ∧
          (∀ u ∈ H, ‖w u‖ = 1) ∧
          (∀ u ∈ H, Q (γ ((j : ℝ) / M) u) (w u) = w u) := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨fun _ => e0, continuousOn_const, fun _ _ => he0_norm, fun u _ => ?_⟩
        have hγ0 : γ 0 u = p0 := by
          simp [γ, raw, mem_S2_iff.mp hp0]
        rw [Nat.cast_zero, zero_div, hγ0, he0_Q, real_inner_self_eq_norm_sq, he0_norm]
        simp
      | succ j ih =>
        intro hj
        obtain ⟨wj, hwj_cont, hwj_norm, hwj_fix⟩ := ih (Nat.le_of_succ_le hj)
        set t0 : ℝ := (j : ℝ) / M
        set t1 : ℝ := ((j + 1 : ℕ) : ℝ) / M
        have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast (Nat.le_of_succ_le hj))⟩
        have ht1 : t1 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hj)⟩
        let raw_w : E3 → E3 := fun u => Q (γ t1 u) (wj u)
        have hraw_w_ge : ∀ u ∈ H, 1 / 2 < ‖raw_w u‖ := by
          intro u hu
          have hdist_Q : ‖Q (γ t1 u) - Q (γ t0 u)‖ < 1 / 2 := by
            rw [← dist_eq_norm]
            exact hδ _ (hγ_S2 t1 ht1 u hu) _ (hγ_S2 t0 ht0 u hu) (hγ_step j hj u hu)
          have hsub : ‖raw_w u - wj u‖ < 1 / 2 := by
            have heq : raw_w u - wj u = (Q (γ t1 u) - Q (γ t0 u)) (wj u) := by
              simp [raw_w, hwj_fix u hu]
            rw [heq]
            calc ‖(Q (γ t1 u) - Q (γ t0 u)) (wj u)‖
                ≤ ‖Q (γ t1 u) - Q (γ t0 u)‖ * ‖wj u‖ := ContinuousLinearMap.le_opNorm _ _
              _ = ‖Q (γ t1 u) - Q (γ t0 u)‖ := by rw [hwj_norm u hu, mul_one]
              _ < 1 / 2 := hdist_Q
          have htri : ‖wj u‖ ≤ ‖raw_w u‖ + ‖raw_w u - wj u‖ := by
            calc ‖wj u‖ = ‖raw_w u - (raw_w u - wj u)‖ := by abel_nf
              _ ≤ ‖raw_w u‖ + ‖raw_w u - wj u‖ := norm_sub_le _ _
          rw [hwj_norm u hu] at htri
          linarith
        let wnext : E3 → E3 := fun u => ‖raw_w u‖⁻¹ • raw_w u
        have hraw_w_cont : ContinuousOn raw_w H :=
          (hQ_cont.comp (hγ_cont t1 ht1) (fun u hu => hγ_S2 t1 ht1 u hu)).clm_apply hwj_cont
        refine ⟨wnext, ?_, ?_, ?_⟩
        · exact ((continuous_norm.comp_continuousOn hraw_w_cont).inv₀ fun u hu =>
            ne_of_gt (lt_trans (by norm_num) (hraw_w_ge u hu))).smul hraw_w_cont
        · intro u hu
          have hpos : 0 < ‖raw_w u‖ := lt_trans (by norm_num) (hraw_w_ge u hu)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
        · intro u hu
          simp only [wnext, raw_w, map_smul, hQ_idem _ (hγ_S2 t1 ht1 u hu)]
    obtain ⟨wM, hwM_cont, hwM_norm, hwM_fix⟩ := hstep M le_rfl
    have hγ1 : ∀ u ∈ H, γ ((M : ℝ) / M) u = u := by
      intro u hu
      rw [div_self hM_pos.ne']
      simp [γ, raw, mem_S2_iff.mp hu.1]
    refine ⟨wM, hwM_cont, fun u hu1 hu2 => hwM_norm u ⟨hu1, hu2⟩, fun u hu1 hu2 => ?_⟩
    simpa [hγ1 u ⟨hu1, hu2⟩] using hwM_fix u ⟨hu1, hu2⟩
  let e2 : E3 := EuclideanSpace.single 2 (1 : ℝ)
  have he2 : e2 ∈ S2 := by simp [S2, e2]
  have hne2 : -e2 ∈ S2 := by simp [S2, e2]
  obtain ⟨wp, hwp_cont, hwp_norm, hwp_fix⟩ := hhemi e2 he2
  obtain ⟨wm, hwm_cont, hwm_norm, hwm_fix⟩ := hhemi (-e2) hne2
  let Dp : Set E3 := {u ∈ S2 | 0 ≤ inner ℝ u e2}
  let Dm : Set E3 := {u ∈ S2 | 0 ≤ inner ℝ u (-e2)}
  let Eq : Set E3 := {u ∈ S2 | inner ℝ u e2 = 0}
  have hEq_conn : IsConnected Eq := by
    let φ : ℝ → E3 := fun θ =>
      Real.cos θ • EuclideanSpace.single 0 (1 : ℝ) + Real.sin θ • EuclideanSpace.single 1 (1 : ℝ)
    have hφ_cont : Continuous φ :=
      (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    have himg : φ '' Set.univ = Eq := by
      ext u
      simp only [Set.mem_image, Set.mem_univ, true_and, Eq, Set.mem_ofPred_eq, mem_S2_iff]
      constructor
      · rintro ⟨θ, rfl⟩
        constructor
        · have hsq : ‖φ θ‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [φ, Fin.sum_univ_three, Real.cos_sq_add_sin_sq]
          nlinarith [norm_nonneg (φ θ)]
        · simp [φ, e2, EuclideanSpace.inner_single_right]
      · rintro ⟨hnu, hu2⟩
        have hu2' : u 2 = 0 := by simpa [e2, EuclideanSpace.inner_single_right] using hu2
        have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq u
          rw [hnu, one_pow, Fin.sum_univ_three] at this
          simp only [Real.norm_eq_abs, sq_abs, hu2', ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, add_zero] at this
          linarith
        let z : ℂ := ⟨u 0, u 1⟩
        have hz : ‖z‖ = 1 := by
          rw [Complex.norm_eq_sqrt_sq_add_sq]
          simp [z, hsq]
        have hz_ne : z ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hz; norm_num at hz
        refine ⟨Complex.arg z, ?_⟩
        ext i
        fin_cases i
        · show (φ (Complex.arg z)) 0 = u 0
          simp only [φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
          rw [Complex.cos_arg hz_ne, hz]
          simp [z]
        · show (φ (Complex.arg z)) 1 = u 1
          simp only [φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
          rw [Complex.sin_arg, hz]
          simp [z]
        · show (φ (Complex.arg z)) 2 = u 2
          simp only [φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, hu2']
          simp
    rw [← himg]
    exact isConnected_univ.image φ hφ_cont.continuousOn
  let s : E3 → ℝ := fun u => inner ℝ (wp u) (wm u)
  have hs_pm : ∀ u ∈ Eq, s u = 1 ∨ s u = -1 := by
    intro u hu
    obtain ⟨e, he_norm, _, hQe⟩ := hQ_proj u hu.1
    have h1 : wp u = inner ℝ e (wp u) • e := by
      have := hwp_fix u hu.1 (le_of_eq hu.2.symm)
      rw [hQe] at this; exact this.symm
    have h2 : wm u = inner ℝ e (wm u) • e := by
      have hu_neg : 0 ≤ inner ℝ u (-e2) := by rw [inner_neg_right, hu.2, neg_zero]
      have := hwm_fix u hu.1 hu_neg
      rw [hQe] at this; exact this.symm
    have ha : |inner ℝ e (wp u)| = 1 := by
      have := hwp_norm u hu.1 (le_of_eq hu.2.symm)
      rw [h1, norm_smul, Real.norm_eq_abs, he_norm, mul_one] at this; exact this
    have hb : |inner ℝ e (wm u)| = 1 := by
      have hu_neg : 0 ≤ inner ℝ u (-e2) := by rw [inner_neg_right, hu.2, neg_zero]
      have := hwm_norm u hu.1 hu_neg
      rw [h2, norm_smul, Real.norm_eq_abs, he_norm, mul_one] at this; exact this
    have hs_eq : s u = inner ℝ e (wp u) * inner ℝ e (wm u) := by
      dsimp only [s]
      conv_lhs => rw [h1, h2]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he_norm]
      ring
    rw [hs_eq]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ha with ha1 | ha1 <;>
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hb with hb1 | hb1 <;>
    simp [ha1, hb1]
  have hs_cont : ContinuousOn s Eq :=
    (hwp_cont.mono fun u hu => ⟨hu.1, le_of_eq hu.2.symm⟩).inner
      (hwm_cont.mono fun u hu => ⟨hu.1, by rw [inner_neg_right, hu.2, neg_zero]⟩)
  have hs_const : (∀ u ∈ Eq, s u = 1) ∨ (∀ u ∈ Eq, s u = -1) := by
    have himg_conn := hEq_conn.image s hs_cont
    obtain ⟨u0, hu0⟩ := hEq_conn.nonempty
    rcases hs_pm u0 hu0 with h0 | h0
    · left
      intro u hu
      by_contra hne
      have hm1 : s u = -1 := (hs_pm u hu).resolve_left hne
      have h0mem : (0 : ℝ) ∈ s '' Eq :=
        himg_conn.isPreconnected.Icc_subset ⟨u, hu, rfl⟩ ⟨u0, hu0, rfl⟩
          ⟨by rw [hm1]; norm_num, by rw [h0]; norm_num⟩
      obtain ⟨w, hw, hsw⟩ := h0mem
      rcases hs_pm w hw with h1 | h1 <;> linarith
    · right
      intro u hu
      by_contra hne
      have hp1 : s u = 1 := (hs_pm u hu).resolve_right hne
      have h0mem : (0 : ℝ) ∈ s '' Eq :=
        himg_conn.isPreconnected.Icc_subset ⟨u0, hu0, rfl⟩ ⟨u, hu, rfl⟩
          ⟨by rw [h0]; norm_num, by rw [hp1]; norm_num⟩
      obtain ⟨w, hw, hsw⟩ := h0mem
      rcases hs_pm w hw with h1 | h1 <;> linarith
  obtain ⟨σ, hσ_abs, hagree⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∀ u ∈ Eq, wp u = σ • wm u := by
    rcases hs_const with hpos | hneg
    · refine ⟨1, by norm_num, fun u hu => ?_⟩
      rw [one_smul]
      have hsq : ‖wp u - wm u‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hwp_norm u hu.1 (le_of_eq hu.2.symm),
          hwm_norm u hu.1 (by rw [inner_neg_right, hu.2, neg_zero]),
          show inner ℝ (wp u) (wm u) = 1 from hpos u hu]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (wp u - wm u)]))
    · refine ⟨-1, by norm_num, fun u hu => ?_⟩
      rw [neg_one_smul]
      have hsq : ‖wp u + wm u‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hwp_norm u hu.1 (le_of_eq hu.2.symm),
          hwm_norm u hu.1 (by rw [inner_neg_right, hu.2, neg_zero]),
          show inner ℝ (wp u) (wm u) = -1 from hneg u hu]
        ring
      exact eq_neg_of_add_eq_zero_left
        (norm_eq_zero.mp (by nlinarith [norm_nonneg (wp u + wm u)]))
  let v : E3 → E3 := fun u => if 0 ≤ inner ℝ u e2 then wp u else σ • wm u
  have hv_Dp : Set.EqOn v wp Dp := fun u hu => by simp [v, hu.2]
  have hv_Dm : Set.EqOn v (fun u => σ • wm u) Dm := by
    intro u hu
    by_cases h0 : 0 ≤ inner ℝ u e2
    · have hle : inner ℝ u e2 ≤ 0 := by
        have := hu.2; rw [inner_neg_right] at this; linarith
      have heq : inner ℝ u e2 = 0 := le_antisymm hle h0
      simp only [v, h0, ite_true]
      exact hagree u ⟨hu.1, heq⟩
    · simp [v, h0]
  have hDp_closed : IsClosed Dp := by
    have hc : Continuous (fun u : E3 => inner ℝ u e2) := by
      have heq : (fun u : E3 => inner ℝ u e2) = ⇑(innerSL ℝ e2) :=
        funext fun u => (real_inner_comm u e2).symm
      rw [heq]
      exact (innerSL ℝ e2).continuous
    exact isCompact_S2.isClosed.inter (isClosed_le continuous_const hc)
  have hDm_closed : IsClosed Dm := by
    have hc : Continuous (fun u : E3 => inner ℝ u (-e2)) := by
      have heq : (fun u : E3 => inner ℝ u (-e2)) = ⇑(innerSL ℝ (-e2)) :=
        funext fun u => (real_inner_comm u (-e2)).symm
      rw [heq]
      exact (innerSL ℝ (-e2)).continuous
    exact isCompact_S2.isClosed.inter (isClosed_le continuous_const hc)
  have hS2_union : Dp ∪ Dm = S2 := by
    ext u
    simp only [Set.mem_union, Dp, Dm, Set.mem_ofPred_eq, inner_neg_right]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_total 0 (inner ℝ u e2) with h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, by linarith⟩
  have hv_cont : ContinuousOn v S2 := by
    rw [← hS2_union]
    exact ContinuousOn.union_of_isClosed (hwp_cont.congr hv_Dp)
      ((hwm_cont.const_smul σ).congr hv_Dm) hDp_closed hDm_closed
  have hv_orth : ∀ u ∈ S2, inner ℝ u (v u) = 0 := by
    intro u hu
    by_cases h0 : 0 ≤ inner ℝ u e2
    · simp only [v, h0, ite_true]
      rw [← hwp_fix u hu h0]
      exact hQ_orth u hu _
    · simp only [v, h0, ite_false, real_inner_smul_right]
      have hneg : 0 ≤ inner ℝ u (-e2) := by rw [inner_neg_right]; linarith
      rw [← hwm_fix u hu hneg, hQ_orth u hu _, mul_zero]
  have hv_norm : ∀ u ∈ S2, ‖v u‖ = 1 := by
    intro u hu
    by_cases h0 : 0 ≤ inner ℝ u e2
    · simp only [v, h0, ite_true]
      exact hwp_norm u hu h0
    · simp only [v, h0, ite_false, norm_smul, Real.norm_eq_abs, hσ_abs, one_mul]
      have hneg : 0 ≤ inner ℝ u (-e2) := by rw [inner_neg_right]; linarith
      exact hwm_norm u hu hneg
  exact hairy_ball_S2 v hv_cont hv_orth hv_norm

end M283568.LineField

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric
open scoped Bundle ContDiff Manifold

/-! ### Existence of an umbilic point -/

section Umbilic

/-- Coefficients of `w ⊗ w`, `w` the unit principal vector of the larger eigenvalue. -/
noncomputable def Mm (G b : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * (G⁻¹ i j + (Real.sqrt ((b.trace / 2) ^ 2 - b.det))⁻¹ *
    ((b * G⁻¹) i j - b.trace / 2 * G⁻¹ i j))

lemma Mm_eq {G b E : Matrix (Fin 2) (Fin 2) ℝ} {l l' : ℝ} (hl : l' < l)
    (hE : E.transpose * G * E = 1) (hb : b * E = E * Matrix.diagonal ![l, l']) :
    Real.sqrt ((b.trace / 2) ^ 2 - b.det) ≠ 0 ∧ ∀ i j, Mm G b i j = E i 0 * E j 0 := by
  have h1 : E * (E.transpose * G) = 1 := mul_eq_one_comm.1 hE
  have hG : G⁻¹ = E * E.transpose := Matrix.inv_eq_left_inv (by rw [Matrix.mul_assoc]; exact h1)
  have hb1 : b = E * Matrix.diagonal ![l, l'] * (E.transpose * G) := by
    rw [← hb, Matrix.mul_assoc, h1, Matrix.mul_one]
  have ht : b.trace = l + l' := by
    rw [hb1, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hE, Matrix.mul_one]
    simp [Matrix.trace_fin_two]
  have hd : b.det = l * l' := by
    have hdet : E.det * (E.transpose * G).det = 1 := by rw [← Matrix.det_mul, h1, Matrix.det_one]
    rw [hb1, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (l * l') * hdet
  have hs : Real.sqrt ((b.trace / 2) ^ 2 - b.det) = (l - l') / 2 := by
    rw [ht, hd, show ((l + l') / 2) ^ 2 - l * l' = ((l - l') / 2) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  have hne : (l - l') ≠ 0 := (sub_pos.2 hl).ne'
  refine ⟨by rw [hs]; exact div_ne_zero hne two_ne_zero, fun i j => ?_⟩
  have hbG : b * G⁻¹ = E * Matrix.diagonal ![l, l'] * E.transpose := by
    rw [hG, ← Matrix.mul_assoc, hb]
  unfold Mm
  rw [hs, hbG, hG, ht]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.diagonal_apply]
  simp
  field_simp
  ring

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {F N : S2 → E3} {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

lemma exists_principal (hsa : IsSelfAdjointEndom B) (q : S2) (hq : q ∉ umbilicSet B) :
    ∃ e e' : TangentSpace (𝓡 2) q, ∃ l l' : ℝ, (inner ℝ e e : ℝ) = 1 ∧ (inner ℝ e e' : ℝ) = 0 ∧
      (inner ℝ e' e' : ℝ) = 1 ∧ B q e = l • e ∧ B q e' = l' • e' ∧ l' < l := by
  have hfd : FiniteDimensional ℝ (TangentSpace (𝓡 2) q) := inferInstanceAs (FiniteDimensional ℝ E2)
  have hn : Module.finrank ℝ (TangentSpace (𝓡 2) q) = 2 := by
    change Module.finrank ℝ E2 = 2; simp
  have hT : (B q : TangentSpace (𝓡 2) q →ₗ[ℝ] TangentSpace (𝓡 2) q).IsSymmetric :=
    fun u v => hsa q u v
  let b := hT.eigenvectorBasis hn
  have hb : ∀ i, B q (b i) = (hT.eigenvalues hn i : ℝ) • b i := fun i =>
    hT.apply_eigenvectorBasis hn i
  have h1 : ∀ i, (inner ℝ (b i) (b i) : ℝ) = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; norm_num
  have h0 : ∀ i j, i ≠ j → (inner ℝ (b i) (b j) : ℝ) = 0 := fun i j h => b.orthonormal.2 h
  rcases lt_trichotomy (hT.eigenvalues hn 0) (hT.eigenvalues hn 1) with h | h | h
  · exact ⟨b 1, b 0, _, _, h1 1, h0 1 0 (by decide), h1 0, hb 1, hb 0, h⟩
  · exfalso
    apply hq
    refine ⟨hT.eigenvalues hn 0, ContinuousLinearMap.ext fun v => ?_⟩
    have hv := b.sum_repr v
    rw [Fin.sum_univ_two] at hv
    rw [← hv, map_add, map_smul, map_smul, hb, hb, ← h, smul_comm _ (hT.eigenvalues hn 0),
      smul_comm _ (hT.eigenvalues hn 0), ← smul_add]
    rfl
  · exact ⟨b 0, b 1, _, _, h1 0, h0 0 1 (by decide), h1 1, hb 0, hb 1, h⟩

omit [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] in
lemma dInv_expand (p : S2) (y : E2) (u : E2) :
    u = (dFwd p y u) 0 • dInv p y (basisVec2 0) + (dFwd p y u) 1 • dInv p y (basisVec2 1) := by
  conv_lhs => rw [← dInv_dFwd p y u, e2_expand (dFwd p y u), map_sum]
  simp only [map_smul, Fin.sum_univ_two]

lemma inner_coord (p : S2) (y : E2) (u v : TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y)) :
    (inner ℝ u v : ℝ) = ∑ i, ∑ j, (dFwd p y u) i * (dFwd p y v) j * metricInChart p y i j := by
  let X : Fin 2 → TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y) := fun i => dInv p y (basisVec2 i)
  have hu : u = (dFwd p y u) 0 • X 0 + (dFwd p y u) 1 • X 1 := dInv_expand p y u
  have hv : v = (dFwd p y v) 0 • X 0 + (dFwd p y v) 1 • X 1 := dInv_expand p y v
  have hm : ∀ i j, metricInChart p y i j = (inner ℝ (X i) (X j) : ℝ) := fun i j => rfl
  simp only [hm, Fin.sum_univ_two]
  conv_lhs => rw [hu, hv]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

omit [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] in
lemma endom_coord (p : S2) (y : E2) (u : E2) (k : Fin 2) :
    (dFwd p y ((B ((extChartAt (𝓡 2) p).symm y) : E2 →L[ℝ] E2) u)) k =
      ∑ j, endomInChart B p y k j * (dFwd p y u) j := by
  have key : ∀ L : E2 →L[ℝ] E2, (dFwd p y (L u)) k =
      ∑ j, (dFwd p y (L (dInv p y (basisVec2 j)))) k * (dFwd p y u) j := by
    intro L
    have hu := congrArg (fun z : E2 => (dFwd p y (L z)) k) (dInv_expand p y u)
    refine hu.trans ?_
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    ring
  exact key _

/-- A realisation of `(S², g)` has an umbilic point. -/
theorem Realizes.umbilic_nonempty (R : Realizes F N B) : (umbilicSet B).Nonempty := by
  by_contra hcon
  have hno : ∀ q, q ∉ umbilicSet B := fun q hq => hcon ⟨q, hq⟩
  choose e e' l l' h1 h2 h3 h4 h5 h6 using fun q => exists_principal R.selfAdjoint q (hno q)
  let w : S2 → E3 := fun q => dι q (e q)
  -- chart formula for `w ⊗ w`
  have hchart : ∀ p y, Real.sqrt (((endomInChart B p y).trace / 2) ^ 2 - (endomInChart B p y).det) ≠ 0 ∧
      ∀ i k : Fin 3, w ((extChartAt (𝓡 2) p).symm y) i * w ((extChartAt (𝓡 2) p).symm y) k =
        ∑ a, ∑ c, Mm (metricInChart p y) (endomInChart B p y) a c *
          (pd a (emb p) y i * pd c (emb p) y k) := by
    intro p y
    set q := (extChartAt (𝓡 2) p).symm y with hq
    let ε : E2 := dFwd p y (e q)
    let ε' : E2 := dFwd p y (e' q)
    let E : Matrix (Fin 2) (Fin 2) ℝ := !![ε 0, ε' 0; ε 1, ε' 1]
    have g1 := (inner_coord p y (e q) (e q)).symm.trans (h1 q)
    have g2 := (inner_coord p y (e q) (e' q)).symm.trans (h2 q)
    have g3 := (inner_coord p y (e' q) (e' q)).symm.trans (h3 q)
    have gs := (R.patch p).symm y 1 0
    simp only [Fin.sum_univ_two] at g1 g2 g3
    have b1 : ∀ k, ∑ j, endomInChart B p y k j * ε j = l q * ε k := by
      intro k
      rw [← endom_coord (B := B) p y (e q) k]
      have : (B q : E2 →L[ℝ] E2) (e q) = l q • (show E2 from e q) := h4 q
      exact (congrArg (fun z : E2 => (dFwd p y z) k) this).trans
        (congrArg (fun z : E2 => z k) ((dFwd p y).map_smul (l q) (show E2 from e q)))
    have b2 : ∀ k, ∑ j, endomInChart B p y k j * ε' j = l' q * ε' k := by
      intro k
      rw [← endom_coord (B := B) p y (e' q) k]
      have : (B q : E2 →L[ℝ] E2) (e' q) = l' q • (show E2 from e' q) := h5 q
      exact (congrArg (fun z : E2 => (dFwd p y z) k) this).trans
        (congrArg (fun z : E2 => z k) ((dFwd p y).map_smul (l' q) (show E2 from e' q)))
    simp only [Fin.sum_univ_two] at b1 b2
    have hE : E.transpose * metricInChart p y * E = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first
        | linear_combination g1
        | linear_combination g2
        | linear_combination g2 + (ε 0 * ε' 1 - ε 1 * ε' 0) * gs
        | linear_combination g2 - (ε 0 * ε' 1 - ε 1 * ε' 0) * gs
        | linear_combination g3
    have hbE : endomInChart B p y * E = E * Matrix.diagonal ![l q, l' q] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] <;>
        first
        | linear_combination b1 0
        | linear_combination b1 1
        | linear_combination b2 0
        | linear_combination b2 1
    obtain ⟨hs, hM⟩ := Mm_eq (h6 q) hE hbE
    refine ⟨hs, fun i k => ?_⟩
    have hw : w q = ε 0 • pd 0 (emb p) y + ε 1 • pd 1 (emb p) y := by
      rw [pd_emb, pd_emb]
      refine (congrArg (dι ((extChartAt (𝓡 2) p).symm y)) (dInv_expand p y (e q))).trans ?_
      rw [map_add, map_smul, map_smul]
    have e0 : E 0 0 = ε 0 := rfl
    have e1 : E 1 0 = ε 1 := rfl
    simp only [hM, hw, Fin.sum_univ_two, e0, e1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  -- continuity of the entries
  have hcont : ∀ i k : Fin 3, Continuous fun q => w q i * w q k := by
    intro i k
    refine continuous_iff_continuousAt.2 fun p => ?_
    have P := R.patch p
    have hbc : ∀ a c, Continuous fun y => endomInChart B p y a c := fun a c =>
      (P.b_contDiff a c).continuous
    have hGc : ∀ a c, Continuous fun y => (metricInChart p y)⁻¹ a c := fun a c =>
      (P.Ginv_contDiff a c).continuous
    have hpc : ∀ a (k : Fin 3), Continuous fun y => pd a (emb p) y k := fun a k =>
      (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).continuous.comp
        (pd_contDiff (emb_contDiff p) (m := ∞) (by simp) a).continuous
    have hsq : Continuous fun y => Real.sqrt (((endomInChart B p y).trace / 2) ^ 2 -
        (endomInChart B p y).det) := by
      simp only [Matrix.trace_fin_two, Matrix.det_fin_two]
      exact Real.continuous_sqrt.comp (((((hbc 0 0).add (hbc 1 1)).div_const 2).pow 2).sub
        (((hbc 0 0).mul (hbc 1 1)).sub ((hbc 0 1).mul (hbc 1 0))))
    have hMc : ∀ a c, Continuous fun y => Mm (metricInChart p y) (endomInChart B p y) a c := by
      intro a c
      unfold Mm
      refine continuous_const.mul ((hGc a c).add
        ((hsq.inv₀ fun y => (hchart p y).1).mul (Continuous.sub ?_ ?_)))
      · simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact ((hbc a 0).mul (hGc 0 c)).add ((hbc a 1).mul (hGc 1 c))
      · simp only [Matrix.trace_fin_two]
        exact (((hbc 0 0).add (hbc 1 1)).div_const 2).mul (hGc a c)
    have hin : Continuous fun y => w ((extChartAt (𝓡 2) p).symm y) i *
        w ((extChartAt (𝓡 2) p).symm y) k := by
      simp only [(hchart p _).2]
      exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun c _ =>
        (hMc a c).mul ((hpc a i).mul (hpc c k))
    have hloc : (fun q => w q i * w q k) =ᶠ[𝓝 p] (fun y => w ((extChartAt (𝓡 2) p).symm y) i *
        w ((extChartAt (𝓡 2) p).symm y) k) ∘ (extChartAt (𝓡 2) p) := by
      filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 2) p] with q hq
      simp only [Function.comp_apply]; rw [(extChartAt (𝓡 2) p).left_inv hq]
    exact (hin.continuousAt.comp (continuousAt_extChartAt p)).congr hloc.symm
  -- `w` never vanishes and is tangent
  have hw0 : ∀ q, w q ≠ 0 := by
    intro q h
    have h7 : (e q : E2) = 0 := (injective_iff_map_eq_zero (dι q)).1 (dι_injective q) _ h
    have h8 : e q = (0 : TangentSpace (𝓡 2) q) := h7
    have h9 := h1 q
    rw [h8, inner_zero_left] at h9
    exact zero_ne_one h9
  have htan : ∀ q : S2, (inner ℝ (q : E3) (w q) : ℝ) = 0 := by
    intro q
    have h : ∀ u : E2, (inner ℝ (((extChartAt (𝓡 2) q).symm (extChartAt (𝓡 2) q q) : S2) : E3)
        (dι ((extChartAt (𝓡 2) q).symm (extChartAt (𝓡 2) q q)) u) : ℝ) = 0 := by
      intro u
      have P := patch_round q
      set y := extChartAt (𝓡 2) q q
      have k0 := P.hNf y 0
      have k1 := P.hNf y 1
      rw [pd_emb] at k0 k1
      rw [dInv_expand q y u, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
      change _ * (inner ℝ (emb q y) _ : ℝ) + _ * (inner ℝ (emb q y) _ : ℝ) = 0
      rw [k0, k1]; ring
    rw [extChartAt_to_inv] at h
    exact h (e q)
  have hnc : Continuous fun q => ‖w q‖ ^ 2 := by
    have : (fun q => ‖w q‖ ^ 2) = fun q => w q 0 * w q 0 + w q 1 * w q 1 + w q 2 * w q 2 :=
      funext fun q => by rw [← real_inner_self_eq_norm_sq, in3]
    rw [this]; exact ((hcont 0 0).add (hcont 1 1)).add (hcont 2 2)
  let Ek : Fin 3 → Fin 3 → E3 →L[ℝ] E3 := fun i k =>
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).smulRight (basisVec3 i)
  let Qs : S2 → E3 →L[ℝ] E3 := fun q => ∑ i, ∑ k, ((‖w q‖ ^ 2)⁻¹ * (w q i * w q k)) • Ek i k
  have hQsc : Continuous Qs := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
    ((hnc.inv₀ fun q => pow_ne_zero 2 (norm_ne_zero_iff.2 (hw0 q))).mul (hcont i k)).smul continuous_const
  have hQs : ∀ q x, Qs q x = (inner ℝ (‖w q‖⁻¹ • w q) x : ℝ) • (‖w q‖⁻¹ • w q) := by
    intro q x
    have hEk : ∀ i k, Ek i k x = x k • basisVec3 i := fun _ _ => rfl
    simp only [Qs, _root_.sum_apply, _root_.smul_apply, hEk]
    rw [real_inner_smul_left, in3]
    ext m
    fin_cases m <;> simp [Fin.sum_univ_three, basisVec3] <;> ring
  classical
  let Q : E3 → E3 →L[ℝ] E3 := fun u => if h : u ∈ Metric.sphere (0 : E3) 1 then Qs ⟨u, h⟩ else 0
  refine LineField.line_field_lift_S2 Q ?_ ?_
  · rw [continuousOn_iff_continuous_restrict]
    have : (Metric.sphere (0 : E3) 1).restrict Q = Qs := funext fun u =>
      (dif_pos u.2 : (if h : (u : E3) ∈ Metric.sphere (0 : E3) 1 then Qs ⟨u, h⟩ else 0) = Qs ⟨u, u.2⟩)
    change Continuous ((Metric.sphere (0 : E3) 1).restrict Q)
    rw [this]; exact hQsc
  · intro u hu
    have hu' : u ∈ Metric.sphere (0 : E3) 1 := hu
    refine ⟨‖w ⟨u, hu'⟩‖⁻¹ • w ⟨u, hu'⟩, ?_, ?_, fun x => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw0 _))]
    · rw [real_inner_smul_right, htan ⟨u, hu'⟩, mul_zero]
    · have : Q u = Qs ⟨u, hu'⟩ := dif_pos hu'
      rw [this, hQs]

end Umbilic
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric
open scoped Bundle ContDiff Manifold

/-! ### The umbilic defect: chart independence, continuity and zero set -/

section Defect
variable {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

/-- Trace and determinant of the chart matrix are those of the endomorphism. -/
lemma chart_tr_det (p : S2) (y : E2) (L : E2 →L[ℝ] E2)
    (hL : L = (B ((extChartAt (𝓡 2) p).symm y) : E2 →L[ℝ] E2)) :
    (endomInChart B p y).trace = LinearMap.trace ℝ E2 (L : E2 →ₗ[ℝ] E2) ∧
      (endomInChart B p y).det = LinearMap.det (L : E2 →ₗ[ℝ] E2) := by
  let bs := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let f : E2 →ₗ[ℝ] E2 := (dFwd p y : E2 →ₗ[ℝ] E2)
  let g : E2 →ₗ[ℝ] E2 := (dInv p y : E2 →ₗ[ℝ] E2)
  let l : E2 →ₗ[ℝ] E2 := (L : E2 →ₗ[ℝ] E2)
  have hgf : g * f = 1 := LinearMap.ext fun v => dInv_dFwd p y v
  have hM : endomInChart B p y = LinearMap.toMatrix bs bs (f * (l * g)) := by
    ext k j
    rw [LinearMap.toMatrix_apply, endom_apply]
    have hb : bs j = basisVec2 j := by simp [bs, basisVec2]
    rw [hb]
    simp only [f, g, l, hL]
    rfl
  constructor
  · rw [hM, ← LinearMap.trace_eq_matrix_trace, LinearMap.trace_mul_comm, mul_assoc, hgf, mul_one]
  · have h1 : LinearMap.det g * LinearMap.det f = 1 := by rw [← map_mul, hgf, map_one]
    rw [hM, LinearMap.det_toMatrix, map_mul, map_mul]
    change LinearMap.det f * (LinearMap.det l * LinearMap.det g) = LinearMap.det l
    linear_combination (LinearMap.det l) * h1

/-- `B q` as an endomorphism of the model space. -/
noncomputable def Lq (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (q : S2) :
    E2 →L[ℝ] E2 := B q

lemma defect_chart (p : S2) (y : E2) : umbilicDefect B ((extChartAt (𝓡 2) p).symm y) =
    Real.sqrt (((endomInChart B p y).trace ^ 2 - 4 * (endomInChart B p y).det) / 2) := by
  set q := (extChartAt (𝓡 2) p).symm y with hq
  obtain ⟨a1, a2⟩ := chart_tr_det (B := B) p y (Lq B q) rfl
  have key : ∀ q' : S2, q' = q → Lq B q' = Lq B q := by rintro _ rfl; rfl
  obtain ⟨b1, b2⟩ := chart_tr_det (B := B) q (extChartAt (𝓡 2) q q)
    (Lq B ((extChartAt (𝓡 2) q).symm (extChartAt (𝓡 2) q q))) rfl
  have k := key _ (extChartAt_to_inv (I := 𝓡 2) q)
  unfold umbilicDefect
  simp only
  rw [a1, a2, b1, b2, k]

lemma defect_continuous (hB : ∀ p k j, Continuous fun y => endomInChart B p y k j) :
    Continuous (umbilicDefect B) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hin : Continuous fun y => umbilicDefect B ((extChartAt (𝓡 2) p).symm y) := by
    simp only [defect_chart, Matrix.trace_fin_two, Matrix.det_fin_two]
    exact Real.continuous_sqrt.comp ((((((hB p 0 0).add (hB p 1 1)).pow 2).sub
      (continuous_const.mul (((hB p 0 0).mul (hB p 1 1)).sub ((hB p 0 1).mul (hB p 1 0)))))).div_const 2)
  have hloc : umbilicDefect B =ᶠ[𝓝 p]
      (fun y => umbilicDefect B ((extChartAt (𝓡 2) p).symm y)) ∘ (extChartAt (𝓡 2) p) := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 2) p] with q hq
    simp only [Function.comp_apply]; rw [(extChartAt (𝓡 2) p).left_inv hq]
  exact (hin.continuousAt.comp (continuousAt_extChartAt p)).congr hloc.symm

/-- Umbilic points are zeros of the defect. -/
lemma defect_of_umbilic {q : S2} (hq : q ∈ umbilicSet B) : umbilicDefect B q = 0 := by
  obtain ⟨c, hc⟩ := hq
  have h : endomInChart B q (extChartAt (𝓡 2) q q) = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h1 : ∀ q' : S2, q' = q → ∀ v : E2, (B q' : E2 →L[ℝ] E2) v = c • v := by
      rintro _ rfl v
      exact DFunLike.congr_fun hc v
    ext k j
    rw [endom_apply]
    have h2 := h1 _ (extChartAt_to_inv (I := 𝓡 2) q) (dInv q (extChartAt (𝓡 2) q q) (basisVec2 j))
    refine (congrArg (fun z : E2 => (dFwd q (extChartAt (𝓡 2) q q) z) k) h2).trans ?_
    simp only [map_smul, dFwd_dInv]
    simp [basisVec2, Matrix.one_apply, Pi.single_apply]
  unfold umbilicDefect
  simp only [h]
  rw [Real.sqrt_eq_zero']
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  nlinarith

end Defect
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric
open scoped Bundle ContDiff Manifold

section DefectZero
variable {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

/-- Eigenvalues are roots of the characteristic polynomial of the chart matrix. -/
lemma eig_char (p : S2) (y : E2) (u : E2) (c : ℝ) (hu : u ≠ 0)
    (h : Lq B ((extChartAt (𝓡 2) p).symm y) u = c • u) :
    c ^ 2 - (endomInChart B p y).trace * c + (endomInChart B p y).det = 0 := by
  have h1 : ∀ k, ∑ j, endomInChart B p y k j * (dFwd p y u) j = c * (dFwd p y u) k := by
    intro k
    rw [← endom_coord (B := B) p y u k]
    exact (congrArg (fun z : E2 => (dFwd p y z) k) h).trans
      (congrArg (fun z : E2 => z k) ((dFwd p y).map_smul c u))
  have h2 : dFwd p y u ≠ 0 := fun h0 => hu (by rw [← dInv_dFwd p y u, h0, map_zero])
  have a0 := h1 0
  have a1 := h1 1
  simp only [Fin.sum_univ_two] at a0 a1
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  set M := endomInChart B p y
  set x := dFwd p y u
  have b0 : (c ^ 2 - (M 0 0 + M 1 1) * c + (M 0 0 * M 1 1 - M 0 1 * M 1 0)) * x 0 = 0 := by
    linear_combination (M 1 1 - c) * a0 - M 0 1 * a1
  have b1 : (c ^ 2 - (M 0 0 + M 1 1) * c + (M 0 0 * M 1 1 - M 0 1 * M 1 0)) * x 1 = 0 := by
    linear_combination (M 0 0 - c) * a1 - M 1 0 * a0
  by_contra hne
  apply h2
  ext k
  fin_cases k
  · exact (mul_eq_zero.1 b0).resolve_left hne
  · exact (mul_eq_zero.1 b1).resolve_left hne

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]

/-- For a self-adjoint field, zeros of the defect are umbilic. -/
lemma umbilic_of_defect (hsa : IsSelfAdjointEndom B) {q : S2} (h : umbilicDefect B q = 0) :
    q ∈ umbilicSet B := by
  by_contra hq
  obtain ⟨e, e', l, l', h1, h2, h3, h4, h5, h6⟩ := exists_principal hsa q hq
  have hne : ∀ v : TangentSpace (𝓡 2) q, (inner ℝ v v : ℝ) = 1 → v ≠ 0 := by
    intro v hv h0
    rw [h0, inner_zero_left] at hv; exact zero_ne_one hv
  have c1 := eig_char (B := B) q (extChartAt (𝓡 2) q q) e l (hne e h1)
    (by rw [extChartAt_to_inv]; exact h4)
  have c2 := eig_char (B := B) q (extChartAt (𝓡 2) q q) e' l' (hne e' h3)
    (by rw [extChartAt_to_inv]; exact h5)
  unfold umbilicDefect at h
  simp only at h
  rw [Real.sqrt_eq_zero'] at h
  set t := (endomInChart B q (extChartAt (𝓡 2) q q)).trace
  set d := (endomInChart B q (extChartAt (𝓡 2) q q)).det
  have k1 : (2 * l - t) ^ 2 = t ^ 2 - 4 * d := by linear_combination 4 * c1
  have k2 : (2 * l' - t) ^ 2 = t ^ 2 - 4 * d := by linear_combination 4 * c2
  have m1 : 2 * l - t = 0 := by
    have : (2 * l - t) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have m2 : 2 * l' - t = 0 := by
    have : (2 * l' - t) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  linarith

theorem Realizes.defect {F N : S2 → E3} (R : Realizes F N B) :
    Continuous (umbilicDefect B) ∧ ∀ x, x ∈ umbilicSet B ↔ umbilicDefect B x = 0 :=
  ⟨defect_continuous fun p k j => ((R.patch p).b_contDiff k j).continuous,
    fun _ => ⟨defect_of_umbilic, umbilic_of_defect R.selfAdjoint⟩⟩

end DefectZero
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold

section Residual
variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]

/-- The chart metric is a nonnegative quadratic form. -/
lemma metric_quad_nonneg (p : S2) (y : E2) (s t : ℝ) :
    0 ≤ s * s * metricInChart p y 0 0 + s * t * metricInChart p y 0 1 +
      (t * s * metricInChart p y 1 0 + t * t * metricInChart p y 1 1) := by
  let X : Fin 2 → TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y) := fun i => dInv p y (basisVec2 i)
  have hm : ∀ i j, metricInChart p y i j = (inner ℝ (X i) (X j) : ℝ) := fun i j => rfl
  have h : 0 ≤ (inner ℝ (s • X 0 + t • X 1) (s • X 0 + t • X 1) : ℝ) := real_inner_self_nonneg
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at h
  simp only [hm]
  linarith

lemma codazziNormSq_nonneg (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) : 0 ≤ codazziNormSq B p := by
  set y := extChartAt (𝓡 2) p p with hy
  have hanti : ∀ a i j, codazziInChart B p a i j y = -codazziInChart B p a j i y := by
    intro a i j; unfold codazziInChart; ring
  have h00 : ∀ a, codazziInChart B p a 0 0 y = 0 := fun a => by have := hanti a 0 0; linarith
  have h11 : ∀ a, codazziInChart B p a 1 1 y = 0 := fun a => by have := hanti a 1 1; linarith
  have hinv : 0 < (invMetricInChart p y).det := by
    unfold invMetricInChart
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.2 (metric_det_pos p y)
  have hq := metric_quad_nonneg p y (codazziInChart B p 0 0 1 y) (codazziInChart B p 1 0 1 y)
  have key : codazziNormSq B p = 2 * (invMetricInChart p y).det *
      (codazziInChart B p 0 0 1 y * codazziInChart B p 0 0 1 y * metricInChart p y 0 0 +
        codazziInChart B p 0 0 1 y * codazziInChart B p 1 0 1 y * metricInChart p y 0 1 +
      (codazziInChart B p 1 0 1 y * codazziInChart B p 0 0 1 y * metricInChart p y 1 0 +
        codazziInChart B p 1 0 1 y * codazziInChart B p 1 0 1 y * metricInChart p y 1 1)) := by
    unfold codazziNormSq
    simp only [← hy, Fin.sum_univ_two, h00, h11, hanti _ 1 0, Matrix.det_fin_two]
    ring
  rw [key]
  positivity

lemma residual_nonneg (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) : 0 ≤ residualObj A := by
  unfold residualObj
  refine integral_nonneg fun p => mul_nonneg ?_ (Real.sqrt_nonneg _)
  refine add_nonneg (add_nonneg (sq_nonneg _) (codazziNormSq_nonneg _ p)) ?_
  unfold negPartNormSq
  positivity

end Residual
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric
open scoped Bundle ContDiff Manifold

/-! ### Assembly: `main` up to residual positivity, uniqueness and uniform convergence -/

section Assembly
variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]

/-- The conclusion of `main` for one embedding, reduced to the three analytic inputs that remain. -/
theorem main_of {K : Set E3} {F : S2 → E3} (h : IsSmoothConvexEmbedding K F)
    (hres : ∀ A, 0 ≤ residualObj A)
    (huniq : ∀ (N : S2 → E3) (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p),
      Realizes F N B → IsOutwardUnitNormal K F N → IsPosSemidefEndom B →
      ∀ B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p,
        IsIntrinsicShapeOperator B' → B' = B)
    (hconv : ∀ B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p,
      IsExtrinsicShapeOperator K F B → IsIntrinsicShapeOperator B →
      ∀ A : ℕ → Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ), (∀ n, IsApproxMinimizer n (A n)) →
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : S2, ‖polyShapeOp (A n) p - B p‖ < ε) ∧
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : S2,
          |umbilicDefect (polyShapeOp (A n)) p - umbilicDefect B p| < ε)) :
    ∃ B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p,
      IsExtrinsicShapeOperator K F B ∧ IsIntrinsicShapeOperator B ∧
      (∀ B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p,
        IsIntrinsicShapeOperator B' → B' = B) ∧
      (umbilicSet B).Nonempty ∧
      (∀ n : ℕ, ∃ A₀ : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ), IsApproxMinimizer n A₀) ∧
      (∀ A : ℕ → Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ),
        (∀ n : ℕ, IsApproxMinimizer n (A n)) →
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : S2,
          ‖polyShapeOp (A n) p - B p‖ < ε) ∧
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : S2,
          |umbilicDefect (polyShapeOp (A n)) p - umbilicDefect B p| < ε) ∧
        (∀ x : ℕ → S2,
          (∀ n : ℕ, umbilicDefect (polyShapeOp (A n)) (x n) ≤
            sInf (Set.range (umbilicDefect (polyShapeOp (A n)))) + (n + 1 : ℝ)⁻¹) →
          Filter.Tendsto (fun n => Metric.infDist (x n) (umbilicSet B)) Filter.atTop (nhds 0)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          umbilicSet B ⊆ {p : S2 | umbilicDefect (polyShapeOp (A n)) p ≤ ε} ∧
          {p : S2 | umbilicDefect (polyShapeOp (A n)) p ≤ ε} ⊆
            {p : S2 | umbilicDefect B p ≤ 2 * ε})) := by
  obtain ⟨N, B, hN, -, R, hE, hI⟩ := exists_extrinsic_intrinsic h
  obtain ⟨hc, hz⟩ := R.defect
  refine ⟨B, hE, hI, huniq N B R hN hI.2.2.1, R.umbilic_nonempty, exists_approxMinimizer hres, fun A hA => ?_⟩
  obtain ⟨h1, h2⟩ := hconv B hE hI A hA
  exact ⟨h1, h2, fun x hx => tendsto_infDist_zeroSet hc (fun _ => Real.sqrt_nonneg _) hz
    R.umbilic_nonempty (fun _ _ => Real.sqrt_nonneg _) h2 x hx, fun ε hε => sublevel_bracket hz h2 ε hε⟩

end Assembly
end M283568

-- Source: https://github.com/LeanPool/lean-pool/blob/HEAD/LeanPool/NavierStokesAndEuler/NavierStokes/TangentODE.lean
namespace NavierStokes.TangentODE

noncomputable section

open Filter Function Set Metric intervalIntegral MeasureTheory
open scoped Topology NNReal ENNReal Nat Interval InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E]

/-- Continuous vector field, globally Lipschitz in its state variable,
on a prescribed compact time interval. -/
structure IntervalSystem (E : Type*) [NormedAddCommGroup E] where
  /-- Left of `IntervalSystem`, of type `ℝ`. -/
  left : ℝ
  /-- Right of `IntervalSystem`, of type `ℝ`. -/
  right : ℝ
  ordered : left ≤ right
  /-- Initial of `IntervalSystem`, of type `E`. -/
  initial : E
  /-- Underlying field of `IntervalSystem`, of type `ℝ → E → E`. -/
  field : ℝ → E → E
  /-- Lip of `IntervalSystem`, of type `ℝ≥0`. -/
  lip : ℝ≥0
  lipschitz : ∀ t ∈ Icc left right, LipschitzWith lip (field t)
  continuous : Continuous (fun p : Icc left right × E => field p.1 p.2)

namespace IntervalSystem

variable (v : IntervalSystem E)

/-- Proj, given by `projIcc v.left v.right v.ordered`. -/
def proj : ℝ → Icc v.left v.right := projIcc v.left v.right v.ordered

theorem proj_of_mem {t : ℝ} (ht : t ∈ Icc v.left v.right) :
    (v.proj t : ℝ) = t := by simp only [proj, projIcc_of_mem v.ordered ht]

theorem proj_coe (t : Icc v.left v.right) : v.proj t = t := projIcc_val _ _

theorem continuous_proj : Continuous v.proj := continuous_projIcc

/-- Compose field, given by `v.field (v.proj t) (f (v.proj t))`. -/
def composeField (f : C(Icc v.left v.right, E)) (t : ℝ) : E :=
  v.field (v.proj t) (f (v.proj t))

theorem continuous_composeField (f : C(Icc v.left v.right, E)) :
    Continuous (v.composeField f) :=
  v.continuous.comp (v.continuous_proj.prodMk (f.continuous.comp v.continuous_proj))

theorem integrable_composeField (f : C(Icc v.left v.right, E)) (a b : ℝ) :
    IntervalIntegrable (v.composeField f) volume a b :=
  (v.continuous_composeField f).intervalIntegrable _ _

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- Integral curve, given by `v.initial + ∫ s in v.left..t, v.composeField f s`. -/
def integralCurve (f : C(Icc v.left v.right, E)) (t : ℝ) : E :=
  v.initial + ∫ s in v.left..t, v.composeField f s

theorem hasDerivAt_integralCurve (f : C(Icc v.left v.right, E)) (t : ℝ) :
    HasDerivAt (v.integralCurve f) (v.composeField f t) t :=
  (integral_hasDerivAt_right (v.integrable_composeField f _ _)
    ((v.continuous_composeField f).stronglyMeasurableAtFilter _ _)
    (v.continuous_composeField f).continuousAt).const_add v.initial

/-- Next as an element of `C(Icc v.left v.right, E)`. -/
def next (f : C(Icc v.left v.right, E)) : C(Icc v.left v.right, E) :=
  ⟨fun t => v.integralCurve f t,
    (continuous_iff_continuousAt.mpr (fun t =>
      (v.hasDerivAt_integralCurve f t).continuousAt)).comp continuous_subtype_val⟩

theorem next_apply (f : C(Icc v.left v.right, E)) (t : Icc v.left v.right) :
    v.next f t = v.initial + ∫ s in v.left..t, v.composeField f s := rfl

theorem dist_next_apply_le_of_le {f g : C(Icc v.left v.right, E)} {n : ℕ} {d : ℝ}
    (h : ∀ t, dist (f t) (g t) ≤ (v.lip * |t.1 - v.left|) ^ n / n ! * d)
    (t : Icc v.left v.right) :
    dist (v.next f t) (v.next g t) ≤
      (v.lip * |t.1 - v.left|) ^ (n + 1) / (n + 1)! * d := by
  simp only [dist_eq_norm, next_apply, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub (v.integrable_composeField f _ _)
      (v.integrable_composeField g _ _),
    norm_integral_eq_norm_integral_uIoc] at *
  calc
    ‖∫ s in Ι v.left t, v.composeField f s - v.composeField g s‖ ≤
        ∫ s in Ι v.left t, v.lip * ((v.lip * |s - v.left|) ^ n / n ! * d) := by
      refine norm_integral_le_of_norm_le (Continuous.integrableOn_uIoc (by fun_prop)) ?_
      refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_
      have hs' : s ∈ Icc v.left v.right :=
        uIcc_subset_Icc ⟨le_rfl, v.ordered⟩ t.2 (Ioc_subset_Icc_self hs)
      have hh := h (v.proj s)
      rw [v.proj_of_mem hs'] at hh
      exact ((v.lipschitz (v.proj s) (v.proj s).2).norm_sub_le _ _).trans
        (mul_le_mul_of_nonneg_left hh v.lip.2)
    _ = (v.lip * |t.1 - v.left|) ^ (n + 1) / (n + 1)! * d := by
      simp_rw [mul_pow, div_eq_mul_inv, mul_assoc, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_mul_const, integral_pow_abs_sub_uIoc, div_eq_mul_inv,
        pow_succ' (v.lip : ℝ), Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
        mul_inv, mul_assoc]

theorem dist_iterate_next_apply_le (f g : C(Icc v.left v.right, E))
    (n : ℕ) (t : Icc v.left v.right) :
    dist (v.next^[n] f t) (v.next^[n] g t) ≤
      (v.lip * |t.1 - v.left|) ^ n / n ! * dist f g := by
  induction n generalizing t with
  | zero =>
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    exact ContinuousMap.dist_apply_le_dist t
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact v.dist_next_apply_le_of_le ih t

theorem dist_iterate_next_le (f g : C(Icc v.left v.right, E)) (n : ℕ) :
    dist (v.next^[n] f) (v.next^[n] g) ≤
      (v.lip * (v.right - v.left)) ^ n / n ! * dist f g := by
  have : Nonempty (Icc v.left v.right) := ⟨⟨v.left, le_rfl, v.ordered⟩⟩
  refine ContinuousMap.dist_le_iff_of_nonempty.mpr fun t =>
    (v.dist_iterate_next_apply_le f g n t).trans ?_
  have ht : |t.1 - v.left| ≤ v.right - v.left := by
    rw [abs_of_nonneg (sub_nonneg.mpr t.2.1)]
    exact sub_le_sub_right t.2.2 _
  gcongr

theorem exists_contracting_iterate :
    ∃ (N : ℕ) (K : ℝ≥0), ContractingWith K v.next^[N] := by
  obtain ⟨N, hN⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop
    (v.lip * (v.right - v.left))).eventually (gt_mem_nhds zero_lt_one)).exists
  have hnonneg : 0 ≤ (v.lip * (v.right - v.left)) ^ N / N ! :=
    div_nonneg (pow_nonneg (mul_nonneg v.lip.2 (sub_nonneg.mpr v.ordered)) _)
      (Nat.cast_nonneg _)
  exact ⟨N, ⟨_, hnonneg⟩, hN, LipschitzWith.of_dist_le_mul fun f g =>
    v.dist_iterate_next_le f g N⟩

theorem exists_fixed : ∃ f : C(Icc v.left v.right, E), v.next f = f := by
  obtain ⟨N, K, hK⟩ := v.exists_contracting_iterate
  exact ⟨_, hK.isFixedPt_fixedPoint_iterate⟩

/-- Finite-interval existence with no smallness condition on interval length or
Lipschitz constant. The resulting extension is differentiable at the endpoints too. -/
theorem exists_solution :
    ∃ u : ℝ → E, u v.left = v.initial ∧
      ∀ t ∈ Icc v.left v.right, HasDerivAt u (v.field t (u t)) t := by
  obtain ⟨f, hf⟩ := v.exists_fixed
  refine ⟨v.integralCurve f, by simp [integralCurve], fun t ht => ?_⟩
  have hval : v.integralCurve f t = f (v.proj t) := by
    have hh := congrArg (fun g : C(Icc v.left v.right, E) => g (v.proj t)) hf
    simpa only [next, ContinuousMap.coe_mk, v.proj_of_mem ht] using hh
  have hd := v.hasDerivAt_integralCurve f t
  simpa only [composeField, v.proj_of_mem ht, hval] using hd

end IntervalSystem

variable [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- A continuous operator coefficient on a compact interval has a common
global Lipschitz bound, including an arbitrary additive forcing. -/
theorem linear_uniform_lipschitz {a b : ℝ} (hab : a ≤ b)
    (A : ℝ → E →L[ℝ] E) (g : ℝ → E) (hA : ContinuousOn A (Icc a b)) :
    ∃ L : ℝ≥0, ∀ t ∈ Icc a b, LipschitzWith L (fun x => A t x + g t) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hC0 : 0 ≤ C := (norm_nonneg (A a)).trans (hC a ⟨le_rfl, hab⟩)
  refine ⟨⟨C, hC0⟩, fun t ht => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_add_right]
  exact ((A t).lipschitz.dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right (hC t ht) dist_nonneg)

/-- Actual existence for a continuous-coefficient inhomogeneous linear ODE
on any finite closed interval. -/
theorem exists_linear_solution {a b : ℝ} (hab : a ≤ b)
    (A : ℝ → E →L[ℝ] E) (g : ℝ → E)
    (hA : ContinuousOn A (Icc a b)) (hg : ContinuousOn g (Icc a b)) (x₀ : E) :
    ∃ u : ℝ → E, u a = x₀ ∧
      ∀ t ∈ Icc a b, HasDerivAt u (A t (u t) + g t) t := by
  obtain ⟨L, hL⟩ := linear_uniform_lipschitz hab A g hA
  let v : IntervalSystem E := {
    left := a
    right := b
    ordered := hab
    initial := x₀
    field := fun t x => A t x + g t
    lip := L
    lipschitz := hL
    continuous := by
      have hcA : Continuous (fun t : Icc a b => A t) := hA.domRestrict
      have hcg : Continuous (fun t : Icc a b => g t) := hg.domRestrict
      exact ((hcA.comp continuous_fst).clm_apply continuous_snd).add
        (hcg.comp continuous_fst) }
  exact v.exists_solution

end

end NavierStokes.TangentODE

namespace M283568
open Filter Topology Set
open scoped ContDiff NNReal

/-! ### Frobenius for flat linear systems `dR = R · A` on a normed space (rays and Grönwall) -/

section Frobenius
variable {E 𝔸 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- Error of the first order variation of the ray equation. -/
noncomputable def frQ (A : E → E →L[ℝ] 𝔸) (y : E) (t : ℝ) (h : E) : 𝔸 :=
  A (t • y) y + t • (A (t • y) y * A (t • y) h) + A (t • y) h + t • (fderiv ℝ A (t • y) y h)
    - (1 + t • A (t • y) h) * A (t • (y + h)) (y + h)

noncomputable def frL (A : E → E →L[ℝ] 𝔸) (y : E) (t : ℝ) (x : E) : E →L[ℝ] 𝔸 :=
  t • (ContinuousLinearMap.mul ℝ 𝔸 (A (t • y) y)).comp (A (t • y)) + A (t • y)
    + t • fderiv ℝ A (t • y) y
    - (t • ((ContinuousLinearMap.mul ℝ 𝔸).flip (A (t • (y + x)) (y + x))).comp (A (t • y))
      + (ContinuousLinearMap.mul ℝ 𝔸 (1 + t • A (t • y) x)).comp
          (t • (ContinuousLinearMap.apply ℝ 𝔸 (y + x)).comp (fderiv ℝ A (t • (y + x)))
            + A (t • (y + x))))

lemma frQ_hasFDerivAt {A : E → E →L[ℝ] 𝔸} (hA : ContDiff ℝ 1 A) (y : E) (t : ℝ) (x : E) :
    HasFDerivAt (frQ A y t) (frL A y t x) x := by
  have hd : HasFDerivAt A (fderiv ℝ A (t • (y + x))) (t • (y + x)) :=
    (hA.differentiable one_ne_zero _).hasFDerivAt
  have h1 : HasFDerivAt (fun h : E => t • (y + h)) (t • ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id x).const_add y).const_smul t
  have h2 : HasFDerivAt (fun h : E => y + h) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_add y
  have h3 := (hd.comp x h1).clm_apply h2
  have ha : HasFDerivAt (fun h : E => A (t • y) h) (A (t • y)) x := (A (t • y)).hasFDerivAt
  have h4 := ((ha.const_smul t).const_add (1 : 𝔸)).mul' h3
  have h5 := ((((ha.const_mul (A (t • y) y)).const_smul t).const_add (A (t • y) y)).add ha).add
    ((fderiv ℝ A (t • y) y).hasFDerivAt.const_smul t)
  refine (h5.sub h4).congr_fderiv ?_
  ext k
  simp [frL, add_mul, mul_add, smul_add, smul_mul_assoc]
  abel

lemma frL_zero {A : E → E →L[ℝ] 𝔸} (flat : ∀ z u v, fderiv ℝ A z u v + A z u * A z v =
    fderiv ℝ A z v u + A z v * A z u) (y : E) (t : ℝ) : frL A y t 0 = 0 := by
  ext k
  have h := congrArg (fun w => t • w) (flat (t • y) y k)
  simp only [smul_add] at h
  simp only [frL, add_zero, map_zero, smul_zero]
  simp
  rw [← sub_eq_zero] at h
  exact Eq.trans (by abel) h

lemma frL_continuous {A : E → E →L[ℝ] 𝔸} (hA : ContDiff ℝ 1 A) (y : E) :
    Continuous (fun p : ℝ × E => frL A y p.1 p.2) := by
  have hc : Continuous A := hA.continuous
  have hf : Continuous (fderiv ℝ A) := hA.continuous_fderiv one_ne_zero
  unfold frL
  fun_prop

/-- Compactness of `[0,1]`: a condition open near `[0,1] × {0}` holds for all small `h`. -/
lemma tube01 {U : Set (ℝ × E)} (hU : IsOpen U) (h : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : E)) ∈ U) :
    ∃ δ > 0, ∀ x : E, ‖x‖ < δ → ∀ t ∈ Icc (0 : ℝ) 1, (t, x) ∈ U := by
  have := isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun (x : E) (t : ℝ) => (t, x) ∈ U) (x₀ := (0 : E)) (K := Icc (0 : ℝ) 1)
    (fun t ht => (continuous_snd.prodMk continuous_fst).continuousAt.eventually
      (hU.mem_nhds (h t ht)))
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp this
  exact ⟨δ, hδ, fun x hx => H (by simpa using hx)⟩

lemma frQ_bound {A : E → E →L[ℝ] 𝔸} (hA : ContDiff ℝ 1 A)
    (flat : ∀ z u v, fderiv ℝ A z u v + A z u * A z v = fderiv ℝ A z v u + A z v * A z u)
    (y : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : E, ‖h‖ < δ → ∀ t ∈ Icc (0 : ℝ) 1, ‖frQ A y t h‖ ≤ ε * ‖h‖ := by
  obtain ⟨δ, hδ, H⟩ := tube01 (U := {p : ℝ × E | ‖frL A y p.1 p.2‖ < ε})
    (isOpen_lt (frL_continuous hA y).norm continuous_const)
    (fun t _ => by simpa [frL_zero flat] using hε)
  refine ⟨δ, hδ, fun h hh t ht => ?_⟩
  have h0 : frQ A y t 0 = 0 := by simp [frQ]
  have := (convex_ball (0 : E) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := frQ A y t) (f' := frL A y t) (C := ε) (x := 0) (y := h)
    (fun x _ => (frQ_hasFDerivAt hA y t x).hasFDerivWithinAt)
    (fun x hx => (H x (by simpa using hx) t ht).le) (by simpa using hδ) (by simpa using hh)
  simpa [h0] using this

theorem exists_flat [CompleteSpace 𝔸] {A : E → E →L[ℝ] 𝔸} (hA : ContDiff ℝ 1 A)
    (flat : ∀ z u v, fderiv ℝ A z u v + A z u * A z v = fderiv ℝ A z v u + A z v * A z u)
    (R₀ : 𝔸) : ∃ R : E → 𝔸, R 0 = R₀ ∧
      ∀ y, HasFDerivAt R ((ContinuousLinearMap.mul ℝ 𝔸 (R y)).comp (A y)) y := by
  have hc : Continuous A := hA.continuous
  have key : ∀ y : E, ∃ u : ℝ → 𝔸, u 0 = R₀ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (u t * A (t • y) y) t := by
    intro y
    obtain ⟨u, h0, hu⟩ := NavierStokes.TangentODE.exists_linear_solution zero_le_one
      (fun t => (ContinuousLinearMap.mul ℝ 𝔸).flip (A (t • y) y)) (fun _ => (0 : 𝔸))
      (by fun_prop) (by fun_prop) R₀
    exact ⟨u, h0, fun t ht => by simpa using hu t ht⟩
  choose ρ hρ0 hρ using key
  refine ⟨fun y => ρ y 1, ?_, fun y => ?_⟩
  · -- at the origin the ray equation is constant
    have hcst := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ρ 0) (f' := fun t => ρ 0 t * A (t • (0 : E)) 0) (C := 0) (x := 0) (y := 1)
      (fun t ht => (hρ 0 t ht).hasDerivWithinAt) (fun t _ => by simp) (by simp) (by simp)
    have h1 : ρ 0 1 - ρ 0 0 = 0 := by simpa using hcst
    show ρ 0 1 = R₀
    rw [← hρ0 0]; exact sub_eq_zero.mp h1
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro η hη
  have hρc : ContinuousOn (ρ y) (Icc 0 1) := fun t ht => (hρ y t ht).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hρc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hcA : Continuous (fun p : ℝ × E => ‖A (p.1 • (y + p.2)) (y + p.2)‖) := by fun_prop
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t : ℝ => ‖A (t • y) y‖) (s := Icc (0 : ℝ) 1) (by fun_prop)
  have hK₀0 : 0 ≤ K₀ := (norm_nonneg _).trans (hK₀ 0 (by simp))
  set K : ℝ≥0 := ⟨K₀ + 1, by positivity⟩ with hK
  have hKv : (K : ℝ) = K₀ + 1 := rfl
  have hK0 : (K : ℝ) ≠ 0 := by rw [hKv]; positivity
  obtain ⟨δ₁, hδ₁, H₁⟩ := tube01 (U := {p : ℝ × E | ‖A (p.1 • (y + p.2)) (y + p.2)‖ < K})
    (isOpen_lt hcA continuous_const) (fun t ht => by
      have := hK₀ t ht
      simp only [norm_norm] at this
      simp only [mem_ofPred_eq, add_zero, hKv]; linarith)
  set c : ℝ := Real.exp (K * (1 - 0)) - 1 with hcdef
  have hc0 : 0 ≤ c := by
    have : (1 : ℝ) ≤ Real.exp (K * (1 - 0)) := Real.one_le_exp (by positivity)
    linarith
  set ε : ℝ := η / ((M + 1) * (c / K + 1)) with hεdef
  have hcK : 0 ≤ c / K := div_nonneg hc0 K.2
  have hε : 0 < ε := by positivity
  obtain ⟨δ₂, hδ₂, H₂⟩ := frQ_bound hA flat y hε
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ₁, Metric.ball_mem_nhds (0 : E) hδ₂] with h h₁ h₂
  have h₁' : ‖h‖ < δ₁ := by simpa using h₁
  have h₂' : ‖h‖ < δ₂ := by simpa using h₂
  -- the comparison curve
  set V : ℝ → 𝔸 := fun t => ρ y t * (1 + t • A (t • y) h) with hV
  set V' : ℝ → 𝔸 := fun t => ρ y t * A (t • y) y * (1 + t • A (t • y) h) +
    ρ y t * (t • fderiv ℝ A (t • y) y h + A (t • y) h) with hV'
  have hVd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt V (V' t) t := by
    intro t ht
    have e1 : HasDerivAt (fun s : ℝ => s • y) y t := by simpa using (hasDerivAt_id t).smul_const y
    have e2 : HasDerivAt (fun s : ℝ => A (s • y)) (fderiv ℝ A (t • y) y) t :=
      (hA.differentiable one_ne_zero (t • y)).hasFDerivAt.comp_hasDerivAt t e1
    have e3 : HasDerivAt (fun s : ℝ => A (s • y) h) (fderiv ℝ A (t • y) y h) t := by
      simpa using e2.clm_apply (hasDerivAt_const t h)
    have e4 : HasDerivAt (fun s : ℝ => 1 + s • A (s • y) h)
        (t • fderiv ℝ A (t • y) y h + A (t • y) h) t := by
      simpa using ((hasDerivAt_id t).smul e3).const_add (1 : 𝔸)
    exact (hρ y t ht).mul e4
  have hIco : ∀ t ∈ Ico (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.le⟩
  have G := dist_le_of_approx_trajectories_ODE_of_mem (a := 0) (b := 1) (K := K)
    (v := fun t x => x * A (t • (y + h)) (y + h)) (s := fun _ => univ)
    (f := ρ (y + h)) (g := V) (f' := fun t => ρ (y + h) t * A (t • (y + h)) (y + h)) (g' := V')
    (εf := 0) (εg := M * (ε * ‖h‖)) (δ := 0)
    (fun t ht => by
      refine (LipschitzWith.of_dist_le_mul fun a b => ?_).lipschitzOnWith
      rw [dist_eq_norm, dist_eq_norm, ← sub_mul, mul_comm (K : ℝ)]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (H₁ h h₁' t (hIco t ht)).le (norm_nonneg _)))
    (fun t ht => (hρ (y + h) t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hρ (y + h) t (hIco t ht)).hasDerivWithinAt)
    (fun t _ => by simp) (fun _ _ => mem_univ _)
    (fun t ht => (hVd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hVd t (hIco t ht)).hasDerivWithinAt)
    (fun t ht => by
      have e : V' t - V t * A (t • (y + h)) (y + h) = ρ y t * frQ A y t h := by
        simp only [hV, hV', frQ, mul_add, add_mul, mul_sub, mul_smul_comm, smul_mul_assoc,
          mul_one, one_mul, mul_assoc]
        abel
      rw [dist_eq_norm, e]
      exact (norm_mul_le _ _).trans (mul_le_mul (hM t (hIco t ht)) (H₂ h h₂' t (hIco t ht))
        (norm_nonneg _) hM0))
    (fun _ _ => mem_univ _) (by simp [hV, hρ0]) 1 (by simp)
  rw [gronwallBound_of_K_ne_0 hK0, dist_eq_norm] at G
  have e : ρ (y + h) 1 - ρ y 1 - ((ContinuousLinearMap.mul ℝ 𝔸 (ρ y 1)).comp (A y)) h =
      ρ (y + h) 1 - V 1 := by
    simp [hV, mul_add]; abel
  rw [e]
  have hh : 0 ≤ ‖h‖ := norm_nonneg _
  have e2 : 0 * Real.exp (K * (1 - 0)) + (0 + M * (ε * ‖h‖)) / K * (Real.exp (K * (1 - 0)) - 1) =
      M * (c / K) * (ε * ‖h‖) := by rw [← hcdef]; ring
  refine (G.trans e2.le).trans ?_
  have e3 : M * (c / K) ≤ (M + 1) * (c / K + 1) := by nlinarith
  calc M * (c / K) * (ε * ‖h‖) ≤ (M + 1) * (c / K + 1) * (ε * ‖h‖) :=
        mul_le_mul_of_nonneg_right e3 (by positivity)
    _ = η * ‖h‖ := by rw [hεdef]; field_simp

end Frobenius
end M283568

namespace M283568
open Filter Topology Set
open scoped ContDiff NNReal

section FrobeniusMore
variable {E 𝔸 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- `R` solves `dR = R · A` at `y`. -/
def Dev (A : E → E →L[ℝ] 𝔸) (R : E → 𝔸) (y : E) : Prop :=
  HasFDerivAt R ((ContinuousLinearMap.mul ℝ 𝔸 (R y)).comp (A y)) y

theorem exists_flat_at [CompleteSpace 𝔸] {A : E → E →L[ℝ] 𝔸} (hA : ContDiff ℝ 1 A)
    (flat : ∀ z u v, fderiv ℝ A z u v + A z u * A z v = fderiv ℝ A z v u + A z v * A z u)
    (y₀ : E) (R₀ : 𝔸) : ∃ R : E → 𝔸, R y₀ = R₀ ∧ ∀ y, Dev A R y := by
  obtain ⟨R, h0, hR⟩ := exists_flat (A := fun z => A (z + y₀))
    (hA.comp (contDiff_id.add contDiff_const))
    (fun z u v => by simpa only [fderiv_comp_add_right] using flat (z + y₀) u v) R₀
  refine ⟨fun y => R (y - y₀), by simpa using h0, fun y => ?_⟩
  have h := (hR (y - y₀)).comp y ((hasFDerivAt_id y).sub_const y₀)
  simp only [sub_add_cancel] at h
  exact h

lemma flat_unique_local {A : E → E →L[ℝ] 𝔸} {U : Set E} (hU : IsOpen U) (hA : ContinuousOn A U)
    {R R' : E → 𝔸} (hR : ∀ y ∈ U, Dev A R y) (hR' : ∀ y ∈ U, Dev A R' y) {y : E} (hy : y ∈ U)
    (h0 : R y = R' y) : ∀ᶠ z in 𝓝 y, R z = R' z := by
  have hK : ∀ᶠ z in 𝓝 y, z ∈ U ∧ ‖A z‖ < ‖A y‖ + 1 :=
    (hU.eventually_mem hy).and ((hA.continuousAt (hU.mem_nhds hy)).norm.eventually
      (gt_mem_nhds (lt_add_one _)))
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.mp hK
  filter_upwards [Metric.ball_mem_nhds y hr] with z hz
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (z - y) ∈ Metric.ball y r := by
    intro t ht
    have := (convex_ball y r).add_smul_sub_mem (Metric.mem_ball_self hr) hz ht
    exact this
  have hl : ∀ t : ℝ, HasDerivAt (fun s : ℝ => y + s • (z - y)) (z - y) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (z - y)).const_add y
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ => R (y + s • (z - y)) - R' (y + s • (z - y)))
      ((R (y + t • (z - y)) - R' (y + t • (z - y))) * A (y + t • (z - y)) (z - y)) t := by
    intro t ht
    have h1 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => y + s • (z - y)) t
      (show HasFDerivAt R _ (y + t • (z - y)) from hR _ (H _ (hseg t ht)).1) (hl t)
    have h2 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => y + s • (z - y)) t
      (show HasFDerivAt R' _ (y + t • (z - y)) from hR' _ (H _ (hseg t ht)).1) (hl t)
    exact (h1.sub h2).congr_deriv (by simp [sub_mul])
  have := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (K := (‖A y‖ + 1) * ‖z - y‖) (a := 0) (b := 1)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [h0])
    (fun t ht => by
      refine (norm_mul_le _ _).trans ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact ((A _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (H _ (hseg t ⟨ht.1, ht.2.le⟩)).2.le (norm_nonneg _))) 1 (by simp)
  simpa [sub_eq_zero] using this

theorem flat_unique {A : E → E →L[ℝ] 𝔸} {U : Set E} (hU : IsOpen U) (hc : IsPreconnected U)
    (hA : ContinuousOn A U) {R R' : E → 𝔸} (hR : ∀ y ∈ U, Dev A R y) (hR' : ∀ y ∈ U, Dev A R' y)
    {y₀ : E} (hy₀ : y₀ ∈ U) (h0 : R y₀ = R' y₀) : ∀ y ∈ U, R y = R' y := by
  have key : U ⊆ {y | ∀ᶠ z in 𝓝 y, R z = R' z} := by
    refine hc.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨y₀, hy₀, flat_unique_local hU hA hR hR' hy₀ h0⟩ ?_
    rintro y ⟨hy, hyU⟩
    refine flat_unique_local hU hA hR hR' hyU ?_
    by_contra hne
    have hd : ∀ᶠ z in 𝓝 y, R z ≠ R' z :=
      ((hR y hyU).continuousAt.prodMk (hR' y hyU).continuousAt).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds hne)
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.mp hy _ hd
    exact hz1 hz2.self_of_nhds
  exact fun y hy => (key hy).self_of_nhds

theorem flat_contDiff {A : E → E →L[ℝ] 𝔸} {R : E → 𝔸} (hR : ∀ y, Dev A R y) (n : ℕ)
    (hA : ContDiff ℝ n A) : ContDiff ℝ (n + 1) R := by
  have hf : fderiv ℝ R = fun y => (ContinuousLinearMap.mul ℝ 𝔸 (R y)).comp (A y) :=
    funext fun y => (hR y).fderiv
  have hd : Differentiable ℝ R := fun y => (hR y).differentiableAt
  have step : ∀ m : ℕ, ContDiff ℝ m A → ContDiff ℝ m R → ContDiff ℝ (m + 1) R := by
    intro m hAm hRm
    refine contDiff_succ_iff_fderiv.2 ⟨hd, by simp, ?_⟩
    rw [hf]
    exact ((ContinuousLinearMap.mul ℝ 𝔸).contDiff.comp hRm).clm_comp hAm
  induction n with
  | zero => exact step 0 hA (contDiff_zero.2 hd.continuous)
  | succ m ih =>
    refine step (m + 1) hA ?_
    have := ih (hA.of_le (by exact_mod_cast Nat.le_succ m))
    exact_mod_cast this

end FrobeniusMore
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Set
open scoped Bundle ContDiff Manifold

/-! ### Developing a flat `𝔸`-valued one-form on `S²` (two antipodal charts) -/

section Develop
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

lemma ch_source (p q : S2) : q ∈ (extChartAt (𝓡 2) p).source ↔ q ≠ -p := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨by simp⟩
  have : (chartAt E2 p).source = {-p}ᶜ := stereographic'_source _
  rw [extChartAt_source, this]; simp

/-- Chart representation of a one-form on `S²`. -/
noncomputable def pull (𝒜 : S2 → E2 →L[ℝ] 𝔸) (p : S2) (y : E2) : E2 →L[ℝ] 𝔸 :=
  (𝒜 ((extChartAt (𝓡 2) p).symm y)).comp (dInv p y)

/-- Derivative of the chart at `a`, at any point, on the model space. -/
noncomputable def mfE (a q : S2) : E2 →L[ℝ] E2 := mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) a) q

/-- Derivative of the transition map between two charts. -/
noncomputable def trD (a p : S2) (y : E2) : E2 →L[ℝ] E2 :=
  (mfE a ((extChartAt (𝓡 2) p).symm y)).comp (dInv p y)

lemma trans_hasFDerivAt (a p : S2) (y : E2)
    (hq : (extChartAt (𝓡 2) p).symm y ∈ (extChartAt (𝓡 2) a).source) :
    HasFDerivAt (fun z => extChartAt (𝓡 2) a ((extChartAt (𝓡 2) p).symm z)) (trD a p y) y := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) a) ((extChartAt (𝓡 2) p).symm y) :=
    mdifferentiableAt_extChartAt (by simpa using hq)
  have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y :=
    (ch_symm_smooth p).mdifferentiable (by simp) y
  exact (HasMFDerivAt.comp y h1.hasMFDerivAt h2.hasMFDerivAt).hasFDerivAt

lemma dInv_trD (a p : S2) (y : E2)
    (hq : (extChartAt (𝓡 2) p).symm y ∈ (extChartAt (𝓡 2) a).source) :
    (dInv a (extChartAt (𝓡 2) a ((extChartAt (𝓡 2) p).symm y))).comp (trD a p y) = dInv p y := by
  have h : mfE a ((extChartAt (𝓡 2) p).symm y) =
      dFwd a (extChartAt (𝓡 2) a ((extChartAt (𝓡 2) p).symm y)) :=
    congrArg (mfE a) ((extChartAt (𝓡 2) a).left_inv hq).symm
  ext1 v
  rw [ContinuousLinearMap.comp_apply, trD, h, ContinuousLinearMap.comp_apply, dInv_dFwd]

lemma pull_trans (𝒜 : S2 → E2 →L[ℝ] 𝔸) (a p : S2) (y : E2)
    (hq : (extChartAt (𝓡 2) p).symm y ∈ (extChartAt (𝓡 2) a).source) :
    pull 𝒜 p y = (pull 𝒜 a (extChartAt (𝓡 2) a ((extChartAt (𝓡 2) p).symm y))).comp
      (trD a p y) := by
  unfold pull
  rw [ContinuousLinearMap.comp_assoc, dInv_trD a p y hq, (extChartAt (𝓡 2) a).left_inv hq]

/-- Flatness is independent of the chart, so it is enough at the centre of each chart. -/
lemma flat_of_center {𝒜 : S2 → E2 →L[ℝ] 𝔸} (hA : ∀ p, ContDiff ℝ 1 (pull 𝒜 p))
    (h : ∀ p u v, fderiv ℝ (pull 𝒜 p) (extChartAt (𝓡 2) p p) u v +
        pull 𝒜 p (extChartAt (𝓡 2) p p) u * pull 𝒜 p (extChartAt (𝓡 2) p p) v =
      fderiv ℝ (pull 𝒜 p) (extChartAt (𝓡 2) p p) v u +
        pull 𝒜 p (extChartAt (𝓡 2) p p) v * pull 𝒜 p (extChartAt (𝓡 2) p p) u) (p : S2) (y u v : E2) :
    fderiv ℝ (pull 𝒜 p) y u v + pull 𝒜 p y u * pull 𝒜 p y v =
      fderiv ℝ (pull 𝒜 p) y v u + pull 𝒜 p y v * pull 𝒜 p y u := by
  obtain ⟨a, ha⟩ : ∃ a, a = (extChartAt (𝓡 2) p).symm y := ⟨_, rfl⟩
  have hsrc : (extChartAt (𝓡 2) p).symm y ∈ (extChartAt (𝓡 2) a).source := by
    rw [← ha]; exact mem_extChartAt_source a
  set φ : E2 → E2 := fun z => extChartAt (𝓡 2) a ((extChartAt (𝓡 2) p).symm z) with hφ
  have hφy : φ y = extChartAt (𝓡 2) a a := congrArg (extChartAt (𝓡 2) a) ha.symm
  have hnear : ∀ᶠ z in 𝓝 y, (extChartAt (𝓡 2) p).symm z ∈ (extChartAt (𝓡 2) a).source :=
    (ch_symm_smooth p).continuous.continuousAt.eventually_mem
      ((isOpen_extChartAt_source a).mem_nhds hsrc)
  have hφ2 : ContDiffAt ℝ 2 φ y := by
    have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (extChartAt (𝓡 2) a) ((extChartAt (𝓡 2) p).symm y) := by
      rw [← ha]; exact contMDiffAt_extChartAt
    exact ((h1.comp y (ch_symm_smooth p).contMDiffAt).contDiffAt).of_le le_infty2
  have hD : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) y) y :=
    ((hφ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsymm : fderiv ℝ (fderiv ℝ φ) y u v = fderiv ℝ (fderiv ℝ φ) y v u :=
    hφ2.isSymmSndFDerivAt (by simp) u v
  have hφ1 : HasFDerivAt φ (fderiv ℝ φ y) y := (hφ2.differentiableAt (by norm_num)).hasFDerivAt
  have hev : pull 𝒜 p =ᶠ[𝓝 y] fun z => (pull 𝒜 a (φ z)).comp (fderiv ℝ φ z) := by
    filter_upwards [hnear] with z hz
    rw [pull_trans 𝒜 a p z hz, (trans_hasFDerivAt a p z hz).fderiv]
  have hAa : HasFDerivAt (pull 𝒜 a) (fderiv ℝ (pull 𝒜 a) (φ y)) (φ y) :=
    ((hA a).differentiable (by norm_num) _).hasFDerivAt
  have hcomp := ((hAa.comp y hφ1).clm_comp hD)
  have hf := hev.fderiv_eq.trans hcomp.fderiv
  have key : ∀ u v, fderiv ℝ (pull 𝒜 p) y u v = pull 𝒜 a (φ y) (fderiv ℝ (fderiv ℝ φ) y u v) +
      fderiv ℝ (pull 𝒜 a) (φ y) (fderiv ℝ φ y u) (fderiv ℝ φ y v) := by
    intro u v
    rw [hf]; simp
  have hpy : pull 𝒜 p y = (pull 𝒜 a (φ y)).comp (fderiv ℝ φ y) := hev.self_of_nhds
  have hc := h a (fderiv ℝ φ y u) (fderiv ℝ φ y v)
  rw [← hφy] at hc
  rw [key, key, hpy, hsymm]
  simp only [ContinuousLinearMap.comp_apply, add_assoc]
  rw [hc]

lemma dev_trans {𝒜 : S2 → E2 →L[ℝ] 𝔸} {a : S2} {R : E2 → 𝔸} (p : S2) (y : E2)
    (hq : (extChartAt (𝓡 2) p).symm y ∈ (extChartAt (𝓡 2) a).source)
    (hR : Dev (pull 𝒜 a) R (extChartAt (𝓡 2) a ((extChartAt (𝓡 2) p).symm y))) :
    Dev (pull 𝒜 p) (fun z => R (extChartAt (𝓡 2) a ((extChartAt (𝓡 2) p).symm z))) y := by
  unfold Dev at hR ⊢
  rw [pull_trans 𝒜 a p y hq]
  exact HasFDerivAt.comp (f := fun z => extChartAt (𝓡 2) a ((extChartAt (𝓡 2) p).symm z)) y hR
    (trans_hasFDerivAt a p y hq)

theorem exists_develop [CompleteSpace 𝔸] {𝒜 : S2 → E2 →L[ℝ] 𝔸}
    (hA : ∀ p, ContDiff ℝ 1 (pull 𝒜 p))
    (flat : ∀ p z u v, fderiv ℝ (pull 𝒜 p) z u v + pull 𝒜 p z u * pull 𝒜 p z v =
      fderiv ℝ (pull 𝒜 p) z v u + pull 𝒜 p z v * pull 𝒜 p z u) (R₀ : 𝔸) :
    ∃ M : S2 → 𝔸, (∃ q₀, M q₀ = R₀) ∧
      ∀ p y, Dev (pull 𝒜 p) (fun z => M ((extChartAt (𝓡 2) p).symm z)) y := by
  classical
  let a : S2 := ⟨basisVec3 0, by simp [basisVec3]⟩
  set ea := extChartAt (𝓡 2) a with hea
  set eb := extChartAt (𝓡 2) (-a) with heb
  have hane : a ≠ -a := by
    intro h
    have := congrArg (fun q : S2 => (q : E3) 0) h
    simp [a, basisVec3] at this
    linarith
  have hsa : ∀ q, q ∈ ea.source ↔ q ≠ -a := ch_source a
  have hsb : ∀ q, q ∈ eb.source ↔ q ≠ a := fun q => by
    have := ch_source (-a) q; rwa [neg_neg] at this
  set W : Set E2 := {ea a}ᶜ with hW
  have hWo : IsOpen W := isOpen_compl_singleton
  have hWc : IsPreconnected W := by
    refine (isConnected_compl_singleton_of_one_lt_rank ?_ _).isPreconnected
    rw [← Module.finrank_eq_rank]; simp
  have hWb : ∀ y ∈ W, ea.symm y ∈ eb.source := by
    intro y hy
    rw [hsb]; intro h
    exact hy (by rw [mem_singleton_iff, ← h, hea, ch_right_inv])
  set y₀ : E2 := ea a + basisVec2 0 with hy₀
  have hy₀W : y₀ ∈ W := by simp [hW, hy₀, basisVec2]
  obtain ⟨M₁, h₁0, h₁⟩ := exists_flat_at (hA a) (flat a) y₀ R₀
  obtain ⟨M₂, h₂0, h₂⟩ := exists_flat_at (hA (-a)) (flat (-a)) (eb (ea.symm y₀)) R₀
  have heq : ∀ y ∈ W, M₁ y = M₂ (eb (ea.symm y)) :=
    flat_unique hWo hWc (hA a).continuous.continuousOn (fun y _ => h₁ y)
      (R' := fun y => M₂ (eb (ea.symm y)))
      (fun y hy => dev_trans a y (hWb y hy) (h₂ _)) hy₀W (by rw [h₁0]; exact h₂0.symm)
  let M : S2 → 𝔸 := fun q => if q = -a then M₂ (eb q) else M₁ (ea q)
  have hM1 : ∀ q, q ≠ -a → M q = M₁ (ea q) := fun q hq => if_neg hq
  have hM2 : ∀ q, q ≠ a → M q = M₂ (eb q) := by
    intro q hq
    by_cases h : q = -a
    · exact if_pos h
    · have hl : ea.symm (ea q) = q := ea.left_inv ((hsa q).2 h)
      rw [hM1 q h, heq (ea q) ?_, hl]
      intro h'
      exact hq (ea.injOn ((hsa q).2 h) ((hsa a).2 hane) h')
  refine ⟨M, ⟨ea.symm y₀, ?_⟩, fun p y => ?_⟩
  · rw [hM2 _ ((hsb _).1 (hWb y₀ hy₀W)), h₂0]
  have hcont : ContinuousAt (extChartAt (𝓡 2) p).symm y := (ch_symm_smooth p).continuous.continuousAt
  by_cases h : (extChartAt (𝓡 2) p).symm y = -a
  · have hq : (extChartAt (𝓡 2) p).symm y ≠ a := by rw [h]; exact hane.symm
    have hD := dev_trans (𝒜 := 𝒜) (a := -a) p y ((hsb _).2 hq) (h₂ _)
    have hev : (fun z => M ((extChartAt (𝓡 2) p).symm z)) =ᶠ[𝓝 y]
        fun z => M₂ (eb ((extChartAt (𝓡 2) p).symm z)) := by
      filter_upwards [hcont.eventually_ne hq] with z hz using hM2 _ hz
    have : HasFDerivAt (fun z => M ((extChartAt (𝓡 2) p).symm z)) ((ContinuousLinearMap.mul ℝ 𝔸
        (M ((extChartAt (𝓡 2) p).symm y))).comp (pull 𝒜 p y)) y := by
      rw [hM2 _ hq]
      exact HasFDerivAt.congr_of_eventuallyEq hD hev
    exact this
  · have hD := dev_trans (𝒜 := 𝒜) (a := a) p y ((hsa _).2 h) (h₁ _)
    have hev : (fun z => M ((extChartAt (𝓡 2) p).symm z)) =ᶠ[𝓝 y]
        fun z => M₁ (ea ((extChartAt (𝓡 2) p).symm z)) := by
      filter_upwards [hcont.eventually_ne h] with z hz using hM1 _ hz
    have : HasFDerivAt (fun z => M ((extChartAt (𝓡 2) p).symm z)) ((ContinuousLinearMap.mul ℝ 𝔸
        (M ((extChartAt (𝓡 2) p).symm y))).comp (pull 𝒜 p y)) y := by
      rw [hM1 _ h]
      exact HasFDerivAt.congr_of_eventuallyEq hD hev
    exact this

end Develop
end M283568

namespace M283568
open OMA.S_mo_283568 Filter Topology
open scoped ContDiff

/-! ### The Bonnet connection form and its flatness -/

section BonnetForm

/-- Operators on `ℝ³ × ℝ`: rotation part and translation part together. -/
abbrev AE := (E3 × ℝ) →L[ℝ] (E3 × ℝ)

/-- The inner product as a bilinear map (hides the conjugation in `innerSL`). -/
noncomputable def iE : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ

lemma iE_apply (a c : E3) : iE a c = inner ℝ a c := rfl

/-- `v ↦ ((w, s) ↦ (⟨n, w⟩ U v - ⟨U v, w⟩ n + s T v, 0))`. -/
noncomputable def frm (n : E3) (U T : E2 →L[ℝ] E3) : E2 →L[ℝ] AE :=
  (ContinuousLinearMap.compL ℝ (E3 × ℝ) E3 (E3 × ℝ) (ContinuousLinearMap.inl ℝ E3 ℝ)).comp
    (((ContinuousLinearMap.smulRightL ℝ (E3 × ℝ) E3
        ((iE n).comp (ContinuousLinearMap.fst ℝ E3 ℝ))).comp U) -
      (((ContinuousLinearMap.smulRightL ℝ (E3 × ℝ) E3).flip n).comp
        (((ContinuousLinearMap.compL ℝ (E3 × ℝ) E3 ℝ).flip (ContinuousLinearMap.fst ℝ E3 ℝ)).comp
          (iE.comp U))) +
      ((ContinuousLinearMap.smulRightL ℝ (E3 × ℝ) E3 (ContinuousLinearMap.snd ℝ E3 ℝ)).comp T))

lemma frm_apply (n : E3) (U T : E2 →L[ℝ] E3) (v : E2) (w : E3) (s : ℝ) :
    frm n U T v (w, s) =
      ((inner ℝ n w : ℝ) • U v - (inner ℝ (U v) w : ℝ) • n + s • T v, 0) := by
  simp [frm, iE_apply]

lemma frm_contDiff {n : E2 → E3} {U T : E2 → E2 →L[ℝ] E3} {k : WithTop ℕ∞} (hn : ContDiff ℝ k n)
    (hU : ContDiff ℝ k U) (hT : ContDiff ℝ k T) : ContDiff ℝ k (fun y => frm (n y) (U y) (T y)) := by
  unfold frm
  refine contDiff_const.clm_comp ((ContDiff.sub ?_ ?_).add (contDiff_const.clm_comp hT))
  · refine ContDiff.clm_comp ?_ hU
    exact (ContinuousLinearMap.contDiff _).comp
      ((iE.contDiff.comp hn).clm_comp contDiff_const)
  · exact ((ContinuousLinearMap.contDiff _).comp hn).clm_comp
      (contDiff_const.clm_comp (contDiff_const.clm_comp hU))

lemma flat_basis {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (D : E2 →L[ℝ] E2 →L[ℝ] 𝔸)
    (L : E2 →L[ℝ] 𝔸) (H : D (basisVec2 0) (basisVec2 1) + L (basisVec2 0) * L (basisVec2 1) =
      D (basisVec2 1) (basisVec2 0) + L (basisVec2 1) * L (basisVec2 0)) (u v : E2) :
    D u v + L u * L v = D v u + L v * L u := by
  have h1 : ∀ v : E2, L v = v 0 • L (basisVec2 0) + v 1 • L (basisVec2 1) := fun v => by
    conv_lhs => rw [e2_expand v, Fin.sum_univ_two, map_add, map_smul, map_smul]
  have h2 : ∀ u v : E2, D u v = u 0 • v 0 • D (basisVec2 0) (basisVec2 0) +
      u 0 • v 1 • D (basisVec2 0) (basisVec2 1) + (u 1 • v 0 • D (basisVec2 1) (basisVec2 0) +
      u 1 • v 1 • D (basisVec2 1) (basisVec2 1)) := fun u v => by
    conv_lhs => rw [e2_expand u, e2_expand v]
    simp only [Fin.sum_univ_two, map_add, map_smul, add_apply, smul_apply, smul_add]
    module
  rw [h2 u v, h2 v u, h1 u, h1 v]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  linear_combination (norm := module) (u 0 * v 1 - u 1 * v 0) • H

/-- The algebra behind flatness. -/
lemma frm_alg {n n0 n1 u0 u1 V01 V10 f0 f1 f01 f10 : E3} {κ : ℝ} (h1 : V01 = V10 + κ • n)
    (hκ : κ = inner ℝ u0 n1 - inner ℝ u1 n0) (hn : inner ℝ n n = (1 : ℝ))
    (hu0 : inner ℝ n u0 = (0 : ℝ)) (hu1 : inner ℝ n u1 = (0 : ℝ))
    (hf0 : inner ℝ n f0 = (0 : ℝ)) (hf1 : inner ℝ n f1 = (0 : ℝ)) (hf : f01 = f10)
    (hs : (inner ℝ u0 f1 : ℝ) = inner ℝ u1 f0)
    (hG : ∀ w : E3, (inner ℝ (n0 + u0) w : ℝ) • (n1 + u1) - (inner ℝ (n1 + u1) w : ℝ) • (n0 + u0) =
      (inner ℝ n0 w : ℝ) • n1 - (inner ℝ n1 w : ℝ) • n0) (w : E3) (s : ℝ) :
    ((inner ℝ n w : ℝ) • V01 + (inner ℝ n0 w : ℝ) • u1 -
        ((inner ℝ u1 w : ℝ) • n0 + (inner ℝ V01 w : ℝ) • n) + s • f01) +
      ((inner ℝ n ((inner ℝ n w : ℝ) • u1 - (inner ℝ u1 w : ℝ) • n + s • f1) : ℝ) • u0 -
        (inner ℝ u0 ((inner ℝ n w : ℝ) • u1 - (inner ℝ u1 w : ℝ) • n + s • f1) : ℝ) • n) =
    ((inner ℝ n w : ℝ) • V10 + (inner ℝ n1 w : ℝ) • u0 -
        ((inner ℝ u0 w : ℝ) • n1 + (inner ℝ V10 w : ℝ) • n) + s • f10) +
      ((inner ℝ n ((inner ℝ n w : ℝ) • u0 - (inner ℝ u0 w : ℝ) • n + s • f0) : ℝ) • u1 -
        (inner ℝ u1 ((inner ℝ n w : ℝ) • u0 - (inner ℝ u0 w : ℝ) • n + s • f0) : ℝ) • n) := by
  have hG' := hG w
  subst h1 hf
  have hu0' : inner ℝ u0 n = (0 : ℝ) := by rw [real_inner_comm]; exact hu0
  have hu1' : inner ℝ u1 n = (0 : ℝ) := by rw [real_inner_comm]; exact hu1
  simp only [inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hn, hu0, hu1, hf0, hf1, hu0', hu1', hs, real_inner_comm u0 u1] at hG' ⊢
  linear_combination (norm := module) hG'

variable {f N : E2 → E3} {G b c : E2 → Matrix (Fin 2) (Fin 2) ℝ}

/-- Flatness of the connection form on a patch, at a point where the second shape matrix `c`
satisfies Gauss, Codazzi and self-adjointness. -/
theorem Patch.frm_flat (P : Patch f N G b) (hc : ∀ k j, Differentiable ℝ (fun y => c y k j)) (y : E2)
    (hcod : ∀ k, cod G c k 0 1 y = 0) (hdet : (c y).det = (b y).det)
    (hsym : ∑ k, c y k 0 * G y k 1 = ∑ k, c y k 1 * G y k 0)
    {U T : E2 → E2 →L[ℝ] E3} (hU : ∀ z j, U z (basisVec2 j) = ∑ k, (c z k j - b z k j) • pd k f z)
    (hT : ∀ z j, T z (basisVec2 j) = pd j f z)
    (hd : DifferentiableAt ℝ (fun z => frm (N z) (U z) (T z)) y) (u v : E2) :
    fderiv ℝ (fun z => frm (N z) (U z) (T z)) y u v +
        frm (N y) (U y) (T y) u * frm (N y) (U y) (T y) v =
      fderiv ℝ (fun z => frm (N z) (U z) (T z)) y v u +
        frm (N y) (U y) (T y) v * frm (N y) (U y) (T y) u := by
  set A : E2 → E2 →L[ℝ] AE := fun z => frm (N z) (U z) (T z) with hA
  have hAy : frm (N y) (U y) (T y) = A y := rfl
  rw [hAy]
  -- reduce to the coordinate vectors
  suffices H : fderiv ℝ A y (basisVec2 0) (basisVec2 1) + A y (basisVec2 0) * A y (basisVec2 1) =
      fderiv ℝ A y (basisVec2 1) (basisVec2 0) + A y (basisVec2 1) * A y (basisVec2 0) by
    exact flat_basis _ _ H u v
  have hbd : ∀ k j, DifferentiableAt ℝ (fun z => b z k j) y := fun k j =>
    (P.b_contDiff k j).differentiable (by norm_num) y
  have hdd : ∀ k j, DifferentiableAt ℝ (fun z => c z k j - b z k j) y := fun k j =>
    (hc k j y).sub (hbd k j)
  have hNd : DifferentiableAt ℝ N y := P.hN.differentiable (by norm_num) y
  set uu : Fin 2 → E2 → E3 := fun j z => ∑ k, (c z k j - b z k j) • pd k f z with huu
  have hs : ∀ j k, DifferentiableAt ℝ (fun z => (c z k j - b z k j) • pd k f z) y := fun j k =>
    (hdd k j).smul (P.dpd k y)
  have huud : ∀ j, DifferentiableAt ℝ (uu j) y := fun j =>
    DifferentiableAt.fun_sum fun k _ => hs j k
  -- derivative of the form evaluated on vectors
  have hder : ∀ i j w s, fderiv ℝ A y (basisVec2 i) (basisVec2 j) (w, s) =
      ((inner ℝ (N y) w : ℝ) • pd i (uu j) y + (inner ℝ (pd i N y) w : ℝ) • uu j y -
        ((inner ℝ (uu j y) w : ℝ) • pd i N y + (inner ℝ (pd i (uu j) y) w : ℝ) • N y) +
        s • pd i (pd j f) y, 0) := by
    intro i j w s
    have e1 : HasFDerivAt (fun z => A z (basisVec2 j) (w, s)) _ y :=
      (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (basisVec2 j) y)).clm_apply
        (hasFDerivAt_const (w, s) y)
    have e2 : (fun z => A z (basisVec2 j) (w, s)) = fun z =>
        ((inner ℝ (N z) w : ℝ) • uu j z - (inner ℝ (uu j z) w : ℝ) • N z + s • pd j f z, (0 : ℝ)) :=
      funext fun z => by rw [hA]; simp only [frm_apply, hU, hT, huu]
    have hw : HasFDerivAt (fun _ : E2 => w) (0 : E2 →L[ℝ] E3) y := hasFDerivAt_const w y
    have e3 := ((((hNd.hasFDerivAt.inner ℝ hw).smul (huud j).hasFDerivAt).sub
      (((huud j).hasFDerivAt.inner ℝ hw).smul hNd.hasFDerivAt)).add
      ((P.dpd j y).hasFDerivAt.const_smul s)).prodMk (hasFDerivAt_const (0 : ℝ) y)
    rw [e2] at e1
    have e4 := DFunLike.congr_fun (e1.unique e3) (basisVec2 i)
    simpa [pd] using e4
  have hAe : ∀ j w s, A y (basisVec2 j) (w, s) =
      ((inner ℝ (N y) w : ℝ) • uu j y - (inner ℝ (uu j y) w : ℝ) • N y + s • pd j f y, 0) := by
    intro j w s
    rw [hA]; simp only [frm_apply, hU, hT, huu]
  -- the geometric identities
  have hu : ∀ j, uu j y = (c y 0 j - b y 0 j) • pd 0 f y + (c y 1 j - b y 1 j) • pd 1 f y := fun j => by
    simp only [huu, Fin.sum_univ_two]
  have hn : ∀ j, pd j N y = b y 0 j • pd 0 f y + b y 1 j • pd 1 f y := fun j => by
    rw [P.hb, Fin.sum_univ_two]
  have hNf0 := P.hNf y 0
  have hNf1 := P.hNf y 1
  have hsff : ∀ i k, (inner ℝ (N y) (pd i (pd k f) y) : ℝ) = -(b y 0 i * G y 0 k + b y 1 i * G y 1 k) :=
    fun i k => by rw [P.sff, Fin.sum_univ_two]
  have hbs : b y 0 0 * G y 0 1 + b y 1 0 * G y 1 1 = b y 0 1 * G y 0 0 + b y 1 1 * G y 1 0 := by
    have h1 := hsff 0 1
    rw [pd_comm (P.hf.of_le (by norm_num)) 0 1 y, hsff 1 0] at h1
    linarith
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsym
  have g10 : G y 1 0 = G y 0 1 := P.symm y 1 0
  have hin : ∀ i j, (inner ℝ (pd i f y) (pd j f y) : ℝ) = G y i j := fun i j => (P.hG y i j).symm
  have hV : ∀ i j, pd i (uu j) y =
      ((c y 0 j - b y 0 j) • pd i (pd 0 f) y +
        (pd i (fun z => c z 0 j) y - pd i (fun z => b z 0 j) y) • pd 0 f y) +
      ((c y 1 j - b y 1 j) • pd i (pd 1 f) y +
        (pd i (fun z => c z 1 j) y - pd i (fun z => b z 1 j) y) • pd 1 f y) := by
    intro i j
    have e : uu j = fun z => ∑ k, (c z k j - b z k j) • pd k f z := rfl
    rw [e, pd_sum2 (hs j), Fin.sum_univ_two, pd_smul (hdd 0 j) (P.dpd 0 y),
      pd_smul (hdd 1 j) (P.dpd 1 y), pd_sub (hc 0 j y) (hbd 0 j), pd_sub (hc 1 j y) (hbd 1 j)]
  have hcod' : ∀ k, (pd 0 (fun z => c z k 1) y - pd 0 (fun z => b z k 1) y) -
      (pd 1 (fun z => c z k 0) y - pd 1 (fun z => b z k 0) y) =
      -(chr G k 0 0 y * (c y 0 1 - b y 0 1) + chr G k 0 1 y * (c y 1 1 - b y 1 1)) +
      (chr G k 1 0 y * (c y 0 0 - b y 0 0) + chr G k 1 1 y * (c y 1 0 - b y 1 0)) := by
    intro k
    have h1 := hcod k
    have h2 := P.codazzi y k 0 1
    unfold cod at h1 h2
    simp only [Fin.sum_univ_two, partialDeriv2_eq] at h1 h2
    rw [P.chr_symm y 0 1 0, P.chr_symm y 1 1 0] at h1 h2
    linear_combination h1 - h2
  have h1 : pd 0 (uu 1) y = pd 1 (uu 0) y +
      ((inner ℝ (uu 0 y) (pd 1 N y) : ℝ) - inner ℝ (uu 1 y) (pd 0 N y)) • N y := by
    have hκ : (inner ℝ (uu 0 y) (pd 1 N y) : ℝ) - inner ℝ (uu 1 y) (pd 0 N y) =
        (c y 0 1 - b y 0 1) * inner ℝ (N y) (pd 0 (pd 0 f) y) +
        (c y 1 1 - b y 1 1) * inner ℝ (N y) (pd 0 (pd 1 f) y) -
        ((c y 0 0 - b y 0 0) * inner ℝ (N y) (pd 1 (pd 0 f) y) +
        (c y 1 0 - b y 1 0) * inner ℝ (N y) (pd 1 (pd 1 f) y)) := by
      rw [hu, hu, hn, hn]
      simp only [hsff, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hin, g10]
      ring
    rw [hκ, hV, hV, P.gaussFormula y 0 0, P.gaussFormula y 0 1, P.gaussFormula y 1 0,
      P.gaussFormula y 1 1]
    simp only [Fin.sum_univ_two, inner_add_right, real_inner_smul_right, hNf0, hNf1, P.hNN,
      mul_zero, mul_one, zero_add, add_zero]
    linear_combination (norm := module) hcod' 0 • pd 0 f y + hcod' 1 • pd 1 f y
  have hdet' : c y 0 0 * c y 1 1 - c y 0 1 * c y 1 0 = b y 0 0 * b y 1 1 - b y 0 1 * b y 1 0 := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two] at hdet; exact hdet
  refine ContinuousLinearMap.ext fun ⟨w, s⟩ => ?_
  have hmul : ∀ (S T : AE) (x : E3 × ℝ), (S * T) x = S (T x) := fun _ _ _ => rfl
  simp only [add_apply, hmul, hder, hAe, zero_smul, add_zero, Prod.mk_add_mk]
  refine Prod.ext ?_ rfl
  refine frm_alg h1 rfl (P.hNN y) ?_ ?_ hNf0 hNf1 (pd_comm (P.hf.of_le (by norm_num)) 0 1 y) ?_ ?_ w s
  · rw [hu]; simp [inner_add_right, real_inner_smul_right, hNf0, hNf1]
  · rw [hu]; simp [inner_add_right, real_inner_smul_right, hNf0, hNf1]
  · rw [hu, hu]
    simp only [inner_add_left, real_inner_smul_left, hin]
    linear_combination hsym - hbs
  · intro w
    rw [hu, hu, hn, hn]
    simp only [inner_add_left, real_inner_smul_left]
    linear_combination (norm := module) hdet' • ((inner ℝ (pd 0 f y) w : ℝ) • pd 1 f y -
      (inner ℝ (pd 1 f y) w : ℝ) • pd 0 f y)

end BonnetForm
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology
open scoped Bundle ContDiff Manifold

/-! ### Bonnet's theorem on `(S², g)`: a Gauss–Codazzi field is a shape operator -/

section BonnetPrep

lemma frm_comp (n : E3) (U T : E2 →L[ℝ] E3) (L : E2 →L[ℝ] E2) :
    (frm n U T).comp L = frm n (U.comp L) (T.comp L) := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun ⟨w, s⟩ => ?_
  rw [ContinuousLinearMap.comp_apply, frm_apply, frm_apply]; rfl

lemma clm_contDiff_of_basis {L : E2 → E2 →L[ℝ] E3} {k : WithTop ℕ∞}
    (h : ∀ j, ContDiff ℝ k (fun y => L y (basisVec2 j))) : ContDiff ℝ k L := by
  have e : L = fun y => ∑ j, (ContinuousLinearMap.smulRightL ℝ E2 E3
      (EuclideanSpace.proj j : E2 →L[ℝ] ℝ)) (L y (basisVec2 j)) := by
    funext y
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [e2_expand v]
    simp [Fin.sum_univ_two]
  rw [e]
  exact ContDiff.sum fun j _ => (ContinuousLinearMap.contDiff _).comp (h j)

/-- A `3 × 3` matrix with orthonormal rows is an isometry. -/
lemma isometry_of_rows {R : E3 →L[ℝ] E3} (h : ∀ w w' : E3, ∑ a, (inner ℝ (R (basisVec3 a)) w : ℝ) *
    inner ℝ (R (basisVec3 a)) w' = inner ℝ w w') (u v : E3) :
    (inner ℝ (R u) (R v) : ℝ) = inner ℝ u v := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i a => R (basisVec3 a) i
  have hc : ∀ (x : E3) (i : Fin 3), (inner ℝ x (basisVec3 i) : ℝ) = x i := fun x i => by
    rw [in3]; fin_cases i <;> simp [basisVec3]
  have h1 : M * M.transpose = 1 := by
    ext i j
    have := h (basisVec3 i) (basisVec3 j)
    simp only [hc] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [M, Matrix.transpose_apply, Matrix.of_apply]
    rw [this]; simp [basisVec3, eq_comm]
  have h2 : M.transpose * M = 1 := mul_eq_one_comm.mp h1
  have h3 : ∀ a b, (inner ℝ (R (basisVec3 a)) (R (basisVec3 b)) : ℝ) = if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun h2 a) b
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] at this
    rw [in3, ← this]; rfl
  have hb : ∀ w : E3, w = w 0 • basisVec3 0 + w 1 • basisVec3 1 + w 2 • basisVec3 2 := by
    intro w; ext i; fin_cases i <;> simp [basisVec3]
  conv_lhs => rw [hb u, hb v]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, h3]
  rw [in3]; simp; ring

/-- The pairing `∑ₐ ⟨R eₐ, w⟩ ⟨R eₐ, w'⟩` is stationary when `R' = R K` with `K` skew. -/
lemma rows_alg (R : E3 →L[ℝ] E3) (n u w w' : E3) :
    ∑ a, ((inner ℝ (R ((inner ℝ n (basisVec3 a) : ℝ) • u - (inner ℝ u (basisVec3 a) : ℝ) • n)) w : ℝ) *
        inner ℝ (R (basisVec3 a)) w' +
      (inner ℝ (R (basisVec3 a)) w : ℝ) *
        inner ℝ (R ((inner ℝ n (basisVec3 a) : ℝ) • u - (inner ℝ u (basisVec3 a) : ℝ) • n)) w') = 0 := by
  have hc : ∀ (x : E3) (i : Fin 3), (inner ℝ x (basisVec3 i) : ℝ) = x i := fun x i => by
    rw [in3]; fin_cases i <;> simp [basisVec3]
  have hb : ∀ x z : E3, (inner ℝ (R x) z : ℝ) = x 0 * inner ℝ (R (basisVec3 0)) z +
      x 1 * inner ℝ (R (basisVec3 1)) z + x 2 * inner ℝ (R (basisVec3 2)) z := by
    intro x z
    have e : x = x 0 • basisVec3 0 + x 1 • basisVec3 1 + x 2 • basisVec3 2 := by
      ext i; fin_cases i <;> simp [basisVec3]
    conv_lhs => rw [e]
    simp only [map_add, map_smul, inner_add_left, real_inner_smul_left]
  simp only [hc, map_sub, map_smul, inner_sub_left, real_inner_smul_left, Fin.sum_univ_three]
  rw [hb u w, hb u w', hb n w, hb n w']
  ring

end BonnetPrep

section Bonnet
variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {F N : S2 → E3} {B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

/-- `dF` and `dF ∘ (B' - B)` on the model space. -/
noncomputable def dfE (F : S2 → E3) (q : S2) : E2 →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F q

noncomputable def enE (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (q : S2) :
    E2 →L[ℝ] E2 := B q

/-- The Bonnet connection on `S²`. -/
noncomputable def bon (F N : S2 → E3)
    (B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (q : S2) : E2 →L[ℝ] AE :=
  frm (N q) ((dfE F q).comp (enE B' q - enE B q)) (dfE F q)

omit [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] in
lemma bon_pull (p : S2) (y : E2) : pull (bon F N B B') p y =
    frm ((N ∘ (extChartAt (𝓡 2) p).symm) y)
      (((dfE F ((extChartAt (𝓡 2) p).symm y)).comp (enE B' ((extChartAt (𝓡 2) p).symm y) -
        enE B ((extChartAt (𝓡 2) p).symm y))).comp (dInv p y))
      ((dfE F ((extChartAt (𝓡 2) p).symm y)).comp (dInv p y)) := frm_comp _ _ _ _

lemma Realizes.bon_contDiff (R : Realizes F N B)
    (hreg : ∀ p k j, ContDiff ℝ 1 (fun y => endomInChart B' p y k j)) (p : S2) :
    ContDiff ℝ 1 (pull (bon F N B B') p) := by
  have hF1 := R.hF.of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  have P := R.patch p
  have e : pull (bon F N B B') p = _ := funext fun y => bon_pull p y
  rw [e]
  refine frm_contDiff (P.hN.of_le (by norm_num)) (clm_contDiff_of_basis fun j => ?_)
    (clm_contDiff_of_basis fun j => ?_)
  · have : (fun y => (((dfE F ((extChartAt (𝓡 2) p).symm y)).comp
        (enE B' ((extChartAt (𝓡 2) p).symm y) - enE B ((extChartAt (𝓡 2) p).symm y))).comp
        (dInv p y)) (basisVec2 j)) = fun y => ∑ k, endomInChart B' p y k j •
          pd k (F ∘ (extChartAt (𝓡 2) p).symm) y - ∑ k, endomInChart B p y k j •
          pd k (F ∘ (extChartAt (𝓡 2) p).symm) y := by
      funext y
      rw [← push_endom hF1 p y j, ← push_endom hF1 p y j]
      exact map_sub (dfE F ((extChartAt (𝓡 2) p).symm y)) _ _
    rw [this]
    exact (ContDiff.sum fun k _ => (hreg p k j).smul (pd_contDiff P.hf (by norm_num) k)).sub
      (ContDiff.sum fun k _ => (P.b_contDiff k j).smul (pd_contDiff P.hf (by norm_num) k))
  · have : (fun y => ((dfE F ((extChartAt (𝓡 2) p).symm y)).comp (dInv p y)) (basisVec2 j)) =
        pd j (F ∘ (extChartAt (𝓡 2) p).symm) := funext fun y => (pd_comp hF1 p y j).symm
    rw [this]
    exact pd_contDiff P.hf (by norm_num) j

lemma Realizes.bon_flat (R : Realizes F N B)
    (hreg : ∀ p k j, ContDiff ℝ 1 (fun y => endomInChart B' p y k j)) (hsa : IsSelfAdjointEndom B')
    (hdet : ∀ p : S2, (endomInChart B' p (extChartAt (𝓡 2) p p)).det = gaussCurvature p)
    (hcod : ∀ (p : S2) (k i j : Fin 2), codazziInChart B' p k i j (extChartAt (𝓡 2) p p) = 0)
    (p : S2) (u v : E2) :
    fderiv ℝ (pull (bon F N B B') p) (extChartAt (𝓡 2) p p) u v +
        pull (bon F N B B') p (extChartAt (𝓡 2) p p) u *
        pull (bon F N B B') p (extChartAt (𝓡 2) p p) v =
      fderiv ℝ (pull (bon F N B B') p) (extChartAt (𝓡 2) p p) v u +
        pull (bon F N B B') p (extChartAt (𝓡 2) p p) v *
        pull (bon F N B B') p (extChartAt (𝓡 2) p p) u := by
  have hF1 := R.hF.of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  have P := R.patch p
  have hA := R.bon_contDiff hreg p
  have e : pull (bon F N B B') p = _ := funext fun y => bon_pull p y
  rw [e] at hA ⊢
  refine P.frm_flat (c := endomInChart B' p) (fun k j => (hreg p k j).differentiable (by norm_num)) _
    (fun k => hcod p k 0 1) ((hdet p).trans (R.gauss p).symm) ?_ (fun z j => ?_)
    (fun z j => (pd_comp hF1 p z j).symm) (hA.differentiable (by norm_num) _) u v
  · -- self-adjointness in coordinates
    set y := extChartAt (𝓡 2) p p
    set q := (extChartAt (𝓡 2) p).symm y
    let x : Fin 2 → TangentSpace (𝓡 2) q := fun j => dInv p y (basisVec2 j)
    have h1 : ∀ j, mfderiv (𝓡 2) 𝓘(ℝ, E3) F q (B' q (x j)) =
        ∑ k, endomInChart B' p y k j • pd k (F ∘ (extChartAt (𝓡 2) p).symm) y :=
      fun j => push_endom hF1 p y j
    have h2 : ∀ j, mfderiv (𝓡 2) 𝓘(ℝ, E3) F q (x j) = pd j (F ∘ (extChartAt (𝓡 2) p).symm) y :=
      fun j => (pd_comp hF1 p y j).symm
    have h3 := (R.iso q (B' q (x 0)) (x 1)).trans ((hsa q (x 0) (x 1)).trans
      (R.iso q (x 0) (B' q (x 1))).symm)
    have h4 : (inner ℝ (∑ k, endomInChart B' p y k 0 • pd k (F ∘ (extChartAt (𝓡 2) p).symm) y)
        (pd 1 (F ∘ (extChartAt (𝓡 2) p).symm) y) : ℝ) =
        inner ℝ (pd 0 (F ∘ (extChartAt (𝓡 2) p).symm) y)
          (∑ k, endomInChart B' p y k 1 • pd k (F ∘ (extChartAt (𝓡 2) p).symm) y) := by
      rw [← h1 0, ← h1 1, ← h2 0, ← h2 1]; exact h3
    rw [sum_inner, inner_sum] at h4
    simp only [real_inner_smul_left, real_inner_smul_right, ← P.hG] at h4
    rw [h4]
    exact Finset.sum_congr rfl fun k _ => by rw [P.symm y 0 k]
  · have : (((dfE F ((extChartAt (𝓡 2) p).symm z)).comp
        (enE B' ((extChartAt (𝓡 2) p).symm z) - enE B ((extChartAt (𝓡 2) p).symm z))).comp
        (dInv p z)) (basisVec2 j) = ∑ k, endomInChart B' p z k j •
          pd k (F ∘ (extChartAt (𝓡 2) p).symm) z - ∑ k, endomInChart B p z k j •
          pd k (F ∘ (extChartAt (𝓡 2) p).symm) z := by
      rw [← push_endom hF1 p z j, ← push_endom hF1 p z j]
      exact map_sub (dfE F ((extChartAt (𝓡 2) p).symm z)) _ _
    rw [this, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => (sub_smul _ _ _).symm

end Bonnet
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology
open scoped Bundle ContDiff Manifold

section BonnetMain

/-- Rotation part of an operator on `ℝ³ × ℝ`. -/
noncomputable def rot (m : AE) : E3 →L[ℝ] E3 :=
  ((ContinuousLinearMap.fst ℝ E3 ℝ).comp m).comp (ContinuousLinearMap.inl ℝ E3 ℝ)

lemma rot_apply (m : AE) (w : E3) : rot m w = (m (w, 0)).1 := rfl

lemma dev_fst {n : E3} {U T : E2 →L[ℝ] E3} {A : E2 → E2 →L[ℝ] AE} {m : E2 → AE} {y : E2}
    (hA : A y = frm n U T) (hm : Dev A m y) {w : E2 → E3} (hw : DifferentiableAt ℝ w y) (s : ℝ) :
    ∃ L : E2 →L[ℝ] E3, HasFDerivAt (fun z => (m z (w z, s)).1) L y ∧
      ∀ v, L v = rot (m y) ((inner ℝ n (w y) : ℝ) • U v - (inner ℝ (U v) (w y) : ℝ) • n + s • T v +
        fderiv ℝ w y v) := by
  have h := (HasFDerivAt.clm_apply hm (hw.hasFDerivAt.prodMk (hasFDerivAt_const s y))).fst
  refine ⟨_, h, fun v => ?_⟩
  have e2 : ∀ x x' : E3, rot (m y) (x + x') = (m y (x, 0) + m y (x', 0)).1 := fun x x' => by
    rw [map_add, rot_apply, rot_apply]; rfl
  rw [e2, ← frm_apply, ← hA, add_comm]
  rfl

lemma fd_comp {F : S2 → E3} (hF : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F) (p : S2) (y : E2) :
    fderiv ℝ (F ∘ (extChartAt (𝓡 2) p).symm) y =
      (dfE F ((extChartAt (𝓡 2) p).symm y)).comp (dInv p y) := by
  have h := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓘(ℝ, E3)) y
    (hF.mdifferentiable (by simp) _) ((ch_symm_smooth p).mdifferentiable (by simp) y)
  rw [← mfderiv_eq_fderiv]; exact h

lemma dfE_eq {F : S2 → E3} (hF : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F) (q : S2) (x : E2) :
    dfE F q x = fderiv ℝ (F ∘ (extChartAt (𝓡 2) q).symm) (extChartAt (𝓡 2) q q) (mfE q q x) :=
  DFunLike.congr_fun (mf_eq hF q) x

lemma dInv_mfE (q : S2) (x : E2) : dInv q (extChartAt (𝓡 2) q q) (mfE q q x) = x := by
  have h : mfE q q = dFwd q (extChartAt (𝓡 2) q q) :=
    congrArg (mfE q) (extChartAt_to_inv (I := 𝓡 2) q).symm
  rw [h, dInv_dFwd]

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {F N : S2 → E3} {B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

/-- **Bonnet's theorem** on `(S², g)`: if one realisation exists, then every `C¹` self-adjoint
field satisfying the Gauss and Codazzi equations is the shape operator of a realisation. -/
theorem Realizes.bonnet (R : Realizes F N B)
    (hreg : ∀ p k j, ContDiff ℝ 1 (fun y => endomInChart B' p y k j)) (hsa : IsSelfAdjointEndom B')
    (hdet : ∀ p : S2, (endomInChart B' p (extChartAt (𝓡 2) p p)).det = gaussCurvature p)
    (hcod : ∀ (p : S2) (k i j : Fin 2), codazziInChart B' p k i j (extChartAt (𝓡 2) p p) = 0) :
    ∃ F' N' : S2 → E3, Realizes F' N' B' := by
  have hF1 := R.hF.of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hN1 := R.hN.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hA := fun p => R.bon_contDiff hreg p
  obtain ⟨M, ⟨q₀, hq₀⟩, hM⟩ := exists_develop hA
    (flat_of_center hA (R.bon_flat hreg hsa hdet hcod)) (1 : AE)
  have hM2 : ∀ p, ContDiff ℝ 2 (fun z => M ((extChartAt (𝓡 2) p).symm z)) := fun p => by
    have := flat_contDiff (hM p) 1 (by exact_mod_cast hA p)
    exact_mod_cast this
  let F' : S2 → E3 := fun q => (M q (0, 1)).1
  let N' : S2 → E3 := fun q => rot (M q) (N q)
  -- chart derivatives of `F'` and `N'`
  have hdF : ∀ p y, HasFDerivAt (F' ∘ (extChartAt (𝓡 2) p).symm)
      ((rot (M ((extChartAt (𝓡 2) p).symm y))).comp
        (fderiv ℝ (F ∘ (extChartAt (𝓡 2) p).symm) y)) y := by
    intro p y
    obtain ⟨L, hL, hLv⟩ := dev_fst (bon_pull p y) (hM p y) (differentiableAt_const (0 : E3)) 1
    refine HasFDerivAt.congr_fderiv hL (ContinuousLinearMap.ext fun v => ?_)
    rw [hLv, fd_comp hF1]
    simp
  have hunit : ∀ q, (inner ℝ (N q) (N q) : ℝ) = 1 := fun q => by
    rw [real_inner_self_eq_norm_sq, R.unit]; norm_num
  have horth : ∀ q (x : E2), (inner ℝ (dfE F q x) (N q) : ℝ) = 0 := fun q x => by
    rw [real_inner_comm]; exact R.orth q x
  have hdN : ∀ p y v, fderiv ℝ (N' ∘ (extChartAt (𝓡 2) p).symm) y v =
      rot (M ((extChartAt (𝓡 2) p).symm y)) (dfE F ((extChartAt (𝓡 2) p).symm y)
        ((enE B' ((extChartAt (𝓡 2) p).symm y) - enE B ((extChartAt (𝓡 2) p).symm y))
          (dInv p y v)) + fderiv ℝ (N ∘ (extChartAt (𝓡 2) p).symm) y v) := by
    intro p y v
    have hNd : DifferentiableAt ℝ (N ∘ (extChartAt (𝓡 2) p).symm) y :=
      (comp_contDiff le_infty1 hN1 p).differentiable (by norm_num) y
    obtain ⟨L, hL, hLv⟩ := dev_fst (bon_pull p y) (hM p y) hNd 0
    have e : fderiv ℝ (N' ∘ (extChartAt (𝓡 2) p).symm) y = L := hL.fderiv
    rw [e, hLv]
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, hunit, horth, one_smul,
      zero_smul, sub_zero, add_zero]
  -- regularity
  have hrot : ∀ p, ContDiff ℝ 2 (fun z => rot (M ((extChartAt (𝓡 2) p).symm z))) := fun p =>
    (contDiff_const.clm_comp (hM2 p)).clm_comp contDiff_const
  have hF' : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F' := contMDiff_of_charts le_infty3 fun p => by
    rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨fun y => (hdF p y).differentiableAt, by simp, ?_⟩
    rw [funext fun y => (hdF p y).fderiv]
    exact (hrot p).clm_comp ((comp_contDiff le_infty3 R.hF p).fderiv_right (by norm_num))
  have hN' : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N' := contMDiff_of_charts le_infty2 fun p =>
    (hrot p).clm_apply (comp_contDiff le_infty2 R.hN p)
  -- the rotation part is orthogonal
  have hiso : ∀ q (u v : E3), (inner ℝ (rot (M q) u) (rot (M q) v) : ℝ) = inner ℝ u v := by
    intro q
    refine isometry_of_rows fun w w' => ?_
    let H : S2 → ℝ := fun q => ∑ a, (inner ℝ (rot (M q) (basisVec3 a)) w : ℝ) *
      inner ℝ (rot (M q) (basisVec3 a)) w'
    have hloc : IsLocallyConstant H := by
      refine (IsLocallyConstant.iff_eventually_eq H).2 fun p => ?_
      have hz : ∀ y, HasFDerivAt (fun z => H ((extChartAt (𝓡 2) p).symm z)) (0 : E2 →L[ℝ] ℝ) y := by
        intro y
        choose L hL hLv using fun a : Fin 3 => dev_fst (bon_pull p y) (hM p y)
          (differentiableAt_const (basisVec3 a : E3)) 0
        have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ =>
          ((hL a).inner ℝ (hasFDerivAt_const w y)).mul ((hL a).inner ℝ (hasFDerivAt_const w' y))
        refine HasFDerivAt.congr_fderiv hs (ContinuousLinearMap.ext fun v => ?_)
        have ha := rows_alg (rot (M ((extChartAt (𝓡 2) p).symm y)))
          ((N ∘ (extChartAt (𝓡 2) p).symm) y)
          (((dfE F ((extChartAt (𝓡 2) p).symm y)).comp (enE B' ((extChartAt (𝓡 2) p).symm y) -
            enE B ((extChartAt (𝓡 2) p).symm y))).comp (dInv p y) v) w w'
        rw [zero_apply, sum_apply]
        refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) ha
        have hLa := hLv a v
        rw [fderiv_const_apply, zero_apply, add_zero, zero_smul, add_zero] at hLa
        rw [← hLa]
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, zero_apply, inner_zero_right,
          zero_add, smul_eq_mul, ← rot_apply]
        ring
      have hc : ∀ y y', H ((extChartAt (𝓡 2) p).symm y) = H ((extChartAt (𝓡 2) p).symm y') :=
        is_const_of_fderiv_eq_zero (fun y => (hz y).differentiableAt) fun y => (hz y).fderiv
      filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 2) p] with q hq
      have := hc (extChartAt (𝓡 2) p q) (extChartAt (𝓡 2) p p)
      rwa [(extChartAt (𝓡 2) p).left_inv hq, extChartAt_to_inv] at this
    have h1 : H q = H q₀ :=
      hloc.apply_eq_of_isPreconnected s2_preconnected (Set.mem_univ _) (Set.mem_univ _)
    refine h1.trans ?_
    have e : ∀ x : E3, rot (M q₀) x = x := fun x => by rw [hq₀]; rfl
    simp only [H, e]
    rw [in3, Fin.sum_univ_three]
    simp [in3, basisVec3]
  -- derivatives on the sphere
  have dF' : ∀ q (x : E2), dfE F' q x = rot (M q) (dfE F q x) := fun q x => by
    rw [dfE_eq (hF'.of_le (by norm_num)), dfE_eq hF1, (hdF q _).fderiv,
      ContinuousLinearMap.comp_apply, extChartAt_to_inv]
  have dN' : ∀ q (x : E2), dfE N' q x = rot (M q) (dfE F q (enE B' q x)) := fun q x => by
    have hs : dfE N q x = dfE F q (enE B q x) := R.shape q x
    rw [dfE_eq (hN'.of_le (by norm_num)), hdN, dInv_mfE, ← dfE_eq hN1, extChartAt_to_inv, hs,
      ← map_add]
    congr 2
    rw [sub_apply]; abel
  have i1 : ∀ q (u v : E2), (inner ℝ (dfE F' q u) (dfE F' q v) : ℝ) =
      inner ℝ (dfE F q u) (dfE F q v) := fun q u v => by rw [dF', dF', hiso]
  have i2 : ∀ q (v : E2), (inner ℝ (rot (M q) (N q)) (dfE F' q v) : ℝ) =
      inner ℝ (N q) (dfE F q v) := fun q v => by rw [dF', hiso]
  refine ⟨F', N', hF', hN', fun q u v => (i1 q u v).trans (R.iso q u v), fun q => ?_,
    fun q v => (i2 q v).trans (R.orth q v), fun q v => (dN' q v).trans (dF' q (enE B' q v)).symm⟩
  have h1 := hiso q (N q) (N q)
  rw [real_inner_self_eq_norm_sq, hunit] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

end BonnetMain
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology MeasureTheory
open scoped Bundle ContDiff Manifold

/-! ### Rigidity, algebraic half: Herglotz' formula plus a sign gives `det (B' - B) = 0` -/

section DetZero

lemma psd_form {α β γ : ℝ} (h : ∀ s t : ℝ, 0 ≤ α * s ^ 2 + 2 * β * s * t + γ * t ^ 2) :
    0 ≤ α ∧ 0 ≤ γ ∧ 0 ≤ α * γ - β ^ 2 := by
  have ha : 0 ≤ α := by simpa using h 1 0
  have hc : 0 ≤ γ := by simpa using h 0 1
  refine ⟨ha, hc, ?_⟩
  rcases hc.eq_or_lt with h0 | h0
  · have hb : β = 0 := by
      by_contra hne
      have h1 := h 1 (-(α + 1) / (2 * β))
      rw [← h0] at h1
      have h2 : 2 * β * 1 * (-(α + 1) / (2 * β)) = -(α + 1) := by field_simp
      rw [h2] at h1; linarith
    rw [hb, ← h0]; simp
  · have h1 := h γ (-β)
    have h2 : 0 ≤ γ * (α * γ - β ^ 2) := by nlinarith
    exact (mul_nonneg_iff_of_pos_left h0).1 h2

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {F N F' N' : S2 → E3}
variable {B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

/-- A translate of a realisation is a realisation. -/
lemma Realizes.translate (R : Realizes F N B) (a : E3) : Realizes (fun q => F q - a) N B := by
  have hF : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 (fun q => F q - a) :=
    contMDiff_of_charts le_infty3 fun p => (comp_contDiff le_infty3 R.hF p).sub contDiff_const
  have hd : ∀ q, dfE (fun q => F q - a) q = dfE F q := fun q => by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [dfE_eq (hF.of_le (by norm_num)), dfE_eq (R.hF.of_le (by norm_num))]
    exact congrArg (fun L : E2 →L[ℝ] E3 => L (mfE q q x))
      (fderiv_sub_const (f := F ∘ (extChartAt (𝓡 2) q).symm) a)
  have i1 : ∀ q (u v : E2), (inner ℝ (dfE (fun q => F q - a) q u) (dfE (fun q => F q - a) q v) : ℝ) =
      inner ℝ (dfE F q u) (dfE F q v) := fun q u v => by rw [hd]
  have i2 : ∀ q (v : E2), (inner ℝ (N q) (dfE (fun q => F q - a) q v) : ℝ) =
      inner ℝ (N q) (dfE F q v) := fun q v => by rw [hd]
  have i3 : ∀ q (v : E2), dfE F q v = dfE (fun q => F q - a) q v := fun q v => by rw [hd]
  exact ⟨hF, R.hN, fun q u v => (i1 q u v).trans (R.iso q u v), R.unit,
    fun q v => (i2 q v).trans (R.orth q v), fun q v => (R.shape q v).trans (i3 q (enE B q v))⟩

/-- The second fundamental form `G b` of a self-adjoint positive semidefinite field at a chart centre. -/
lemma form_psd (hsa : IsSelfAdjointEndom B) (hpsd : IsPosSemidefEndom B) (q : S2) :
    let G := metricInChart q (extChartAt (𝓡 2) q q)
    let b := matAt B q
    (G * b) 1 0 = (G * b) 0 1 ∧ 0 ≤ (G * b) 0 0 ∧ 0 ≤ (G * b) 1 1 ∧
      0 ≤ (G * b) 0 0 * (G * b) 1 1 - (G * b) 0 1 ^ 2 := by
  intro G b
  set y := extChartAt (𝓡 2) q q with hy
  let X : Fin 2 → TangentSpace (𝓡 2) ((extChartAt (𝓡 2) q).symm y) := fun i => dInv q y (basisVec2 i)
  have hG : ∀ i j, (inner ℝ (X i) (B _ (X j)) : ℝ) = (G * b) i j := by
    intro i j
    have h1 := inner_coord q y (X i) (B _ (X j))
    have h2 : ∀ k, (dFwd q y (B _ (X j))) k = b k j := fun k => rfl
    have h3 : dFwd q y (X i) = basisVec2 i := dFwd_dInv q y _
    rw [h1, h3, Matrix.mul_apply]
    have hGi : ∀ i k, metricInChart q y i k = G i k := fun _ _ => rfl
    simp only [h2, hGi, Fin.sum_univ_two]
    fin_cases i <;> simp [basisVec2, mul_comm]
  have hs : (G * b) 1 0 = (G * b) 0 1 := by
    rw [← hG, ← hG, real_inner_comm]; exact hsa _ _ _
  refine ⟨hs, ?_⟩
  refine psd_form fun s t => ?_
  have h := hpsd _ (s • X 0 + t • X 1)
  rw [real_inner_comm, map_add, map_smul, map_smul] at h
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hG, hs] at h
  linarith

/-- `det (B' - B) ≤ 0` for two self-adjoint positive semidefinite fields with equal determinant. -/
lemma det_sub_le (hsa : IsSelfAdjointEndom B) (hpsd : IsPosSemidefEndom B)
    (hsa' : IsSelfAdjointEndom B') (hpsd' : IsPosSemidefEndom B') (q : S2)
    (hdet : (matAt B' q).det = (matAt B q).det) : (matAt B' q - matAt B q).det ≤ 0 := by
  obtain ⟨s1, a1, c1, d1⟩ := form_psd hsa hpsd q
  obtain ⟨s2, a2, c2, d2⟩ := form_psd hsa' hpsd' q
  set G := metricInChart q (extChartAt (𝓡 2) q q)
  have hGp : 0 < G.det := metric_det_pos q _
  have e1 : (G * matAt B q).det = G.det * (matAt B q).det := Matrix.det_mul _ _
  have e2 : (G * matAt B' q).det = G.det * (matAt B' q).det := Matrix.det_mul _ _
  have e3 : (G * (matAt B' q - matAt B q)).det = G.det * (matAt B' q - matAt B q).det :=
    Matrix.det_mul _ _
  rw [Matrix.det_fin_two, s1] at e1
  rw [Matrix.det_fin_two, s2] at e2
  rw [Matrix.mul_sub, Matrix.det_fin_two] at e3
  simp only [Matrix.sub_apply, s1, s2] at e3
  have key := det_sub_nonpos (b' := (G * matAt B' q) 0 1) a1 c1 a2 c2 d1 (by rw [hdet] at e2; linarith)
  have : G.det * (matAt B' q - matAt B q).det ≤ 0 := by rw [← e3]; linarith
  exact nonpos_of_mul_nonpos_right this hGp

/-- **Herglotz' argument.** If `⟨F, N⟩ > 0` everywhere and `⟨F', N'⟩ ≥ 0` wherever `det (B' - B) ≠ 0`,
then `det (B' - B) = 0` everywhere. -/
theorem det_sub_eq_zero (R : Realizes F N B) (R' : Realizes F' N' B') (hpsd : IsPosSemidefEndom B)
    (hpsd' : IsPosSemidefEndom B') (hpos : ∀ p, 0 < (inner ℝ (F p) (N p) : ℝ))
    (hnn : ∀ p, (matAt B' p - matAt B p).det ≠ 0 → 0 ≤ (inner ℝ (F' p) (N' p) : ℝ)) (p : S2) :
    (matAt B' p - matAt B p).det = 0 := by
  obtain ⟨hc, hi⟩ := herglotz_pair R R'
  have hle : ∀ p, (matAt B' p - matAt B p).det ≤ 0 := fun p =>
    det_sub_le R.selfAdjoint hpsd R'.selfAdjoint hpsd' p ((R'.gauss p).trans (R.gauss p).symm)
  set φ : S2 → ℝ := fun p => |ratio F N p| *
      (((inner ℝ (F p) (N p) : ℝ) + inner ℝ (F' p) (N' p)) * (matAt B' p - matAt B p).det) with hφ
  have hφ0 : ∀ p, φ p ≤ 0 := fun p => by
    refine mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) ?_
    by_cases h : (matAt B' p - matAt B p).det = 0
    · rw [h, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos (add_nonneg (hpos p).le (hnn p h)) (hle p)
  by_contra hne
  have h2 : 0 < (inner ℝ (F p) (N p) : ℝ) + inner ℝ (F' p) (N' p) :=
    add_pos_of_pos_of_nonneg (hpos p) (hnn p hne)
  have h1 : φ p ≠ 0 := mul_ne_zero (abs_ne_zero.2 (R.ratio_ne p)) (mul_ne_zero h2.ne' hne)
  have h3 := integral_pos_of_integrable_nonneg_nonzero (μ := (volume : Measure E3).toSphere)
    (f := fun p => -φ p) (x := p) hc.neg
    (hc.neg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun p => neg_nonneg.2 (hφ0 p)) (neg_ne_zero.2 h1)
  rw [integral_neg, hi, neg_zero] at h3
  exact lt_irrefl _ h3

omit [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] in
/-- An endomorphism field is determined at `q` by its matrix in the chart centred at `q`. -/
lemma eq_of_matAt {q : S2} (h : matAt B' q = matAt B q) : B' q = B q := by
  set y := extChartAt (𝓡 2) q q with hy
  have key : ∀ u : E2, enE B' ((extChartAt (𝓡 2) q).symm y) u = enE B ((extChartAt (𝓡 2) q).symm y) u := by
    intro u
    have h1 : dFwd q y (enE B' ((extChartAt (𝓡 2) q).symm y) u) =
        dFwd q y (enE B ((extChartAt (𝓡 2) q).symm y) u) := by
      ext k
      refine (endom_coord (B := B') q y u k).trans (Eq.trans ?_ (endom_coord (B := B) q y u k).symm)
      exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (congrFun (congrFun h k) j)
    rw [← dInv_dFwd q y (enE B' _ u), h1, dInv_dFwd]
  have h2 : (extChartAt (𝓡 2) q).symm y = q := extChartAt_to_inv q
  rw [h2] at key
  exact ContinuousLinearMap.ext key

/-- Where the curvature is positive, `det (B' - B) = 0` forces `B' = B`. -/
theorem eq_of_curvature_pos (hsa : IsSelfAdjointEndom B) (hpsd : IsPosSemidefEndom B)
    (hsa' : IsSelfAdjointEndom B') (hpsd' : IsPosSemidefEndom B') (q : S2)
    (hdet : (matAt B' q).det = (matAt B q).det) (hK : 0 < (matAt B q).det)
    (h0 : (matAt B' q - matAt B q).det = 0) : B' q = B q := by
  obtain ⟨s1, a1, c1, d1⟩ := form_psd hsa hpsd q
  obtain ⟨s2, a2, c2, d2⟩ := form_psd hsa' hpsd' q
  set G := metricInChart q (extChartAt (𝓡 2) q q)
  have hGp : 0 < G.det := metric_det_pos q _
  have e1 : (G * matAt B q).det = G.det * (matAt B q).det := Matrix.det_mul _ _
  have e2 : (G * matAt B' q).det = G.det * (matAt B' q).det := Matrix.det_mul _ _
  have e3 : (G * (matAt B' q - matAt B q)).det = G.det * (matAt B' q - matAt B q).det :=
    Matrix.det_mul _ _
  rw [Matrix.det_fin_two, s1] at e1
  rw [Matrix.det_fin_two, s2, hdet] at e2
  rw [h0, mul_zero, Matrix.mul_sub, Matrix.det_fin_two] at e3
  simp only [Matrix.sub_apply, s1, s2] at e3
  have hk : 0 < G.det * (matAt B q).det := mul_pos hGp hK
  have p1 : 0 < (G * matAt B q) 0 0 := a1.lt_of_ne fun h => by
    rw [← h] at e1; nlinarith [sq_nonneg ((G * matAt B q) 0 1)]
  have p2 : 0 < (G * matAt B' q) 0 0 := a2.lt_of_ne fun h => by
    rw [← h] at e2; nlinarith [sq_nonneg ((G * matAt B' q) 0 1)]
  obtain ⟨r1, r2, r3⟩ := eq_of_det_sub_eq_zero (c := (G * matAt B q) 1 1) (c' := (G * matAt B' q) 1 1)
    (b := (G * matAt B q) 0 1) (b' := (G * matAt B' q) 0 1) p1 p2 (by linarith) (by linarith)
    (by linarith)
  have hGG : G * matAt B' q = G * matAt B q := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact r1
    · exact r2
    · exact s2.trans (r2.trans s1.symm)
    · exact r3
  have hu : IsUnit G.det := hGp.ne'.isUnit
  refine eq_of_matAt ?_
  have h1 := congrArg (G⁻¹ * ·) hGG
  simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul G hu, Matrix.one_mul] using h1

end DetZero
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold

/-! ### Herglotz' formula with a weight -/

section Weighted

/-- Chart derivative at the centre. -/
noncomputable def dc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (Φ : S2 → V) (p : S2)
    (i : Fin 2) : V := pd i (Φ ∘ (extChartAt (𝓡 2) p).symm) (extChartAt (𝓡 2) p p)

/-- `dF ∘ C` at the centre. -/
noncomputable def fc (F : S2 → E3) (C : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) (j : Fin 2) : E3 := ∑ k, matAt C p k j • dc F p k

lemma ch_self {V : Type*} (Φ : S2 → V) (p : S2) :
    (Φ ∘ (extChartAt (𝓡 2) p).symm) (extChartAt (𝓡 2) p p) = Φ p :=
  congrArg Φ (extChartAt_to_inv (I := 𝓡 2) p)

lemma dc_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {Φ : S2 → V} {g : V → W} {p : S2}
    (hΦ : Differentiable ℝ (Φ ∘ (extChartAt (𝓡 2) p).symm)) (hg : Differentiable ℝ g) (i : Fin 2) :
    dc (fun q => g (Φ q)) p i = fderiv ℝ g (Φ p) (dc Φ p i) := by
  have h := ((hg _).hasFDerivAt.comp (extChartAt (𝓡 2) p p) (hΦ _).hasFDerivAt).fderiv
  have h2 := congrArg (fun L : E2 →L[ℝ] W => L (basisVec2 i)) h
  rw [ch_self] at h2
  exact h2

lemma dc_mul {φ ψ : S2 → ℝ} {p : S2}
    (h : Differentiable ℝ (φ ∘ (extChartAt (𝓡 2) p).symm))
    (h' : Differentiable ℝ (ψ ∘ (extChartAt (𝓡 2) p).symm)) (i : Fin 2) :
    dc (fun q => φ q * ψ q) p i = φ p * dc ψ p i + dc φ p i * ψ p := by
  have := pd_mul (h (extChartAt (𝓡 2) p p)) (h' _) i
  rw [ch_self, ch_self] at this
  exact this

lemma dc_inner {u v : S2 → E3} {p : S2}
    (h : Differentiable ℝ (u ∘ (extChartAt (𝓡 2) p).symm))
    (h' : Differentiable ℝ (v ∘ (extChartAt (𝓡 2) p).symm)) (i : Fin 2) :
    dc (fun q => (inner ℝ (u q) (v q) : ℝ)) p i =
      inner ℝ (u p) (dc v p i) + inner ℝ (dc u p i) (v p) := by
  have := pd_inner (h (extChartAt (𝓡 2) p p)) (h' _) i
  rw [ch_self, ch_self] at this
  exact this

lemma dc_sub_const {u : S2 → E3} (a : E3) (p : S2) (i : Fin 2) :
    dc (fun q => u q - a) p i = dc u p i :=
  congrArg (fun L : E2 →L[ℝ] E3 => L (basisVec2 i))
    (fderiv_sub_const (f := u ∘ (extChartAt (𝓡 2) p).symm) a)

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {F N : S2 → E3} {B C : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

theorem Realizes.weighted (R : Realizes F N B) {Φ : S2 → ℝ}
    (hΦ : ∀ p, ContDiff ℝ 1 (Φ ∘ (extChartAt (𝓡 2) p).symm))
    (hC : ∀ p k j, ContDiff ℝ 1 (fun y => endomInChart C p y k j))
    (hcod : ∀ p k, codazziInChart C p k 0 1 (extChartAt (𝓡 2) p p) = 0) :
    Continuous (fun p : S2 => Φ p * (ratio F N p * ((inner ℝ (F p) (N p) : ℝ) *
      mix (matAt B p) (matAt C p) - (matAt C p).trace)) +
        (dc Φ p 0 * (inner ℝ (cr (F p) (N p)) (fc F C p 1) : ℝ) -
          dc Φ p 1 * (inner ℝ (cr (F p) (N p)) (fc F C p 0) : ℝ)) / jac p) ∧
    ∫ p : S2, (Φ p * (ratio F N p * ((inner ℝ (F p) (N p) : ℝ) *
      mix (matAt B p) (matAt C p) - (matAt C p).trace)) +
        (dc Φ p 0 * (inner ℝ (cr (F p) (N p)) (fc F C p 1) : ℝ) -
          dc Φ p 1 * (inner ℝ (cr (F p) (N p)) (fc F C p 0) : ℝ)) / jac p)
        ∂(volume : Measure E3).toSphere = 0 := by
  have hF1 := R.hF.of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  let ℓ : S2 → E2 →L[ℝ] ℝ := fun q => Φ q • (innerSL ℝ (cr (F q) (N q))).comp
    ((mfderiv (𝓡 2) 𝓘(ℝ, E3) F q : E2 →L[ℝ] E3).comp (C q : E2 →L[ℝ] E2))
  let m : S2 → Fin 2 → E2 → ℝ := fun p j y =>
    (inner ℝ (cr ((F ∘ (extChartAt (𝓡 2) p).symm) y) ((N ∘ (extChartAt (𝓡 2) p).symm) y))
        (∑ k, endomInChart C p y k j • pd k (F ∘ (extChartAt (𝓡 2) p).symm) y) : ℝ)
  have hm : ∀ p j, ContDiff ℝ 1 (m p j) := fun p j => by
    have P := R.patch p
    exact (cr_contDiff (P.hf.of_le (by norm_num)) (P.hN.of_le (by norm_num))).inner ℝ
      (ContDiff.sum fun k _ => (hC p k j).smul (pd_contDiff P.hf (by norm_num) k))
  have hℓ : ∀ p y j, ℓ ((extChartAt (𝓡 2) p).symm y) (dInv p y (basisVec2 j)) =
      (Φ ∘ (extChartAt (𝓡 2) p).symm) y * m p j y := by
    intro p y j
    simp only [m]
    rw [← push_endom hF1 p y j]; rfl
  obtain ⟨a, ha, haℓ⟩ := exists_covector ℓ (fun p j => by
    simp only [hℓ]
    exact (hΦ p).mul (hm p j))
  obtain ⟨c, hc, hcc, hint⟩ := stokes_chart ha
  have key : (fun p : S2 => Φ p * (ratio F N p * ((inner ℝ (F p) (N p) : ℝ) *
      mix (matAt B p) (matAt C p) - (matAt C p).trace)) +
        (dc Φ p 0 * (inner ℝ (cr (F p) (N p)) (fc F C p 1) : ℝ) -
          dc Φ p 1 * (inner ℝ (cr (F p) (N p)) (fc F C p 0) : ℝ)) / jac p) = fun p => -c p := by
    funext p
    have h1 := hc p
    have h2 := (R.patch p).herglotz (fun k j => (hC p k j).differentiable (by norm_num))
      (extChartAt (𝓡 2) p p) (fun k => hcod p k)
    unfold curlC at h1
    simp only [haℓ, hℓ] at h1
    rw [pd_mul ((hΦ p).differentiable (by norm_num) _) ((hm p 1).differentiable (by norm_num) _),
      pd_mul ((hΦ p).differentiable (by norm_num) _) ((hm p 0).differentiable (by norm_num) _)] at h1
    have h2' : pd 0 (m p 1) (extChartAt (𝓡 2) p p) - pd 1 (m p 0) (extChartAt (𝓡 2) p p) = _ := h2
    have h3 : ∀ j, m p j (extChartAt (𝓡 2) p p) = (inner ℝ (cr (F p) (N p)) (fc F C p j) : ℝ) := by
      intro j; simp only [m]; rw [ch_self, ch_self]; rfl
    rw [ch_self, ch_self] at h2'
    rw [ch_self, h3, h3] at h1
    have hj := jac_ne_zero p
    have hd : ∀ i, pd i (Φ ∘ (extChartAt (𝓡 2) p).symm) (extChartAt (𝓡 2) p p) = dc Φ p i := fun _ => rfl
    rw [hd, hd] at h1
    have h4 : c p = -((Φ p * (pd 0 (m p 1) (extChartAt (𝓡 2) p p) - pd 1 (m p 0) (extChartAt (𝓡 2) p p))
        + (dc Φ p 0 * (inner ℝ (cr (F p) (N p)) (fc F C p 1) : ℝ) -
          dc Φ p 1 * (inner ℝ (cr (F p) (N p)) (fc F C p 0) : ℝ))) / jac p) := by
      field_simp
      linarith
    rw [h4, h2']
    unfold ratio matAt
    field_simp
  rw [key]
  exact ⟨hcc.neg, by rw [integral_neg, hint, neg_zero]⟩

/-- Chart data of a realisation at a point: the values of the patch equations at the centre. -/
lemma Realizes.dN (R : Realizes F N B) (p : S2) (j : Fin 2) :
    dc N p j = ∑ k, matAt B p k j • dc F p k := (R.patch p).hb _ j

lemma Realizes.dN_eq (R : Realizes F N B) (p : S2) (j : Fin 2) : dc N p j = fc F B p j := R.dN p j

lemma Realizes.dF_orth (R : Realizes F N B) (p : S2) (j : Fin 2) :
    (inner ℝ (N p) (dc F p j) : ℝ) = 0 := by
  have := (R.patch p).hNf (extChartAt (𝓡 2) p p) j
  rwa [ch_self] at this

end Weighted
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold

/-! ### Step D, flux half: the support function is nonnegative off the flat part -/

section Flux

lemma zero_of_int {W : S2 → ℝ} (hc : Continuous W) (h0 : ∀ p, 0 ≤ W p)
    (hi : ∫ p, W p ∂(volume : Measure E3).toSphere = 0) (p : S2) : W p = 0 := by
  by_contra hne
  have h3 := integral_pos_of_integrable_nonneg_nonzero (μ := (volume : Measure E3).toSphere)
    (f := W) (x := p) hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) h0 hne
  rw [hi] at h3
  exact lt_irrefl _ h3

/-- A trace free, determinant free, `G`-symmetric matrix vanishes. -/
lemma mat_zero {G E : Matrix (Fin 2) (Fin 2) ℝ} (hG : 0 < G.det) (hGs : G 1 0 = G 0 1)
    (hs : (G * E) 1 0 = (G * E) 0 1) (ht : E.trace = 0) (hd : E.det = 0) : E = 0 := by
  rw [Matrix.det_fin_two] at hG hd
  rw [Matrix.trace_fin_two] at ht
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hs
  rw [hGs] at hG hs
  set a := E 0 0
  set b := E 0 1
  set c := E 1 0
  have hdd : E 1 1 = -a := by linarith
  rw [hdd] at hs hd
  have hbc : b * c = -a ^ 2 := by linarith
  have h1 : (G 0 0 * b + G 1 1 * c) ^ 2 + 4 * a ^ 2 * (G 0 0 * G 1 1 - G 0 1 * G 0 1) = 0 := by
    have h2 : G 0 0 * b - G 1 1 * c = 2 * G 0 1 * a := by linarith
    have h3 : (G 0 0 * b - G 1 1 * c) ^ 2 = 4 * G 0 1 ^ 2 * a ^ 2 := by rw [h2]; ring
    linear_combination h3 + 4 * G 0 0 * G 1 1 * hbc
  have ha2 : a ^ 2 * (G 0 0 * G 1 1 - G 0 1 * G 0 1) = 0 := le_antisymm
    (by nlinarith [sq_nonneg (G 0 0 * b + G 1 1 * c)]) (by positivity)
  have ha : a = 0 := by
    rcases mul_eq_zero.1 ha2 with h | h
    · exact pow_eq_zero_iff (by norm_num) |>.1 h
    · exact absurd h hG.ne'
  have h4 : G 0 0 * b + G 1 1 * c = 0 := by
    rw [ha] at h1; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
  have h5 : G 0 0 * b - G 1 1 * c = 0 := by rw [ha] at hs; linarith
  have hG0 : G 0 0 ≠ 0 := fun h => by rw [h] at hG; nlinarith [sq_nonneg (G 0 1)]
  have hG1 : G 1 1 ≠ 0 := fun h => by rw [h] at hG; nlinarith [sq_nonneg (G 0 1)]
  have hb : b = 0 := (mul_eq_zero.1 (show G 0 0 * b = 0 by linarith)).resolve_left hG0
  have hc : c = 0 := (mul_eq_zero.1 (show G 1 1 * c = 0 by linarith)).resolve_left hG1
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hdd.trans (by rw [ha, neg_zero]; rfl)

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {F N : S2 → E3} {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

lemma metric_symm (p : S2) (y : E2) : metricInChart p y 1 0 = metricInChart p y 0 1 := by
  rw [metric_apply, metric_apply, real_inner_comm]

lemma metric_diag (p : S2) (y : E2) (i : Fin 2) : 0 < metricInChart p y i i := by
  have h0 : ∀ i, 0 ≤ metricInChart p y i i := fun i => by
    rw [metric_apply]; exact real_inner_self_nonneg
  have h := metric_det_pos p y
  rw [Matrix.det_fin_two, metric_symm] at h
  refine (h0 i).lt_of_ne fun h1 => ?_
  fin_cases i
  · have h2 : metricInChart p y 0 0 = 0 := h1.symm
    rw [h2] at h; nlinarith [sq_nonneg (metricInChart p y 0 1)]
  · have h2 : metricInChart p y 1 1 = 0 := h1.symm
    rw [h2] at h; nlinarith [sq_nonneg (metricInChart p y 0 1)]

lemma trace_nonneg (hsa : IsSelfAdjointEndom B) (hpsd : IsPosSemidefEndom B) (q : S2) :
    0 ≤ (matAt B q).trace := by
  obtain ⟨s1, a1, c1, d1⟩ := form_psd hsa hpsd q
  have hG := metric_det_pos q (extChartAt (𝓡 2) q q)
  have g0 := metric_diag q (extChartAt (𝓡 2) q q) 0
  have g1 := metric_diag q (extChartAt (𝓡 2) q q) 1
  have gs := metric_symm q (extChartAt (𝓡 2) q q)
  set G := metricInChart q (extChartAt (𝓡 2) q q)
  set b := matAt B q
  have h1 : G.det * b.trace = G 1 1 * (G * b) 0 0 + G 0 0 * (G * b) 1 1 - 2 * G 0 1 * (G * b) 0 1 := by
    have h2 : 2 * G 0 1 * (G * b) 0 1 = G 0 1 * (G * b) 1 0 + G 0 1 * (G * b) 0 1 := by rw [s1]; ring
    rw [h2]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two, gs]
    ring
  rw [Matrix.det_fin_two, gs] at hG
  refine (mul_nonneg_iff_of_pos_left (metric_det_pos q (extChartAt (𝓡 2) q q))).1 ?_
  change 0 ≤ G.det * b.trace
  rw [h1]
  by_contra hcon
  push Not at hcon
  set β := (G * b) 0 1
  set α := (G * b) 0 0
  set γ := (G * b) 1 1
  have e1 : 0 ≤ G 1 1 * α + G 0 0 * γ := by positivity
  have e2 : (G 1 1 * α + G 0 0 * γ) ^ 2 < (2 * G 0 1 * β) ^ 2 := by
    apply pow_lt_pow_left₀ (by linarith) e1 (by norm_num)
  have e3 : 4 * (G 0 1 * G 0 1) * β ^ 2 ≤ 4 * (G 0 0 * G 1 1) * (α * γ) := by
    have := mul_le_mul hG.le.ge d1.ge (by positivity) (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.2 (sub_pos.1 hG).le) (sq_nonneg β),
      mul_nonneg (mul_nonneg g0.le g1.le) d1]
  nlinarith [sq_nonneg (G 1 1 * α - G 0 0 * γ)]

/-- If the support function is nonnegative where the curvature is positive, then the shape operator
vanishes where the support function is negative (weighted Minkowski formula). -/
theorem Realizes.flux (R : Realizes F N B) (hpsd : IsPosSemidefEndom B)
    (hpos : ∀ p, 0 < (matAt B p).det → 0 ≤ (inner ℝ (F p) (N p) : ℝ)) (p : S2)
    (hp : (inner ℝ (F p) (N p) : ℝ) < 0) : matAt B p = 0 := by
  have hdF : ∀ p, ContDiff ℝ 1 (F ∘ (extChartAt (𝓡 2) p).symm) := fun p =>
    (R.patch p).hf.of_le (by norm_num)
  have hdN : ∀ p, ContDiff ℝ 1 (N ∘ (extChartAt (𝓡 2) p).symm) := fun p =>
    (R.patch p).hN.of_le (by norm_num)
  let s : S2 → ℝ := fun q => inner ℝ (F q) (N q)
  have hs : ∀ p, ContDiff ℝ 1 (s ∘ (extChartAt (𝓡 2) p).symm) := fun p => (hdF p).inner ℝ (hdN p)
  let g : ℝ → ℝ := fun t => expNegInvGlue (-t)
  have hg : ContDiff ℝ 1 g := expNegInvGlue.contDiff.comp contDiff_neg
  have hg0 : ∀ t, 0 ≤ g t := fun t => expNegInvGlue.nonneg _
  have hg1 : ∀ t, 0 ≤ t → g t = 0 := fun t ht => expNegInvGlue.zero_of_nonpos (by linarith)
  have hg2 : ∀ t, 0 ≤ t → fderiv ℝ g t = 0 := fun t ht =>
    IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun u => by rw [hg1 t ht]; exact hg0 u)
  have hdet0 : ∀ q, s q < 0 → (matAt B q).det = 0 := fun q hq => by
    obtain ⟨s1, a1, c1, d1⟩ := form_psd R.selfAdjoint hpsd q
    have hG := metric_det_pos q (extChartAt (𝓡 2) q q)
    have e1 := Matrix.det_mul (metricInChart q (extChartAt (𝓡 2) q q)) (matAt B q)
    rw [Matrix.det_fin_two, s1] at e1
    have h0 : 0 ≤ (matAt B q).det := (mul_nonneg_iff_of_pos_left hG).1 (by rw [← e1]; linarith)
    by_contra hne
    exact absurd (hpos q (h0.lt_of_ne (Ne.symm hne))) (not_le.2 hq)
  obtain ⟨hc, hi⟩ := R.weighted (Φ := fun q => g (s q)) (C := B) (fun p => hg.comp (hs p))
    (fun p => (R.patch p).b_contDiff) (fun p k => R.codazzi p k 0 1 _)
  have key : ∀ q, g (s q) * (ratio F N q * ((inner ℝ (F q) (N q) : ℝ) *
      mix (matAt B q) (matAt B q) - (matAt B q).trace)) +
        (dc (fun q => g (s q)) q 0 * (inner ℝ (cr (F q) (N q)) (fc F B q 1) : ℝ) -
          dc (fun q => g (s q)) q 1 * (inner ℝ (cr (F q) (N q)) (fc F B q 0) : ℝ)) / jac q =
      -(g (s q) * (ratio F N q * (matAt B q).trace)) := by
    intro q
    have hd : ∀ i, dc (fun q => g (s q)) q i = fderiv ℝ g (s q) (dc s q i) := fun i =>
      dc_comp ((hs q).differentiable (by norm_num)) (hg.differentiable (by norm_num)) i
    rw [hd, hd]
    rcases le_or_gt 0 (s q) with h | h
    · rw [hg1 _ h, hg2 _ h]; simp
    · have h0 := hdet0 q h
      have hm : mix (matAt B q) (matAt B q) = 0 := by
        rw [Matrix.det_fin_two] at h0; unfold mix; linarith
      have hds : ∀ i, dc s q i = (inner ℝ (F q) (fc F B q i) : ℝ) := fun i => by
        have := dc_inner (p := q) ((hdF q).differentiable (by norm_num))
          ((hdN q).differentiable (by norm_num)) i
        rw [R.dN_eq, real_inner_comm (N q) (dc F q i), R.dF_orth, add_zero] at this
        exact this
      have hlin : ∀ x : ℝ, fderiv ℝ g (s q) x = x * fderiv ℝ g (s q) 1 := fun x => by
        simp
      have hz : (inner ℝ (F q) (fc F B q 0) : ℝ) * inner ℝ (cr (F q) (N q)) (fc F B q 1) -
          (inner ℝ (F q) (fc F B q 1) : ℝ) * inner ℝ (cr (F q) (N q)) (fc F B q 0) = 0 := by
        rw [Matrix.det_fin_two] at h0
        simp only [fc, Fin.sum_univ_two, inner_add_right, real_inner_smul_right]
        linear_combination ((inner ℝ (F q) (dc F q 0) : ℝ) * inner ℝ (cr (F q) (N q)) (dc F q 1) -
          (inner ℝ (F q) (dc F q 1) : ℝ) * inner ℝ (cr (F q) (N q)) (dc F q 0)) * h0
      rw [hm, hds, hds, hlin, hlin (inner ℝ (F q) (fc F B q 1) : ℝ)]
      have hz2 : (inner ℝ (F q) (fc F B q 0) : ℝ) * fderiv ℝ g (s q) 1 *
          inner ℝ (cr (F q) (N q)) (fc F B q 1) - (inner ℝ (F q) (fc F B q 1) : ℝ) *
          fderiv ℝ g (s q) 1 * inner ℝ (cr (F q) (N q)) (fc F B q 0) = 0 := by
        linear_combination (fderiv ℝ g (s q) 1) * hz
      rw [hz2]; ring
  replace hc : Continuous fun q => -(g (s q) * (ratio F N q * (matAt B q).trace)) :=
    hc.congr fun q => key q
  replace hi : ∫ q, -(g (s q) * (ratio F N q * (matAt B q).trace)) ∂(volume : Measure E3).toSphere = 0 :=
    (integral_congr_ae (Filter.Eventually.of_forall fun q => key q)).symm.trans hi
  have hW : ∀ q, g (s q) * (ratio F N q * (matAt B q).trace) = 0 := by
    have hc' : Continuous fun q => g (s q) * (ratio F N q * (matAt B q).trace) :=
      hc.neg.congr fun q => neg_neg _
    rw [integral_neg, neg_eq_zero] at hi
    rcases R.ratio_sign with hr | hr
    · exact zero_of_int hc' (fun q => mul_nonneg (hg0 _) (mul_nonneg (hr q).le
        (trace_nonneg R.selfAdjoint hpsd q))) hi
    · intro q
      have := zero_of_int hc (fun q => neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hg0 _)
        (mul_nonpos_of_nonpos_of_nonneg (hr q).le (trace_nonneg R.selfAdjoint hpsd q))))
        (by rw [integral_neg, hi, neg_zero]) q
      linarith
  have hgp : g (s p) ≠ 0 := (expNegInvGlue.pos_of_pos (by linarith [show s p < 0 from hp])).ne'
  have ht : (matAt B p).trace = 0 :=
    ((mul_eq_zero.1 (hW p)).resolve_left hgp |> mul_eq_zero.1).resolve_left (R.ratio_ne p)
  exact mat_zero (metric_det_pos p _) (metric_symm p _)
    (form_psd R.selfAdjoint hpsd p).1 ht (hdet0 p hp)

end Flux
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold

/-! ### Step E, preparation: two weighted integral formulas for `D = B' - B` -/

section Star

lemma cr_sub_left (a b c : E3) : cr (a - b) c = cr a c - cr b c := by
  ext k
  fin_cases k
  · change (a 1 - b 1) * c 2 - (a 2 - b 2) * c 1 = (a 1 * c 2 - a 2 * c 1) - (b 1 * c 2 - b 2 * c 1)
    ring
  · change (a 2 - b 2) * c 0 - (a 0 - b 0) * c 2 = (a 2 * c 0 - a 0 * c 2) - (b 2 * c 0 - b 0 * c 2)
    ring
  · change (a 0 - b 0) * c 1 - (a 1 - b 1) * c 0 = (a 0 * c 1 - a 1 * c 0) - (b 0 * c 1 - b 1 * c 0)
    ring

lemma ratio_eq (F N : S2 → E3) (p : S2) :
    ratio F N p = (inner ℝ (cr (dc F p 0) (dc F p 1)) (N p) : ℝ) / jac p := rfl

/-- Two `G`-symmetric matrices of rank at most one whose sum has rank at most one are proportional. -/
lemma mat_prop {G b d : Matrix (Fin 2) (Fin 2) ℝ} (hG : 0 < G.det) (hGs : G 1 0 = G 0 1)
    (hb : (G * b) 1 0 = (G * b) 0 1) (hd : (G * d) 1 0 = (G * d) 0 1) (h1 : b.det = 0)
    (h2 : d.det = 0) (h3 : mix b d = 0) : d.trace • b = b.trace • d := by
  rw [← sub_eq_zero]
  refine mat_zero hG hGs ?_ ?_ ?_
  · rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, hb, hd]
  · rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]; ring
  · rw [Matrix.det_fin_two] at h1 h2
    unfold mix at h3
    rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (d 0 0 + d 1 1) ^ 2 * h1 + (b 0 0 + b 1 1) ^ 2 * h2 -
      (d 0 0 + d 1 1) * (b 0 0 + b 1 1) * h3

lemma mat_cross {b d : Matrix (Fin 2) (Fin 2) ℝ} (h : d.trace • b = b.trace • d)
    (ht : b.trace ≠ 0) (hb : b.det = 0) (k l : Fin 2) : b k 0 * d l 1 = b k 1 * d l 0 := by
  have h1 : ∀ i j, d.trace * b i j = b.trace * d i j := fun i j => by
    simpa using congrFun (congrFun h i) j
  refine mul_left_cancel₀ ht ?_
  have h2 : b k 0 * b l 1 = b k 1 * b l 0 := by
    rw [Matrix.det_fin_two] at hb
    fin_cases k <;> fin_cases l <;> simp <;> linarith
  linear_combination d.trace * h2 - b k 0 * h1 l 1 + b k 1 * h1 l 0

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {F N F' N' : S2 → E3}
variable {B B' C : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

/-- The difference field. -/
noncomputable def dif (B' B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) :
    (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p := fun p => B' p - B p

omit [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] in
lemma endom_dif (p : S2) (y : E2) (k j : Fin 2) : endomInChart (dif B' B) p y k j =
    endomInChart B' p y k j - endomInChart B p y k j := by
  have h : dFwd p y ((show E2 from B' ((extChartAt (𝓡 2) p).symm y) (dInv p y (basisVec2 j))) -
      (show E2 from B ((extChartAt (𝓡 2) p).symm y) (dInv p y (basisVec2 j)))) = _ := map_sub _ _ _
  exact congrArg (fun w : E2 => w k) h

omit [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] in
lemma matAt_dif (p : S2) : matAt (dif B' B) p = matAt B' p - matAt B p := by
  ext k j; exact endom_dif p _ k j

lemma Realizes.dif_contDiff (R : Realizes F N B) (R' : Realizes F' N' B') (p : S2) (k j : Fin 2) :
    ContDiff ℝ 1 (fun y => endomInChart (dif B' B) p y k j) := by
  simp only [endom_dif]
  exact ((R'.patch p).b_contDiff k j).sub ((R.patch p).b_contDiff k j)

lemma Realizes.dif_codazzi (R : Realizes F N B) (R' : Realizes F' N' B') (p : S2) (k : Fin 2) (y : E2) :
    codazziInChart (dif B' B) p k 0 1 y = 0 := by
  have h1 := R.codazzi p k 0 1 y
  have h2 := R'.codazzi p k 0 1 y
  have hd : ∀ i j, partialDeriv2 (fun z => endomInChart (dif B' B) p z k j) i y =
      partialDeriv2 (fun z => endomInChart B' p z k j) i y -
        partialDeriv2 (fun z => endomInChart B p z k j) i y := fun i j => by
    simp only [endom_dif, partialDeriv2_eq]
    exact pd_sub (((R'.patch p).b_contDiff k j).differentiable (by norm_num) y)
      (((R.patch p).b_contDiff k j).differentiable (by norm_num) y) i
  unfold codazziInChart covDerivEndomInChart at *
  rw [hd, hd]
  simp only [endom_dif, Fin.sum_univ_two] at *
  linear_combination h2 - h1

/-- The hypotheses of step E, at one point. -/
structure Flat (B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) : Prop where
  sa : IsSelfAdjointEndom B
  sa' : IsSelfAdjointEndom B'
  psd : IsPosSemidefEndom B
  psd' : IsPosSemidefEndom B'
  det : ∀ p, (matAt B' p).det = (matAt B p).det
  h0 : ∀ p, (matAt B' p - matAt B p).det = 0
  hK : ∀ p, 0 < (matAt B p).det → B' p = B p

lemma Flat.sym (H : Flat B B') (p : S2) :
    (metricInChart p (extChartAt (𝓡 2) p p) * matAt (dif B' B) p) 1 0 =
      (metricInChart p (extChartAt (𝓡 2) p p) * matAt (dif B' B) p) 0 1 := by
  rw [matAt_dif, Matrix.mul_sub, Matrix.sub_apply, Matrix.sub_apply, (form_psd H.sa H.psd p).1,
    (form_psd H.sa' H.psd' p).1]

lemma Flat.det_nonneg (H : Flat B B') (p : S2) : 0 ≤ (matAt B p).det := by
  obtain ⟨s1, a1, c1, d1⟩ := form_psd H.sa H.psd p
  have hG := metric_det_pos p (extChartAt (𝓡 2) p p)
  have e1 := Matrix.det_mul (metricInChart p (extChartAt (𝓡 2) p p)) (matAt B p)
  rw [Matrix.det_fin_two, s1] at e1
  exact (mul_nonneg_iff_of_pos_left hG).1 (by rw [← e1]; linarith)

lemma Flat.dif_zero (H : Flat B B') {p : S2} (h : 0 < (matAt B p).det) : matAt (dif B' B) p = 0 := by
  rw [matAt_dif, sub_eq_zero]
  unfold matAt
  ext k j
  have hq : (extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p p) = p := extChartAt_to_inv p
  have h2 : B' ((extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p p)) =
      B ((extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p p)) := by rw [hq]; exact H.hK p h
  rw [endom_apply, endom_apply, h2]

lemma Flat.mix (H : Flat B B') (p : S2) : mix (matAt B p) (matAt (dif B' B) p) = 0 := by
  have h1 := H.det p
  have h2 := H.h0 p
  rw [matAt_dif]
  rw [Matrix.det_fin_two, Matrix.det_fin_two] at h1
  rw [Matrix.det_fin_two] at h2
  simp only [Matrix.sub_apply] at h2
  unfold M283568.mix
  simp only [Matrix.sub_apply]
  linarith

lemma Flat.prop (H : Flat B B') {p : S2} (h : (matAt B p).det = 0) :
    (matAt (dif B' B) p).trace • matAt B p = (matAt B p).trace • matAt (dif B' B) p :=
  mat_prop (metric_det_pos p _) (metric_symm p _) (form_psd H.sa H.psd p).1 (H.sym p) h
    (by rw [matAt_dif]; exact H.h0 p) (H.mix p)

lemma Flat.cross (H : Flat B B') (p : S2) (k l : Fin 2) :
    matAt B p k 0 * matAt (dif B' B) p l 1 = matAt B p k 1 * matAt (dif B' B) p l 0 := by
  rcases (H.det_nonneg p).eq_or_lt with h | h
  · by_cases ht : (matAt B p).trace = 0
    · have h1 : matAt B p = 0 := mat_zero (metric_det_pos p _) (metric_symm p _)
        (form_psd H.sa H.psd p).1 ht h.symm
      simp [h1]
    · exact mat_cross (H.prop h.symm) ht h.symm k l
  · rw [H.dif_zero h]; simp

/-- The `dψ(N)` term vanishes. -/
lemma Flat.dN_term (H : Flat B B') (R : Realizes F N B) (L : E3 →L[ℝ] ℝ) (w : E3) (p : S2) :
    L (dc N p 0) * (inner ℝ w (fc F (dif B' B) p 1) : ℝ) -
      L (dc N p 1) * (inner ℝ w (fc F (dif B' B) p 0) : ℝ) = 0 := by
  rw [R.dN, R.dN]
  simp only [fc, Fin.sum_univ_two, inner_add_right, real_inner_smul_right, map_add, map_smul, smul_eq_mul]
  have h := H.cross p
  linear_combination
    L (dc F p 0) * (inner ℝ w (dc F p 0) : ℝ) * h 0 0 + L (dc F p 0) * (inner ℝ w (dc F p 1) : ℝ) * h 0 1 +
    L (dc F p 1) * (inner ℝ w (dc F p 0) : ℝ) * h 1 0 + L (dc F p 1) * (inner ℝ w (dc F p 1) : ℝ) * h 1 1

theorem Flat.star_trace (H : Flat B B') (R : Realizes F N B) (R' : Realizes F' N' B') {ψ : E3 → ℝ}
    (hψ : ContDiff ℝ 1 ψ) :
    Continuous (fun p : S2 => ψ (N p) * (ratio F N p * (matAt (dif B' B) p).trace)) ∧
      ∫ p : S2, ψ (N p) * (ratio F N p * (matAt (dif B' B) p).trace)
        ∂(volume : Measure E3).toSphere = 0 := by
  have hdN : ∀ p, ContDiff ℝ 1 (N ∘ (extChartAt (𝓡 2) p).symm) := fun p =>
    (R.patch p).hN.of_le (by norm_num)
  obtain ⟨hc, hi⟩ := R.weighted (Φ := fun q => ψ (N q)) (C := dif B' B) (fun p => hψ.comp (hdN p))
    (R.dif_contDiff R') (fun p k => R.dif_codazzi R' p k _)
  have key : ∀ q, ψ (N q) * (ratio F N q * ((inner ℝ (F q) (N q) : ℝ) *
      M283568.mix (matAt B q) (matAt (dif B' B) q) - (matAt (dif B' B) q).trace)) +
        (dc (fun q => ψ (N q)) q 0 * (inner ℝ (cr (F q) (N q)) (fc F (dif B' B) q 1) : ℝ) -
          dc (fun q => ψ (N q)) q 1 * (inner ℝ (cr (F q) (N q)) (fc F (dif B' B) q 0) : ℝ)) / jac q =
      -(ψ (N q) * (ratio F N q * (matAt (dif B' B) q).trace)) := by
    intro q
    have hd : ∀ i, dc (fun q => ψ (N q)) q i = fderiv ℝ ψ (N q) (dc N q i) := fun i =>
      dc_comp ((hdN q).differentiable (by norm_num)) (hψ.differentiable (by norm_num)) i
    rw [hd, hd, H.dN_term R, H.mix]
    ring
  constructor
  · exact (hc.congr key).neg.congr fun q => neg_neg _
  · have h2 := (integral_congr_ae (Filter.Eventually.of_forall fun q => key q)).symm.trans hi
    rw [integral_neg, neg_eq_zero] at h2
    exact h2

/-- The quadratic form `cof D (e, e)`, up to the area ratio. -/
noncomputable def qD (F N : S2 → E3) (C : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (e : E3) (p : S2) : ℝ :=
  ((inner ℝ (dc F p 0) e : ℝ) * (inner ℝ (cr e (N p)) (fc F C p 1) : ℝ) -
    (inner ℝ (dc F p 1) e : ℝ) * (inner ℝ (cr e (N p)) (fc F C p 0) : ℝ)) / jac p

theorem Flat.star_quad (H : Flat B B') (R : Realizes F N B) (R' : Realizes F' N' B') {ψ : E3 → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {g h : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (h t) t) (hh : Continuous h) (e : E3) :
    Continuous (fun p : S2 => ψ (N p) * h (inner ℝ (F p) e) * qD F N (dif B' B) e p) ∧
      ∫ p : S2, ψ (N p) * h (inner ℝ (F p) e) * qD F N (dif B' B) e p
        ∂(volume : Measure E3).toSphere = 0 := by
  have hdF : ∀ p, ContDiff ℝ 1 (F ∘ (extChartAt (𝓡 2) p).symm) := fun p =>
    (R.patch p).hf.of_le (by norm_num)
  have hdN : ∀ p, ContDiff ℝ 1 (N ∘ (extChartAt (𝓡 2) p).symm) := fun p =>
    (R.patch p).hN.of_le (by norm_num)
  have hgd : deriv g = h := funext fun t => (hg t).deriv
  have hg1 : ContDiff ℝ 1 g := contDiff_one_iff_deriv.2 ⟨fun t => (hg t).differentiableAt, by rwa [hgd]⟩
  have hGc : ContDiff ℝ 1 (fun w : E3 => g (inner ℝ w e)) :=
    hg1.comp (contDiff_id.inner ℝ contDiff_const)
  let Φ : S2 → ℝ := fun q => ψ (N q) * g (inner ℝ (F q) e)
  have hΦ : ∀ p, ContDiff ℝ 1 (Φ ∘ (extChartAt (𝓡 2) p).symm) := fun p =>
    (hψ.comp (hdN p)).mul (hGc.comp (hdF p))
  obtain ⟨hc, hi⟩ := R.weighted (C := dif B' B) hΦ (R.dif_contDiff R') (fun p k => R.dif_codazzi R' p k _)
  obtain ⟨hc', hi'⟩ := (R.translate e).weighted (C := dif B' B) hΦ (R.dif_contDiff R')
    (fun p k => R.dif_codazzi R' p k _)
  have hint : ∀ {φ : S2 → ℝ}, Continuous φ → Integrable φ (volume : Measure E3).toSphere :=
    fun h => h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs := integral_sub (hint hc) (hint hc')
  rw [hi, hi', sub_zero] at hs
  have hsc := hc.sub hc'
  have key : ∀ q, (Φ q * (ratio F N q * ((inner ℝ (F q) (N q) : ℝ) *
      M283568.mix (matAt B q) (matAt (dif B' B) q) - (matAt (dif B' B) q).trace)) +
        (dc Φ q 0 * (inner ℝ (cr (F q) (N q)) (fc F (dif B' B) q 1) : ℝ) -
          dc Φ q 1 * (inner ℝ (cr (F q) (N q)) (fc F (dif B' B) q 0) : ℝ)) / jac q) -
      (Φ q * (ratio (fun q => F q - e) N q * ((inner ℝ (F q - e) (N q) : ℝ) *
      M283568.mix (matAt B q) (matAt (dif B' B) q) - (matAt (dif B' B) q).trace)) +
        (dc Φ q 0 * (inner ℝ (cr (F q - e) (N q)) (fc (fun q => F q - e) (dif B' B) q 1) : ℝ) -
          dc Φ q 1 * (inner ℝ (cr (F q - e) (N q)) (fc (fun q => F q - e) (dif B' B) q 0) : ℝ)) / jac q) =
      ψ (N q) * h (inner ℝ (F q) e) * qD F N (dif B' B) e q := by
    intro q
    have hr : ratio (fun q => F q - e) N q = ratio F N q := by
      rw [ratio_eq, ratio_eq, dc_sub_const, dc_sub_const]
    have hf : ∀ j, fc (fun q => F q - e) (dif B' B) q j = fc F (dif B' B) q j := fun j => by
      simp only [fc, dc_sub_const]
    have hd : ∀ i, dc Φ q i = ψ (N q) * (h (inner ℝ (F q) e) * (inner ℝ (dc F q i) e : ℝ)) +
        fderiv ℝ ψ (N q) (dc N q i) * g (inner ℝ (F q) e) := fun i => by
      have h1 := dc_mul (p := q) (φ := fun q => ψ (N q)) (ψ := fun q => g (inner ℝ (F q) e))
        ((hψ.comp (hdN q)).differentiable (by norm_num)) ((hGc.comp (hdF q)).differentiable (by norm_num)) i
      have h2 : dc (fun q => ψ (N q)) q i = fderiv ℝ ψ (N q) (dc N q i) :=
        dc_comp ((hdN q).differentiable (by norm_num)) (hψ.differentiable (by norm_num)) i
      have h3 : dc (fun q => g (inner ℝ (F q) e)) q i =
          fderiv ℝ (fun w : E3 => g (inner ℝ w e)) (F q) (dc F q i) :=
        dc_comp ((hdF q).differentiable (by norm_num)) (hGc.differentiable (by norm_num)) i
      have h4 : HasFDerivAt (fun w : E3 => (inner ℝ w e : ℝ)) (innerSL ℝ e) (F q) := by
        have := (innerSL ℝ e).hasFDerivAt (x := F q)
        refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
        exact real_inner_comm e w
      have h5 := ((hg (inner ℝ (F q) e)).comp_hasFDerivAt (F q) h4).fderiv
      have h6 : fderiv ℝ (fun w : E3 => g (inner ℝ w e)) (F q) (dc F q i) =
          h (inner ℝ (F q) e) * (inner ℝ (dc F q i) e : ℝ) := by
        have h7 := congrArg (fun L : E3 →L[ℝ] ℝ => L (dc F q i)) h5
        refine h7.trans ?_
        change h (inner ℝ (F q) e) * (inner ℝ e (dc F q i) : ℝ) = _
        exact congrArg (h (inner ℝ (F q) e) * ·) (real_inner_comm (dc F q i) e)
      rw [← h6, ← h3, ← h2]; exact h1
    rw [hr, hf, hf, H.mix, cr_sub_left, inner_sub_left, inner_sub_left, inner_sub_left, hd, hd, qD]
    have hz := H.dN_term R (fderiv ℝ ψ (N q)) (cr e (N q)) q
    have hj := jac_ne_zero q
    field_simp
    linear_combination g (inner ℝ (F q) e) * hz
  exact ⟨hsc.congr key, (integral_congr_ae (Filter.Eventually.of_forall fun q => key q)).symm.trans hs⟩

end Star
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold

/-! ### Step E: the flat part -/

section StepE

lemma det_lin (u v n : E3) (a b : ℝ) :
    (inner ℝ (cr (a • u + b • v) n) u : ℝ) = b * (inner ℝ (cr u v) n : ℝ) ∧
    (inner ℝ (cr (a • u + b • v) n) v : ℝ) = -a * (inner ℝ (cr u v) n : ℝ) := by
  have cr0 : ∀ a d : E3, cr a d 0 = a 1 * d 2 - a 2 * d 1 := fun _ _ => rfl
  have cr1 : ∀ a d : E3, cr a d 1 = a 2 * d 0 - a 0 * d 2 := fun _ _ => rfl
  have cr2 : ∀ a d : E3, cr a d 2 = a 0 * d 1 - a 1 * d 0 := fun _ _ => rfl
  constructor <;> simp only [in3, cr0, cr1, cr2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {K : Set E3} {F N F' N' : S2 → E3}
variable {B B' C : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

lemma mem_body (h : IsSmoothConvexEmbedding K F) (q : S2) : F q ∈ K :=
  h.1.isClosed.frontier_subset (h.2.2.2.2.2.1 ▸ Set.mem_range_self q)

/-- Two points with the same outward normal: the chord is in the kernel of the shape operator. -/
lemma segment_normal (h : IsSmoothConvexEmbedding K F) (hN : IsOutwardUnitNormal K F N)
    (R : Realizes F N B) {p r : S2} (hpr : N r = N p) :
    (inner ℝ (F p - F r) (N p) : ℝ) = 0 ∧ ∀ j, (inner ℝ (F p - F r) (dc N p j) : ℝ) = 0 := by
  have h1 : ∀ q, 0 ≤ (inner ℝ (F q - F r) (N q) : ℝ) := fun q => by
    have := (hN.2 q).2.2 (F r) (mem_body h r)
    rw [← neg_sub, inner_neg_left] at this; linarith
  have h2 : (inner ℝ (F p - F r) (N p) : ℝ) = 0 := by
    have := (hN.2 r).2.2 (F p) (mem_body h p)
    rw [hpr] at this
    exact le_antisymm this (h1 p)
  refine ⟨h2, fun j => ?_⟩
  have hdF : ContDiff ℝ 1 (F ∘ (extChartAt (𝓡 2) p).symm) := (R.patch p).hf.of_le (by norm_num)
  have hdN : ContDiff ℝ 1 (N ∘ (extChartAt (𝓡 2) p).symm) := (R.patch p).hN.of_le (by norm_num)
  have h3 := dc_inner (p := p) (u := fun q => F q - F r) (v := N)
    ((hdF.sub contDiff_const).differentiable (by norm_num)) (hdN.differentiable (by norm_num)) j
  rw [dc_sub_const, real_inner_comm (N p) (dc F p j), R.dF_orth, add_zero] at h3
  rw [← h3]
  have h4 : fderiv ℝ ((fun q => (inner ℝ (F q - F r) (N q) : ℝ)) ∘ (extChartAt (𝓡 2) p).symm)
      (extChartAt (𝓡 2) p p) = 0 := by
    refine IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
    rw [ch_self (fun q => (inner ℝ (F q - F r) (N q) : ℝ)) p]
    exact h2.le.trans (h1 _)
  unfold dc pd
  rw [h4]; rfl

lemma Realizes.fc_coeff (R : Realizes F N B) (p : S2) {j : Fin 2} (h : fc F C p j = 0) (k : Fin 2) :
    matAt C p k j = 0 := by
  have h1 := congrArg (fun w : E3 => (inner ℝ (dual (F ∘ (extChartAt (𝓡 2) p).symm) (metricInChart p) k
    (extChartAt (𝓡 2) p p)) w : ℝ)) h
  simp only [fc, inner_zero_right, inner_sum, real_inner_smul_right] at h1
  have h2 : ∀ m, (inner ℝ (dual (F ∘ (extChartAt (𝓡 2) p).symm) (metricInChart p) k
    (extChartAt (𝓡 2) p p)) (dc F p m) : ℝ) = if k = m then 1 else 0 := fun m => by
    exact (R.patch p).dual_pd (extChartAt (𝓡 2) p p) k m
  simp only [h2] at h1
  simpa using h1

/-- Step E at a point where `B ≠ 0`. -/
theorem Flat.caseI (H : Flat B B') (R : Realizes F N B) (R' : Realizes F' N' B')
    (h : IsSmoothConvexEmbedding K F) (hN : IsOutwardUnitNormal K F N) (p : S2)
    (hb : matAt B p ≠ 0) : matAt (dif B' B) p = 0 := by
  by_contra hd
  have hdet : (matAt B p).det = 0 := by
    by_contra hne
    exact hd (H.dif_zero ((H.det_nonneg p).lt_of_ne (Ne.symm hne)))
  have ht : (matAt B p).trace ≠ 0 := fun h0 => hb (mat_zero (metric_det_pos p _) (metric_symm p _)
    (form_psd H.sa H.psd p).1 h0 hdet)
  have hprop := H.prop hdet
  have hpr : ∀ i j, (matAt (dif B' B) p).trace * matAt B p i j =
      (matAt B p).trace * matAt (dif B' B) p i j := fun i j => by
    simpa using congrFun (congrFun hprop i) j
  have htd : (matAt (dif B' B) p).trace ≠ 0 := fun h0 => hd (by
    ext i j
    have := hpr i j
    rw [h0, zero_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_left ht)
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hxb : ∀ k, matAt B p k 0 * x 0 + matAt B p k 1 * x 1 = 0 := fun k => by
    have := congrFun hx k
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hxd : ∀ k, matAt (dif B' B) p k 0 * x 0 + matAt (dif B' B) p k 1 * x 1 = 0 := fun k => by
    refine (mul_eq_zero.1 (?_ : (matAt B p).trace * _ = 0)).resolve_left ht
    linear_combination (matAt (dif B' B) p).trace * hxb k - x 0 * hpr k 0 - x 1 * hpr k 1
  set e : E3 := x 0 • dc F p 0 + x 1 • dc F p 1 with he
  obtain ⟨m0, m1⟩ := det_lin (dc F p 0) (dc F p 1) (N p) (x 0) (x 1)
  rw [← he] at m0 m1
  have hδ : (inner ℝ (cr (dc F p 0) (dc F p 1)) (N p) : ℝ) ≠ 0 := fun h0 => R.ratio_ne p (by
    rw [ratio_eq, h0, zero_div])
  set δ : ℝ := inner ℝ (cr (dc F p 0) (dc F p 1)) (N p) with hδd
  have he0 : e ≠ 0 := fun h0 => by
    have hc0 : cr 0 (N p) = 0 := by ext k; fin_cases k <;> simp [cr]
    rw [h0, hc0, inner_zero_left] at m0 m1
    have x1 : x 1 = 0 := (mul_eq_zero.1 m0.symm).resolve_right hδ
    have x0 : x 0 = 0 := neg_eq_zero.1 ((mul_eq_zero.1 m1.symm).resolve_right hδ)
    exact hx0 (by ext i; fin_cases i; exacts [x0, x1])
  have hq : qD F N (dif B' B) e p ≠ 0 := by
    have h1 : qD F N (dif B' B) e p = -(δ * (matAt (dif B' B) p).trace * (inner ℝ e e : ℝ)) / jac p := by
      have h2 : (inner ℝ e e : ℝ) = x 0 * inner ℝ (dc F p 0) e + x 1 * inner ℝ (dc F p 1) e := by
        conv_lhs => rw [he]
        rw [← he, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      rw [h2, Matrix.trace_fin_two]
      unfold qD
      congr 1
      simp only [fc, Fin.sum_univ_two, inner_add_right, real_inner_smul_right, m0, m1]
      linear_combination (inner ℝ (dc F p 0) e : ℝ) * δ * hxd 0 - (inner ℝ (dc F p 1) e : ℝ) * δ * (-1) * hxd 1
    rw [h1]
    exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hδ htd)
      (inner_self_ne_zero.2 he0))) (jac_ne_zero p)
  have huniq : ∀ r, N r = N p → (inner ℝ (F r) e : ℝ) = inner ℝ (F p) e → r = p := by
    intro r hr hre
    obtain ⟨s1, s2⟩ := segment_normal h hN R hr
    have s3 : (inner ℝ (F p - F r) e : ℝ) = 0 := by rw [inner_sub_left, hre, sub_self]
    set u := F p - F r with hu
    simp only [R.dN, Fin.sum_univ_two, inner_add_right, real_inner_smul_right] at s2
    rw [he, inner_add_right, real_inner_smul_right, real_inner_smul_right] at s3
    set u0 : ℝ := inner ℝ u (dc F p 0)
    set u1 : ℝ := inner ℝ u (dc F p 1)
    rw [Matrix.trace_fin_two] at ht
    have t1 : x 0 * u1 = 0 := (mul_eq_zero.1 (show (matAt B p 0 0 + matAt B p 1 1) * (x 0 * u1) = 0 by
      linear_combination u1 * hxb 0 + x 0 * s2 1 - matAt B p 0 1 * s3)).resolve_left ht
    have t2 : x 1 * u0 = 0 := (mul_eq_zero.1 (show (matAt B p 0 0 + matAt B p 1 1) * (x 1 * u0) = 0 by
      linear_combination u0 * hxb 1 + x 1 * s2 0 - matAt B p 1 0 * s3)).resolve_left ht
    have hu01 : u0 = 0 ∧ u1 = 0 := by
      by_cases x0 : x 0 = 0
      · have x1 : x 1 ≠ 0 := fun x1 => hx0 (by ext i; fin_cases i; exacts [x0, x1])
        have hu0 := (mul_eq_zero.1 t2).resolve_left x1
        rw [x0, zero_mul, zero_add] at s3
        exact ⟨hu0, (mul_eq_zero.1 s3).resolve_left x1⟩
      · have hu1 := (mul_eq_zero.1 t1).resolve_left x0
        rw [hu1, mul_zero, add_zero] at s3
        exact ⟨(mul_eq_zero.1 s3).resolve_left x0, hu1⟩
    have hu0 : u = 0 := by
      refine (R.patch p).eq_zero (extChartAt (𝓡 2) p p) (fun i => ?_) ?_
      · rw [real_inner_comm]
        fin_cases i
        · exact hu01.1
        · exact hu01.2
      · rw [ch_self, real_inner_comm]; exact s1
    exact h.2.2.2.2.1 (sub_eq_zero.1 hu0).symm
  -- localisation
  set Q : S2 → ℝ := qD F N (dif B' B) e with hQ
  have hQc : Continuous Q := (H.star_quad R R' (ψ := fun _ => 1) contDiff_const (g := id)
    (h := fun _ => 1) hasDerivAt_id continuous_const e).1.congr (fun q => by simp [hQ])
  have hFc : Continuous F := R.hF.continuous
  have hNc : Continuous N := R.hN.continuous
  have hC : IsCompact {r | Q r * Q p ≤ 0} :=
    (isClosed_le (hQc.mul continuous_const) continuous_const).isCompact
  let ρ : S2 → ℝ := fun r => ‖N r - N p‖ ^ 2 + ((inner ℝ (F r) e : ℝ) - inner ℝ (F p) e) ^ 2
  have hρ : Continuous ρ := ((hNc.sub continuous_const).norm.pow 2).add
    (((hFc.inner continuous_const).sub continuous_const).pow 2)
  obtain ⟨m, hm, hmC⟩ := hC.exists_forall_le' (f := ρ) hρ.continuousOn (a := 0) (fun r hr => by
    have h0 : 0 ≤ ρ r := by positivity
    refine h0.lt_of_ne fun h1 => ?_
    have h2 : ‖N r - N p‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖N r - N p‖, sq_nonneg ((inner ℝ (F r) e : ℝ) - inner ℝ (F p) e)]
    have h3 : ((inner ℝ (F r) e : ℝ) - inner ℝ (F p) e) ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖N r - N p‖, sq_nonneg ((inner ℝ (F r) e : ℝ) - inner ℝ (F p) e)]
    have h4 := huniq r (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h2)))
      (sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h3))
    rw [h4] at hr
    exact absurd hr (not_le.2 (mul_self_pos.2 hq)))
  let ψ : E3 → ℝ := fun n => expNegInvGlue (m / 2 - ‖n - N p‖ ^ 2)
  let hh : ℝ → ℝ := fun t => expNegInvGlue (m / 2 - (t - inner ℝ (F p) e) ^ 2)
  have hψ : ContDiff ℝ 1 ψ := expNegInvGlue.contDiff.comp
    (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ))
  have hhc : Continuous hh := (expNegInvGlue.contDiff (n := 0)).continuous.comp
    (continuous_const.sub ((continuous_id.sub continuous_const).pow 2))
  obtain ⟨hc, hi⟩ := H.star_quad R R' hψ (g := fun t => ∫ s in (0 : ℝ)..t, hh s)
    (fun t => (hhc.integral_hasStrictDerivAt 0 t).hasDerivAt) hhc e
  have hz := zero_of_int (W := fun r => ψ (N r) * hh (inner ℝ (F r) e) * qD F N (dif B' B) e r * Q p)
    (hc.mul (continuous_const (y := Q p))) (fun r => by
    change 0 ≤ ψ (N r) * hh (inner ℝ (F r) e) * Q r * Q p
    by_cases hr : Q r * Q p ≤ 0
    · have h1 := hmC r hr
      have h2 : ψ (N r) * hh (inner ℝ (F r) e) = 0 := by
        rcases le_or_gt (m / 2) (‖N r - N p‖ ^ 2) with h3 | h3
        · rw [show ψ (N r) = 0 from expNegInvGlue.zero_of_nonpos (by linarith), zero_mul]
        · rw [show hh (inner ℝ (F r) e) = 0 from expNegInvGlue.zero_of_nonpos (by
            have : m ≤ ‖N r - N p‖ ^ 2 + ((inner ℝ (F r) e : ℝ) - inner ℝ (F p) e) ^ 2 := h1
            linarith), mul_zero]
      rw [h2, zero_mul, zero_mul]
    · rw [mul_assoc]
      exact mul_nonneg (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))
        (not_le.1 hr).le) (by rw [integral_mul_const, hi, zero_mul]) p
  have p1 : 0 < ψ (N p) := expNegInvGlue.pos_of_pos (by simp [hm])
  have p2 : 0 < hh (inner ℝ (F p) e) := expNegInvGlue.pos_of_pos (by simp [hm])
  exact (mul_ne_zero (mul_ne_zero (mul_pos p1 p2).ne' hq) hq) hz

end StepE
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold

/-! ### Step E: planar pieces, and the conclusion -/

section StepE2
variable {C : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

lemma endom_zero {p : S2} {y : E2} (h : C ((extChartAt (𝓡 2) p).symm y) = 0) (k j : Fin 2) :
    endomInChart C p y k j = 0 := by
  rw [endom_apply, h]
  have : dFwd p y (0 : E2) = 0 := map_zero _
  exact congrArg (fun w : E2 => w k) this

lemma zero_of_matAt {q : S2} (h : matAt C q = 0) : C q = 0 := by
  refine eq_of_matAt (B' := C) (B := fun _ => 0) ?_
  rw [h]
  ext k j
  exact (endom_zero (C := fun _ => 0) rfl k j).symm

lemma eventually_chart {P : S2 → Prop} {p : S2}
    (h : ∀ᶠ y in 𝓝 (extChartAt (𝓡 2) p p), P ((extChartAt (𝓡 2) p).symm y)) : ∀ᶠ q in 𝓝 p, P q := by
  have h1 := (continuousAt_extChartAt (I := 𝓡 2) p).eventually h
  filter_upwards [h1, extChartAt_source_mem_nhds (I := 𝓡 2) p] with q hq hs
  rwa [(extChartAt (𝓡 2) p).left_inv hs] at hq

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {K : Set E3} {F N F' N' : S2 → E3}
variable {B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

theorem Flat.caseII (H : Flat B B') (R : Realizes F N B) (R' : Realizes F' N' B')
    (h : IsSmoothConvexEmbedding K F) (hN : IsOutwardUnitNormal K F N)
    (hall : ∀ p, matAt B p ≠ 0 → matAt (dif B' B) p = 0) (p : S2) : matAt (dif B' B) p = 0 := by
  by_contra hd
  set y0 := extChartAt (𝓡 2) p p with hy0
  obtain ⟨k, j, hkj⟩ : ∃ k j, endomInChart (dif B' B) p y0 k j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hd (by ext k j; exact hcon k j)
  have hev : ∀ᶠ y in 𝓝 y0, endomInChart (dif B' B) p y k j ≠ 0 :=
    (R.dif_contDiff R' p k j).continuous.continuousAt.eventually_ne hkj
  have hne : ∀ y, endomInChart (dif B' B) p y k j ≠ 0 →
      matAt (dif B' B) ((extChartAt (𝓡 2) p).symm y) ≠ 0 := fun y hy h0 =>
    hy (endom_zero (zero_of_matAt h0) k j)
  have hBz : ∀ y, endomInChart (dif B' B) p y k j ≠ 0 → B ((extChartAt (𝓡 2) p).symm y) = 0 :=
    fun y hy => zero_of_matAt (by_contra fun hb => hne y hy (hall _ hb))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have P := R.patch p
  have hconst : ∀ y ∈ ball y0 ε, N ((extChartAt (𝓡 2) p).symm y) = N p := by
    intro y hy
    have hdz : ∀ z ∈ ball y0 ε, fderiv ℝ (N ∘ (extChartAt (𝓡 2) p).symm) z = 0 := fun z hz => by
      have h1 : ∀ i, pd i (N ∘ (extChartAt (𝓡 2) p).symm) z = 0 := fun i => by
        rw [P.hb]
        exact Finset.sum_eq_zero fun k _ => by rw [endom_zero (hBz z (hball z hz)), zero_smul]
      refine ContinuousLinearMap.ext fun v => ?_
      rw [e2_expand v, map_sum]
      simp only [map_smul]
      exact Finset.sum_eq_zero fun i _ => by
        rw [show fderiv ℝ (N ∘ (extChartAt (𝓡 2) p).symm) z (basisVec2 i) = 0 from h1 i, smul_zero]
    have h2 := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball y0 ε).isPreconnected
      (P.hN.differentiable (by norm_num)).differentiableOn hdz hy (mem_ball_self hε)
    rw [ch_self] at h2
    exact h2
  -- the whole face is flat for `B`
  have hface : ∀ r, N r = N p → matAt B r = 0 := by
    intro r hr
    have hv : ∀ j, dc N r j = 0 := fun j => by
      set v := dc N r j with hvd
      have h1 : ∀ᶠ y in 𝓝 y0, (inner ℝ ((F ∘ (extChartAt (𝓡 2) p).symm) y) v : ℝ) = inner ℝ (F r) v := by
        filter_upwards [ball_mem_nhds y0 hε] with y hy
        have := (segment_normal h hN R (p := r) (r := (extChartAt (𝓡 2) p).symm y)
          ((hconst y hy).trans hr.symm)).2 j
        rw [inner_sub_left] at this
        exact (sub_eq_zero.1 this).symm
      refine P.eq_zero y0 (fun i => ?_) ?_
      · have h2 := pd_inner (P.hf.differentiable (by norm_num) y0) (differentiableAt_const v) i
        have h3 : pd i (fun y => (inner ℝ ((F ∘ (extChartAt (𝓡 2) p).symm) y) v : ℝ)) y0 = 0 := by
          unfold pd
          rw [Filter.EventuallyEq.fderiv_eq (f₁ := fun y =>
            (inner ℝ ((F ∘ (extChartAt (𝓡 2) p).symm) y) v : ℝ)) (f := fun _ => (inner ℝ (F r) v : ℝ)) h1]
          simp
        have h4 : pd i (fun _ : E2 => v) y0 = 0 := by simp [pd]
        rw [h3, h4, inner_zero_right, zero_add] at h2
        exact h2.symm
      · rw [ch_self, ← hr, hvd, R.dN_eq, fc, inner_sum]
        exact Finset.sum_eq_zero fun k _ => by rw [real_inner_smul_right, R.dF_orth, mul_zero]
    ext k j
    exact R.fc_coeff r (by rw [← R.dN_eq]; exact hv j) k
  -- sign of the trace on the face
  have htr : ∀ r, N r = N p → 0 ≤ (matAt (dif B' B) r).trace := fun r hr => by
    rw [matAt_dif, hface r hr, sub_zero]
    exact trace_nonneg H.sa' H.psd' r
  have hdiv : ∀ q, matAt (dif B' B) q ≠ 0 → (matAt (dif B' B) q).trace ≠ 0 := fun q hq h0 =>
    hq (mat_zero (metric_det_pos q _) (metric_symm q _) (H.sym q) h0
      (by rw [matAt_dif]; exact H.h0 q))
  let u : S2 → ℝ := fun q => ratio F N q * (matAt (dif B' B) q).trace
  have huc : Continuous u := (H.star_trace R R' (ψ := fun _ => 1) contDiff_const).1.congr
    fun q => one_mul _
  have hNc : Continuous N := R.hN.continuous
  let S : Set S2 := {q | N q = N p}
  have hS : MeasurableSet S := (isClosed_eq hNc continuous_const).measurableSet
  have hint : ∀ {φ : S2 → ℝ}, Continuous φ → Integrable φ (volume : Measure E3).toSphere :=
    fun h => h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let ψ : ℕ → E3 → ℝ := fun n w => Real.exp (n * ((inner ℝ w (N p) : ℝ) - 1))
  have hψ : ∀ n, ContDiff ℝ 1 (ψ n) := fun n => Real.contDiff_exp.comp
    (contDiff_const.mul ((contDiff_id.inner ℝ contDiff_const).sub contDiff_const))
  have hle : ∀ q, (inner ℝ (N q) (N p) : ℝ) ≤ 1 := fun q => by
    have := real_inner_le_norm (N q) (N p)
    rwa [R.unit, R.unit, one_mul] at this
  have hlim : Tendsto (fun n : ℕ => ∫ q, ψ n (N q) * u q ∂(volume : Measure E3).toSphere) atTop
      (𝓝 (∫ q, S.indicator u q ∂(volume : Measure E3).toSphere)) := by
    refine tendsto_integral_of_dominated_convergence (fun q => ‖u q‖)
      (fun n => (((hψ n).continuous.comp hNc).mul huc).aestronglyMeasurable) (hint huc.norm)
      (fun n => Filter.Eventually.of_forall fun q => ?_) (Filter.Eventually.of_forall fun q => ?_)
    · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith [hle q])
    · by_cases hq : N q = N p
      · rw [Set.indicator_of_mem (show q ∈ S from hq)]
        have : ∀ n : ℕ, ψ n (N q) * u q = u q := fun n => by
          simp only [ψ]
          rw [hq, real_inner_self_eq_norm_sq, R.unit]; simp
        simp only [this]
        exact tendsto_const_nhds
      · rw [Set.indicator_of_notMem (show q ∉ S from hq)]
        have h1 : (inner ℝ (N q) (N p) : ℝ) - 1 < 0 := by
          by_contra hcon
          have h5 := norm_sub_sq_real (N q) (N p)
          rw [R.unit, R.unit] at h5
          have h6 : ‖N q - N p‖ ^ 2 = 0 := le_antisymm (by rw [h5]; linarith) (sq_nonneg _)
          exact hq (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h6)))
        have h2 : Tendsto (fun n : ℕ => ψ n (N q)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg h1)
        simpa using h2.mul_const (u q)
  have h0 : ∫ q, S.indicator u q ∂(volume : Measure E3).toSphere = 0 := by
    refine tendsto_nhds_unique hlim ?_
    have : ∀ n, ∫ q, ψ n (N q) * u q ∂(volume : Measure E3).toSphere = 0 := fun n =>
      (H.star_trace R R' (hψ n)).2
    simp only [this]
    exact tendsto_const_nhds
  have hae : S.indicator u =ᵐ[(volume : Measure E3).toSphere] 0 := by
    have hi : Integrable (S.indicator u) (volume : Measure E3).toSphere := (hint huc).indicator hS
    rcases R.ratio_sign with hr | hr
    · refine (integral_eq_zero_iff_of_nonneg (fun q => ?_) hi).1 h0
      exact Set.indicator_nonneg (fun q hq => mul_nonneg (hr q).le (htr q hq)) q
    · have h1 : ∫ q, -(S.indicator u q) ∂(volume : Measure E3).toSphere = 0 := by
        rw [integral_neg, h0, neg_zero]
      have h2 := (integral_eq_zero_iff_of_nonneg (f := fun q => -(S.indicator u q)) (fun q => ?_) hi.neg).1 h1
      · filter_upwards [h2] with q hq
        exact neg_eq_zero.1 hq
      · exact neg_nonneg.2 (Set.indicator_nonpos (fun q hq =>
          mul_nonpos_of_nonpos_of_nonneg (hr q).le (htr q hq)) q)
  have hnh : ∀ᶠ q in 𝓝 p, S.indicator u q ≠ 0 := by
    refine eventually_chart ?_
    filter_upwards [ball_mem_nhds y0 hε] with y hy
    rw [Set.indicator_of_mem (show _ ∈ S from hconst y hy)]
    exact mul_ne_zero (R.ratio_ne _) (hdiv _ (hne y (hball y hy)))
  have h3 := MeasureTheory.Measure.measure_pos_of_mem_nhds (volume : Measure E3).toSphere hnh
  exact h3.ne' (ae_iff.1 hae)

theorem Flat.eq (H : Flat B B') (R : Realizes F N B) (R' : Realizes F' N' B')
    (h : IsSmoothConvexEmbedding K F) (hN : IsOutwardUnitNormal K F N) : B' = B := by
  funext p
  have h1 := H.caseII R R' h hN (H.caseI R R' h hN) p
  rw [matAt_dif, sub_eq_zero] at h1
  exact eq_of_matAt h1

end StepE2
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold

/-! ### Step D, area half: `N` and `N'` cover the same area -/

section Area

/-- A linear map multiplies the triple product by its determinant. -/
lemma triple_det (A : E3 →L[ℝ] E3) (u v w : E3) :
    (inner ℝ (cr (A u) (A v)) (A w) : ℝ) = A.det * (inner ℝ (cr u v) w : ℝ) := by
  have hexp : ∀ (x : E3) (i : Fin 3), A x i = x 0 * A (basisVec3 0) i + x 1 * A (basisVec3 1) i +
      x 2 * A (basisVec3 2) i := fun x i => by
    have h1 : x = x 0 • basisVec3 0 + x 1 • basisVec3 1 + x 2 • basisVec3 2 := by
      ext k; fin_cases k <;> simp [basisVec3]
    conv_lhs => rw [h1]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hdet : A.det = (Matrix.of fun i j => A (basisVec3 j) i).det := by
    have h := LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (A : E3 →ₗ[ℝ] E3)
    refine Eq.trans h.symm (congrArg Matrix.det ?_)
    ext i j
    simp [LinearMap.toMatrix_apply, basisVec3]
  have cr0 : ∀ a d : E3, cr a d 0 = a 1 * d 2 - a 2 * d 1 := fun _ _ => rfl
  have cr1 : ∀ a d : E3, cr a d 1 = a 2 * d 0 - a 0 * d 2 := fun _ _ => rfl
  have cr2 : ∀ a d : E3, cr a d 2 = a 0 * d 1 - a 1 * d 0 := fun _ _ => rfl
  rw [hdet, Matrix.det_fin_three]
  simp only [in3, cr0, cr1, cr2, Matrix.of_apply]
  rw [hexp u 0, hexp u 1, hexp u 2, hexp v 0, hexp v 1, hexp v 2, hexp w 0, hexp w 1, hexp w 2]
  ring

lemma radV_ne (a : S2 → E3) {y : E3} (hy : y ≠ 0) : radV a y = a (nrm y hy) := by
  ext k; exact radialExtend_ne (fun x => a x k) hy

lemma nrm_smul (y : E3) (hy : y ≠ 0) : ‖y‖ • (nrm y hy : E3) = y := by
  change ‖y‖ • (‖y‖⁻¹ • y) = y
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]

lemma nrm_pos_smul {t : ℝ} (ht : 0 < t) (p : S2) (h : t • (p : E3) ≠ 0) : nrm (t • (p : E3)) h = p := by
  apply Subtype.ext
  change ‖t • (p : E3)‖⁻¹ • (t • (p : E3)) = p
  rw [norm_smul, s2_norm, mul_one, Real.norm_of_nonneg ht.le, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- The degree one homogeneous extension. -/
noncomputable def cone (a : S2 → E3) (y : E3) : E3 := ‖y‖ • radV a y

lemma cone_smul (a : S2 → E3) {t : ℝ} (ht : 0 < t) (p : S2) : cone a (t • (p : E3)) = t • a p := by
  have h : t • (p : E3) ≠ 0 := smul_ne_zero ht.ne' (s2_ne p)
  rw [cone, radV_ne a h, nrm_pos_smul ht, norm_smul, s2_norm, mul_one, Real.norm_of_nonneg ht.le]

lemma cone_contDiffAt {a : S2 → E3} (ha : ∀ p : S2, ContDiff ℝ 1 (a ∘ (extChartAt (𝓡 2) p).symm))
    {y : E3} (hy : y ≠ 0) : ContDiffAt ℝ 1 (cone a) y :=
  (contDiffAt_id.norm ℝ hy).smul (radV_contDiffAt ha hy)

/-- Values of the derivative of the cone map on the frame `(p, ∂₀, ∂₁)`. -/
lemma cone_fderiv {a : S2 → E3} (ha : ∀ p : S2, ContDiff ℝ 1 (a ∘ (extChartAt (𝓡 2) p).symm))
    {t : ℝ} (ht : 0 < t) (p : S2) : fderiv ℝ (cone a) (t • (p : E3)) (p : E3) = a p ∧
      ∀ i, fderiv ℝ (cone a) (t • (p : E3)) (pd i (emb p) (extChartAt (𝓡 2) p p)) = dc a p i := by
  have hne : t • (p : E3) ≠ 0 := smul_ne_zero ht.ne' (s2_ne p)
  have hd : HasFDerivAt (cone a) (fderiv ℝ (cone a) (t • (p : E3))) (t • (p : E3)) :=
    ((cone_contDiffAt ha hne).differentiableAt (by norm_num)).hasFDerivAt
  constructor
  · have h1 : HasDerivAt (fun s : ℝ => s • (p : E3)) (p : E3) t := by
      simpa using (hasDerivAt_id t).smul_const (p : E3)
    have h2 := hd.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun s : ℝ => s • a p) (a p) t := by
      simpa using (hasDerivAt_id t).smul_const (a p)
    refine h2.unique (h3.congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds ht] with s hs
    exact cone_smul a hs p
  · intro i
    have he : HasFDerivAt (fun z => t • emb p z) (t • fderiv ℝ (emb p) (extChartAt (𝓡 2) p p))
        (extChartAt (𝓡 2) p p) :=
      ((emb_contDiff p).differentiable (by simp) _).hasFDerivAt.const_smul t
    have hd' : HasFDerivAt (cone a) (fderiv ℝ (cone a) (t • (p : E3)))
        ((fun z => t • emb p z) (extChartAt (𝓡 2) p p)) := by
      change HasFDerivAt (cone a) _ (t • emb p (extChartAt (𝓡 2) p p))
      rw [emb_self]; exact hd
    have h2 := HasFDerivAt.comp (g := cone a) (f := fun z => t • emb p z) (extChartAt (𝓡 2) p p) hd' he
    have h3 : HasFDerivAt (fun z => t • (a ∘ (extChartAt (𝓡 2) p).symm) z)
        (t • fderiv ℝ (a ∘ (extChartAt (𝓡 2) p).symm) (extChartAt (𝓡 2) p p)) (extChartAt (𝓡 2) p p) :=
      ((ha p).differentiable (by norm_num) _).hasFDerivAt.const_smul t
    have h4 : cone a ∘ (fun z => t • emb p z) = fun z => t • (a ∘ (extChartAt (𝓡 2) p).symm) z :=
      funext fun z => cone_smul a ht _
    rw [h4] at h2
    have h5 := congrArg (fun L : E2 →L[ℝ] E3 => L (basisVec2 i)) (h2.unique h3)
    have h6 : t • fderiv ℝ (cone a) (t • (p : E3)) (pd i (emb p) (extChartAt (𝓡 2) p p)) = t • dc a p i := by
      rw [← map_smul]; exact h5
    exact smul_right_injective E3 ht.ne' h6

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {K : Set E3} {F N F' N' : S2 → E3}
variable {B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

/-- Jacobian of the cone over the Gauss map. -/
lemma Realizes.cone_det (R : Realizes F N B) {t : ℝ} (ht : 0 < t) (p : S2) :
    (fderiv ℝ (cone N) (t • (p : E3))).det = (matAt B p).det * ratio F N p := by
  have hdN : ∀ p, ContDiff ℝ 1 (N ∘ (extChartAt (𝓡 2) p).symm) := fun p =>
    (R.patch p).hN.of_le (by norm_num)
  obtain ⟨h1, h2⟩ := cone_fderiv hdN ht p
  have h3 := triple_det (fderiv ℝ (cone N) (t • (p : E3))) (pd 0 (emb p) (extChartAt (𝓡 2) p p))
    (pd 1 (emb p) (extChartAt (𝓡 2) p p)) (p : E3)
  rw [h1, h2, h2] at h3
  have hj := jac_ne_zero p
  have h4 : (inner ℝ (cr (dc N p 0) (dc N p 1)) (N p) : ℝ) =
      (matAt B p).det * inner ℝ (cr (dc F p 0) (dc F p 1)) (N p) := by
    have cr0 : ∀ a d : E3, cr a d 0 = a 1 * d 2 - a 2 * d 1 := fun _ _ => rfl
    have cr1 : ∀ a d : E3, cr a d 1 = a 2 * d 0 - a 0 * d 2 := fun _ _ => rfl
    have cr2 : ∀ a d : E3, cr a d 2 = a 0 * d 1 - a 1 * d 0 := fun _ _ => rfl
    rw [R.dN, R.dN, Matrix.det_fin_two]
    simp only [Fin.sum_univ_two, in3, cr0, cr1, cr2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [ratio_eq, ← mul_div_assoc, ← h4, h3]
  exact (mul_div_cancel_right₀ _ hj).symm

lemma Realizes.cone_norm (R : Realizes F N B) {y : E3} (hy : y ≠ 0) : ‖cone N y‖ = ‖y‖ := by
  rw [cone, norm_smul, norm_norm, radV_ne N hy, R.unit, mul_one]

/-- The Gauss map of a convex boundary is injective where the curvature does not vanish. -/
lemma gauss_inj (h : IsSmoothConvexEmbedding K F) (hN : IsOutwardUnitNormal K F N)
    (R : Realizes F N B) {p r : S2} (hdet : (matAt B p).det ≠ 0) (hr : N r = N p) : r = p := by
  obtain ⟨s1, s2⟩ := segment_normal h hN R hr
  set u := F p - F r with hu
  simp only [R.dN, Fin.sum_univ_two, inner_add_right, real_inner_smul_right] at s2
  rw [Matrix.det_fin_two] at hdet
  have t0 : (inner ℝ u (dc F p 0) : ℝ) = 0 := (mul_eq_zero.1 (show _ * (inner ℝ u (dc F p 0) : ℝ) = 0 by
    linear_combination matAt B p 1 1 * s2 0 - matAt B p 1 0 * s2 1)).resolve_left hdet
  have t1 : (inner ℝ u (dc F p 1) : ℝ) = 0 := (mul_eq_zero.1 (show _ * (inner ℝ u (dc F p 1) : ℝ) = 0 by
    linear_combination matAt B p 0 0 * s2 1 - matAt B p 0 1 * s2 0)).resolve_left hdet
  have hu0 : u = 0 := by
    refine (R.patch p).eq_zero (extChartAt (𝓡 2) p p) (fun i => ?_) ?_
    · rw [real_inner_comm]
      fin_cases i
      · exact t0
      · exact t1
    · rw [ch_self, real_inner_comm]; exact s1
  exact h.2.2.2.2.1 (sub_eq_zero.1 hu0).symm

/-- At a maximum of a height function the normal is `± e`, and `+ e` if the curvature is not zero. -/
lemma Realizes.height_max (R : Realizes F N B) (hpsd : IsPosSemidefEndom B) {e : E3} (he : ‖e‖ = 1)
    {q : S2} (hq : ∀ r, (inner ℝ (F r) e : ℝ) ≤ inner ℝ (F q) e) :
    N q = e ∨ (N q = -e ∧ (matAt B q).det = 0) := by
  set y0 := extChartAt (𝓡 2) q q with hy0
  set f := F ∘ (extChartAt (𝓡 2) q).symm with hf
  have P : Patch f (N ∘ (extChartAt (𝓡 2) q).symm) (metricInChart q) (endomInChart B q) := R.patch q
  have hfq : f y0 = F q := ch_self F q
  have hNq : (N ∘ (extChartAt (𝓡 2) q).symm) y0 = N q := ch_self N q
  have hfd : Differentiable ℝ f := P.hf.differentiable (by norm_num)
  have hmax : ∀ y, (inner ℝ (f y) e : ℝ) ≤ inner ℝ (f y0) e := fun y => by rw [hfq]; exact hq _
  have hpdh : ∀ i y, pd i (fun y => (inner ℝ (f y) e : ℝ)) y = inner ℝ (pd i f y) e := fun i y => by
    have h1 := pd_inner (hfd y) (differentiableAt_const e) i
    have h2 : pd i (fun _ : E2 => e) y = 0 := by simp [pd]
    rw [h2, inner_zero_right, zero_add] at h1; exact h1
  have hcrit : ∀ i, (inner ℝ (pd i f y0) e : ℝ) = 0 := fun i => by
    rw [← hpdh]
    unfold pd
    rw [IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall hmax)]; rfl
  set c : ℝ := inner ℝ (N q) e with hc
  have hec : e = c • N q := by
    rw [← sub_eq_zero]
    refine P.eq_zero y0 (fun i => ?_) ?_
    · rw [inner_sub_right, hcrit, real_inner_smul_right, real_inner_comm, ← hNq, P.hNf]; ring
    · rw [hNq, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, R.unit, ← hc]; ring
  have hc1 : |c| = 1 := by
    have := congrArg norm hec
    rw [he, norm_smul, R.unit, mul_one, Real.norm_eq_abs] at this
    exact this.symm
  rcases eq_or_eq_neg_of_abs_eq hc1 with h1 | h1
  · left; rw [hec, h1, one_smul]
  · right
    have hNe : N q = -e := by rw [hec, h1]; simp
    refine ⟨hNe, ?_⟩
    by_contra hdet
    -- second derivative in the direction `basisVec2 0`
    obtain ⟨s1, a1, c1, d1⟩ := form_psd R.selfAdjoint hpsd q
    have hGp := metric_det_pos q y0
    have e1 := Matrix.det_mul (metricInChart q y0) (matAt B q)
    rw [Matrix.det_fin_two, s1] at e1
    have h00 : 0 < (metricInChart q y0 * matAt B q) 0 0 := by
      refine a1.lt_of_ne fun h0 => ?_
      rw [← h0] at e1 d1
      have h2 : (metricInChart q y0 * matAt B q) 0 1 = 0 := by
        have : (metricInChart q y0 * matAt B q) 0 1 ^ 2 = 0 :=
          le_antisymm (by linarith) (sq_nonneg _)
        exact pow_eq_zero_iff (by norm_num) |>.1 this
      rw [h2] at e1
      exact (mul_ne_zero hGp.ne' hdet) (by rw [← e1]; ring)
    have hsff : (inner ℝ (pd 0 (pd 0 f) y0) (N q) : ℝ) = -(metricInChart q y0 * matAt B q) 0 0 := by
      have h3 : (fun y => (inner ℝ ((N ∘ (extChartAt (𝓡 2) q).symm) y) (pd 0 f y) : ℝ)) = fun _ => 0 :=
        funext fun y => P.hNf y 0
      have h4 := pd_inner (P.hN.differentiable (by norm_num) y0) (P.dpd 0 y0) 0
      rw [h3] at h4
      have h5 : pd 0 (fun _ : E2 => (0 : ℝ)) y0 = 0 := by simp [pd]
      rw [h5, hNq, P.hb, sum_inner] at h4
      have h6 : ∑ i, (inner ℝ (endomInChart B q y0 i 0 • pd i f y0) (pd 0 f y0) : ℝ) =
          (metricInChart q y0 * matAt B q) 0 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_smul_left, ← P.hG, P.symm y0 i 0]
        exact mul_comm _ _
      rw [h6] at h4
      rw [real_inner_comm]; linarith
    let g : ℝ → ℝ := fun t => inner ℝ (f (y0 + t • basisVec2 0)) e
    have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => y0 + t • basisVec2 0) (basisVec2 0) t := fun t => by
      simpa using ((hasDerivAt_id t).smul_const (basisVec2 0)).const_add y0
    have hg1 : ∀ t, HasDerivAt g (inner ℝ (pd 0 f (y0 + t • basisVec2 0)) e) t := fun t => by
      have h2 := ((hfd (y0 + t • basisVec2 0)).hasFDerivAt.comp_hasDerivAt t (hline t)).inner ℝ
        (hasDerivAt_const t e)
      simp only [inner_zero_right, zero_add] at h2
      exact h2
    have hg2 : HasDerivAt (fun t : ℝ => (inner ℝ (pd 0 f (y0 + t • basisVec2 0)) e : ℝ))
        (inner ℝ (pd 0 (pd 0 f) y0) e) 0 := by
      have h2 : HasFDerivAt (pd 0 f) (fderiv ℝ (pd 0 f) y0) (y0 + (0 : ℝ) • basisVec2 0) := by
        rw [zero_smul, add_zero]; exact (P.dpd 0 y0).hasFDerivAt
      have h3 := (h2.comp_hasDerivAt (0 : ℝ) (hline 0)).inner ℝ (hasDerivAt_const (0 : ℝ) e)
      simp only [inner_zero_right, zero_add] at h3
      exact h3
    have hdg : deriv g = fun t => (inner ℝ (pd 0 f (y0 + t • basisVec2 0)) e : ℝ) :=
      funext fun t => (hg1 t).deriv
    have hddg : deriv (deriv g) 0 = (metricInChart q y0 * matAt B q) 0 0 := by
      rw [hdg, hg2.deriv, ← neg_neg e, ← hNe, inner_neg_right, hsff, neg_neg]
    have hg0 : g 0 = inner ℝ (f y0) e := by simp [g]
    have hmin : IsLocalMin g 0 := isLocalMin_of_deriv_deriv_pos (by rw [hddg]; exact h00)
      (by rw [hdg]; simpa using hcrit 0) (hg1 0).continuousAt
    have hcst : g =ᶠ[𝓝 0] fun _ => g 0 := by
      filter_upwards [hmin] with t ht
      exact le_antisymm (by rw [hg0]; exact hmax _) ht
    have hd0 : deriv g =ᶠ[𝓝 0] fun _ => 0 := by
      have := hcst.deriv
      filter_upwards [this] with t ht
      rw [ht]; simp
    have : deriv (deriv g) 0 = 0 := by rw [hd0.deriv_eq]; simp
    rw [hddg] at this
    exact h00.ne' this

end Area
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold ENNReal

section AreaMain
variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {K : Set E3} {F N F' N' : S2 → E3}
variable {B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

/-- Where the curvature is positive, the tangent plane of the second surface supports it. -/
theorem support_region (h : IsSmoothConvexEmbedding K F) (hN : IsOutwardUnitNormal K F N)
    (R : Realizes F N B) (R' : Realizes F' N' B') (hpsd' : IsPosSemidefEndom B') {p : S2}
    (hp : 0 < (matAt B p).det) (r : S2) : (inner ℝ (F' r - F' p) (N' p) : ℝ) ≤ 0 := by
  have hdN : ∀ p, ContDiff ℝ 1 (N ∘ (extChartAt (𝓡 2) p).symm) := fun p =>
    (R.patch p).hN.of_le (by norm_num)
  have hdN' : ∀ p, ContDiff ℝ 1 (N' ∘ (extChartAt (𝓡 2) p).symm) := fun p =>
    (R'.patch p).hN.of_le (by norm_num)
  have hdF' : ∀ p, ContDiff ℝ 1 (F' ∘ (extChartAt (𝓡 2) p).symm) := fun p =>
    (R'.patch p).hf.of_le (by norm_num)
  have hdet : ∀ p, (matAt B' p).det = (matAt B p).det := fun p =>
    (R'.gauss p).trans (R.gauss p).symm
  have habs : ∀ p, |ratio F N p| = |ratio F' N' p| := fun p => by
    rw [← sq_eq_sq_iff_abs_eq_abs, R.ratio_sq, R'.ratio_sq]
  let Ω : Set E3 := ball 0 1 \ {0}
  have hΩo : IsOpen Ω := isOpen_ball.sdiff isClosed_singleton
  have hΩ0 : ∀ y ∈ Ω, y ≠ 0 := fun y hy => hy.2
  have hΩn : ∀ y ∈ Ω, ∀ z : E3, ‖z‖ = ‖y‖ → z ∈ Ω := fun y hy z hz => by
    refine ⟨by rw [mem_ball_zero_iff, hz]; exact mem_ball_zero_iff.1 hy.1, fun h0 => hy.2 ?_⟩
    rw [Set.mem_singleton_iff.1 h0, norm_zero] at hz
    exact norm_eq_zero.1 hz.symm
  let J : E3 → ℝ := fun y => (fderiv ℝ (cone N) y).det
  let J' : E3 → ℝ := fun y => (fderiv ℝ (cone N') y).det
  have hJ : ∀ y (hy : y ≠ 0), J y = (matAt B (nrm y hy)).det * ratio F N (nrm y hy) := fun y hy => by
    have := R.cone_det (norm_pos_iff.2 hy) (nrm y hy)
    rwa [nrm_smul] at this
  have hJ' : ∀ y (hy : y ≠ 0), J' y = (matAt B' (nrm y hy)).det * ratio F' N' (nrm y hy) := fun y hy => by
    have := R'.cone_det (norm_pos_iff.2 hy) (nrm y hy)
    rwa [nrm_smul] at this
  have hJJ : ∀ y, y ≠ 0 → |J' y| = |J y| := fun y hy => by
    rw [hJ y hy, hJ' y hy, abs_mul, abs_mul, habs, hdet]
  have hJc : ContinuousOn J Ω := fun y hy => by
    have h1 : ContinuousAt (fderiv ℝ (cone N)) y :=
      ((cone_contDiffAt hdN (hΩ0 y hy)).fderiv_right (m := 0) (by norm_num)).continuousAt
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp h1).continuousWithinAt
  let U : Set E3 := Ω ∩ J ⁻¹' {0}ᶜ
  have hUo : IsOpen U := hJc.isOpen_inter_preimage hΩo isOpen_compl_singleton
  let s : S2 → E3 → ℝ := fun r y => inner ℝ (F' r - radV F' y) (radV N' y)
  let W : Set E3 := ⋃ r, U ∩ s r ⁻¹' Set.Ioi 0
  have hWo : IsOpen W := isOpen_iUnion fun r => by
    refine ContinuousOn.isOpen_inter_preimage (fun y hy => ?_) hUo isOpen_Ioi
    have hy0 := hΩ0 y hy.1
    exact ((continuousAt_const.sub (radV_contDiffAt hdF' hy0).continuousAt).inner
      (radV_contDiffAt hdN' hy0).continuousAt).continuousWithinAt
  have hWU : W ⊆ U := Set.iUnion_subset fun r => Set.inter_subset_left
  -- upper bound for the area of the convex surface
  have hdf : ∀ y ∈ Ω, HasFDerivAt (cone N) (fderiv ℝ (cone N) y) y := fun y hy =>
    ((cone_contDiffAt hdN (hΩ0 y hy)).differentiableAt (by norm_num)).hasFDerivAt
  have hdf' : ∀ y ∈ Ω, HasFDerivAt (cone N') (fderiv ℝ (cone N') y) y := fun y hy =>
    ((cone_contDiffAt hdN' (hΩ0 y hy)).differentiableAt (by norm_num)).hasFDerivAt
  have hinj : Set.InjOn (cone N) U := by
    intro y hy z hz hyz
    have hy0 := hΩ0 y hy.1
    have hz0 := hΩ0 z hz.1
    have hn : ‖y‖ = ‖z‖ := by rw [← R.cone_norm hy0, ← R.cone_norm hz0, hyz]
    rw [cone, cone, radV_ne N hy0, radV_ne N hz0, hn] at hyz
    have h1 : N (nrm y hy0) = N (nrm z hz0) := smul_right_injective E3 (norm_ne_zero_iff.2 hz0) hyz
    have h2 : (matAt B (nrm z hz0)).det ≠ 0 := fun h0 => hz.2 (by
      change J z = 0
      rw [hJ z hz0, h0, zero_mul])
    have h3 := gauss_inj h hN R h2 h1
    rw [← nrm_smul y hy0, ← nrm_smul z hz0, h3, hn]
  have e1 : ∫⁻ y in U, ENNReal.ofReal |J y| ≤ volume Ω := by
    rw [lintegral_abs_det_fderiv_eq_addHaar_image volume hUo.measurableSet
      (fun y hy => (hdf y hy.1).hasFDerivWithinAt) hinj]
    refine measure_mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hΩn y hy.1 _ (R.cone_norm (hΩ0 y hy.1))
  -- lower bound for the area of the second surface
  let Z : Set E3 := {y | y ∈ Ω ∧ J' y = 0}
  have hZ : volume (cone N' '' Z) = 0 := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun y hy => (hdf' y hy.1).hasFDerivWithinAt) (fun y hy => hy.2)
  have hcov : Ω ⊆ cone N' '' (U \ W) ∪ (cone N' '' Z ∪ -(cone N' '' Z)) := by
    intro w hw
    have hw0 := hΩ0 w hw
    have hwn := norm_pos_iff.2 hw0
    have hF'c : Continuous F' := R'.hF.continuous
    obtain ⟨q, -, hq⟩ := (isCompact_univ (X := S2)).exists_isMaxOn ⟨nrm w hw0, Set.mem_univ _⟩
      (Continuous.continuousOn (f := fun q => (inner ℝ (F' q) (nrm w hw0 : E3) : ℝ))
        (Continuous.inner hF'c continuous_const))
    have hq' : ∀ r, (inner ℝ (F' r) (nrm w hw0 : E3) : ℝ) ≤ inner ℝ (F' q) (nrm w hw0 : E3) :=
      fun r => hq (Set.mem_univ r)
    have hyΩ : ‖w‖ • (q : E3) ∈ Ω := hΩn w hw _ (by
      rw [norm_smul, s2_norm, mul_one, norm_norm])
    have hy0 := hΩ0 _ hyΩ
    have hnq : nrm (‖w‖ • (q : E3)) hy0 = q := nrm_pos_smul hwn q hy0
    have hcq : cone N' (‖w‖ • (q : E3)) = ‖w‖ • N' q := cone_smul N' hwn q
    rcases R'.height_max hpsd' (s2_norm (nrm w hw0)) hq' with h1 | ⟨h1, h2⟩
    · have h3 : cone N' (‖w‖ • (q : E3)) = w := by rw [hcq, h1, nrm_smul]
      by_cases h4 : J' (‖w‖ • (q : E3)) = 0
      · exact Or.inr (Or.inl ⟨_, ⟨hyΩ, h4⟩, h3⟩)
      · refine Or.inl ⟨_, ⟨⟨hyΩ, fun h5 => h4 ?_⟩, fun h5 => ?_⟩, h3⟩
        · have h6 := hJJ _ hy0
          rw [show J (‖w‖ • (q : E3)) = 0 from h5, abs_zero] at h6
          exact abs_eq_zero.1 h6
        · obtain ⟨r, hr⟩ := Set.mem_iUnion.1 h5
          have h6 : 0 < (inner ℝ (F' r - radV F' (‖w‖ • (q : E3))) (radV N' (‖w‖ • (q : E3))) : ℝ) := hr.2
          rw [radV_ne F' hy0, radV_ne N' hy0, hnq, h1, inner_sub_left] at h6
          linarith [hq' r]
    · refine Or.inr (Or.inr ⟨_, ⟨hyΩ, ?_⟩, ?_⟩)
      · rw [hJ' _ hy0, hnq, h2, zero_mul]
      · rw [hcq, h1, smul_neg, nrm_smul]
  have e2 : volume Ω ≤ ∫⁻ y in U \ W, ENNReal.ofReal |J y| := by
    have hm : MeasurableSet (U \ W) := hUo.measurableSet.diff hWo.measurableSet
    calc volume Ω ≤ volume (cone N' '' (U \ W)) + (volume (cone N' '' Z) + volume (-(cone N' '' Z))) :=
          (measure_mono hcov).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_union_le _ _)))
      _ = volume (cone N' '' (U \ W)) := by rw [Measure.measure_neg, hZ, add_zero, add_zero]
      _ ≤ ∫⁻ y in U \ W, ENNReal.ofReal |J' y| := addHaar_image_le_lintegral_abs_det_fderiv volume hm
          (fun y hy => (hdf' y hy.1.1).hasFDerivWithinAt)
      _ = ∫⁻ y in U \ W, ENNReal.ofReal |J y| := setLIntegral_congr_fun hm fun y hy => by
          change ENNReal.ofReal |J' y| = ENNReal.ofReal |J y|
          rw [hJJ y (hΩ0 y hy.1.1)]
  have hfin : volume Ω ≠ ⊤ := ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
  have e3 := lintegral_inter_add_sdiff (μ := volume) (fun y => ENNReal.ofReal |J y|) U hWo.measurableSet
  have e4 : ∫⁻ y in U ∩ W, ENNReal.ofReal |J y| = 0 := by
    have h1 : ∫⁻ y in U \ W, ENNReal.ofReal |J y| ≠ ⊤ :=
      ((lintegral_mono_set Set.sdiff_subset).trans e1).trans_lt (lt_top_iff_ne_top.2 hfin) |>.ne
    have h2 : (∫⁻ y in U ∩ W, ENNReal.ofReal |J y|) + ∫⁻ y in U \ W, ENNReal.ofReal |J y| ≤
        0 + ∫⁻ y in U \ W, ENNReal.ofReal |J y| := by
      rw [e3, zero_add]; exact e1.trans e2
    exact le_antisymm ((ENNReal.add_le_add_iff_right h1).1 h2) bot_le
  by_contra hcon
  push Not at hcon
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hy0 : (1 / 2 : ℝ) • (p : E3) ≠ 0 := smul_ne_zero hhalf.ne' (s2_ne p)
  have hnp := nrm_pos_smul hhalf p hy0
  have hyU : (1 / 2 : ℝ) • (p : E3) ∈ U := by
    refine ⟨⟨?_, hy0⟩, fun h0 => ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, s2_norm]; norm_num
    · have h1 : J ((1 / 2 : ℝ) • (p : E3)) = 0 := h0
      rw [hJ _ hy0, hnp] at h1
      exact mul_ne_zero hp.ne' (R.ratio_ne p) h1
  have hyW : (1 / 2 : ℝ) • (p : E3) ∈ W := Set.mem_iUnion.2 ⟨r, hyU, by
    change 0 < (inner ℝ (F' r - radV F' ((1 / 2 : ℝ) • (p : E3))) (radV N' ((1 / 2 : ℝ) • (p : E3))) : ℝ)
    rw [radV_ne F' hy0, radV_ne N' hy0, hnp]; exact hcon⟩
  have hmeas : Measurable fun y => ENNReal.ofReal |J y| :=
    ENNReal.measurable_ofReal.comp ((ContinuousLinearMap.continuous_det.measurable.comp
      (measurable_fderiv ℝ (cone N))).abs)
  have h5 : 0 < ∫⁻ y in U ∩ W, ENNReal.ofReal |J y| := by
    rw [setLIntegral_pos_iff hmeas]
    refine lt_of_lt_of_le ((hUo.inter hWo).measure_pos volume ⟨_, hyU, hyW⟩) (measure_mono fun y hy => ⟨?_, hy⟩)
    have h6 : J y ≠ 0 := hy.1.2
    exact (ENNReal.ofReal_pos.2 (abs_pos.2 h6)).ne'
  exact h5.ne' e4

/-- Step D: the second surface has a nonnegative support function where `det (B' - B) ≠ 0`. -/
theorem support_nonneg (h : IsSmoothConvexEmbedding K F) (hN : IsOutwardUnitNormal K F N)
    (R : Realizes F N B) (R' : Realizes F' N' B') (hpsd' : IsPosSemidefEndom B') (r p : S2)
    (hd : (matAt B' p - matAt B p).det ≠ 0) : 0 ≤ (inner ℝ (F' p - F' r) (N' p) : ℝ) := by
  by_contra hcon
  push Not at hcon
  have hdet : ∀ p, (matAt B' p).det = (matAt B p).det := fun p =>
    (R'.gauss p).trans (R.gauss p).symm
  have h1 := (R'.translate (F' r)).flux hpsd' (fun q hq => by
    have := support_region h hN R R' hpsd' (p := q) (by rw [← hdet]; exact hq) r
    rw [← neg_sub, inner_neg_left] at this
    linarith) p hcon
  have h2 : (matAt B p).det = 0 := by rw [← hdet, h1]; simp
  refine hd ?_
  rw [h1, zero_sub, Matrix.det_neg, h2, mul_zero]

end AreaMain
end M283568

namespace M283568
open OMA.S_mo_283568 Filter Topology Metric MeasureTheory
open scoped ContDiff

/-! ### Step G: rotation derivatives and the round Laplacian -/

section Rot

/-- Rotation derivative `x_i ∂_j u - x_j ∂_i u`. -/
noncomputable def Xr (i j : Fin 3) (u : E3 → ℝ) (x : E3) : ℝ := fderiv ℝ u x (Jrot i j x)

/-- Round Laplacian as a sum of squares of rotation derivatives. -/
noncomputable def Lp (u : E3 → ℝ) (x : E3) : ℝ :=
  Xr 0 1 (Xr 0 1 u) x + Xr 0 2 (Xr 0 2 u) x + Xr 1 2 (Xr 1 2 u) x

lemma fd_app {u : E3 → ℝ} {x : E3} (hu : ContDiffAt ℝ 2 u x) (A : E3 →L[ℝ] E3) (w : E3) :
    fderiv ℝ (fun y => fderiv ℝ u y (A y)) x w =
      fderiv ℝ (fderiv ℝ u) x w (A x) + fderiv ℝ u x (A w) := by
  have h1 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  rw [(h1.clm_apply A.hasFDerivAt).fderiv]
  simp [add_comm]

lemma fd_const {u : E3 → ℝ} {x : E3} (hu : ContDiffAt ℝ 2 u x) (v w : E3) :
    fderiv ℝ (fun y => fderiv ℝ u y v) x w = fderiv ℝ (fderiv ℝ u) x w v := by
  have h1 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  rw [(h1.clm_apply (hasFDerivAt_const v x)).fderiv]
  simp

lemma fd_symm {u : E3 → ℝ} {x : E3} (hu : ContDiffAt ℝ 2 u x) (v w : E3) :
    fderiv ℝ (fderiv ℝ u) x v w = fderiv ℝ (fderiv ℝ u) x w v :=
  (hu.isSymmSndFDerivAt (by simp)) v w

lemma Xr_contDiff {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (i j : Fin 3) : ContDiff ℝ ∞ (Xr i j u) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply (Jrot i j).contDiff

lemma Lp_contDiff {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (Lp u) :=
  ((Xr_contDiff (Xr_contDiff hu 0 1) 0 1).add (Xr_contDiff (Xr_contDiff hu 0 2) 0 2)).add
    (Xr_contDiff (Xr_contDiff hu 1 2) 1 2)

lemma Xr_add {u v : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i j : Fin 3) :
    Xr i j (fun x => u x + v x) = fun x => Xr i j u x + Xr i j v x := by
  funext x
  unfold Xr
  rw [fderiv_fun_add (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]; rfl

lemma Xr_mul {u v : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i j : Fin 3) (x : E3) :
    Xr i j (fun x => u x * v x) x = u x * Xr i j v x + v x * Xr i j u x := by
  unfold Xr
  rw [fderiv_fun_mul (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]; rfl

/-- Expansion of an iterated rotation derivative. -/
lemma Xr_Xr {u : E3 → ℝ} {x : E3} (hu : ContDiffAt ℝ 2 u x) (i j k l : Fin 3) :
    Xr i j (Xr k l u) x = fderiv ℝ (fderiv ℝ u) x (Jrot i j x) (Jrot k l x) +
      fderiv ℝ u x (Jrot k l (Jrot i j x)) := fd_app hu (Jrot k l) _

lemma Xr_comm {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (x : E3) :
    Xr 0 1 (Xr 0 2 u) x = Xr 0 2 (Xr 0 1 u) x - Xr 1 2 u x ∧
    Xr 0 1 (Xr 1 2 u) x = Xr 1 2 (Xr 0 1 u) x + Xr 0 2 u x ∧
    Xr 0 2 (Xr 1 2 u) x = Xr 1 2 (Xr 0 2 u) x - Xr 0 1 u x := by
  have h2 : ContDiffAt ℝ 2 u x := (hu.of_le le_infty2).contDiffAt
  have key : ∀ (i j k l m n : Fin 3) (c : ℝ),
      Jrot k l (Jrot i j x) - Jrot i j (Jrot k l x) = c • Jrot m n x →
      Xr i j (Xr k l u) x = Xr k l (Xr i j u) x + c * Xr m n u x := by
    intro i j k l m n c h
    rw [Xr_Xr h2, Xr_Xr h2, fd_symm h2 (Jrot k l x) (Jrot i j x)]
    have h3 := congrArg (fderiv ℝ u x) h
    rw [map_sub, map_smul, smul_eq_mul] at h3
    unfold Xr
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [key 0 1 0 2 1 2 (-1) (by ext k; simp only [PiLp.sub_apply, PiLp.smul_apply, Jrot_coord]; fin_cases k <;> simp)]
    ring
  · rw [key 0 1 1 2 0 2 1 (by ext k; simp only [PiLp.sub_apply, PiLp.smul_apply, Jrot_coord]; fin_cases k <;> simp)]
    ring
  · rw [key 0 2 1 2 0 1 (-1) (by ext k; simp only [PiLp.sub_apply, PiLp.smul_apply, Jrot_coord]; fin_cases k <;> simp)]
    ring

/-- `|x|² Δ = ∑ X² + D²(x, x) + 2 D(x)` in `ℝ³`. -/
lemma laplace_polar {U : E3 → ℝ} {x : E3} (hU : ContDiffAt ℝ 2 U x) (hx : ‖x‖ = 1) :
    ∑ i : Fin 3, partialDeriv3 (partialDeriv3 U i) i x =
      Lp U x + fderiv ℝ (fderiv ℝ U) x x x + 2 * fderiv ℝ U x x := by
  have hJ : ∀ i j, Jrot i j x = x i • basisVec3 j - x j • basisVec3 i := fun i j => rfl
  have hJJ : ∀ i j : Fin 3, i ≠ j → Jrot i j (Jrot i j x) = -(x i • basisVec3 i) - x j • basisVec3 j := by
    intro i j hij
    ext k
    simp only [Jrot_coord, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, basisVec3]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij ⊢
  have hxe : x = x 0 • basisVec3 0 + x 1 • basisVec3 1 + x 2 • basisVec3 2 := by
    ext k; fin_cases k <;> simp [basisVec3]
  have hn : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have := in3 x x
    rw [real_inner_self_eq_norm_sq, hx] at this; linarith
  unfold Lp
  rw [Xr_Xr hU, Xr_Xr hU, Xr_Xr hU, hJJ 0 1 (by decide), hJJ 0 2 (by decide), hJJ 1 2 (by decide), hJ, hJ, hJ]
  have hp : ∀ i, partialDeriv3 (partialDeriv3 U i) i x =
      fderiv ℝ (fderiv ℝ U) x (basisVec3 i) (basisVec3 i) := fun i => fd_const hU _ _
  simp only [hp, Fin.sum_univ_three]
  have s01 := fd_symm hU (basisVec3 0) (basisVec3 1)
  have s02 := fd_symm hU (basisVec3 0) (basisVec3 2)
  have s12 := fd_symm hU (basisVec3 1) (basisVec3 2)
  have e2 : ∀ L : E3 →L[ℝ] ℝ, L x = x 0 * L (basisVec3 0) + x 1 * L (basisVec3 1) + x 2 * L (basisVec3 2) :=
    fun L => by
      have h := congrArg L hxe
      rw [map_add, map_add, map_smul, map_smul, map_smul] at h
      exact h
  have e1 := e2 (fderiv ℝ U x)
  set H := fderiv ℝ (fderiv ℝ U) x with hH
  have e3 : ∀ w, H x w = x 0 * H (basisVec3 0) w + x 1 * H (basisVec3 1) w + x 2 * H (basisVec3 2) w :=
    fun w => e2 (H.flip w)
  rw [e1, e3, e2 (H (basisVec3 0)), e2 (H (basisVec3 1)), e2 (H (basisVec3 2))]
  simp only [map_sub, map_neg, map_smul, smul_eq_mul, sub_apply, smul_apply]
  rw [s01, s02, s12]
  linear_combination (-(H (basisVec3 0) (basisVec3 0)) - H (basisVec3 1) (basisVec3 1) -
    H (basisVec3 2) (basisVec3 2)) * hn

/-- Integration by parts for rotation derivatives. -/
lemma Xr_parts {u v : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) {i j : Fin 3} (hij : i ≠ j) :
    ∫ x : S2, u x * Xr i j v x ∂(volume : Measure E3).toSphere =
      -∫ x : S2, v x * Xr i j u x ∂(volume : Measure E3).toSphere := by
  have h1 := integral_rot_eq_zero hij (f := fun x => u x * v x) fun x _ =>
    ((hu.mul hv).of_le le_infty1).contDiffAt
  have h2 : ∀ x : S2, fderiv ℝ (fun x => u x * v x) x (Jrot i j (x : E3)) =
      u x * Xr i j v x + v x * Xr i j u x := fun x => Xr_mul hu hv i j x
  simp only [h2] at h1
  have hint : ∀ {φ : E3 → ℝ}, Continuous φ → Integrable (fun x : S2 => φ x) (volume : Measure E3).toSphere :=
    fun h => (h.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add (f := fun x : S2 => u x * Xr i j v x) (g := fun x : S2 => v x * Xr i j u x)
    (hint (hu.continuous.mul (Xr_contDiff hv i j).continuous))
    (hint (hv.continuous.mul (Xr_contDiff hu i j).continuous))] at h1
  linarith

end Rot
end M283568

namespace M283568
open OMA.S_mo_283568 Filter Topology Metric MeasureTheory
open scoped ContDiff

/-! ### Step G: energy identities, and `sphereLaplacian` of a restriction -/

section Energy

/-- The three rotation derivatives. -/
noncomputable def Xa (a : Fin 3) : (E3 → ℝ) → E3 → ℝ := ![Xr 0 1, Xr 0 2, Xr 1 2] a

lemma Lp_eq (u : E3 → ℝ) (x : E3) : Lp u x = ∑ a, Xa a (Xa a u) x := by
  rw [Fin.sum_univ_three]; rfl

lemma Xa_contDiff {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (a : Fin 3) : ContDiff ℝ ∞ (Xa a u) := by
  fin_cases a
  · exact Xr_contDiff hu 0 1
  · exact Xr_contDiff hu 0 2
  · exact Xr_contDiff hu 1 2

lemma Xa_parts {u v : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (a : Fin 3) :
    ∫ x : S2, u x * Xa a v x ∂(volume : Measure E3).toSphere =
      -∫ x : S2, v x * Xa a u x ∂(volume : Measure E3).toSphere := by
  fin_cases a
  · exact Xr_parts hu hv (by decide)
  · exact Xr_parts hu hv (by decide)
  · exact Xr_parts hu hv (by decide)

/-- The round Laplacian commutes with rotations. -/
lemma Xa_Lp {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (a : Fin 3) : Xa a (Lp u) = Lp (Xa a u) := by
  have c1 : Xr 0 1 (Xr 0 2 u) = fun x => Xr 0 2 (Xr 0 1 u) x + (-1) * Xr 1 2 u x := funext fun x => by
    rw [(Xr_comm hu x).1]; ring
  have c2 : Xr 0 1 (Xr 1 2 u) = fun x => Xr 1 2 (Xr 0 1 u) x + 1 * Xr 0 2 u x := funext fun x => by
    rw [(Xr_comm hu x).2.1]; ring
  have c3 : Xr 0 2 (Xr 1 2 u) = fun x => Xr 1 2 (Xr 0 2 u) x + (-1) * Xr 0 1 u x := funext fun x => by
    rw [(Xr_comm hu x).2.2]; ring
  have hX := fun i j => Xr_contDiff hu i j
  have hXX := fun i j k l => Xr_contDiff (hX k l) i j
  have hlin : ∀ (i j : Fin 3) {v w : E3 → ℝ} (_ : ContDiff ℝ ∞ v) (_ : ContDiff ℝ ∞ w) (c : ℝ) (x : E3),
      Xr i j (fun x => v x + c * w x) x = Xr i j v x + c * Xr i j w x := by
    intro i j v w hv hw c x
    rw [Xr_add hv (contDiff_const.mul hw)]
    have : Xr i j (fun x => c * w x) x = c * Xr i j w x := by
      unfold Xr
      rw [fderiv_const_mul (hw.differentiable (by simp) x)]; rfl
    exact congrArg (Xr i j v x + ·) this
  have hL : ∀ i j x, Xr i j (Lp u) x = Xr i j (Xr 0 1 (Xr 0 1 u)) x + Xr i j (Xr 0 2 (Xr 0 2 u)) x +
      Xr i j (Xr 1 2 (Xr 1 2 u)) x := fun i j x => by
    have h1 : Lp u = fun x => (Xr 0 1 (Xr 0 1 u) x + Xr 0 2 (Xr 0 2 u) x) + Xr 1 2 (Xr 1 2 u) x := rfl
    rw [h1, Xr_add ((hXX 0 1 0 1).add (hXX 0 2 0 2)) (hXX 1 2 1 2)]
    exact congrArg (· + _) (congrFun (Xr_add (hXX 0 1 0 1) (hXX 0 2 0 2) i j) x)
  funext x
  fin_cases a
  · change Xr 0 1 (Lp u) x = Lp (Xr 0 1 u) x
    rw [hL, (Xr_comm (hX 0 2) x).1, (Xr_comm (hX 1 2) x).2.1, c1, c2,
      hlin 0 2 (hXX 0 2 0 1) (hX 1 2), hlin 1 2 (hXX 1 2 0 1) (hX 0 2)]
    unfold Lp; ring
  · change Xr 0 2 (Lp u) x = Lp (Xr 0 2 u) x
    have d1 : Xr 0 2 (Xr 0 1 u) = fun x => Xr 0 1 (Xr 0 2 u) x + 1 * Xr 1 2 u x := funext fun x => by
      rw [(Xr_comm hu x).1]; ring
    have d2 : Xr 0 2 (Xr 0 1 (Xr 0 1 u)) x = Xr 0 1 (Xr 0 2 (Xr 0 1 u)) x + Xr 1 2 (Xr 0 1 u) x := by
      rw [(Xr_comm (hX 0 1) x).1]; ring
    rw [hL, d2, (Xr_comm (hX 1 2) x).2.2, c3, d1, hlin 0 1 (hXX 0 1 0 2) (hX 1 2),
      hlin 1 2 (hXX 1 2 0 2) (hX 0 1), (Xr_comm hu x).2.1]
    unfold Lp; ring
  · change Xr 1 2 (Lp u) x = Lp (Xr 1 2 u) x
    have d1 : Xr 1 2 (Xr 0 1 u) = fun x => Xr 0 1 (Xr 1 2 u) x + (-1) * Xr 0 2 u x := funext fun x => by
      rw [(Xr_comm hu x).2.1]; ring
    have d2 : Xr 1 2 (Xr 0 2 u) = fun x => Xr 0 2 (Xr 1 2 u) x + 1 * Xr 0 1 u x := funext fun x => by
      rw [(Xr_comm hu x).2.2]; ring
    have d3 : Xr 1 2 (Xr 0 1 (Xr 0 1 u)) x = Xr 0 1 (Xr 1 2 (Xr 0 1 u)) x - Xr 0 2 (Xr 0 1 u) x := by
      rw [(Xr_comm (hX 0 1) x).2.1]; ring
    have d4 : Xr 1 2 (Xr 0 2 (Xr 0 2 u)) x = Xr 0 2 (Xr 1 2 (Xr 0 2 u)) x + Xr 0 1 (Xr 0 2 u) x := by
      rw [(Xr_comm (hX 0 2) x).2.2]; ring
    rw [hL, d3, d4, d1, d2, hlin 0 1 (hXX 0 1 1 2) (hX 0 2), hlin 0 2 (hXX 0 2 1 2) (hX 0 1)]
    unfold Lp; ring

lemma int_cont {φ : E3 → ℝ} (h : Continuous φ) :
    Integrable (fun x : S2 => φ x) (volume : Measure E3).toSphere :=
  (h.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- First energy identity. -/
lemma energy_one {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) :
    ∑ a, ∫ x : S2, (Xa a u x) ^ 2 ∂(volume : Measure E3).toSphere =
      -∫ x : S2, u x * Lp u x ∂(volume : Measure E3).toSphere := by
  have h1 : ∀ a, ∫ x : S2, (Xa a u x) ^ 2 ∂(volume : Measure E3).toSphere =
      -∫ x : S2, u x * Xa a (Xa a u) x ∂(volume : Measure E3).toSphere := fun a => by
    rw [Xa_parts hu (Xa_contDiff hu a), neg_neg]
    simp only [sq]
  simp only [h1, Lp_eq, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [integral_finsetSum _ fun a _ => int_cont (φ := fun x => u x * Xa a (Xa a u) x)
    (hu.continuous.mul (Xa_contDiff (Xa_contDiff hu a) a).continuous)]

/-- Second energy identity. -/
lemma energy_two {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) :
    ∑ b, ∑ a, ∫ x : S2, (Xa a (Xa b u) x) ^ 2 ∂(volume : Measure E3).toSphere =
      ∫ x : S2, (Lp u x) ^ 2 ∂(volume : Measure E3).toSphere := by
  have h1 : ∀ b, ∑ a, ∫ x : S2, (Xa a (Xa b u) x) ^ 2 ∂(volume : Measure E3).toSphere =
      ∫ x : S2, Lp u x * Xa b (Xa b u) x ∂(volume : Measure E3).toSphere := fun b => by
    rw [energy_one (Xa_contDiff hu b), ← Xa_Lp hu b, Xa_parts (Xa_contDiff hu b) (Lp_contDiff hu), neg_neg]
  simp only [h1]
  rw [← integral_finsetSum _ fun b _ => int_cont (φ := fun x => Lp u x * Xa b (Xa b u) x)
    ((Lp_contDiff hu).continuous.mul (Xa_contDiff (Xa_contDiff hu b) b).continuous)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change ∑ b, Lp u x * Xa b (Xa b u) x = Lp u x ^ 2
  rw [← Finset.mul_sum, ← Lp_eq, sq]

lemma Xr_congr {u v : E3 → ℝ} {x : E3} (h : u =ᶠ[𝓝 x] v) (i j : Fin 3) : Xr i j u x = Xr i j v x := by
  unfold Xr; rw [h.fderiv_eq]

/-- Rotation derivatives commute with the radial projection. -/
lemma Xr_pi {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) {i j : Fin 3} (hij : i ≠ j) {y : E3} (hy : y ≠ 0) :
    Xr i j (fun z => u (‖z‖⁻¹ • z)) y = Xr i j u (‖y‖⁻¹ • y) := by
  have hr : ContDiffAt ℝ 1 (fun z : E3 => ‖z‖⁻¹ • z) y :=
    ((contDiffAt_id.norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id
  have h0 : ∀ x : E3, rotC i j 0 x = x := fun x => by simp [rotC]
  have h1 : HasFDerivAt (fun z => u (‖z‖⁻¹ • z)) (fderiv ℝ (fun z => u (‖z‖⁻¹ • z)) y) (rotC i j 0 y) := by
    rw [h0]
    exact ((((hu.of_le le_infty1).contDiffAt).comp y hr).differentiableAt (by norm_num)).hasFDerivAt
  have h2 := h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_rotC hij y 0)
  have h3 : HasFDerivAt u (fderiv ℝ u (‖y‖⁻¹ • y)) (rotC i j 0 (‖y‖⁻¹ • y)) := by
    rw [h0]; exact (hu.differentiable (by simp) _).hasFDerivAt
  have h4 := h3.comp_hasDerivAt (0 : ℝ) (hasDerivAt_rotC hij (‖y‖⁻¹ • y) 0)
  have h5 : ((fun z => u (‖z‖⁻¹ • z)) ∘ fun s => rotC i j s y) = u ∘ fun s => rotC i j s (‖y‖⁻¹ • y) :=
    funext fun s => by
      change u (‖rotC i j s y‖⁻¹ • rotC i j s y) = u (rotC i j s (‖y‖⁻¹ • y))
      rw [norm_rotC hij, map_smul]
  rw [h5] at h2
  have h6 := h2.unique h4
  rw [h0, h0] at h6
  exact h6

/-- The statement's round Laplacian of the restriction of a smooth function. -/
theorem sphereLaplacian_restrict {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (x : S2) :
    sphereLaplacian (fun q : S2 => u q) x = Lp u x := by
  set U := radialExtend (fun q : S2 => u q) with hU
  have hUe : ∀ y : E3, y ≠ 0 → U y = u (‖y‖⁻¹ • y) := fun y hy => radialExtend_ne _ hy
  have hev : ∀ y : E3, y ≠ 0 → U =ᶠ[𝓝 y] fun z => u (‖z‖⁻¹ • z) := fun y hy => by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz using hUe z hz
  have hUs : ∀ y : E3, y ≠ 0 → ContDiffAt ℝ 2 U y := fun y hy => by
    have hr : ContDiffAt ℝ 2 (fun z : E3 => ‖z‖⁻¹ • z) y :=
      ((contDiffAt_id.norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id
    exact (((hu.of_le le_infty2).contDiffAt).comp y hr).congr_of_eventuallyEq (hev y hy)
  have hx0 := s2_ne x
  have hxx : ‖(x : E3)‖⁻¹ • (x : E3) = x := by rw [s2_norm, inv_one, one_smul]
  have hX : ∀ (i j : Fin 3), i ≠ j → Xr i j (Xr i j U) x = Xr i j (Xr i j u) x := fun i j hij => by
    have h1 : Xr i j U =ᶠ[𝓝 (x : E3)] fun z => Xr i j u (‖z‖⁻¹ • z) := by
      filter_upwards [isOpen_ne.mem_nhds hx0] with z hz
      rw [Xr_congr (hev z hz), Xr_pi hu hij hz]
    rw [Xr_congr h1, Xr_pi (Xr_contDiff hu i j) hij hx0, hxx]
  -- Euler: the radial derivative vanishes
  have hE : ∀ y : E3, y ≠ 0 → fderiv ℝ U y y = 0 := fun y hy => by
    have h1 : HasDerivAt (fun s : ℝ => s • y) y 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
    have h2 : HasFDerivAt U (fderiv ℝ U y) ((1 : ℝ) • y) := by
      rw [one_smul]; exact ((hUs y hy).differentiableAt (by norm_num)).hasFDerivAt
    have h3 := h2.comp_hasDerivAt (1 : ℝ) h1
    have h4 : (U ∘ fun s : ℝ => s • y) =ᶠ[𝓝 1] fun _ => U y := by
      filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with s hs
      change U (s • y) = U y
      rw [hUe _ (smul_ne_zero hs.ne' hy), hUe y hy, norm_smul, Real.norm_of_nonneg hs.le, mul_inv,
        smul_smul, mul_assoc, mul_comm ‖y‖⁻¹ s, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    exact h3.unique ((hasDerivAt_const (1 : ℝ) (U y)).congr_of_eventuallyEq h4)
  have hE2 : fderiv ℝ (fderiv ℝ U) x x x = 0 := by
    have h1 := fd_app (hUs x hx0) (ContinuousLinearMap.id ℝ E3) (x : E3)
    have h2 : (fun y : E3 => fderiv ℝ U y (ContinuousLinearMap.id ℝ E3 y)) =ᶠ[𝓝 (x : E3)] fun _ => 0 := by
      filter_upwards [isOpen_ne.mem_nhds hx0] with z hz using hE z hz
    rw [h2.fderiv_eq] at h1
    have h3 : fderiv ℝ U x (ContinuousLinearMap.id ℝ E3 x) = 0 := hE x hx0
    rw [h3] at h1
    simpa using h1.symm
  have h := laplace_polar (hUs x hx0) (s2_norm x)
  rw [hE2, hE x hx0, mul_zero, add_zero, add_zero] at h
  refine Eq.trans h ?_
  unfold Lp
  rw [hX 0 1 (by decide), hX 0 2 (by decide), hX 1 2 (by decide)]

/-- The squared `H⁴` norm in terms of the operator `Lp`. -/
theorem sphereH4_restrict {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) : sphereH4NormSq (fun q : S2 => u q) =
    ∫ x : S2, ((u x) ^ 2 + (Lp u x) ^ 2 + (Lp (Lp u) x) ^ 2) ∂(volume : Measure E3).toSphere := by
  have h1 : sphereLaplacian (fun q : S2 => u q) = fun q : S2 => Lp u q :=
    funext fun x => sphereLaplacian_restrict hu x
  unfold sphereH4NormSq
  rw [h1]
  simp only [sphereLaplacian_restrict (Lp_contDiff hu)]

end Energy
end M283568

namespace M283568
open OMA.S_mo_283568 Filter Topology Metric MeasureTheory
open scoped ContDiff

/-! ### Step G: the `H⁴` norm bounds all rotation derivatives of order at most four in `L²` -/

section Bounds

/-- `L²(S²)` norm squared. -/
noncomputable def en (u : E3 → ℝ) : ℝ := ∫ x : S2, (u x) ^ 2 ∂(volume : Measure E3).toSphere

lemma en_nonneg (u : E3 → ℝ) : 0 ≤ en u := integral_nonneg fun _ => sq_nonneg _

lemma h4_eq {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) :
    sphereH4NormSq (fun q : S2 => u q) = en u + en (Lp u) + en (Lp (Lp u)) := by
  have c0 := hu.continuous
  have c1 := (Lp_contDiff hu).continuous
  have c2 := (Lp_contDiff (Lp_contDiff hu)).continuous
  rw [sphereH4_restrict hu,
    integral_add (f := fun x : S2 => (u x) ^ 2 + (Lp u x) ^ 2) (g := fun x : S2 => (Lp (Lp u) x) ^ 2)
      (int_cont (φ := fun x => u x ^ 2 + Lp u x ^ 2) ((c0.pow 2).add (c1.pow 2)))
      (int_cont (φ := fun x => Lp (Lp u) x ^ 2) (c2.pow 2)),
    integral_add (f := fun x : S2 => (u x) ^ 2) (g := fun x : S2 => (Lp u x) ^ 2)
      (int_cont (φ := fun x => u x ^ 2) (c0.pow 2)) (int_cont (φ := fun x => Lp u x ^ 2) (c1.pow 2))]
  rfl

lemma en_one {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (a : Fin 3) : en (Xa a u) ≤ en u + en (Lp u) := by
  have c0 := hu.continuous
  have c1 := (Lp_contDiff hu).continuous
  have h1 : en (Xa a u) ≤ ∑ a, en (Xa a u) :=
    Finset.single_le_sum (f := fun a => en (Xa a u)) (fun a _ => en_nonneg _) (Finset.mem_univ a)
  refine h1.trans ((energy_one hu).le.trans ?_)
  unfold en
  rw [← integral_neg, ← integral_add (int_cont (φ := fun x => u x ^ 2) (c0.pow 2))
    (int_cont (φ := fun x => Lp u x ^ 2) (c1.pow 2))]
  refine integral_mono (int_cont (φ := fun x => -(u x * Lp u x)) (c0.mul c1).neg)
    (int_cont (φ := fun x => u x ^ 2 + Lp u x ^ 2) ((c0.pow 2).add (c1.pow 2))) fun x => ?_
  change -(u x * Lp u x) ≤ u x ^ 2 + Lp u x ^ 2
  nlinarith [sq_nonneg (u x + Lp u x), sq_nonneg (u x), sq_nonneg (Lp u x)]

lemma en_two {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (a b : Fin 3) : en (Xa a (Xa b u)) ≤ en (Lp u) := by
  have h1 : en (Xa a (Xa b u)) ≤ ∑ a, en (Xa a (Xa b u)) :=
    Finset.single_le_sum (f := fun a => en (Xa a (Xa b u))) (fun a _ => en_nonneg _) (Finset.mem_univ a)
  have h2 : ∑ a, en (Xa a (Xa b u)) ≤ ∑ b, ∑ a, en (Xa a (Xa b u)) :=
    Finset.single_le_sum (f := fun b => ∑ a, en (Xa a (Xa b u)))
      (fun b _ => Finset.sum_nonneg fun a _ => en_nonneg _) (Finset.mem_univ b)
  exact h1.trans (h2.trans (energy_two hu).le)

/-- All rotation derivatives of order at most four are controlled by the `H⁴` norm of the statement. -/
theorem en_le_h4 {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) :
    en u ≤ sphereH4NormSq (fun q : S2 => u q) ∧
    (∀ a, en (Xa a u) ≤ sphereH4NormSq (fun q : S2 => u q)) ∧
    (∀ a b, en (Xa a (Xa b u)) ≤ sphereH4NormSq (fun q : S2 => u q)) ∧
    (∀ a b c, en (Xa a (Xa b (Xa c u))) ≤ sphereH4NormSq (fun q : S2 => u q)) ∧
    (∀ a b c d, en (Xa a (Xa b (Xa c (Xa d u)))) ≤ sphereH4NormSq (fun q : S2 => u q)) := by
  rw [h4_eq hu]
  have n0 := en_nonneg u
  have n1 := en_nonneg (Lp u)
  have n2 := en_nonneg (Lp (Lp u))
  have hL := Lp_contDiff hu
  refine ⟨by linarith, fun a => (en_one hu a).trans (by linarith),
    fun a b => (en_two hu a b).trans (by linarith), fun a b c => ?_, fun a b c d => ?_⟩
  · refine (en_two (Xa_contDiff hu c) a b).trans ?_
    rw [← Xa_Lp hu c]
    exact (en_one hL c).trans (by linarith)
  · refine (en_two (Xa_contDiff (Xa_contDiff hu d) c) a b).trans ?_
    rw [← Xa_Lp (Xa_contDiff hu d) c, ← Xa_Lp hu d]
    exact (en_two hL c d).trans (by linarith)

/-- A tangential derivative on the unit sphere in terms of rotation derivatives. -/
lemma fderiv_tangent {u : E3 → ℝ} {z τ : E3} (hz : ‖z‖ = 1) (hτ : (inner ℝ z τ : ℝ) = 0) :
    fderiv ℝ u z τ = (z 0 * τ 1 - z 1 * τ 0) * Xa 0 u z + (z 0 * τ 2 - z 2 * τ 0) * Xa 1 u z +
      (z 1 * τ 2 - z 2 * τ 1) * Xa 2 u z := by
  have hn : z 0 * z 0 + z 1 * z 1 + z 2 * z 2 = 1 := by
    rw [← in3, real_inner_self_eq_norm_sq, hz]; norm_num
  rw [in3] at hτ
  have h1 : τ = (z 0 * τ 1 - z 1 * τ 0) • Jrot 0 1 z + (z 0 * τ 2 - z 2 * τ 0) • Jrot 0 2 z +
      (z 1 * τ 2 - z 2 * τ 1) • Jrot 1 2 z := by
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Jrot_coord]
    fin_cases k <;> simp
    · linear_combination (-(τ 0)) * hn + z 0 * hτ
    · linear_combination (-(τ 1)) * hn + z 1 * hτ
    · linear_combination (-(τ 2)) * hn + z 2 * hτ
  have h2 := congrArg (fderiv ℝ u z) h1
  rw [map_add, map_add, map_smul, map_smul, map_smul] at h2
  exact h2

end Bounds
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle
open scoped Bundle ContDiff Manifold

section Remaining
variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]

/-- The second surface has a nonnegative support function (for a suitable origin)
wherever `det (B' - B) ≠ 0`. -/
theorem realizes_support {K : Set E3} {F : S2 → E3} (h : IsSmoothConvexEmbedding K F) {N : S2 → E3}
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p} (R : Realizes F N B)
    (hN : IsOutwardUnitNormal K F N) (hpsd : IsPosSemidefEndom B) {F' N' : S2 → E3}
    {B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p} (R' : Realizes F' N' B')
    (hpsd' : IsPosSemidefEndom B') :
    ∃ a : E3, ∀ p, (matAt B' p - matAt B p).det ≠ 0 → 0 ≤ (inner ℝ (F' p - a) (N' p) : ℝ) :=
  ⟨F' ⟨basisVec3 0, by simp [basisVec3]⟩, fun p hp => support_nonneg h hN R R' hpsd' _ p hp⟩

/-- The flat part. If `B' = B` where the curvature is positive and
`det (B' - B) = 0` everywhere, then `B' = B`. -/
theorem realizes_flat {K : Set E3} {F : S2 → E3} (h : IsSmoothConvexEmbedding K F) {N : S2 → E3}
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p} (R : Realizes F N B)
    (hN : IsOutwardUnitNormal K F N) (hpsd : IsPosSemidefEndom B) {F' N' : S2 → E3}
    {B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p} (R' : Realizes F' N' B')
    (hpsd' : IsPosSemidefEndom B') (h0 : ∀ p, (matAt B' p - matAt B p).det = 0)
    (hK : ∀ p, 0 < (matAt B p).det → B' p = B p) : B' = B :=
  Flat.eq ⟨R.selfAdjoint, R'.selfAdjoint, hpsd, hpsd', fun p => (R'.gauss p).trans (R.gauss p).symm,
    h0, hK⟩ R R' h hN

/-- Points of the interior lie strictly inside every supporting half space. -/
lemma support_pos {K : Set E3} {F N : S2 → E3} (hN : IsOutwardUnitNormal K F N) {x₀ : E3}
    (hx : x₀ ∈ interior K) (p : S2) : 0 < (inner ℝ (F p - x₀) (N p) : ℝ) := by
  obtain ⟨hn, -, hle⟩ := hN.2 p
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx
  have hm : x₀ + (r / 2) • N p ∈ K := interior_subset (hb (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith))
  have h1 := hle _ hm
  rw [show x₀ + (r / 2) • N p - F p = (r / 2) • N p - (F p - x₀) by abel, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hn] at h1
  nlinarith

/-- Cohn-Vossen rigidity for `K_g ≥ 0`, for two realisations of the same metric, the first one a
convex boundary and the second one with positive semidefinite shape operator. -/
theorem realizes_rigid {K : Set E3} {F : S2 → E3} (h : IsSmoothConvexEmbedding K F) {N : S2 → E3}
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p} (R : Realizes F N B)
    (hN : IsOutwardUnitNormal K F N) (hpsd : IsPosSemidefEndom B) {F' N' : S2 → E3}
    {B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p} (R' : Realizes F' N' B')
    (hpsd' : IsPosSemidefEndom B') : B' = B := by
  obtain ⟨a, ha⟩ := realizes_support h R hN hpsd R' hpsd'
  obtain ⟨x₀, hx⟩ := h.2.2.1
  have h0 := det_sub_eq_zero (R.translate x₀) (R'.translate a) hpsd hpsd' (support_pos hN hx) ha
  exact realizes_flat h R hN hpsd R' hpsd' h0 fun p hp =>
    eq_of_curvature_pos R.selfAdjoint hpsd R'.selfAdjoint hpsd' p
      ((R'.gauss p).trans (R.gauss p).symm) hp (h0 p)

theorem shape_unique {K : Set E3} {F : S2 → E3} (h : IsSmoothConvexEmbedding K F) (N : S2 → E3)
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (R : Realizes F N B)
    (hN : IsOutwardUnitNormal K F N) (hpsdB : IsPosSemidefEndom B)
    (B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (hB' : IsIntrinsicShapeOperator B') : B' = B := by
  obtain ⟨hreg, hsa, hpsd, hdet, hcod⟩ := hB'
  have hreg1 : ∀ p k j, ContDiff ℝ 1 (fun y => endomInChart B' p y k j) := fun p k j => by
    have := hreg p k j
    rw [ch_target, contDiffOn_univ] at this
    exact this.of_le (by norm_num)
  obtain ⟨F', N', R'⟩ := R.bonnet hreg1 hsa hdet hcod
  exact realizes_rigid h R hN hpsdB R' hpsd

end Remaining
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold

/-! ### Step G: ambient matrix fields and their endomorphism fields -/

section Fields

/-- Matrix field on `ℝ³`, by entries. -/
abbrev Fld := Fin 3 → Fin 3 → E3 → ℝ

/-- Values and rotation derivatives of a matrix field at a point. -/
abbrev Jet := (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → Fin 3 → ℝ)

/-- One-jet of a field on `S²`. -/
noncomputable def jet (u : Fld) (p : S2) : Jet := (fun i j => u i j p, fun a i j => Xa a (u i j) p)

/-- Linear map with matrix `m`. -/
noncomputable def toC (m : Fin 3 → Fin 3 → ℝ) : E3 →L[ℝ] E3 :=
  ∑ i : Fin 3, ∑ j : Fin 3, m i j • (EuclideanSpace.proj j).smulRight (basisVec3 i)

lemma toC_apply (m : Fin 3 → Fin 3 → ℝ) (x : E3) (i : Fin 3) : toC m x i = ∑ j, m i j * x j := by
  unfold toC
  fin_cases i <;> simp [Fin.sum_univ_three, basisVec3]

lemma toC_inner (m : Fin 3 → Fin 3 → ℝ) (x y : E3) :
    (inner ℝ (toC m x) y : ℝ) = ∑ i, ∑ j, m i j * x j * y i := by
  rw [in3, toC_apply, toC_apply, toC_apply, Fin.sum_univ_three (f := fun i => ∑ j, m i j * x j * y i)]
  simp only [Finset.sum_mul]

/-- Polynomial as a function on `ℝ³`. -/
noncomputable def ev (P : MvPolynomial (Fin 3) ℝ) (x : E3) : ℝ := MvPolynomial.eval (fun k => x k) P

lemma ev_contDiff (P : MvPolynomial (Fin 3) ℝ) : ContDiff ℝ ∞ (ev P) := by
  have hc : ∀ k : Fin 3, ContDiff ℝ ∞ fun x : E3 => x k := fun k =>
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff
  induction P using MvPolynomial.induction_on with
  | C a => rw [show ev (MvPolynomial.C a) = fun _ => a from funext fun x => by simp [ev]]; exact contDiff_const
  | add p q hp hq => rw [show ev (p + q) = fun x => ev p x + ev q x from funext fun x => by simp [ev]]; exact hp.add hq
  | mul_X p k hp =>
    rw [show ev (p * MvPolynomial.X k) = fun x => ev p x * x k from funext fun x => by simp [ev]]
    exact hp.mul (hc k)

/-- Tangential projection of the polynomial matrix `A`, as functions on `ℝ³`. -/
noncomputable def tp (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) : Fld := fun r s x =>
  ∑ k, ∑ l, ((if r = k then (1 : ℝ) else 0) - x r * x k) * ev (A k l) x *
    ((if l = s then (1 : ℝ) else 0) - x l * x s)

lemma tp_contDiff (A) (r s : Fin 3) : ContDiff ℝ ∞ (tp A r s) := by
  have hc : ∀ k : Fin 3, ContDiff ℝ ∞ fun x : E3 => x k := fun k =>
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff
  exact ContDiff.sum fun k _ => ContDiff.sum fun l _ =>
    ((contDiff_const.sub ((hc r).mul (hc k))).mul (ev_contDiff _)).mul
      (contDiff_const.sub ((hc l).mul (hc s)))

lemma tp_eq (A) (x : S2) (r s : Fin 3) : tangAmbientMatrix A x r s = tp A r s x := by
  unfold tangAmbientMatrix tp
  simp only [Matrix.mul_apply, tangProj, evalPolyMat, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

lemma tensorH4_tp (A) : tensorH4NormSq A = ∑ r, ∑ s, sphereH4NormSq (fun q : S2 => tp A r s q) := by
  unfold tensorH4NormSq
  simp only [tp_eq]

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]

/-- The endomorphism field `dι* ∘ u ∘ dι` of a matrix field. -/
noncomputable def op (u : Fld) (p : S2) : TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p :=
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) := inferInstanceAs (FiniteDimensional ℝ E2)
  letI : CompleteSpace (TangentSpace (𝓡 2) p) := FiniteDimensional.complete ℝ (TangentSpace (𝓡 2) p)
  let d : TangentSpace (𝓡 2) p →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p
  d.adjoint.comp ((toC fun i j => u i j p).comp d)

lemma op_poly (A) : polyShapeOp A = op (fun i j => ev (A i j)) := rfl

/-- Defining property of `op`. -/
lemma op_inner (u : Fld) (p : S2) (v w : TangentSpace (𝓡 2) p) :
    (inner ℝ (op u p v) w : ℝ) = inner ℝ (toC (fun i j => u i j p) (dι p v)) (dι p w) := by
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) := inferInstanceAs (FiniteDimensional ℝ E2)
  let _ : CompleteSpace (TangentSpace (𝓡 2) p) := FiniteDimensional.complete ℝ (TangentSpace (𝓡 2) p)
  let d : TangentSpace (𝓡 2) p →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p
  exact ContinuousLinearMap.adjoint_inner_left d w (toC (fun i j => u i j p) (d v))

/-- `op u` is determined by the quadratic data of `u` on the tangent plane. -/
lemma op_eq_of {u : Fld} {p : S2} {L : TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (h : ∀ v w : TangentSpace (𝓡 2) p,
      (inner ℝ (toC (fun i j => u i j p) (dι p v)) (dι p w) : ℝ) = inner ℝ (L v) w) : op u p = L := by
  ext1 v
  refine ext_inner_right ℝ fun w => ?_
  rw [op_inner, h]

lemma dι_orth (p : S2) (v : E2) : (inner ℝ (p : E3) (dι p v) : ℝ) = 0 := by
  have h : ∀ i, (inner ℝ (p : E3) (pd i (emb p) (extChartAt (𝓡 2) p p)) : ℝ) = 0 := fun i => by
    have := (patch_round p).hNf (extChartAt (𝓡 2) p p) i
    rwa [emb_self] at this
  have h2 : v = ∑ k, (dFwd p (extChartAt (𝓡 2) p p) v) k • dInv p (extChartAt (𝓡 2) p p) (basisVec2 k) := by
    conv_lhs => rw [← dInv_dFwd p (extChartAt (𝓡 2) p p) v, e2_expand (dFwd p (extChartAt (𝓡 2) p p) v),
      map_sum]
    simp only [map_smul]
  simp only [pd_emb] at h
  have h3 : ∀ q : S2, q = p → ∀ w : E2, dι q w = dι p w := by rintro _ rfl _; rfl
  rw [h2, Fin.sum_univ_two, (dι p).map_add, (dι p).map_smul, (dι p).map_smul, inner_add_right,
    real_inner_smul_right, real_inner_smul_right]
  have h4 := fun i => (h3 _ (extChartAt_to_inv (I := 𝓡 2) p)
    (dInv p (extChartAt (𝓡 2) p p) (basisVec2 i))) ▸ h i
  rw [h4 0, h4 1]; ring

/-- Only the tangential part of `A` matters. -/
lemma op_tp (A) : polyShapeOp A = op (tp A) := by
  funext p
  rw [op_poly]
  refine op_eq_of fun v w => ?_
  rw [op_inner, toC_inner, toC_inner]
  have hv := dι_orth p v
  have hw := dι_orth p w
  rw [in3] at hv hw
  have key : ∀ (a : Fin 3 → ℝ) (r : Fin 3), (∑ k, (p : E3) k * a k = 0) →
      ∑ k, ((if r = k then (1 : ℝ) else 0) - (p : E3) r * (p : E3) k) * a k = a r := by
    intro a r h
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, h]
    simp
  have hv' : ∑ k, (p : E3) k * (dι p v) k = 0 := by rw [Fin.sum_univ_three]; exact hv
  have hw' : ∑ k, (p : E3) k * (dι p w) k = 0 := by rw [Fin.sum_univ_three]; exact hw
  have e1 : ∀ r, (∑ k, ((if k = r then (1 : ℝ) else 0) - (p : E3) k * (p : E3) r) * (dι p v) r) = _ :=
    fun r => rfl
  calc ∑ i, ∑ j, ev (A i j) p * (dι p v) j * (dι p w) i
      = ∑ k, ∑ l, ev (A k l) p * (∑ s, ((if l = s then (1 : ℝ) else 0) - (p : E3) l * (p : E3) s) * (dι p v) s) *
          (∑ r, ((if k = r then (1 : ℝ) else 0) - (p : E3) k * (p : E3) r) * (dι p w) r) := by
        simp only [key _ _ hv', key _ _ hw']
    _ = ∑ i, ∑ j, tp A i j p * (dι p v) j * (dι p w) i := by
        unfold tp
        simp only [Fin.sum_univ_three]
        simp
        ring

end Fields
end M283568

namespace M283568
open OMA.S_mo_283568 Filter Topology Metric MeasureTheory
open scoped ContDiff

/-! ### Step G: a coordinate free Sobolev inequality on `S²` from the kernels `((1 + ⟨x, y⟩) / 2)ⁿ` -/

section SobolevKernel

/-- The zonal function `(1 + ⟨x, y⟩) / 2`. -/
noncomputable def sbs (x y : E3) : ℝ := (1 + inner ℝ x y) / 2

lemma sb_s_contDiff (x : E3) : ContDiff ℝ ∞ (sbs x) :=
  (contDiff_const.add (innerSL ℝ x).contDiff).div_const 2

lemma sb_s_deriv (x y : E3) : HasFDerivAt (sbs x) ((1 / 2 : ℝ) • innerSL ℝ x) y := by
  have h := (((innerSL ℝ x).hasFDerivAt (x := y)).const_add 1).const_mul (1 / 2 : ℝ)
  have e : (fun z => (1 / 2 : ℝ) * (1 + innerSL ℝ x z)) = sbs x := funext fun z => by
    simp only [sbs, innerSL_apply_apply]; ring
  rwa [e] at h

lemma sb_Xr_pow (x : E3) (k : ℕ) (i j : Fin 3) : Xr i j (fun y => sbs x y ^ (k + 1)) =
    fun y => ((k + 1 : ℝ) / 2 * sbs x y ^ k) * inner ℝ x (Jrot i j y) := by
  funext y
  unfold Xr
  rw [((sb_s_deriv x y).pow (k + 1)).fderiv]
  simp
  ring

lemma sb_XrXr_pow (x : E3) (k : ℕ) (i j : Fin 3) (y : E3) :
    Xr i j (Xr i j (fun y => sbs x y ^ (k + 1))) y = (k + 1 : ℝ) / 2 * (sbs x y ^ k *
      inner ℝ x (Jrot i j (Jrot i j y)) + k * sbs x y ^ (k - 1) / 2 * (inner ℝ x (Jrot i j y)) ^ 2) := by
  rw [sb_Xr_pow]
  have h1 := ((sb_s_deriv x y).pow k).const_mul ((k + 1 : ℝ) / 2)
  have h2 := ((innerSL ℝ x).comp (Jrot i j)).hasFDerivAt (x := y)
  have h3 := h1.mul h2
  have e : (fun y => ((k + 1 : ℝ) / 2 * sbs x y ^ k) * (inner ℝ x (Jrot i j y) : ℝ)) =
    (fun y => (k + 1 : ℝ) / 2 * sbs x y ^ k) * ⇑((innerSL ℝ x).comp (Jrot i j)) := rfl
  unfold Xr
  rw [e, h3.fderiv]
  simp
  ring

/-- The round Laplacian of a power of the zonal function. -/
lemma sb_Lp_pow (x y : S2) (k : ℕ) : Lp (fun y => sbs x y ^ (k + 1)) y =
    (k + 1 : ℝ) * ((k + 1 : ℝ) * sbs x y ^ k - (k + 2 : ℝ) * sbs x y ^ (k + 1)) := by
  unfold Lp
  rw [sb_XrXr_pow, sb_XrXr_pow, sb_XrXr_pow]
  have hx : (x : E3) 0 * (x : E3) 0 + (x : E3) 1 * (x : E3) 1 + (x : E3) 2 * (x : E3) 2 = 1 := by
    rw [← in3, real_inner_self_eq_norm_sq, s2_norm]; norm_num
  have hy : (y : E3) 0 * (y : E3) 0 + (y : E3) 1 * (y : E3) 1 + (y : E3) 2 * (y : E3) 2 = 1 := by
    rw [← in3, real_inner_self_eq_norm_sq, s2_norm]; norm_num
  have ht : (inner ℝ (x : E3) (y : E3) : ℝ) = 2 * sbs x y - 1 := by unfold sbs; ring
  have a1 : (inner ℝ (x : E3) (Jrot 0 1 (Jrot 0 1 y)) : ℝ) + inner ℝ (x : E3) (Jrot 0 2 (Jrot 0 2 y)) +
      inner ℝ (x : E3) (Jrot 1 2 (Jrot 1 2 y)) = -2 * (2 * sbs x y - 1) := by
    rw [← ht]
    simp only [in3, Jrot_coord]
    simp
    ring
  have a2 : (inner ℝ (x : E3) (Jrot 0 1 y) : ℝ) ^ 2 + (inner ℝ (x : E3) (Jrot 0 2 y) : ℝ) ^ 2 +
      (inner ℝ (x : E3) (Jrot 1 2 y) : ℝ) ^ 2 = 1 - (2 * sbs x y - 1) ^ 2 := by
    rw [← ht]
    simp only [in3, Jrot_coord]
    simp
    linear_combination ((y : E3) 0 * (y : E3) 0 + (y : E3) 1 * (y : E3) 1 + (y : E3) 2 * (y : E3) 2) * hx + hy
  have a3 : (k : ℝ) * sbs x y ^ (k - 1) * sbs x y = k * sbs x y ^ k := by
    cases k with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ]
  linear_combination ((k + 1 : ℝ) / 2 * sbs x y ^ k) * a1 +
    ((k + 1 : ℝ) / 4 * (k * sbs x y ^ (k - 1))) * a2 + ((k + 1 : ℝ) * (1 - sbs x y)) * a3

lemma sb_s_mem (x y : S2) : 0 ≤ sbs x y ∧ sbs x y ≤ 1 := by
  have h := abs_le.1 (abs_real_inner_le_norm (x : E3) (y : E3))
  rw [s2_norm, s2_norm] at h
  unfold sbs
  constructor <;> linarith [h.1, h.2]

lemma sb_dist (x y : S2) : ‖(y : E3) - x‖ ^ 2 = 4 * (1 - sbs x y) := by
  rw [norm_sub_sq_real, s2_norm, s2_norm, real_inner_comm]; unfold sbs; ring

lemma sb_Lp_symm {u v : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ∫ y : S2, Lp v y * u y ∂(volume : Measure E3).toSphere =
      ∫ y : S2, v y * Lp u y ∂(volume : Measure E3).toSphere := by
  have key : ∀ {u v : E3 → ℝ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
      ∫ y : S2, u y * Lp v y ∂(volume : Measure E3).toSphere =
        ∑ a, -∫ y : S2, Xa a v y * Xa a u y ∂(volume : Measure E3).toSphere := by
    intro u v hu hv
    simp only [Lp_eq, Finset.mul_sum]
    rw [integral_finsetSum _ fun a _ => int_cont (φ := fun x => u x * Xa a (Xa a v) x)
      (hu.continuous.mul (Xa_contDiff (Xa_contDiff hv a) a).continuous)]
    exact Finset.sum_congr rfl fun a _ => Xa_parts hu (Xa_contDiff hv a) a
  rw [key hv hu]
  simp only [mul_comm (Lp v _)]
  rw [key hu hv]
  simp only [mul_comm]

/-- Total area of the round sphere. -/
noncomputable def sbk : ℝ := ∫ _ : S2, (1 : ℝ) ∂(volume : Measure E3).toSphere

lemma sbk_pos : 0 < sbk :=
  integral_pos_of_integrable_nonneg_nonzero (μ := (volume : Measure E3).toSphere)
    (f := fun _ : S2 => (1 : ℝ)) (x := ⟨basisVec3 0, by simp [basisVec3]⟩) continuous_const
    (int_cont (φ := fun _ => 1) continuous_const) (fun _ => zero_le_one) one_ne_zero

lemma sb_pow_contDiff (x : E3) (k : ℕ) : ContDiff ℝ ∞ (fun y => sbs x y ^ k) := (sb_s_contDiff x).pow k

/-- Moments `(k + 1) ∫ s^k u`, telescoping. -/
lemma sb_step (x : S2) {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (k : ℕ) :
    (k + 1 : ℝ) * ((k + 1 : ℝ) * ∫ y : S2, sbs x y ^ k * u y ∂(volume : Measure E3).toSphere -
      (k + 2 : ℝ) * ∫ y : S2, sbs x y ^ (k + 1) * u y ∂(volume : Measure E3).toSphere) =
      ∫ y : S2, sbs x y ^ (k + 1) * Lp u y ∂(volume : Measure E3).toSphere := by
  rw [← sb_Lp_symm hu (sb_pow_contDiff x (k + 1))]
  have hi : ∀ m, Integrable (fun y : S2 => sbs x y ^ m * u y) (volume : Measure E3).toSphere := fun m =>
    int_cont (φ := fun y => sbs x y ^ m * u y) ((sb_pow_contDiff x m).continuous.mul hu.continuous)
  rw [← integral_const_mul (k + 1 : ℝ) (fun y : S2 => sbs x y ^ k * u y),
    ← integral_const_mul (k + 2 : ℝ) (fun y : S2 => sbs x y ^ (k + 1) * u y),
    ← integral_sub ((hi k).const_mul _) ((hi (k + 1)).const_mul _), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change _ = Lp (fun y => sbs x y ^ (k + 1)) y * u y
  rw [sb_Lp_pow]; ring

lemma sb_moment (x : S2) (k : ℕ) :
    (k + 1 : ℝ) * ∫ y : S2, sbs x y ^ k ∂(volume : Measure E3).toSphere = sbk := by
  induction k with
  | zero => simp [sbk]
  | succ k ih =>
    have h := sb_step x (u := fun _ => 1) contDiff_const k
    have h0 : ∀ (c : ℝ) i j, Xr i j (fun _ => c) = fun _ => 0 := fun c i j => funext fun y => by simp [Xr]
    have h1 : ∀ y : E3, Lp (fun _ => (1 : ℝ)) y = 0 := fun y => by simp [Lp, h0]
    simp only [h1, mul_one, mul_zero, integral_zero] at h
    have h2 : (k + 1 : ℝ) ≠ 0 := by positivity
    have h3 := (mul_eq_zero.1 h).resolve_left h2
    push_cast
    linarith

lemma sb_abs_int {f g : E3 → ℝ} (hf : Continuous f) (hg : Continuous g) {l : ℝ} (hl : 0 < l) :
    |∫ y : S2, f y * g y ∂(volume : Measure E3).toSphere| ≤
      (l * ∫ y : S2, f y ^ 2 ∂(volume : Measure E3).toSphere + en g / l) / 2 := by
  unfold en
  rw [← integral_const_mul, ← integral_div l, ← integral_add
    ((int_cont (φ := fun y => f y ^ 2) (hf.pow 2)).const_mul l)
    ((int_cont (φ := fun y => g y ^ 2) (hg.pow 2)).div_const l), ← integral_div]
  refine (abs_integral_le_integral_abs).trans (integral_mono
    (int_cont (φ := fun y => |f y * g y|) (hf.mul hg).abs)
    (int_cont (φ := fun y => (l * f y ^ 2 + g y ^ 2 / l) / 2)
      (((continuous_const.mul (hf.pow 2)).add ((hg.pow 2).div_const l)).div_const 2)) fun y => ?_)
  change |f y * g y| ≤ (l * f y ^ 2 + g y ^ 2 / l) / 2
  have h1 : l * f y ^ 2 + g y ^ 2 / l - 2 * |f y * g y| = (l * |f y| - |g y|) ^ 2 / l := by
    rw [abs_mul, ← sq_abs (f y), ← sq_abs (g y)]; field_simp; ring
  have h2 : 0 ≤ (l * |f y| - |g y|) ^ 2 / l := by positivity
  linarith

/-- The telescoping sequence `(k + 1) ∫ s^k u`. -/
noncomputable def sbD (x : S2) (u : E3 → ℝ) (k : ℕ) : ℝ :=
  (k + 1 : ℝ) * ∫ y : S2, sbs x y ^ k * u y ∂(volume : Measure E3).toSphere

lemma sb_D_step (x : S2) {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (k : ℕ) :
    |sbD x u k - sbD x u (k + 1)| ≤ (sbk + en (Lp u)) * (1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  set l := Real.sqrt (k + 1) with hl
  have hl0 : 0 < l := Real.sqrt_pos.2 hk
  have hll : l * l = k + 1 := Real.mul_self_sqrt hk.le
  have h1 := sb_step x hu k
  have h2 := sb_abs_int (sb_pow_contDiff x (k + 1)).continuous (Lp_contDiff hu).continuous hl0
  have h3 : ∫ y : S2, (sbs x y ^ (k + 1)) ^ 2 ∂(volume : Measure E3).toSphere ≤ sbk / (k + 1) := by
    rw [le_div_iff₀ hk, mul_comm, ← sb_moment x k]
    refine mul_le_mul_of_nonneg_left (integral_mono
      (int_cont (φ := fun y => (sbs x y ^ (k + 1)) ^ 2) ((sb_pow_contDiff x (k + 1)).continuous.pow 2))
      (int_cont (φ := fun y => sbs x y ^ k) (sb_pow_contDiff x k).continuous) fun y => ?_) hk.le
    change (sbs x y ^ (k + 1)) ^ 2 ≤ sbs x y ^ k
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (sb_s_mem x y).1 (sb_s_mem x y).2 (by omega)
  have h4 : sbD x u k - sbD x u (k + 1) =
      (∫ y : S2, sbs x y ^ (k + 1) * Lp u y ∂(volume : Measure E3).toSphere) / (k + 1) := by
    rw [← h1, mul_div_cancel_left₀ _ hk.ne']; unfold sbD; push_cast; ring
  have h5 : ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) = (k + 1) * l := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by push_cast; exact hk), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    push_cast; rfl
  rw [h4, abs_div, abs_of_pos hk, h5, mul_one_div, div_le_div_iff₀ hk (by positivity)]
  have h6 : l * ∫ y : S2, (sbs x y ^ (k + 1)) ^ 2 ∂(volume : Measure E3).toSphere ≤ sbk / l := by
    calc _ ≤ l * (sbk / (k + 1)) := mul_le_mul_of_nonneg_left h3 hl0.le
      _ = sbk / l := by rw [← hll]; field_simp
  have h7 : 0 ≤ (sbk + en (Lp u)) / l := div_nonneg (add_nonneg sbk_pos.le (en_nonneg _)) hl0.le
  have h8 : |∫ y : S2, sbs x y ^ (k + 1) * Lp u y ∂(volume : Measure E3).toSphere| ≤
      (sbk + en (Lp u)) / l := by
    have : (sbk + en (Lp u)) / l = sbk / l + en (Lp u) / l := add_div _ _ _
    linarith
  calc _ ≤ (sbk + en (Lp u)) / l * ((k + 1) * l) := mul_le_mul_of_nonneg_right h8 (by positivity)
    _ = _ := by field_simp

/-- `sbD x u k → sbk * u x`. -/
lemma sb_D_lim (x : S2) {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) :
    Tendsto (sbD x u) atTop (𝓝 (sbk * u x)) := by
  obtain ⟨c, hc⟩ := (isCompact_closedBall (0 : E3) 1).exists_bound_of_continuousOn
    (hu.continuous_fderiv (by simp)).continuousOn
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc x (by simp))
  have hlip : ∀ y : S2, |u y - u x| ≤ c * ‖(y : E3) - x‖ := fun y =>
    (convex_closedBall (0 : E3) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hu.differentiable (by simp) z) hc (by simp) (by simp)
  rw [← tendsto_sub_nhds_zero_iff]
  have hb : ∀ n : ℕ, ‖sbD x u n - sbk * u x‖ ≤ c * (5 / 2) * sbk * Real.sqrt (1 / ((n : ℝ) + 1)) := by
    intro n
    have hn : (0 : ℝ) < n + 1 := by positivity
    set d := Real.sqrt (1 / ((n : ℝ) + 1)) with hd
    have hd0 : 0 < d := Real.sqrt_pos.2 (by positivity)
    have hdd : d * d = 1 / (n + 1) := Real.mul_self_sqrt (by positivity)
    have hP := fun m => (sb_pow_contDiff x m).continuous
    have e1 : sbD x u n - sbk * u x =
        (n + 1 : ℝ) * ∫ y : S2, sbs x y ^ n * (u y - u x) ∂(volume : Measure E3).toSphere := by
      unfold sbD
      simp only [mul_sub]
      rw [integral_sub (int_cont (φ := fun y => sbs x y ^ n * u y) ((hP n).mul hu.continuous))
        (int_cont (φ := fun y => sbs x y ^ n * u x) ((hP n).mul continuous_const)), integral_mul_const,
        ← sb_moment x n]
      ring
    have m1 := sb_moment x n
    have m2 := sb_moment x (n + 1)
    set I0 := ∫ y : S2, sbs x y ^ n ∂(volume : Measure E3).toSphere with hI0
    set I1 := ∫ y : S2, sbs x y ^ (n + 1) ∂(volume : Measure E3).toSphere with hI1
    have e2 : |∫ y : S2, sbs x y ^ n * (u y - u x) ∂(volume : Measure E3).toSphere| ≤
        c / 2 * (d * I0 + 4 / d * (I0 - I1)) := by
      have i0 := int_cont (φ := fun y => sbs x y ^ n) (hP n)
      have i1 := int_cont (φ := fun y => sbs x y ^ (n + 1)) (hP (n + 1))
      have i2 : Integrable (fun y : S2 => sbs x y ^ n - sbs x y ^ (n + 1)) (volume : Measure E3).toSphere :=
        i0.sub i1
      rw [hI0, hI1, ← integral_sub i0 i1, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (i0.const_mul d) (i2.const_mul (4 / d)), ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono
        (int_cont (φ := fun y => |sbs x y ^ n * (u y - u x)|)
          ((hP n).mul (hu.continuous.sub continuous_const)).abs)
        (((i0.const_mul d).add (i2.const_mul (4 / d))).const_mul (c / 2)) fun y => ?_)
      change |sbs x y ^ n * (u y - u x)| ≤
        c / 2 * (d * sbs x y ^ n + 4 / d * (sbs x y ^ n - sbs x y ^ (n + 1)))
      have hs := pow_nonneg (sb_s_mem x y).1 n
      rw [abs_mul, abs_of_nonneg hs]
      have h1 : ‖(y : E3) - x‖ ≤ (d + 4 / d * (1 - sbs x y)) / 2 := by
        have h2 : d + 4 / d * (1 - sbs x y) - 2 * ‖(y : E3) - x‖ = (d - ‖(y : E3) - x‖) ^ 2 / d := by
          have := sb_dist x y
          field_simp
          linear_combination -this
        have h3 : 0 ≤ (d - ‖(y : E3) - x‖) ^ 2 / d := by positivity
        linarith
      calc _ ≤ sbs x y ^ n * (c * ((d + 4 / d * (1 - sbs x y)) / 2)) :=
            mul_le_mul_of_nonneg_left ((hlip y).trans (mul_le_mul_of_nonneg_left h1 hc0)) hs
        _ = _ := by rw [pow_succ]; ring
    rw [e1, Real.norm_eq_abs, abs_mul, abs_of_pos hn]
    refine (mul_le_mul_of_nonneg_left e2 hn.le).trans ?_
    push_cast at m2
    have m3 : (n + 1 : ℝ) * (I0 - I1) = sbk / (n + 2) := by
      rw [eq_div_iff (by positivity)]
      linear_combination (n + 2 : ℝ) * m1 - (n + 1 : ℝ) * m2
    have m4 : sbk / (n + 2) ≤ sbk * (d * d) := by
      rw [hdd, mul_one_div]
      exact div_le_div_of_nonneg_left sbk_pos.le hn (by linarith)
    have e3 : (n + 1 : ℝ) * (c / 2 * (d * I0 + 4 / d * (I0 - I1))) =
        c / 2 * (d * sbk + 4 / d * (sbk / (n + 2))) := by
      rw [← m3, ← m1]; ring
    rw [e3]
    calc _ ≤ c / 2 * (d * sbk + 4 / d * (sbk * (d * d))) := by gcongr
      _ = _ := by field_simp; ring
  refine squeeze_zero_norm hb ?_
  have h1 : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [Real.sqrt_zero] at this
  simpa using h1.const_mul (c * (5 / 2) * sbk)

/-- Sobolev inequality on `S²`. -/
theorem sb_sup : ∃ S : ℝ, 0 ≤ S ∧ ∀ u : E3 → ℝ, ContDiff ℝ ∞ u → ∀ x : S2,
    |u x| ≤ S * (1 + en u + en (Lp u)) := by
  have hsum : Summable fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (by norm_num))
  set T := ∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun k => by positivity
  have hk := sbk_pos
  refine ⟨(1 + sbk) * (1 + T) / sbk, by positivity, fun u hu x => ?_⟩
  have e0 := en_nonneg u
  have e1 := en_nonneg (Lp u)
  have h0 : |sbD x u 0| ≤ sbk + en u := by
    have h := sb_abs_int (continuous_const (y := (1 : ℝ))) hu.continuous one_pos
    simp only [one_pow, one_mul, div_one] at h
    have : sbD x u 0 = ∫ y : S2, u y ∂(volume : Measure E3).toSphere := by simp [sbD]
    rw [this]
    exact h.trans (by change (sbk + en u) / 2 ≤ _; linarith)
  have hn : ∀ n, |sbD x u n| ≤ sbk + en u + (sbk + en (Lp u)) * T := by
    intro n
    have h1 : sbD x u n = sbD x u 0 - ∑ k ∈ Finset.range n, (sbD x u k - sbD x u (k + 1)) := by
      rw [Finset.sum_range_sub']; ring
    have h2 : |∑ k ∈ Finset.range n, (sbD x u k - sbD x u (k + 1))| ≤ (sbk + en (Lp u)) * T := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => sb_D_step x hu k).trans ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun k _ => by positivity) (by positivity)
    rw [h1]
    exact (abs_sub _ _).trans (add_le_add h0 h2)
  have h3 := le_of_tendsto' (sb_D_lim x hu).abs hn
  rw [abs_mul, abs_of_pos hk] at h3
  rw [div_mul_eq_mul_div, le_div_iff₀ hk, mul_comm]
  refine h3.trans ?_
  have : 0 ≤ T * en u := by positivity
  have : 0 ≤ sbk * en u := by positivity
  have : 0 ≤ sbk * en (Lp u) := by positivity
  have : 0 ≤ sbk * T * en (Lp u) := by positivity
  have : 0 ≤ sbk * T * en u := by positivity
  nlinarith

end SobolevKernel

/-- Uniform bounds for all rotation derivatives of order at most two in terms of the `H⁴` norm. -/
theorem sb_bounds (M : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ u : E3 → ℝ, ContDiff ℝ ∞ u →
    sphereH4NormSq (fun q : S2 => u q) ≤ M → ∀ x : S2,
      |u x| ≤ K ∧ (∀ a, |Xa a u x| ≤ K) ∧ ∀ a b, |Xa a (Xa b u) x| ≤ K := by
  obtain ⟨S, hS, h⟩ := sb_sup
  refine ⟨S * (1 + |M| + |M|), by positivity, fun u hu hM x => ?_⟩
  have hM' := hM.trans (le_abs_self M)
  obtain ⟨b0, b1, b2, -, -⟩ := en_le_h4 hu
  have hL := Lp_contDiff hu
  have h4 := h4_eq hu
  have n0 := en_nonneg u
  have n1 := en_nonneg (Lp u)
  have n2 := en_nonneg (Lp (Lp u))
  have fin : ∀ v, ContDiff ℝ ∞ v → en v ≤ |M| → en (Lp v) ≤ |M| → |v x| ≤ S * (1 + |M| + |M|) :=
    fun v hv h1 h2 => (h v hv x).trans (mul_le_mul_of_nonneg_left (by linarith) hS)
  refine ⟨fin u hu (by linarith) (by linarith), fun a => fin _ (Xa_contDiff hu a) ((b1 a).trans hM') ?_,
    fun a b => fin _ (Xa_contDiff (Xa_contDiff hu b) a) ((b2 a b).trans hM') ?_⟩
  · rw [← Xa_Lp hu a]
    exact (en_one hL a).trans (by linarith)
  · rw [← Xa_Lp (Xa_contDiff hu b) a, ← Xa_Lp hu b]
    exact (en_two hL a b).trans (by linarith)

end M283568

namespace M283568
open OMA.S_mo_283568 Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold

/-! ### Step G: compactness in `C¹(S²)` -/

section SobolevCompact

/-- The rotation fields. -/
noncomputable def sbJ (a : Fin 3) : E3 →L[ℝ] E3 := ![Jrot 0 1, Jrot 0 2, Jrot 1 2] a

lemma sb_Xa (a : Fin 3) (u : E3 → ℝ) (x : E3) : Xa a u x = fderiv ℝ u x (sbJ a x) := by
  fin_cases a <;> rfl

/-- The derivative at `z` of a degree-zero homogeneous function with rotation derivatives `v`. -/
noncomputable def sbG (v : Fin 3 → ℝ) (z : E3) : E3 →L[ℝ] ℝ :=
  ∑ a, ((‖z‖ ^ 2)⁻¹ * v a) • innerSL ℝ (sbJ a z)

lemma sb_G_apply (v : Fin 3 → ℝ) (z w : E3) :
    sbG v z w = ∑ a, ((‖z‖ ^ 2)⁻¹ * v a) * inner ℝ (sbJ a z) w := by simp [sbG]

lemma sb_J_norm (a : Fin 3) (z : E3) : ‖sbJ a z‖ ≤ 2 * ‖z‖ := by
  have h : ∀ i j : Fin 3, ‖Jrot i j z‖ ≤ 2 * ‖z‖ := fun i j => by
    have hn : ∀ k, ‖basisVec3 k‖ = 1 := fun k => by simp [basisVec3]
    rw [Jrot_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, hn, hn]
    linarith [PiLp.norm_apply_le z i, PiLp.norm_apply_le z j]
  fin_cases a
  · exact h 0 1
  · exact h 0 2
  · exact h 1 2

lemma sb_G_norm {v : Fin 3 → ℝ} {z : E3} (hz : z ≠ 0) {e : ℝ} (he : ∀ a, |v a| ≤ e) :
    ‖sbG v z‖ ≤ 6 * e / ‖z‖ := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h : ∀ a ∈ Finset.univ, ‖((‖z‖ ^ 2)⁻¹ * v a) • innerSL ℝ (sbJ a z)‖ ≤ 2 * e / ‖z‖ := fun a _ => by
    rw [norm_smul, innerSL_apply_norm, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    calc _ ≤ (‖z‖ ^ 2)⁻¹ * e * (2 * ‖z‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (he a) (by positivity)) (sb_J_norm a z) (norm_nonneg _)
            (mul_nonneg (by positivity) ((abs_nonneg _).trans (he a)))
      _ = _ := by field_simp
  refine (norm_sum_le_of_le _ h).trans (le_of_eq ?_)
  simp; ring

lemma sb_G_sub (v w : Fin 3 → ℝ) (z : E3) : sbG v z - sbG w z = sbG (fun a => v a - w a) z := by
  ext w
  rw [sub_apply, sb_G_apply, sb_G_apply, sb_G_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Derivative of the degree-zero homogeneous extension. -/
lemma sb_fd {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) {z : E3} (hz : z ≠ 0) :
    HasFDerivAt (fun z : E3 => u (‖z‖⁻¹ • z)) (sbG (fun a => Xa a u (‖z‖⁻¹ • z)) z) z := by
  have hr : ContDiffAt ℝ 1 (fun z : E3 => ‖z‖⁻¹ • z) z :=
    ((contDiffAt_id.norm ℝ hz).inv (norm_ne_zero_iff.2 hz)).smul contDiffAt_id
  have hd : HasFDerivAt (fun z : E3 => u (‖z‖⁻¹ • z)) (fderiv ℝ (fun z : E3 => u (‖z‖⁻¹ • z)) z) z :=
    ((((hu.of_le le_infty1).contDiffAt).comp z hr).differentiableAt (by norm_num)).hasFDerivAt
  set D := fderiv ℝ (fun z : E3 => u (‖z‖⁻¹ • z)) z with hD
  have hE : D z = 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s • z) z 1 := by simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
    have h2 : HasFDerivAt (fun z : E3 => u (‖z‖⁻¹ • z)) D ((1 : ℝ) • z) := by rw [one_smul]; exact hd
    have h3 := h2.comp_hasDerivAt (1 : ℝ) h1
    refine h3.unique ((hasDerivAt_const (1 : ℝ) (u (‖z‖⁻¹ • z))).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with s hs
    change u (‖s • z‖⁻¹ • s • z) = _
    rw [norm_smul, Real.norm_of_nonneg hs.le, mul_inv, smul_smul, mul_assoc, mul_comm ‖z‖⁻¹ s, ← mul_assoc,
      inv_mul_cancel₀ hs.ne', one_mul]
  have hJ : ∀ a, D (sbJ a z) = Xa a u (‖z‖⁻¹ • z) := fun a => by
    fin_cases a
    · exact Xr_pi hu (by decide) hz
    · exact Xr_pi hu (by decide) hz
    · exact Xr_pi hu (by decide) hz
  have hz2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  convert hd using 1
  ext w
  rw [sb_G_apply]
  have h1 : ‖z‖ ^ 2 • w = (∑ a, (inner ℝ (sbJ a z) w : ℝ) • sbJ a z) + (inner ℝ z w : ℝ) • z := by
    rw [← real_inner_self_eq_norm_sq]
    ext k
    rw [Fin.sum_univ_three]
    change (inner ℝ z z : ℝ) * w k = _
    simp only [sbJ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, in3]
    fin_cases k <;> simp [Jrot_coord] <;> ring
  have h2 := congrArg D h1
  rw [map_add, map_smul, map_smul, hE, smul_zero, add_zero, map_sum] at h2
  simp only [map_smul, hJ, smul_eq_mul] at h2
  rw [← mul_right_inj' hz2, h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by field_simp

lemma sb_G_J {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (p : S2) (b : Fin 3) :
    sbG (fun a => Xa a u p) p (sbJ b p) = Xa b u p := by
  have h := sb_fd hu (s2_ne p)
  have hp : ‖(p : E3)‖⁻¹ • (p : E3) = p := by rw [s2_norm, inv_one, one_smul]
  rw [hp] at h
  have h2 : ∀ i j : Fin 3, i ≠ j → sbG (fun a => Xa a u p) p (Jrot i j p) = Xr i j u p := fun i j hij => by
    have := Xr_pi hu hij (s2_ne p)
    unfold Xr at this ⊢
    rw [h.fderiv, hp] at this
    exact this
  fin_cases b
  · exact h2 0 1 (by decide)
  · exact h2 0 2 (by decide)
  · exact h2 1 2 (by decide)

lemma sb_lip {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) {K : ℝ} (hK : ∀ a (x : S2), |Xa a u x| ≤ K) (x y : S2)
    (hxy : ‖(y : E3) - x‖ < 1 / 2) : |u y - u x| ≤ 12 * K * ‖(y : E3) - x‖ := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 x)
  have hb : ∀ z ∈ ball (x : E3) (1 / 2), 1 / 2 < ‖z‖ := fun z hz => by
    have h1 := norm_sub_norm_le (x : E3) z
    rw [s2_norm, norm_sub_rev] at h1
    rw [mem_ball_iff_norm] at hz
    linarith
  have h := (convex_ball (x : E3) (1 / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z : E3 => u (‖z‖⁻¹ • z)) (f' := fun z => sbG (fun a => Xa a u (‖z‖⁻¹ • z)) z) (C := 12 * K)
    (x := (x : E3)) (y := (y : E3)) (fun z hz => (sb_fd hu (norm_pos_iff.1 (by linarith [hb z hz]))).hasFDerivWithinAt)
    (fun z hz => by
      have h0 := hb z hz
      have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
      refine (sb_G_norm hz0 (e := K) fun a => hK a (nrm z hz0)).trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith) (by simp) (by rwa [mem_ball_iff_norm])
  simp only [s2_norm, inv_one, one_smul] at h
  exact h

lemma sb_ext_cont {f : S2 → ℝ} (hf : Continuous f) {y : E3} (hy : y ≠ 0) :
    ContinuousAt (radialExtend f) y :=
  (radialExtend_contDiffAt (n := 0) (fun p => contDiff_zero.2
    (hf.comp (ch_symm_smooth p).continuous)) hy).continuousAt

/-- Limits of `C¹` converging sequences are `C¹`. -/
lemma sb_limit {u : ℕ → E3 → ℝ} (hu : ∀ n, ContDiff ℝ ∞ (u n)) {f : S2 → ℝ} {g : Fin 3 → S2 → ℝ}
    (hg : ∀ a, Continuous (g a)) (h0 : TendstoUniformly (fun n (p : S2) => u n p) f atTop)
    (h1 : ∀ a, TendstoUniformly (fun n (p : S2) => Xa a (u n) p) (g a) atTop) :
    (∀ y : E3, y ≠ 0 → ContDiffAt ℝ 1 (radialExtend f) y) ∧ ∀ a (p : S2), Xa a (radialExtend f) p = g a p := by
  let G : E3 → E3 →L[ℝ] ℝ := fun z => sbG (fun a => radialExtend (g a) z) z
  have hder : ∀ y : E3, y ≠ 0 → HasFDerivAt (radialExtend f) (G y) y := by
    intro y hy
    have hy' := norm_pos_iff.2 hy
    have hz : ∀ z ∈ {z : E3 | ‖y‖ / 2 < ‖z‖}, z ≠ 0 := fun z hz =>
      norm_pos_iff.1 (lt_trans (half_pos hy') hz)
    refine hasFDerivAt_of_tendstoUniformlyOn (l := atTop) (s := {z : E3 | ‖y‖ / 2 < ‖z‖})
      (f := fun n z => u n (‖z‖⁻¹ • z)) (f' := fun n z => sbG (fun a => Xa a (u n) (‖z‖⁻¹ • z)) z)
      (isOpen_lt continuous_const continuous_norm) ?_ (fun n z h => sb_fd (hu n) (hz z h)) (fun z h => ?_)
      (half_lt_self hy' : ‖y‖ / 2 < ‖y‖)
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have he : 0 < ε * ‖y‖ / 24 := by positivity
      have h2 := fun a => Metric.tendstoUniformly_iff.1 (h1 a) _ he
      filter_upwards [h2 0, h2 1, h2 2] with n e0 e1 e2 z h
      have hz0 := hz z h
      have hb : ∀ a, |radialExtend (g a) z - Xa a (u n) (‖z‖⁻¹ • z)| ≤ ε * ‖y‖ / 24 := fun a => by
        rw [radialExtend_ne _ hz0]
        fin_cases a
        · exact (e0 (nrm z hz0)).le
        · exact (e1 (nrm z hz0)).le
        · exact (e2 (nrm z hz0)).le
      rw [dist_eq_norm, sb_G_sub]
      refine (sb_G_norm hz0 hb).trans_lt ?_
      have h' : ‖y‖ / 2 < ‖z‖ := h
      rw [div_lt_iff₀ (norm_pos_iff.2 hz0)]
      nlinarith
    · rw [radialExtend_ne _ (hz z h)]
      exact h0.tendsto_at (nrm z (hz z h))
  have hcont : ∀ y : E3, y ≠ 0 → ContinuousAt G y := fun y hy => by
    have hn : ContinuousAt (fun z : E3 => (‖z‖ ^ 2)⁻¹) y :=
      (continuous_norm.pow 2).continuousAt.inv₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hy))
    exact tendsto_finsetSum _ fun a _ => (hn.mul (sb_ext_cont (hg a) hy)).smul
      ((innerSL ℝ).continuous.comp (sbJ a).continuous).continuousAt
  refine ⟨fun y hy => contDiffAt_one_iff.2 ⟨G, {z | z ≠ 0}, isOpen_ne.mem_nhds hy,
    fun z hz => (hcont z hz).continuousWithinAt, fun z hz => hder z hz⟩, fun a p => ?_⟩
  rw [sb_Xa, (hder p (s2_ne p)).fderiv]
  refine tendsto_nhds_unique (f := fun n => Xa a (u n) p) (l := atTop) ?_ ((h1 a).tendsto_at p)
  have h2 : ∀ n, Xa a (u n) p = sbG (fun a => Xa a (u n) p) p (sbJ a p) := fun n => (sb_G_J (hu n) p a).symm
  simp only [h2]
  simp only [G, sb_G_apply, radialExtend_coe]
  exact tendsto_finsetSum _ fun b _ => (((h1 b).tendsto_at p).const_mul _).mul_const _

/-- Rellich / Sobolev compactness: bounded `H⁴` norms give `C¹` convergent subsequences. -/
theorem sobolev_compact {ι : Type} [Fintype ι] {u : ι → ℕ → E3 → ℝ} (hu : ∀ i n, ContDiff ℝ ∞ (u i n))
    {M : ℝ} (hM : ∀ i n, sphereH4NormSq (fun q : S2 => u i n q) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U : ι → E3 → ℝ, (∀ i (y : E3), y ≠ 0 → ContDiffAt ℝ 1 (U i) y) ∧
      (∀ i, TendstoUniformly (fun n (p : S2) => u i (φ n) p) (fun p : S2 => U i p) atTop) ∧
      (∀ i a, TendstoUniformly (fun n (p : S2) => Xa a (u i (φ n)) p) (fun p : S2 => Xa a (U i) p) atTop) := by
  obtain ⟨K, hK0, hK⟩ := sb_bounds M
  let g : ℕ → ι × Option (Fin 3) → E3 → ℝ := fun n c => c.2.elim (u c.1 n) fun a => Xa a (u c.1 n)
  have hg : ∀ n c, ContDiff ℝ ∞ (g n c) := by
    rintro n ⟨i, _ | a⟩
    · exact hu i n
    · exact Xa_contDiff (hu i n) a
  have hb : ∀ n c (x : S2), |g n c x| ≤ K := by
    rintro n ⟨i, _ | a⟩ x
    · exact (hK _ (hu i n) (hM i n) x).1
    · exact (hK _ (hu i n) (hM i n) x).2.1 a
  have hb1 : ∀ n c b (x : S2), |Xa b (g n c) x| ≤ K := by
    rintro n ⟨i, _ | a⟩ b x
    · exact (hK _ (hu i n) (hM i n) x).2.1 b
    · exact (hK _ (hu i n) (hM i n) x).2.2 b a
  let f : ℕ → BoundedContinuousFunction S2 (ι × Option (Fin 3) → ℝ) := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun p c => g n c p,
      continuous_pi fun c => (hg n c).continuous.comp continuous_subtype_val⟩
  have hf : ∀ n p c, f n p c = g n c p := fun _ _ _ => rfl
  have hcomp := BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ι × Option (Fin 3) → ℝ) K)
    (isCompact_closedBall _ _) (Set.range f) (by
      rintro _ p ⟨n, rfl⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hK0]
      exact fun c => hb n c p) (by
      intro p
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      refine ⟨min (1 / 2) (ε / (12 * K + 1)), by positivity, ?_⟩
      rintro q hq ⟨_, n, rfl⟩
      have hq1 : ‖(q : E3) - p‖ < min (1 / 2) (ε / (12 * K + 1)) := by rwa [← dist_eq_norm]
      have hq2 := (lt_div_iff₀ (by positivity)).1 (hq1.trans_le (min_le_right _ _))
      rw [dist_comm, dist_eq_norm, pi_norm_lt_iff hε]
      intro c
      have h := sb_lip (hg n c) (fun a x => hb1 n c a x) p q (hq1.trans_le (min_le_left _ _))
      refine lt_of_le_of_lt h ?_
      nlinarith [norm_nonneg ((q : E3) - p)])
  obtain ⟨F, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := f) fun n => subset_closure (Set.mem_range_self n)
  have hlim' := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hlim
  have hc : ∀ c, TendstoUniformly (fun n (p : S2) => g (φ n) c p) (fun p => F p c) atTop := fun c =>
    (Pi.uniformContinuous_proj _ c).comp_tendstoUniformly hlim'
  have key := fun i => sb_limit (u := fun n => u i (φ n)) (f := fun p => F p (i, none))
    (g := fun a p => F p (i, some a)) (fun n => hu i (φ n)) (fun a => (continuous_apply _).comp F.continuous)
    (hc (i, none)) fun a => hc (i, some a)
  refine ⟨φ, hφ, fun i => radialExtend fun p => F p (i, none), fun i => (key i).1, fun i => ?_, fun i a => ?_⟩
  · simp only [radialExtend_coe]; exact hc (i, none)
  · simp only [(key i).2]; exact hc (i, some a)

end SobolevCompact
end M283568

namespace M283568
open OMA.S_mo_283568 Filter Topology Metric MeasureTheory
open scoped ContDiff

/-! ### Step G: the zonal kernel `((1 + ⟨x, y⟩) / 2) ^ n` -/

section Zonal

/-- The zonal kernel. -/
noncomputable def zkK (n : ℕ) (x y : E3) : ℝ := ((1 + (inner ℝ x y : ℝ)) / 2) ^ n

/-- Unnormalised zonal average. -/
noncomputable def zkZ (n : ℕ) (v : E3 → ℝ) (x : E3) : ℝ :=
  ∫ y : S2, zkK n x y * v y ∂(volume : Measure E3).toSphere

lemma zk_coord (k : Fin 3) : ContDiff ℝ ∞ fun x : E3 => x k :=
  (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff

lemma zkK_contDiff (n : ℕ) (x : E3) : ContDiff ℝ ∞ (zkK n x) :=
  ((contDiff_const.add (innerSL ℝ x).contDiff).div_const 2).pow n

lemma zk_lin {g0 g1 g2 g3 : E3 → ℝ} (h0 : Continuous g0) (h1 : Continuous g1) (h2 : Continuous g2)
    (h3 : Continuous g3) (c0 c1 c2 c3 : ℝ) :
    ∫ y : S2, (c0 * g0 y + (c1 * g1 y + (c2 * g2 y + c3 * g3 y))) ∂(volume : Measure E3).toSphere =
      c0 * ∫ y : S2, g0 y ∂(volume : Measure E3).toSphere + (c1 * ∫ y : S2, g1 y ∂(volume : Measure E3).toSphere
        + (c2 * ∫ y : S2, g2 y ∂(volume : Measure E3).toSphere +
          c3 * ∫ y : S2, g3 y ∂(volume : Measure E3).toSphere)) := by
  have i0 := (int_cont h0).const_mul c0
  have i1 := (int_cont h1).const_mul c1
  have i2 := (int_cont h2).const_mul c2
  have i3 := (int_cont h3).const_mul c3
  rw [integral_add (f := fun y : S2 => c0 * g0 y)
      (g := fun y : S2 => c1 * g1 y + (c2 * g2 y + c3 * g3 y)) i0 (i1.add (i2.add i3)),
    integral_add (f := fun y : S2 => c1 * g1 y) (g := fun y : S2 => c2 * g2 y + c3 * g3 y) i1 (i2.add i3),
    integral_add (f := fun y : S2 => c2 * g2 y) (g := fun y : S2 => c3 * g3 y) i2 i3,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

lemma zkZ_succ (n : ℕ) {v : E3 → ℝ} (hv : Continuous v) (x : E3) :
    zkZ (n + 1) v x = 1 / 2 * zkZ n v x + (x 0 / 2 * zkZ n (fun y => y 0 * v y) x +
      (x 1 / 2 * zkZ n (fun y => y 1 * v y) x + x 2 / 2 * zkZ n (fun y => y 2 * v y) x)) := by
  have hK := (zkK_contDiff n x).continuous
  have hc := fun k => (zk_coord k).continuous
  unfold zkZ
  rw [← zk_lin (g0 := fun y => zkK n x y * v y) (g1 := fun y => zkK n x y * (y 0 * v y))
    (g2 := fun y => zkK n x y * (y 1 * v y)) (g3 := fun y => zkK n x y * (y 2 * v y))
    (hK.mul hv) (hK.mul ((hc 0).mul hv)) (hK.mul ((hc 1).mul hv)) (hK.mul ((hc 2).mul hv))]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [zkK, pow_succ, in3]
  ring

/-- The zonal average of a continuous function is a polynomial of degree at most `n`. -/
lemma zk_poly (n : ℕ) : ∀ {v : E3 → ℝ}, Continuous v →
    ∃ P : MvPolynomial (Fin 3) ℝ, P.totalDegree ≤ n ∧ ev P = zkZ n v := by
  induction n with
  | zero =>
    intro v _
    refine ⟨MvPolynomial.C (∫ y : S2, v y ∂(volume : Measure E3).toSphere), by simp, funext fun x => ?_⟩
    simp [ev, zkZ, zkK]
  | succ n ih =>
    intro v hv
    have hc := fun k => (zk_coord k).continuous
    obtain ⟨P, hP, eP⟩ := ih hv
    choose Q hQ eQ using fun k => ih ((hc k).mul hv)
    have hX : ∀ k : Fin 3, (MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.X k * Q k)).totalDegree ≤ n + 1 := by
      intro k
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X]
      have := hQ k
      omega
    refine ⟨MvPolynomial.C (1 / 2) * P + (MvPolynomial.C (1 / 2) * (MvPolynomial.X 0 * Q 0) +
      (MvPolynomial.C (1 / 2) * (MvPolynomial.X 1 * Q 1) + MvPolynomial.C (1 / 2) * (MvPolynomial.X 2 * Q 2))),
      ?_, funext fun x => ?_⟩
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ((MvPolynomial.totalDegree_add _ _).trans
        (max_le (hX 0) ((MvPolynomial.totalDegree_add _ _).trans (max_le (hX 1) (hX 2))))))
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      omega
    · rw [zkZ_succ n hv, ← eP]
      have e : ∀ k, zkZ n (fun y => y k * v y) x = ev (Q k) x := fun k => (congrFun (eQ k) x).symm
      rw [e, e, e]
      simp [ev]
      ring

lemma zkZ_contDiff (n : ℕ) {v : E3 → ℝ} (hv : Continuous v) : ContDiff ℝ ∞ (zkZ n v) := by
  obtain ⟨P, -, h⟩ := zk_poly n hv
  rw [← h]; exact ev_contDiff P

lemma zk_Xa (a : Fin 3) : ∃ i j : Fin 3, i ≠ j ∧ ∀ u, Xa a u = Xr i j u := by
  fin_cases a
  · exact ⟨0, 1, by decide, fun _ => rfl⟩
  · exact ⟨0, 2, by decide, fun _ => rfl⟩
  · exact ⟨1, 2, by decide, fun _ => rfl⟩

lemma zk_Xmul {u v : E3 → ℝ} {x : E3} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (i j : Fin 3) : Xr i j (fun y => u y * v y) x = u x * Xr i j v x + Xr i j u x * v x := by
  unfold Xr
  rw [fderiv_fun_mul hu hv]
  simp; ring

lemma zk_Xadd {u v : E3 → ℝ} {x : E3} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (i j : Fin 3) : Xr i j (fun y => u y + v y) x = Xr i j u x + Xr i j v x := by
  unfold Xr
  rw [fderiv_fun_add hu hv]
  simp

lemma zk_Xconst (c : ℝ) (i j : Fin 3) (x : E3) : Xr i j (fun _ => c) x = 0 := by
  unfold Xr; simp

lemma zk_Xcoord (i j k : Fin 3) (x : E3) : Xr i j (fun y : E3 => y k) x = Jrot i j x k := by
  unfold Xr
  rw [show (fun y : E3 => y k) = (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) from rfl, ContinuousLinearMap.fderiv]
  rfl

lemma zkZ_add (n : ℕ) {v w : E3 → ℝ} (hv : Continuous v) (hw : Continuous w) (x : E3) :
    zkZ n (fun y => v y + w y) x = zkZ n v x + zkZ n w x := by
  have hK := (zkK_contDiff n x).continuous
  unfold zkZ
  rw [← integral_add (f := fun y : S2 => zkK n x y * v y) (g := fun y : S2 => zkK n x y * w y)
    (int_cont (hK.mul hv)) (int_cont (hK.mul hw))]
  simp only [mul_add]

lemma zk_alg {i j : Fin 3} (hij : i ≠ j) (x Z : Fin 3 → ℝ) :
    x 0 / 2 * ((if (0 : Fin 3) = j then Z i else 0) - (if (0 : Fin 3) = i then Z j else 0)) +
      (x i * (if (0 : Fin 3) = j then 1 else 0) - x j * (if (0 : Fin 3) = i then 1 else 0)) / 2 * Z 0 +
    (x 1 / 2 * ((if (1 : Fin 3) = j then Z i else 0) - (if (1 : Fin 3) = i then Z j else 0)) +
      (x i * (if (1 : Fin 3) = j then 1 else 0) - x j * (if (1 : Fin 3) = i then 1 else 0)) / 2 * Z 1) +
    (x 2 / 2 * ((if (2 : Fin 3) = j then Z i else 0) - (if (2 : Fin 3) = i then Z j else 0)) +
      (x i * (if (2 : Fin 3) = j then 1 else 0) - x j * (if (2 : Fin 3) = i then 1 else 0)) / 2 * Z 2) = 0 := by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> ring

/-- Zonal averages commute with rotation derivatives. -/
lemma zk_comm (n : ℕ) {i j : Fin 3} (hij : i ≠ j) : ∀ {v : E3 → ℝ}, ContDiff ℝ ∞ v → ∀ x,
    Xr i j (zkZ n v) x = zkZ n (Xr i j v) x := by
  induction n with
  | zero =>
    intro v hv x
    have h1 : zkZ 0 v = fun _ => ∫ y : S2, v y ∂(volume : Measure E3).toSphere := by
      funext x; simp [zkZ, zkK]
    have h2 := Xr_parts (u := fun _ => (1 : ℝ)) contDiff_const hv hij
    simp only [zk_Xconst, mul_zero, integral_zero, neg_zero] at h2
    rw [h1, zk_Xconst]
    simpa [zkZ, zkK] using h2.symm
  | succ n ih =>
    intro v hv x
    have hd : ∀ {w : E3 → ℝ}, ContDiff ℝ ∞ w → DifferentiableAt ℝ w x := fun h =>
      h.differentiable (by simp) x
    have hXv := Xr_contDiff hv i j
    have hkv := fun k : Fin 3 => (zk_coord k).mul hv
    have hZ := fun k : Fin 3 => zkZ_contDiff n (hkv k).continuous
    have hZ0 := zkZ_contDiff n hv.continuous
    have hx := fun k : Fin 3 => (zk_coord k).div_const 2
    have e0 : ∀ k : Fin 3, Xr i j (fun x : E3 => x k / 2) x = Jrot i j x k / 2 := fun k => by
      have := zk_Xmul (u := fun _ => (1 / 2 : ℝ)) (x := x) (differentiableAt_const _) (hd (zk_coord k)) i j
      rw [zk_Xconst, zk_Xcoord] at this
      rw [show (fun x : E3 => x k / 2) = fun x : E3 => 1 / 2 * x k from funext fun x => by ring, this]
      ring
    -- derivative of `yₖ v`
    have e1 : ∀ k : Fin 3, zkZ n (Xr i j (fun y => y k * v y)) x =
        zkZ n (fun y => y k * Xr i j v y) x + zkZ n (fun y => Jrot i j y k * v y) x := fun k => by
      rw [← zkZ_add n (v := fun y => y k * Xr i j v y) (w := fun y => Jrot i j y k * v y)
        ((zk_coord k).mul hXv).continuous
        (((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).comp (Jrot i j)).continuous.mul hv.continuous)]
      congr 1
      funext y
      rw [zk_Xmul ((zk_coord k).differentiable (by simp) y) (hv.differentiable (by simp) y), zk_Xcoord]
    have e2 : ∀ k : Fin 3, Xr i j (fun x => x k / 2 * zkZ n (fun y => y k * v y) x) x =
        x k / 2 * (zkZ n (fun y => y k * Xr i j v y) x + zkZ n (fun y => Jrot i j y k * v y) x) +
          Jrot i j x k / 2 * zkZ n (fun y => y k * v y) x := fun k => by
      rw [zk_Xmul (hd (hx k)) (hd (hZ k)), e0, ih (hkv k), e1]
    have e3 : ∀ k : Fin 3, zkZ n (fun y => Jrot i j y k * v y) x =
        (if k = j then zkZ n (fun y => y i * v y) x else 0) -
          (if k = i then zkZ n (fun y => y j * v y) x else 0) := fun k => by
      by_cases h1 : k = j
      · have h2 : k ≠ i := fun h => hij (h.symm.trans h1)
        rw [if_pos h1, if_neg h2, sub_zero]
        congr 1; funext y; rw [Jrot_coord]; simp [h1, hij.symm]
      · by_cases h2 : k = i
        · rw [if_neg h1, if_pos h2, zero_sub]
          have : (fun y => Jrot i j y k * v y) = fun y => -(y j * v y) := by
            funext y; rw [Jrot_coord]; simp [h2, hij]
          rw [this]
          unfold zkZ
          rw [← integral_neg]
          simp only [mul_neg]
        · rw [if_neg h1, if_neg h2]
          have : (fun y => Jrot i j y k * v y) = fun y => 0 := by
            funext y; rw [Jrot_coord]; simp [h1, h2]
          rw [this]
          simp [zkZ]
    have hfun : zkZ (n + 1) v = fun x => 1 / 2 * zkZ n v x + (x 0 / 2 * zkZ n (fun y => y 0 * v y) x +
      (x 1 / 2 * zkZ n (fun y => y 1 * v y) x + x 2 / 2 * zkZ n (fun y => y 2 * v y) x)) :=
      funext (zkZ_succ n hv.continuous)
    have m := fun k => (hx k).mul (hZ k)
    rw [hfun, zk_Xadd (hd (contDiff_const.mul hZ0)) (hd ((m 0).add ((m 1).add (m 2)))),
      zk_Xadd (hd (m 0)) (hd ((m 1).add (m 2))), zk_Xadd (hd (m 1)) (hd (m 2)), e2, e2, e2,
      zk_Xmul (differentiableAt_const _) (hd hZ0), zk_Xconst, ih hv, zkZ_succ n hXv.continuous]
    rw [e3, e3, e3]
    simp only [Jrot_coord]
    have := zk_alg hij (fun k => x k) (fun k => zkZ n (fun y => y k * v y) x)
    simp only at this
    linear_combination this

end Zonal
end M283568

namespace M283568
open OMA.S_mo_283568 Filter Topology Metric MeasureTheory
open scoped ContDiff

section ZonalRate

/-- Total mass of the round sphere measure. -/
noncomputable def zkO : ℝ := ∫ _ : S2, (1 : ℝ) ∂(volume : Measure E3).toSphere

lemma zkO_pos : 0 < zkO := by
  refine lt_of_le_of_ne (integral_nonneg fun _ => zero_le_one) fun h => ?_
  exact one_ne_zero (zero_of_int (W := fun _ => (1 : ℝ)) continuous_const (fun _ => zero_le_one) h.symm
    ⟨basisVec3 0, by simp [basisVec3]⟩)

lemma zk_base (x y : S2) : 0 ≤ (1 + (inner ℝ (x : E3) y : ℝ)) / 2 ∧ (1 + (inner ℝ (x : E3) y : ℝ)) / 2 ≤ 1 := by
  have h := abs_le.1 (abs_real_inner_le_norm (x : E3) y)
  rw [s2_norm, s2_norm] at h
  constructor <;> linarith [h.1, h.2]

lemma zkK_nonneg (n : ℕ) (x y : S2) : 0 ≤ zkK n x y := pow_nonneg (zk_base x y).1 n

/-- Recurrence for the mass of the kernel, from two integrations by parts. -/
lemma zk_moment (n : ℕ) (x : S2) :
    ((n : ℝ) + 2) * (zkZ n (fun _ => 1) x - zkZ (n + 1) (fun _ => 1) x) = zkZ n (fun _ => 1) x := by
  have hK := fun m => zkK_contDiff m (x : E3)
  have hl : ∀ i j : Fin 3, ContDiff ℝ ∞ fun y : E3 => y i * (x : E3) j - y j * (x : E3) i := fun i j =>
    ((zk_coord i).mul contDiff_const).sub ((zk_coord j).mul contDiff_const)
  -- derivative of the kernel
  have hXK : ∀ (i j : Fin 3) (y : E3), Xr i j (zkK n x) y =
      n * zkK (n - 1) x y * ((y i * (x : E3) j - y j * (x : E3) i) / 2) := fun i j y => by
    have h1 : HasFDerivAt (fun y : E3 => (1 + (inner ℝ (x : E3) y : ℝ)) / 2)
        ((1 / 2 : ℝ) • innerSL ℝ (x : E3)) y := by
      have h0 := (((innerSL ℝ (x : E3)).hasFDerivAt (x := y)).const_add 1).const_mul (1 / 2 : ℝ)
      refine h0.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      change (1 + (inner ℝ (x : E3) z : ℝ)) / 2 = 1 / 2 * (1 + (inner ℝ (x : E3) z : ℝ))
      ring
    have h2 := (h1.pow n).fderiv
    unfold Xr
    rw [show zkK n x = fun y : E3 => ((1 + (inner ℝ (x : E3) y : ℝ)) / 2) ^ n from rfl, h2]
    have h3 : (inner ℝ (x : E3) (Jrot i j y) : ℝ) = y i * (x : E3) j - y j * (x : E3) i := by
      rw [Jrot_apply, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      simp [basisVec3, EuclideanSpace.inner_single_right]
    change (n • ((1 + (inner ℝ (x : E3) y : ℝ)) / 2) ^ (n - 1)) • ((1 / 2 : ℝ) •
      (inner ℝ (x : E3) (Jrot i j y) : ℝ)) = _
    rw [h3]
    simp only [smul_eq_mul, nsmul_eq_mul, zkK]
    ring
  have hXl : ∀ {i j : Fin 3}, i ≠ j → ∀ y : E3, Xr i j (fun y : E3 => y i * (x : E3) j - y j * (x : E3) i) y =
      -(y j * (x : E3) j) - y i * (x : E3) i := fun {i j} hij y => by
    have h1 : HasFDerivAt (fun y : E3 => y i * (x : E3) j - y j * (x : E3) i)
        ((x : E3) j • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) - (x : E3) i • (EuclideanSpace.proj j : E3 →L[ℝ] ℝ)) y :=
      ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.mul_const _).sub
        ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).hasFDerivAt.mul_const _)
    unfold Xr
    rw [h1.fderiv]
    simp [Jrot_coord, hij, hij.symm]
    ring
  -- parts
  obtain ⟨G, hG⟩ : ∃ G : Fin 3 → Fin 3 → S2 → ℝ, G = fun (i j : Fin 3) (y : S2) =>
      zkK n x y * (-(y : E3) j * (x : E3) j - (y : E3) i * (x : E3) i) +
      n * zkK (n - 1) x y * (((y : E3) i * (x : E3) j - (y : E3) j * (x : E3) i) ^ 2 / 2) := ⟨_, rfl⟩
  have hp : ∀ {i j : Fin 3}, i ≠ j → ∫ y : S2, G i j y ∂(volume : Measure E3).toSphere = 0 := fun {i j} hij => by
    have h1 := Xr_parts (contDiff_const (c := (1 : ℝ))) ((hK n).mul (hl i j)) hij
    simp only [zk_Xconst, mul_zero, integral_zero, neg_zero, one_mul] at h1
    refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans h1
    simp only [hG]
    rw [zk_Xmul ((hK n).differentiable (by simp) _) ((hl i j).differentiable (by simp) _), hXK, hXl hij]
    ring
  have hi : ∀ i j : Fin 3, Integrable (G i j) (volume : Measure E3).toSphere := fun i j => by
    rw [hG]
    exact int_cont (φ := fun y => zkK n x y * (-y j * (x : E3) j - y i * (x : E3) i) +
      n * zkK (n - 1) x y * ((y i * (x : E3) j - y j * (x : E3) i) ^ 2 / 2))
      (((hK n).continuous.mul (((zk_coord j).continuous.neg.mul continuous_const).sub
        ((zk_coord i).continuous.mul continuous_const))).add
        ((continuous_const.mul (hK (n - 1)).continuous).mul (((hl i j).continuous.pow 2).div_const 2)))
  have h0 : ∫ y : S2, (G 0 1 y + G 0 2 y + G 1 2 y) ∂(volume : Measure E3).toSphere = 0 := by
    rw [integral_add (f := fun y => G 0 1 y + G 0 2 y) ((hi 0 1).add (hi 0 2)) (hi 1 2),
      integral_add (hi 0 1) (hi 0 2), hp (by decide), hp (by decide), hp (by decide), add_zero, add_zero]
  have hxn : (x : E3) 0 * (x : E3) 0 + (x : E3) 1 * (x : E3) 1 + (x : E3) 2 * (x : E3) 2 = 1 := by
    rw [← in3, real_inner_self_eq_norm_sq, s2_norm]; norm_num
  have h2 : ∫ y : S2, (((n : ℝ) + 2) * (zkK n x y - zkK (n + 1) x y) - zkK n x y) * 2
      ∂(volume : Measure E3).toSphere = 0 := by
    refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans h0
    simp only [hG]
    have hyn : (y : E3) 0 * (y : E3) 0 + (y : E3) 1 * (y : E3) 1 + (y : E3) 2 * (y : E3) 2 = 1 := by
      rw [← in3, real_inner_self_eq_norm_sq, s2_norm]; norm_num
    have ht := in3 (x : E3) (y : E3)
    set s := (1 + (inner ℝ (x : E3) (y : E3) : ℝ)) / 2 with hs
    have hKs : ∀ m, zkK m x y = s ^ m := fun _ => rfl
    have hts : (x : E3) 0 * (y : E3) 0 + (x : E3) 1 * (y : E3) 1 + (x : E3) 2 * (y : E3) 2 = 2 * s - 1 := by
      rw [← ht, hs]; ring
    have hw : ((y : E3) 0 * (x : E3) 1 - (y : E3) 1 * (x : E3) 0) ^ 2 +
        ((y : E3) 0 * (x : E3) 2 - (y : E3) 2 * (x : E3) 0) ^ 2 +
        ((y : E3) 1 * (x : E3) 2 - (y : E3) 2 * (x : E3) 1) ^ 2 = 4 * s * (1 - s) := by
      linear_combination ((y : E3) 0 * (y : E3) 0 + (y : E3) 1 * (y : E3) 1 + (y : E3) 2 * (y : E3) 2) * hxn +
        hyn - ((x : E3) 0 * (y : E3) 0 + (x : E3) 1 * (y : E3) 1 + (x : E3) 2 * (y : E3) 2 + (2 * s - 1)) * hts
    simp only [hKs]
    have hn : (n : ℝ) * s ^ (n - 1) * s = n * s ^ n := by
      cases n with
      | zero => simp
      | succ m => rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ]
    rw [pow_succ]
    linear_combination (-2 * (1 - s)) * hn - (n : ℝ) * s ^ (n - 1) / 2 * hw + 2 * s ^ n * hts
  rw [integral_mul_const] at h2
  have h3 := (mul_eq_zero.1 h2).resolve_right two_ne_zero
  have c := fun m => int_cont (hK m).continuous
  rw [integral_sub (f := fun y : S2 => ((n : ℝ) + 2) * (zkK n x y - zkK (n + 1) x y)) (g := fun y : S2 => zkK n x y)
    (((c n).sub (c (n + 1))).const_mul _) (c n), integral_const_mul, integral_sub (c n) (c (n + 1))] at h3
  simp only [zkZ, mul_one]
  linarith

/-- Mass of the kernel. -/
lemma zk_mass (n : ℕ) (x : S2) : zkZ n (fun _ => 1) x = zkO / (n + 1) := by
  induction n with
  | zero => simp [zkZ, zkK, zkO]
  | succ n ih =>
    have h := zk_moment n x
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [ih] at h
    push_cast
    field_simp at h ⊢
    refine mul_left_cancel₀ h1.ne' ?_
    linear_combination -h

/-- Normalised zonal average. -/
noncomputable def zkT (n : ℕ) (v : E3 → ℝ) (x : E3) : ℝ := ((n : ℝ) + 1) / zkO * zkZ n v x

/-- Averages with weights: if `|v y| ≤ g y` on the sphere and `∫ K g ≤ c · mass` then `|T v| ≤ c`. -/
lemma zkT_le (n : ℕ) {v g : E3 → ℝ} (hv : Continuous v) (hg : Continuous g) (x : S2)
    (h : ∀ y : S2, |v y| ≤ g y) {c : ℝ} (hc : zkZ n g x ≤ c * (zkO / (n + 1))) : |zkT n v x| ≤ c := by
  have hO := zkO_pos
  have hK := (zkK_contDiff n x).continuous
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : |zkZ n v x| ≤ zkZ n g x := by
    refine (abs_integral_le_integral_abs).trans (integral_mono (int_cont (φ := fun y => |zkK n x y * v y|)
      (hK.mul hv).abs) (int_cont (φ := fun y => zkK n x y * g y) (hK.mul hg)) fun y => ?_)
    simp only
    rw [abs_mul, abs_of_nonneg (zkK_nonneg n x y)]
    exact mul_le_mul_of_nonneg_left (h y) (zkK_nonneg n x y)
  unfold zkT
  rw [abs_mul, abs_of_pos (div_pos h1 hO)]
  refine (mul_le_mul_of_nonneg_left (h2.trans hc) (div_pos h1 hO).le).trans (le_of_eq ?_)
  field_simp

lemma zkZ_const (n : ℕ) (c : ℝ) (x : S2) : zkZ n (fun _ => c) x = c * (zkO / (n + 1)) := by
  rw [← zk_mass n x]
  unfold zkZ
  rw [← integral_const_mul]
  congr 1; funext y; ring

lemma zkT_sup (n : ℕ) {v : E3 → ℝ} (hv : Continuous v) {c : ℝ} (h : ∀ y : S2, |v y| ≤ c) (x : S2) :
    |zkT n v x| ≤ c :=
  zkT_le n hv continuous_const x h (zkZ_const n c x).le

/-- Convergence rate for Lipschitz functions. -/
lemma zkT_rate (n : ℕ) {v : E3 → ℝ} (hv : Continuous v) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x y : S2, |v x - v y| ≤ L * ‖(x : E3) - y‖) (x : S2) :
    |zkT n v x - v x| ≤ 2 * L / Real.sqrt (n + 1) := by
  have hO := zkO_pos
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set K := Real.sqrt (n + 1) with hKdef
  have hKp : 0 < K := Real.sqrt_pos.2 h1
  have hK2 : K * K = n + 1 := Real.mul_self_sqrt h1.le
  have hKc := fun m => (zkK_contDiff m (x : E3)).continuous
  have e : zkT n v x - v x = zkT n (fun y => v y - v x) x := by
    have h2 : zkZ n (fun y => v y - v x) x = zkZ n v x - zkZ n (fun _ => v x) x := by
      unfold zkZ
      rw [← integral_sub (f := fun y : S2 => zkK n x y * v y) (g := fun y : S2 => zkK n x y * v x)
        (int_cont ((hKc n).mul hv)) (int_cont ((hKc n).mul continuous_const))]
      simp only [mul_sub]
    unfold zkT
    rw [h2, zkZ_const]
    field_simp
  rw [e]
  have hbc : Continuous fun y : E3 => L * (1 / K + K * (1 - (1 + (inner ℝ (x : E3) y : ℝ)) / 2)) :=
    continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_const.sub
      ((continuous_const.add (innerSL ℝ (x : E3)).continuous).div_const 2))))
  refine zkT_le n (hv.sub continuous_const) hbc x (fun y => ?_) ?_
  · change |v y - v x| ≤ _
    rw [abs_sub_comm]
    refine (h x y).trans (mul_le_mul_of_nonneg_left ?_ hL)
    have h3 : ‖(x : E3) - y‖ ^ 2 = 4 * (1 - (1 + (inner ℝ (x : E3) y : ℝ)) / 2) := by
      rw [norm_sub_sq_real, s2_norm, s2_norm]; ring
    set r := ‖(x : E3) - y‖
    have h4 : 1 - (1 + (inner ℝ (x : E3) y : ℝ)) / 2 = r ^ 2 / 4 := by linarith
    rw [h4]
    have h5 : 1 / K + K * (r ^ 2 / 4) - r = (1 - K * r / 2) ^ 2 / K := by field_simp; ring
    have h6 : 0 ≤ (1 - K * r / 2) ^ 2 / K := by positivity
    linarith
  · have h3 : zkZ n (fun y : E3 => L * (1 / K + K * (1 - (1 + (inner ℝ (x : E3) y : ℝ)) / 2))) x =
        L * (1 / K * zkZ n (fun _ => 1) x + K * (zkZ n (fun _ => 1) x - zkZ (n + 1) (fun _ => 1) x)) := by
      have c := fun m => int_cont (hKc m)
      unfold zkZ
      simp only [mul_one]
      rw [← integral_sub (c n) (c (n + 1)), ← integral_const_mul, ← integral_const_mul,
        ← integral_add (f := fun y : S2 => 1 / K * zkK n x y)
          (g := fun y : S2 => K * (zkK n x y - zkK (n + 1) x y)) ((c n).const_mul _)
          (((c n).sub (c (n + 1))).const_mul _), ← integral_const_mul]
      congr 1; funext y
      simp only [zkK, pow_succ]; ring
    rw [h3, zk_mass, zk_mass, show 2 * L / K = L * (2 / K) by ring, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hL
    push_cast
    rw [← hK2]
    have h5 : 2 / K * (zkO / (K * K)) - (1 / K * (zkO / (K * K)) + K * (zkO / (K * K) - zkO / (K * K + 1))) =
        zkO / (K * (K * K) * (K * K + 1)) := by field_simp; ring
    have h6 : 0 ≤ zkO / (K * (K * K) * (K * K + 1)) := by positivity
    linarith

lemma zkT_X (n : ℕ) {v : E3 → ℝ} (hv : ContDiff ℝ ∞ v) (a : Fin 3) : Xa a (zkT n v) = zkT n (Xa a v) := by
  obtain ⟨i, j, hij, h⟩ := zk_Xa a
  funext x
  rw [h, h]
  unfold zkT
  rw [zk_Xmul (differentiableAt_const _) ((zkZ_contDiff n hv.continuous).differentiable (by simp) x),
    zk_Xconst, zk_comm n hij hv]
  ring

lemma zkT_contDiff (n : ℕ) {v : E3 → ℝ} (hv : Continuous v) : ContDiff ℝ ∞ (zkT n v) :=
  contDiff_const.mul (zkZ_contDiff n hv)

lemma zkT_poly (n : ℕ) {v : E3 → ℝ} (hv : Continuous v) :
    ∃ P : MvPolynomial (Fin 3) ℝ, P.totalDegree ≤ n ∧ ev P = zkT n v := by
  obtain ⟨P, hP, h⟩ := zk_poly n hv
  refine ⟨MvPolynomial.C (((n : ℝ) + 1) / zkO) * P, (MvPolynomial.totalDegree_mul _ _).trans (by
    rw [MvPolynomial.totalDegree_C, zero_add]; exact hP), funext fun x => ?_⟩
  unfold zkT
  rw [← h]
  simp [ev]

/-- Smooth functions are Lipschitz and bounded on the sphere. -/
lemma zk_lip {v : E3 → ℝ} (hv : ContDiff ℝ ∞ v) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ x y : S2, |v x - v y| ≤ L * ‖(x : E3) - y‖) ∧ ∀ x : S2, |v x| ≤ L := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : E3) 1).exists_bound_of_continuousOn
    (hv.continuous_fderiv (by simp)).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) 1).exists_bound_of_continuousOn hv.continuous.continuousOn
  have hm : ∀ x : S2, (x : E3) ∈ closedBall (0 : E3) 1 := fun x => by
    rw [mem_closedBall_zero_iff, s2_norm]
  refine ⟨max (max L M) 0, le_max_right _ _, fun x y => ?_, fun x =>
    (hM _ (hm x)).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  exact (convex_closedBall (0 : E3) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hv.differentiable (by simp) z)
    (fun z hz => (hL z hz).trans ((le_max_left _ _).trans (le_max_left _ _))) (hm y) (hm x)

end ZonalRate
end M283568

namespace M283568
open OMA.S_mo_283568 Filter Topology Metric MeasureTheory
open scoped ContDiff

section ZonalBounds

/-- All rotation derivatives of order at most `k` are bounded on `S²`, uniformly in the index. -/
def zkBd : ℕ → (ℕ → E3 → ℝ) → Prop
  | 0, U => ∃ C : ℝ, ∀ n (p : S2), |U n p| ≤ C
  | k + 1, U => (∃ C : ℝ, ∀ n (p : S2), |U n p| ≤ C) ∧ ∀ a, zkBd k fun n => Xa a (U n)

lemma zkBd.bdd : ∀ {k : ℕ} {U : ℕ → E3 → ℝ}, zkBd k U → ∃ C : ℝ, ∀ n (p : S2), |U n p| ≤ C
  | 0, _, h => h
  | _ + 1, _, h => h.1

lemma zkBd.pred : ∀ {k : ℕ} {U : ℕ → E3 → ℝ}, zkBd (k + 1) U → zkBd k U
  | 0, _, h => h.1
  | _ + 1, _, h => ⟨h.1, fun a => (h.2 a).pred⟩

lemma zk_XaAdd {u v : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (a : Fin 3) :
    Xa a (fun x => u x + v x) = fun x => Xa a u x + Xa a v x := by
  obtain ⟨i, j, -, h⟩ := zk_Xa a
  rw [h, h, h, Xr_add hu hv]

lemma zk_XaMul {u v : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (a : Fin 3) :
    Xa a (fun x => u x * v x) = fun x => u x * Xa a v x + v x * Xa a u x := by
  obtain ⟨i, j, -, h⟩ := zk_Xa a
  rw [h, h, h]
  exact funext fun x => Xr_mul hu hv i j x

lemma zkBd.add : ∀ {k : ℕ} {U V : ℕ → E3 → ℝ}, (∀ n, ContDiff ℝ ∞ (U n)) → (∀ n, ContDiff ℝ ∞ (V n)) →
    zkBd k U → zkBd k V → zkBd k fun n x => U n x + V n x := by
  have b : ∀ {U V : ℕ → E3 → ℝ}, (∃ C : ℝ, ∀ n (p : S2), |U n p| ≤ C) → (∃ C : ℝ, ∀ n (p : S2), |V n p| ≤ C) →
      ∃ C : ℝ, ∀ n (p : S2), |U n p + V n p| ≤ C := by
    rintro U V ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun n p => (abs_add_le _ _).trans (add_le_add (hC n p) (hD n p))⟩
  intro k
  induction k with
  | zero => exact fun _ _ h h' => b h h'
  | succ k ih =>
    intro U V hU hV h h'
    refine ⟨b h.1 h'.1, fun a => ?_⟩
    simp only [zk_XaAdd (hU _) (hV _) a]
    exact ih (fun n => Xa_contDiff (hU n) a) (fun n => Xa_contDiff (hV n) a) (h.2 a) (h'.2 a)

lemma zkBd.mul : ∀ {k : ℕ} {U V : ℕ → E3 → ℝ}, (∀ n, ContDiff ℝ ∞ (U n)) → (∀ n, ContDiff ℝ ∞ (V n)) →
    zkBd k U → zkBd k V → zkBd k fun n x => U n x * V n x := by
  have b : ∀ {U V : ℕ → E3 → ℝ}, (∃ C : ℝ, ∀ n (p : S2), |U n p| ≤ C) → (∃ C : ℝ, ∀ n (p : S2), |V n p| ≤ C) →
      ∃ C : ℝ, ∀ n (p : S2), |U n p * V n p| ≤ C := by
    rintro U V ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C * D, fun n p => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hC n p) (hD n p) (abs_nonneg _) ((abs_nonneg _).trans (hC n p))
  intro k
  induction k with
  | zero => exact fun _ _ h h' => b h h'
  | succ k ih =>
    intro U V hU hV h h'
    refine ⟨b h.1 h'.1, fun a => ?_⟩
    simp only [zk_XaMul (hU _) (hV _) a]
    have hU' := fun n => Xa_contDiff (hU n) a
    have hV' := fun n => Xa_contDiff (hV n) a
    exact zkBd.add (fun n => (hU n).mul (hV' n)) (fun n => (hV n).mul (hU' n))
      (ih hU hV' h.pred (h'.2 a)) (ih hV hU' h'.pred (h.2 a))

lemma zkBd_const : ∀ {k : ℕ} {u : E3 → ℝ}, ContDiff ℝ ∞ u → zkBd k fun _ => u
  | 0, _, hu => (zk_lip hu).elim fun L h => ⟨L, fun _ => h.2.2⟩
  | _ + 1, _, hu => ⟨(zk_lip hu).elim fun L h => ⟨L, fun _ => h.2.2⟩, fun a => zkBd_const (Xa_contDiff hu a)⟩

lemma zkBd_T : ∀ {k : ℕ} {u : E3 → ℝ}, ContDiff ℝ ∞ u → zkBd k fun n => zkT n u
  | 0, _, hu => (zk_lip hu).elim fun L h => ⟨L, fun n => zkT_sup n hu.continuous h.2.2⟩
  | _ + 1, _, hu => ⟨(zk_lip hu).elim fun L h => ⟨L, fun n => zkT_sup n hu.continuous h.2.2⟩, fun a => by
      simp only [zkT_X _ hu a]
      exact zkBd_T (Xa_contDiff hu a)⟩

lemma zkBd.sum {ι : Type} (s : Finset ι) {k : ℕ} {U : ι → ℕ → E3 → ℝ} (hU : ∀ i n, ContDiff ℝ ∞ (U i n))
    (h : ∀ i, zkBd k (U i)) : zkBd k fun n x => ∑ i ∈ s, U i n x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zkBd_const (k := k) (contDiff_const (c := (0 : ℝ)))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact zkBd.add (hU i) (fun n => ContDiff.sum fun j _ => hU j n) (h i) ih

lemma zkBd.lp {k : ℕ} {U : ℕ → E3 → ℝ} (hU : ∀ n, ContDiff ℝ ∞ (U n)) (h : zkBd (k + 2) U) :
    zkBd k fun n => Lp (U n) := by
  have e : (fun n => Lp (U n)) = fun n x => ∑ a, Xa a (Xa a (U n)) x := funext fun n => funext fun x => Lp_eq _ x
  rw [e]
  exact zkBd.sum _ (U := fun a n => Xa a (Xa a (U n)))
    (fun a n => Xa_contDiff (Xa_contDiff (hU n) a) a) fun a => (h.2 a).2 a

/-- Uniform `C⁴` bounds give uniform `H⁴` bounds. -/
lemma zkBd.h4 {U : ℕ → E3 → ℝ} (hU : ∀ n, ContDiff ℝ ∞ (U n)) (h : zkBd 4 U) :
    ∃ C : ℝ, ∀ n, sphereH4NormSq (fun q : S2 => U n q) ≤ C := by
  have hL := fun n => Lp_contDiff (hU n)
  have h1 := h.lp hU
  obtain ⟨C0, c0⟩ := h.bdd
  obtain ⟨C1, c1⟩ := h1.bdd
  obtain ⟨C2, c2⟩ := (h1.lp hL).bdd
  have hs : ∀ {t C : ℝ}, |t| ≤ C → t ^ 2 ≤ C ^ 2 := fun {t C} ht =>
    sq_le_sq' (by linarith [neg_abs_le t]) ((le_abs_self t).trans ht)
  refine ⟨∫ _ : S2, (C0 ^ 2 + C1 ^ 2 + C2 ^ 2) ∂(volume : Measure E3).toSphere, fun n => ?_⟩
  rw [sphereH4_restrict (hU n)]
  refine integral_mono (int_cont (φ := fun x => U n x ^ 2 + Lp (U n) x ^ 2 + Lp (Lp (U n)) x ^ 2)
    ((((hU n).continuous.pow 2).add ((hL n).continuous.pow 2)).add ((Lp_contDiff (hL n)).continuous.pow 2)))
    (int_cont (φ := fun _ => C0 ^ 2 + C1 ^ 2 + C2 ^ 2) continuous_const) fun x => ?_
  exact add_le_add (add_le_add (hs (c0 n x)) (hs (c1 n x))) (hs (c2 n x))

/-- Polynomial approximation with rate, and bounded `H⁴` norm of the tangential part. -/
theorem poly_approx {u : Fld} (hu : ∀ i j, ContDiff ℝ ∞ (u i j)) (hs : ∀ i j, u i j = u j i) :
    ∃ (A : ℕ → Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) (C : ℝ), ∀ n, IsPolySym3 n (A n) ∧
      tensorH4NormSq (A n) ≤ C ∧
      (∀ i j (p : S2), |ev (A n i j) p - u i j p| ≤ C / Real.sqrt (n + 1)) ∧
      (∀ a i j (p : S2), |Xa a (ev (A n i j)) p - Xa a (u i j) p| ≤ C / Real.sqrt (n + 1)) := by
  choose P hP eP using fun (n : ℕ) (v : {v : E3 → ℝ // Continuous v}) => zkT_poly n v.2
  let A : ℕ → Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ) := fun n =>
    Matrix.of fun i j => P n ⟨u i j, (hu i j).continuous⟩
  have hA : ∀ n i j, ev (A n i j) = zkT n (u i j) := fun n i j => eP n ⟨u i j, (hu i j).continuous⟩
  -- the `H⁴` bound
  have hB : ∀ r s, ∃ C : ℝ, ∀ n, sphereH4NormSq (fun q : S2 => tp (A n) r s q) ≤ C := fun r s => by
    refine zkBd.h4 (fun n => tp_contDiff _ r s) ?_
    have hd : ∀ k l : Fin 3, ContDiff ℝ ∞ fun x : E3 => (if k = l then (1 : ℝ) else 0) - x k * x l :=
      fun k l => contDiff_const.sub ((zk_coord k).mul (zk_coord l))
    have hT : ∀ k l n, ContDiff ℝ ∞ (zkT n (u k l)) := fun k l n => zkT_contDiff n (hu k l).continuous
    unfold tp
    simp only [hA]
    exact zkBd.sum _ (U := fun k n x => ∑ l, ((if r = k then (1 : ℝ) else 0) - x r * x k) * zkT n (u k l) x *
        ((if l = s then (1 : ℝ) else 0) - x l * x s))
      (fun k n => ContDiff.sum fun l _ => ((hd r k).mul (hT k l n)).mul (hd l s)) fun k =>
      zkBd.sum _ (U := fun l n x => ((if r = k then (1 : ℝ) else 0) - x r * x k) * zkT n (u k l) x *
        ((if l = s then (1 : ℝ) else 0) - x l * x s))
        (fun l n => ((hd r k).mul (hT k l n)).mul (hd l s)) fun l =>
        zkBd.mul (fun n => (hd r k).mul (hT k l n)) (fun _ => hd l s)
          (zkBd.mul (fun _ => hd r k) (hT k l) (zkBd_const (hd r k)) (zkBd_T (hu k l))) (zkBd_const (hd l s))
  choose C hC using hB
  -- Lipschitz constants
  choose L0 l0 L1 _ using fun i j => zk_lip (hu i j)
  choose M0 m0 M1 _ using fun a i j => zk_lip (Xa_contDiff (hu i j) a)
  set D : ℝ := |∑ r, ∑ s, C r s| + ((∑ i, ∑ j, 2 * L0 i j) + ∑ a, ∑ i, ∑ j, 2 * M0 a i j) with hD
  have hL2 : 0 ≤ ∑ i, ∑ j, 2 * L0 i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    linarith [l0 i j]
  have hM2 : 0 ≤ ∑ a, ∑ i, ∑ j, 2 * M0 a i j := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => by linarith [m0 a i j]
  have hC0 := abs_nonneg (∑ r, ∑ s, C r s)
  refine ⟨A, D, fun n => ⟨⟨?_, fun i j => hP n _⟩, ?_, fun i j p => ?_, fun a i j p => ?_⟩⟩
  · ext1 i j
    change P n ⟨u j i, _⟩ = P n ⟨u i j, _⟩
    congr 2
    exact hs j i
  · rw [tensorH4_tp]
    refine (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => hC r s n).trans ?_
    linarith [le_abs_self (∑ r, ∑ s, C r s)]
  · rw [hA]
    refine (zkT_rate n (hu i j).continuous (l0 i j) (L1 i j) p).trans
      (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have e1 := Finset.single_le_sum (f := fun j => 2 * L0 i j) (fun j _ => by linarith [l0 i j])
      (Finset.mem_univ j)
    have e2 := Finset.single_le_sum (f := fun i => ∑ j, 2 * L0 i j)
      (fun i _ => Finset.sum_nonneg fun j _ => by linarith [l0 i j]) (Finset.mem_univ i)
    linarith
  · rw [hA, zkT_X n (hu i j) a]
    refine (zkT_rate n (Xa_contDiff (hu i j) a).continuous (m0 a i j) (M1 a i j) p).trans
      (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have e1 := Finset.single_le_sum (f := fun j => 2 * M0 a i j) (fun j _ => by linarith [m0 a i j])
      (Finset.mem_univ j)
    have e2 := Finset.single_le_sum (f := fun i => ∑ j, 2 * M0 a i j)
      (fun i _ => Finset.sum_nonneg fun j _ => by linarith [m0 a i j]) (Finset.mem_univ i)
    have e3 := Finset.single_le_sum (f := fun a => ∑ i, ∑ j, 2 * M0 a i j)
      (fun a _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by linarith [m0 a i j])
      (Finset.mem_univ a)
    linarith

end ZonalBounds
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold

/-! ### Step G: the Codazzi norm of `op u` as a quadratic form in the one-jet of `u` -/

section CodFrame

/-- Two functions that agree on `S²` have the same rotation derivatives there. -/
lemma cf_Xr_sph {f g : E3 → ℝ} {p : S2} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (h : ∀ q : S2, f q = g q) {i j : Fin 3} (hij : i ≠ j) : Xr i j f p = Xr i j g p := by
  have h0 : rotC i j 0 (p : E3) = p := by simp [rotC]
  have key : ∀ {f : E3 → ℝ}, DifferentiableAt ℝ f p →
      HasDerivAt (f ∘ fun s => rotC i j s (p : E3)) (Xr i j f p) 0 := fun {f} hf => by
    have h1 : HasFDerivAt f (fderiv ℝ f p) (rotC i j 0 (p : E3)) := by rw [h0]; exact hf.hasFDerivAt
    have h2 := h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_rotC hij (p : E3) 0)
    rwa [h0] at h2
  have e : (f ∘ fun s => rotC i j s (p : E3)) = g ∘ fun s => rotC i j s (p : E3) := funext fun s =>
    h ⟨rotC i j s p, by rw [mem_sphere_zero_iff_norm, norm_rotC hij, s2_norm]⟩
  have h1 := key hf
  rw [e] at h1
  exact h1.unique (key hg)

/-- Codazzi defect of a tensor in terms of the exterior derivative of `df ∘ c`. -/
lemma cf_cod {f N : E2 → E3} {G b c : E2 → Matrix (Fin 2) (Fin 2) ℝ} (P : Patch f N G b) {y : E2}
    (hc : ∀ k j, DifferentiableAt ℝ (fun z => c z k j) y) (k i j : Fin 2) :
    cod G c k i j y = inner ℝ (dual f G k y)
      (pd i (fun z => ∑ m, c z m j • pd m f z) y - pd j (fun z => ∑ m, c z m i • pd m f z) y) := by
  have key : ∀ i j : Fin 2, inner ℝ (dual f G k y) (pd i (fun z => ∑ m, c z m j • pd m f z) y) =
      partialDeriv2 (fun z => c z k j) i y + ∑ l : Fin 2, chr G k i l y * c y l j := by
    intro i j
    have hs : ∀ m, DifferentiableAt ℝ (fun z => c z m j • pd m f z) y := fun m =>
      (hc m j).smul (P.dpd m y)
    rw [pd_sum2 hs, inner_sum]
    have h2 : ∀ m, inner ℝ (dual f G k y) (pd i (fun z => c z m j • pd m f z) y) =
        chr G k i m y * c y m j + pd i (fun z => c z m j) y * (if k = m then (1 : ℝ) else 0) := by
      intro m
      rw [pd_smul (hc m j) (P.dpd m y), inner_add_right, real_inner_smul_right,
        real_inner_smul_right, P.dual_pd, P.chr_eq, mul_comm (c y m j)]
    simp only [h2, Finset.sum_add_distrib, partialDeriv2_eq]
    simp [add_comm]
  have h4 : ∑ l : Fin 2, chr G l i j y * c y k l = ∑ l : Fin 2, chr G l j i y * c y k l :=
    Finset.sum_congr rfl fun l _ => by rw [P.chr_symm]
  rw [inner_sub_right, key, key]
  unfold cod
  rw [h4]; ring

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {F N : S2 → E3} {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

/-- `dι*`, the adjoint with respect to `g`. -/
noncomputable def cfS (q : S2) : E3 →L[ℝ] TangentSpace (𝓡 2) q :=
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 2) q) := inferInstanceAs (FiniteDimensional ℝ E2)
  letI : CompleteSpace (TangentSpace (𝓡 2) q) := FiniteDimensional.complete ℝ (TangentSpace (𝓡 2) q)
  let d : TangentSpace (𝓡 2) q →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) q
  d.adjoint

lemma cfS_inner (q : S2) (w : E3) (v : TangentSpace (𝓡 2) q) :
    (inner ℝ (cfS q w) v : ℝ) = inner ℝ w (dι q v) := by
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) q) := inferInstanceAs (FiniteDimensional ℝ E2)
  let _ : CompleteSpace (TangentSpace (𝓡 2) q) := FiniteDimensional.complete ℝ (TangentSpace (𝓡 2) q)
  let d : TangentSpace (𝓡 2) q →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) q
  exact ContinuousLinearMap.adjoint_inner_left d v w

/-- `dF ∘ dι*`. -/
noncomputable def cfT (F : S2 → E3) (q : S2) : E3 →L[ℝ] E3 :=
  (mfderiv (𝓡 2) 𝓘(ℝ, E3) F q : TangentSpace (𝓡 2) q →L[ℝ] E3).comp (cfS q)

lemma cfT_op (u : Fld) (q : S2) (v : E2) :
    dfE F q (enE (op u) q v) = cfT F q (toC (fun i j => u i j q) (dι q v)) := rfl

/-- Entries of `dF ∘ dι*`. -/
noncomputable def cfM (F : S2 → E3) (k m : Fin 3) (q : S2) : ℝ := cfT F q (basisVec3 m) k

lemma cfT_apply (q : S2) (w : E3) (k : Fin 3) : cfT F q w k = ∑ m, cfM F k m q * w m := by
  have h : w = ∑ m, w m • basisVec3 m := by
    ext i; fin_cases i <;> simp [basisVec3, Fin.sum_univ_three]
  conv_lhs => rw [h, map_sum]
  simp only [map_smul, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cfM]
  ring

/-- `dF ∘ dι*` in a chart. -/
lemma cfT_chart (R : Realizes F N B) (p : S2) (y : E2) (w : E3) :
    cfT F ((extChartAt (𝓡 2) p).symm y) w = ∑ l, (inner ℝ w (pd l (emb p) y) : ℝ) •
      dual (F ∘ (extChartAt (𝓡 2) p).symm) (metricInChart p) l y := by
  have P := R.patch p
  rw [← sub_eq_zero]
  refine P.eq_zero y (fun i => ?_) ?_
  · have h1 : (inner ℝ (pd i (F ∘ (extChartAt (𝓡 2) p).symm) y)
        (cfT F ((extChartAt (𝓡 2) p).symm y) w) : ℝ) = inner ℝ w (pd i (emb p) y) := by
      rw [pd_comp (R.hF.of_le (by norm_num)), pd_emb]
      exact (R.iso _ _ _).trans ((real_inner_comm _ _).trans (cfS_inner _ _ _))
    rw [inner_sub_right, h1, inner_sum]
    have h2 : ∀ l, (inner ℝ (pd i (F ∘ (extChartAt (𝓡 2) p).symm) y) ((inner ℝ w (pd l (emb p) y) : ℝ) •
        dual (F ∘ (extChartAt (𝓡 2) p).symm) (metricInChart p) l y) : ℝ) =
        inner ℝ w (pd l (emb p) y) * if l = i then (1 : ℝ) else 0 := fun l => by
      rw [real_inner_smul_right]
      exact congrArg _ ((real_inner_comm _ _).trans (P.dual_pd y l i))
    simp only [h2]
    simp
  · rw [inner_sub_right, inner_sum]
    have h2 : ∀ l, (inner ℝ ((N ∘ (extChartAt (𝓡 2) p).symm) y) ((inner ℝ w (pd l (emb p) y) : ℝ) •
        dual (F ∘ (extChartAt (𝓡 2) p).symm) (metricInChart p) l y) : ℝ) = 0 := fun l => by
      rw [real_inner_smul_right]
      exact mul_eq_zero_of_right _ ((real_inner_comm _ _).trans (P.dual_N y l))
    simp only [h2, Finset.sum_const_zero, sub_zero]
    exact R.orth _ _

lemma cfM_contDiff (R : Realizes F N B) (k m : Fin 3) (p : S2) :
    ContDiff ℝ 1 (cfM F k m ∘ (extChartAt (𝓡 2) p).symm) := by
  have h : cfM F k m ∘ (extChartAt (𝓡 2) p).symm = fun y =>
      (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) (∑ l, (inner ℝ (basisVec3 m) (pd l (emb p) y) : ℝ) •
        dual (F ∘ (extChartAt (𝓡 2) p).symm) (metricInChart p) l y) := funext fun y => by
    rw [← cfT_chart R]; rfl
  rw [h]
  refine (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff.comp (ContDiff.sum fun l _ => ?_)
  exact (contDiff_const.inner ℝ (pd_contDiff ((emb_contDiff p).of_le le_infty2) (by norm_num) l)).smul
    (((R.patch p).dual_contDiff l).of_le (by norm_num))

end CodFrame
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold

section CodFrame2
variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {F N : S2 → E3} {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

/-- Row `k` of `dF ∘ dι* ∘ u`. -/
noncomputable def cfRow (F : S2 → E3) (u : Fld) (k : Fin 3) (q : S2) : E3 :=
  WithLp.toLp 2 fun l => ∑ m, cfM F k m q * u m l q

/-- The curl of the rows, as a linear function of the one-jet. -/
def cfc (M : Fin 3 → Fin 3 → ℝ) (D : Fin 3 → Fin 3 → Fin 3 → ℝ) (J : Jet) (k : Fin 3) : ℝ :=
  ∑ m, (-(M k m * J.2 2 m 0 + D 2 k m * J.1 m 0) + (M k m * J.2 1 m 1 + D 1 k m * J.1 m 1) -
    (M k m * J.2 0 m 2 + D 0 k m * J.1 m 2))

lemma cfRow_contDiff (R : Realizes F N B) {u : Fld}
    (hu : ∀ i j (y : E3), y ≠ 0 → ContDiffAt ℝ 1 (u i j) y) (k : Fin 3) (p : S2) :
    ContDiff ℝ 1 (cfRow F u k ∘ (extChartAt (𝓡 2) p).symm) := by
  rw [contDiff_euclidean]
  intro l
  refine ContDiff.sum (s := Finset.univ) (f := fun m z => (cfM F k m ∘ (extChartAt (𝓡 2) p).symm) z * u m l (emb p z))
    fun m _ => (cfM_contDiff R k m p).mul (contDiff_iff_contDiffAt.2 fun z => ?_)
  exact (hu m l _ (s2_ne _)).comp z ((emb_contDiff p).of_le le_infty1).contDiffAt

lemma cfM_ext (R : Realizes F N B) (k m : Fin 3) {y : E3} (hy : y ≠ 0) :
    ContDiffAt ℝ 1 (radialExtend (cfM F k m)) y := radialExtend_contDiffAt (cfM_contDiff R k m) hy

lemma cf_row_deriv (R : Realizes F N B) {u : Fld}
    (hu : ∀ i j (y : E3), y ≠ 0 → ContDiffAt ℝ 1 (u i j) y) (k l : Fin 3) (p : S2) {i j : Fin 3}
    (hij : i ≠ j) : fderiv ℝ (fun y => radV (cfRow F u k) y l) p (Jrot i j p) =
      ∑ m, (cfM F k m p * Xr i j (u m l) p + Xr i j (radialExtend (cfM F k m)) p * u m l p) := by
  have hp := s2_ne p
  have h1 : DifferentiableAt ℝ (fun y => radV (cfRow F u k) y l) p :=
    ((EuclideanSpace.proj l : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp (p : E3)
      (radV_contDiffAt (cfRow_contDiff R hu k) hp)).differentiableAt (by norm_num)
  have h2 : ∀ m, HasFDerivAt (fun y => radialExtend (cfM F k m) y * u m l y)
      (radialExtend (cfM F k m) p • fderiv ℝ (u m l) p +
        u m l p • fderiv ℝ (radialExtend (cfM F k m)) p) (p : E3) := fun m =>
    ((cfM_ext R k m hp).differentiableAt (by norm_num)).hasFDerivAt.mul
      ((hu m l _ hp).differentiableAt (by norm_num)).hasFDerivAt
  have h3 := HasFDerivAt.fun_sum (u := Finset.univ) fun m _ => h2 m
  have h4 := cf_Xr_sph h1 h3.differentiableAt (fun q => by
    rw [radV_coe]
    simp only [radialExtend_coe]
    rfl) hij
  refine h4.trans ?_
  unfold Xr
  rw [h3.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [radialExtend_coe]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

omit [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] in
lemma cf_Xr_swap (i j : Fin 3) (f : E3 → ℝ) (x : E3) : Xr i j f x = -Xr j i f x := by
  unfold Xr
  rw [← map_neg, Jrot_apply, Jrot_apply, neg_sub]

lemma cf_curl (R : Realizes F N B) {u : Fld}
    (hu : ∀ i j (y : E3), y ≠ 0 → ContDiffAt ℝ 1 (u i j) y) (k : Fin 3) (p : S2) :
    curlS (radV (cfRow F u k)) p = cfc (fun k m => cfM F k m p)
      (fun a k m => Xa a (radialExtend (cfM F k m)) p) (jet u p) k := by
  unfold curlS cfc
  rw [cf_row_deriv R hu k 0 p (by decide), cf_row_deriv R hu k 1 p (by decide),
    cf_row_deriv R hu k 2 p (by decide), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e0 : ∀ f : E3 → ℝ, Xa 0 f p = Xr 0 1 f p := fun _ => rfl
  have e1 : ∀ f : E3 → ℝ, Xa 1 f p = Xr 0 2 f p := fun _ => rfl
  have e2 : ∀ f : E3 → ℝ, Xa 2 f p = Xr 1 2 f p := fun _ => rfl
  simp only [jet, e0, e1, e2]
  rw [cf_Xr_swap 2 1, cf_Xr_swap 2 1, cf_Xr_swap 1 0, cf_Xr_swap 1 0]
  ring

/-- `dF ∘ op u` in a chart, through the rows. -/
lemma cf_omega (R : Realizes F N B) (u : Fld) (p : S2) (z : E2) (j : Fin 2) :
    ∑ m, endomInChart (op u) p z m j • pd m (F ∘ (extChartAt (𝓡 2) p).symm) z =
      WithLp.toLp 2 fun k => (inner ℝ ((cfRow F u k ∘ (extChartAt (𝓡 2) p).symm) z) (pd j (emb p) z) : ℝ) := by
  rw [← push_endom (R.hF.of_le (by norm_num)) p z j]
  ext k
  refine (congrArg (fun w : E3 => w k)
    (cfT_op (F := F) u ((extChartAt (𝓡 2) p).symm z) (dInv p z (basisVec2 j)))).trans ?_
  simp only
  rw [cfT_apply, ← pd_emb, in3]
  simp only [toC_apply, Function.comp_apply, cfRow, Fin.sum_univ_three]
  ring

/-- The Codazzi norm through the vector `V = d(dF ∘ C)`. -/
lemma cf_norm (R : Realizes F N B) (C : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) {V : E3} (hV : ∀ a, codazziInChart C p a 0 1 (extChartAt (𝓡 2) p p) =
      inner ℝ (dual (F ∘ (extChartAt (𝓡 2) p).symm) (metricInChart p) a (extChartAt (𝓡 2) p p)) V) :
    codazziNormSq C p = 2 * ((metricInChart p (extChartAt (𝓡 2) p p)).det)⁻¹ *
      ((inner ℝ V V : ℝ) - (inner ℝ (N p) V : ℝ) ^ 2) := by
  have P := R.patch p
  set y := extChartAt (𝓡 2) p p with hy
  have hNy : (N ∘ (extChartAt (𝓡 2) p).symm) y = N p := ch_self N p
  have hanti : ∀ a i j, codazziInChart C p a i j y = -codazziInChart C p a j i y := by
    intro a i j; unfold codazziInChart; ring
  have h00 : ∀ a, codazziInChart C p a 0 0 y = 0 := fun a => by have := hanti a 0 0; linarith
  have h11 : ∀ a, codazziInChart C p a 1 1 y = 0 := fun a => by have := hanti a 1 1; linarith
  have hdet : (invMetricInChart p y).det = ((metricInChart p y).det)⁻¹ := by
    unfold invMetricInChart
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have key : codazziNormSq C p = 2 * (invMetricInChart p y).det *
      (codazziInChart C p 0 0 1 y * codazziInChart C p 0 0 1 y * metricInChart p y 0 0 +
        codazziInChart C p 0 0 1 y * codazziInChart C p 1 0 1 y * metricInChart p y 0 1 +
      (codazziInChart C p 1 0 1 y * codazziInChart C p 0 0 1 y * metricInChart p y 1 0 +
        codazziInChart C p 1 0 1 y * codazziInChart C p 1 0 1 y * metricInChart p y 1 1)) := by
    unfold codazziNormSq
    simp only [← hy, Fin.sum_univ_two, h00, h11, hanti _ 1 0, Matrix.det_fin_two]
    ring
  rw [key, hdet, hV, hV]
  congr 1
  have hE := P.expand y V
  have o0 := P.hNf y 0
  have o1 := P.hNf y 1
  have hn := P.hNN y
  rw [hNy] at hE o0 o1 hn
  rw [Fin.sum_univ_two] at hE
  have g := P.hG y
  set f := F ∘ (extChartAt (𝓡 2) p).symm
  set x0 : ℝ := inner ℝ (dual f (metricInChart p) 0 y) V
  set x1 : ℝ := inner ℝ (dual f (metricInChart p) 1 y) V
  set n : ℝ := inner ℝ (N p) V
  have h2 : (inner ℝ V V : ℝ) = inner ℝ (x0 • pd 0 f y + x1 • pd 1 f y + n • N p)
    (x0 • pd 0 f y + x1 • pd 1 f y + n • N p) := by rw [← hE]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (N p) (pd 0 f y), real_inner_comm (N p) (pd 1 f y), ← g, hn] at h2
  rw [real_inner_comm, o0, real_inner_comm, o1] at h2
  rw [h2]; ring

end CodFrame2
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold

section CodFrame3
variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {F N : S2 → E3} {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

/-- The Codazzi norm of `op u` in the global frame. -/
lemma cf_formula (R : Realizes F N B) {u : Fld}
    (hu : ∀ i j (y : E3), y ≠ 0 → ContDiffAt ℝ 1 (u i j) y) (p : S2) :
    codazziNormSq (op u) p = 2 * (∑ k, curlS (radV (cfRow F u k)) p ^ 2 -
      (∑ k, N p k * curlS (radV (cfRow F u k)) p) ^ 2) / ratio F N p ^ 2 := by
  have P := R.patch p
  set y := extChartAt (𝓡 2) p p with hy
  set f := F ∘ (extChartAt (𝓡 2) p).symm with hf
  let W : Fin 2 → E2 → E3 := fun j z =>
    WithLp.toLp 2 fun k => (inner ℝ ((cfRow F u k ∘ (extChartAt (𝓡 2) p).symm) z) (pd j (emb p) z) : ℝ)
  have hWk : ∀ j k, ContDiff ℝ 1 fun z => W j z k := fun j k =>
    (cfRow_contDiff R hu k p).inner ℝ (pd_contDiff ((emb_contDiff p).of_le le_infty2) (by norm_num) j)
  have hW : ∀ j, ContDiff ℝ 1 (W j) := fun j => contDiff_euclidean.2 (hWk j)
  have hom : ∀ j, (fun z => ∑ m, endomInChart (op u) p z m j • pd m f z) = W j := fun j =>
    funext fun z => cf_omega R u p z j
  have hc : ∀ k j, DifferentiableAt ℝ (fun z => endomInChart (op u) p z k j) y := fun k j => by
    have h : (fun z => endomInChart (op u) p z k j) =
        fun z => (inner ℝ (dual f (metricInChart p) k z) (W j z) : ℝ) := funext fun z => by
      rw [← hom j, inner_sum]
      simp [real_inner_smul_right, P.dual_pd]
    rw [h]
    exact (((P.dual_contDiff k).of_le (by norm_num)).inner ℝ (hW j)).differentiable (by norm_num) y
  let c : E3 := WithLp.toLp 2 fun k => curlS (radV (cfRow F u k)) p
  have hV : pd 0 (W 1) y - pd 1 (W 0) y = (-(jac p)) • c := by
    ext k
    have h1 := curlC_eq (cfRow_contDiff R hu k) p
    rw [PiLp.sub_apply, ← pd_coord ((hW 1).differentiable (by norm_num) y),
      ← pd_coord ((hW 0).differentiable (by norm_num) y), PiLp.smul_apply, smul_eq_mul, neg_mul]
    exact h1
  have h2 := cf_norm R (op u) p (V := pd 0 (W 1) y - pd 1 (W 0) y) (fun a => by
    have := cf_cod P hc a 0 1
    rw [hom, hom] at this
    exact this)
  rw [h2, hV, R.ratio_sq p, inner_smul_left, inner_smul_right, inner_smul_right, in3 c c, in3 (N p) c]
  have hj := jac_ne_zero p
  have hd := (metric_det_pos p y).ne'
  simp only [Fin.sum_univ_three, c, conj_trivial, ← hy]
  field_simp

/-- (D2) Codazzi norm as a continuous quadratic form in the one-jet. -/
theorem codazzi_frame (R : Realizes F N B) : ∃ Q : S2 × Jet → ℝ, Continuous Q ∧
    (∀ p (t : ℝ) J, Q (p, t • J) = t ^ 2 * Q (p, J)) ∧
    ∀ u : Fld, (∀ i j (y : E3), y ≠ 0 → ContDiffAt ℝ 1 (u i j) y) →
      ∀ p, codazziNormSq (op u) p = Q (p, jet u p) := by
  let c : S2 → Jet → Fin 3 → ℝ := fun p J => cfc (fun k m => cfM F k m p)
    (fun a k m => Xa a (radialExtend (cfM F k m)) p) J
  refine ⟨fun x => 2 * (∑ k, c x.1 x.2 k ^ 2 - (∑ k, N x.1 k * c x.1 x.2 k) ^ 2) / ratio F N x.1 ^ 2,
    ?_, ?_, ?_⟩
  · have hM : ∀ k m, Continuous fun x : S2 × Jet => cfM F k m x.1 := fun k m => by
      have h : Continuous (cfM F k m) := continuous_iff_continuousAt.2 fun q => by
        have h1 := (cfM_ext R k m (s2_ne q)).continuousAt.comp continuous_subtype_val.continuousAt
        exact h1.congr (Eventually.of_forall fun z => radialExtend_coe _ z)
      exact h.comp continuous_fst
    have hX : ∀ (i j k m : Fin 3), Continuous fun q : S2 => Xr i j (radialExtend (cfM F k m)) q :=
      fun i j k m => continuous_iff_continuousAt.2 fun q => by
        have h1 : ContinuousAt (fderiv ℝ (radialExtend (cfM F k m))) (q : E3) :=
          ((cfM_ext R k m (s2_ne q)).fderiv_right (m := 0) (by norm_num)).continuousAt
        exact (h1.comp continuous_subtype_val.continuousAt).clm_apply
          ((Jrot i j).continuous.comp continuous_subtype_val).continuousAt
    have hD : ∀ (a k m : Fin 3), Continuous fun x : S2 × Jet =>
        Xa a (radialExtend (cfM F k m)) x.1 := fun a k m => by
      fin_cases a
      · exact (hX 0 1 k m).comp continuous_fst
      · exact (hX 0 2 k m).comp continuous_fst
      · exact (hX 1 2 k m).comp continuous_fst
    have hN : ∀ k, Continuous fun x : S2 × Jet => N x.1 k := fun k =>
      ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).continuous.comp R.hN.continuous).comp continuous_fst
    have hr : Continuous fun x : S2 × Jet => ratio F N x.1 := R.ratio_continuous.comp continuous_fst
    have hc : ∀ k, Continuous fun x : S2 × Jet => c x.1 x.2 k := fun k => by
      have h1 : ∀ m l, Continuous fun x : S2 × Jet => x.2.1 m l := fun m l => by fun_prop
      have h2 : ∀ a m l, Continuous fun x : S2 × Jet => x.2.2 a m l := fun a m l => by fun_prop
      exact continuous_finsetSum _ fun m _ =>
        ((((hM k m).mul (h2 2 m 0)).add ((hD 2 k m).mul (h1 m 0))).neg.add
          (((hM k m).mul (h2 1 m 1)).add ((hD 1 k m).mul (h1 m 1)))).sub
          (((hM k m).mul (h2 0 m 2)).add ((hD 0 k m).mul (h1 m 2)))
    exact (continuous_const.mul ((continuous_finsetSum _ fun k _ => (hc k).pow 2).sub
      ((continuous_finsetSum _ fun k _ => (hN k).mul (hc k)).pow 2))).div (hr.pow 2)
        fun x => pow_ne_zero 2 (R.ratio_ne x.1)
  · intro p t J
    have h : ∀ k, c p (t • J) k = t * c p J k := fun k => by
      simp only [c, cfc, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    simp only [h, Fin.sum_univ_three]
    ring
  · intro u hu p
    rw [cf_formula R hu p]
    simp only [cf_curl R hu]
    rfl

end CodFrame3
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold

/-! ### Step G: `op u` in charts, its trace, determinant, norm and regularity -/

section Frame
variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {F N : S2 → E3} {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

/-- The matrix `⟨u ∂ⱼ, ∂ₗ⟩` in a chart. -/
noncomputable def fr_h (u : Fld) (p : S2) (y : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun l j => inner ℝ (toC (fun a b => u a b (emb p y)) (pd j (emb p) y)) (pd l (emb p) y)

lemma fr_endom (u : Fld) (p : S2) (y : E2) :
    endomInChart (op u) p y = (metricInChart p y)⁻¹ * fr_h u p y := by
  have h : metricInChart p y * endomInChart (op u) p y = fr_h u p y := by
    ext l j
    have h1 := (inner_coord p y _ _).symm.trans
      (op_inner u ((extChartAt (𝓡 2) p).symm y) (dInv p y (basisVec2 j)) (dInv p y (basisVec2 l)))
    have h2 : fr_h u p y l j = inner ℝ (toC (fun i j => u i j ((extChartAt (𝓡 2) p).symm y))
        (dι ((extChartAt (𝓡 2) p).symm y) (dInv p y (basisVec2 j))))
        (dι ((extChartAt (𝓡 2) p).symm y) (dInv p y (basisVec2 l))) := by
      rw [← pd_emb, ← pd_emb]; rfl
    rw [h2, ← h1, Matrix.mul_apply]
    have h3 : ∀ m, (dFwd p y (dInv p y (basisVec2 l))) m = if m = l then 1 else 0 := fun m => by
      rw [dFwd_dInv]; simp [basisVec2]
    have h4 : ∀ i, metricInChart p y l i = metricInChart p y i l := fun i => by
      rw [metric_apply, metric_apply, real_inner_comm]
    simp only [h3, h4, endom_apply]
    simp [mul_comm]
  rw [← h, Matrix.nonsing_inv_mul_cancel_left _ _ (metric_det_pos p y).ne'.isUnit]

/-- (D4) Regularity in charts. -/
theorem op_contDiff (R : Realizes F N B) {u : Fld} (hu : ∀ i j (y : E3), y ≠ 0 → ContDiffAt ℝ 1 (u i j) y)
    (p : S2) (k j : Fin 2) : ContDiff ℝ 1 (fun y => endomInChart (op u) p y k j) := by
  have hc : ∀ (j : Fin 2) (a : Fin 3), ContDiff ℝ 1 fun y => pd j (emb p) y a := fun j a =>
    (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).contDiff.comp
      (pd_contDiff ((emb_contDiff p).of_le le_infty2) (m := 1) (by norm_num) j)
  have hU : ∀ a b, ContDiff ℝ 1 fun y => u a b (emb p y) := fun a b =>
    contDiff_iff_contDiffAt.2 fun y => (hu a b _ (s2_ne _)).comp y
      (((emb_contDiff p).of_le le_infty1).contDiffAt)
  simp only [fr_endom, Matrix.mul_apply, fr_h, Matrix.of_apply, toC_inner]
  exact ContDiff.sum fun l _ => (((R.patch p).Ginv_contDiff k l).of_le (by norm_num)).mul
    (ContDiff.sum fun a _ => ContDiff.sum fun b _ => ((hU a b).mul (hc j b)).mul (hc l a))

/-- Gradient of the `j`-th coordinate function of `S²`, `dι* eⱼ`. -/
lemma fr_grad (p : S2) (j : Fin 3) : ∃ a : TangentSpace (𝓡 2) p,
    ∀ w : TangentSpace (𝓡 2) p, (inner ℝ a w : ℝ) = dι p w j := by
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) := inferInstanceAs (FiniteDimensional ℝ E2)
  let _ : CompleteSpace (TangentSpace (𝓡 2) p) := FiniteDimensional.complete ℝ (TangentSpace (𝓡 2) p)
  let d : TangentSpace (𝓡 2) p →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p
  refine ⟨d.adjoint (basisVec3 j), fun w => ?_⟩
  refine (ContinuousLinearMap.adjoint_inner_left d w (basisVec3 j)).trans ?_
  unfold basisVec3
  rw [EuclideanSpace.inner_single_left]; simp; rfl

/-- `dι* eⱼ`. -/
noncomputable def fr_a (p : S2) (j : Fin 3) : TangentSpace (𝓡 2) p := (fr_grad p j).choose

lemma fr_a_inner (p : S2) (j : Fin 3) (w : TangentSpace (𝓡 2) p) :
    (inner ℝ (fr_a p j) w : ℝ) = dι p w j := (fr_grad p j).choose_spec w

/-- The ambient inverse metric `dι dι*`. -/
noncomputable def fr_q (p : S2) (i j : Fin 3) : ℝ := dι p (fr_a p j) i

lemma fr_q_symm (p : S2) (i j : Fin 3) : fr_q p i j = fr_q p j i := by
  unfold fr_q; rw [← fr_a_inner, ← fr_a_inner, real_inner_comm]

/-- Coordinate vectors as columns. -/
noncomputable def fr_E (p : S2) (y : E2) : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i k => pd k (emb p) y i

lemma fr_q_chart (p : S2) (y : E2) (i j : Fin 3) : fr_q ((extChartAt (𝓡 2) p).symm y) i j =
    (fr_E p y * (metricInChart p y)⁻¹ * (fr_E p y).transpose) i j := by
  set x := (extChartAt (𝓡 2) p).symm y
  set a : E2 := fr_a x j with ha
  -- coordinates of the gradient
  have h1 : ∀ l, ∑ k, (dFwd p y a) k * metricInChart p y k l = fr_E p y j l := fun l => by
    have e := (inner_coord p y _ _).symm.trans (fr_a_inner x j (dInv p y (basisVec2 l)))
    have e2 : dι x (dInv p y (basisVec2 l)) j = fr_E p y j l := by rw [← pd_emb]; rfl
    rw [e2] at e
    have h3 : ∀ m, (dFwd p y (dInv p y (basisVec2 l))) m = if m = l then 1 else 0 := fun m => by
      rw [dFwd_dInv]; simp [basisVec2]
    simp only [h3] at e
    rw [← e]; simp [ha]
  have h2 : ∀ k, (dFwd p y a) k = ∑ l, fr_E p y j l * (metricInChart p y)⁻¹ l k := fun k => by
    have e : Matrix.vecMul (fun k => (dFwd p y a) k) (metricInChart p y) = fun l => fr_E p y j l :=
      funext fun l => h1 l
    have e2 := congrArg (fun v => Matrix.vecMul v (metricInChart p y)⁻¹) e
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (metric_det_pos p y).ne'.isUnit,
      Matrix.vecMul_one] at e2
    exact congrFun e2 k
  have h5 : fr_q x i j = (dFwd p y a) 0 * fr_E p y i 0 + (dFwd p y a) 1 * fr_E p y i 1 := by
    have e := congrArg (fun w : E2 => dι x w i) (dInv_expand p y a)
    have e2 : ∀ k, dι x (dInv p y (basisVec2 k)) i = fr_E p y i k := fun k => by rw [← pd_emb]; rfl
    refine e.trans ?_
    rw [← e2, ← e2]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hs : ∀ k l, (metricInChart p y)⁻¹ k l = (metricInChart p y)⁻¹ l k := fun k l => by
    have ht : (metricInChart p y).transpose = metricInChart p y := by
      ext a c; rw [Matrix.transpose_apply, metric_apply, metric_apply, real_inner_comm]
    have := congrFun (congrFun (Matrix.transpose_nonsing_inv (metricInChart p y)) l) k
    rw [ht] at this; exact this
  rw [h5, h2, h2]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  rw [hs 1 0]
  ring

lemma fr_q_continuous (R : Realizes F N B) : Continuous (fr_q : S2 → Fin 3 → Fin 3 → ℝ) := by
  refine continuous_pi fun i => continuous_pi fun j => continuous_iff_continuousAt.2 fun p => ?_
  have hc : ∀ (j : Fin 2) (a : Fin 3), Continuous fun y => pd j (emb p) y a := fun j a =>
    (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).continuous.comp
      (pd_contDiff ((emb_contDiff p).of_le le_infty2) (m := 1) (by norm_num) j).continuous
  have hin : Continuous fun y => fr_q ((extChartAt (𝓡 2) p).symm y) i j := by
    simp only [fr_q_chart, Matrix.mul_apply, Matrix.transpose_apply, fr_E, Matrix.of_apply]
    exact continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun l _ =>
      (hc l i).mul ((R.patch p).Ginv_contDiff l k).continuous).mul (hc k j)
  have hloc : (fun q => fr_q q i j) =ᶠ[𝓝 p]
      (fun y => fr_q ((extChartAt (𝓡 2) p).symm y) i j) ∘ (extChartAt (𝓡 2) p) := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 2) p] with q hq
    simp only [Function.comp_apply]; rw [(extChartAt (𝓡 2) p).left_inv hq]
  exact (hin.continuousAt.comp (continuousAt_extChartAt p)).congr hloc.symm

/-- (D1) Trace, determinant, norm. -/
theorem trdet_frame (R : Realizes F N B) : ∃ q : S2 → Fin 3 → Fin 3 → ℝ, Continuous q ∧
    ∀ (u : Fld) p, (matAt (op u) p).trace = ∑ i, ∑ j, q p i j * u i j p ∧
      (matAt (op u) p).det = ((∑ i, ∑ j, q p i j * u i j p) ^ 2 -
        ∑ i, ∑ j, (∑ k, q p i k * u k j p) * (∑ k, q p j k * u k i p)) / 2 := by
  refine ⟨fr_q, fr_q_continuous R, fun u p => ?_⟩
  set y := extChartAt (𝓡 2) p p with hy
  let E := fr_E p y
  let W := (metricInChart p y)⁻¹
  let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => u i j p
  let q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => fr_q p i j
  have hq : q = E * W * E.transpose := by
    ext i j
    have := fr_q_chart p y i j
    rw [hy, extChartAt_to_inv] at this
    exact this
  have hM : matAt (op u) p = W * (E.transpose * U * E) := by
    unfold matAt
    rw [← hy, fr_endom]
    congr 1
    ext l j
    simp only [fr_h, Matrix.of_apply, toC_inner, Matrix.mul_apply, Matrix.transpose_apply, E, U, fr_E,
      hy, emb_self, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have t1 : (matAt (op u) p).trace = (q * U).trace := by
    rw [hM, hq, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have t2 : (matAt (op u) p * matAt (op u) p).trace = (q * U * (q * U)).trace := by
    rw [hM, hq]
    have : W * (E.transpose * U * E) * (W * (E.transpose * U * E)) =
        (W * E.transpose * U * E * W * E.transpose * U) * E := by simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e1 : (q * U).trace = ∑ i, ∑ j, fr_q p i j * u i j p := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, q, U, Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [fr_q_symm]
  have e2 : (q * U * (q * U)).trace =
      ∑ i, ∑ j, (∑ k, fr_q p i k * u k j p) * (∑ k, fr_q p j k * u k i p) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, q, U, Matrix.of_apply]
  refine ⟨t1.trans e1, ?_⟩
  rw [← e1, ← e2, ← t1, ← t2]
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem op_norm_le (R : Realizes F N B) : ∃ C : ℝ, ∀ (u : Fld) p, ‖op u p‖ ≤ C * ∑ i, ∑ j, |u i j p| := by
  have hcont : Continuous fun p : S2 => ∑ j, fr_q p j j := continuous_finsetSum _ fun j _ =>
    continuous_pi_iff.1 (continuous_pi_iff.1 (fr_q_continuous R) j) j
  obtain ⟨K, hK⟩ := (isCompact_range hcont).bddAbove
  have hd : ∀ (p : S2) (v : TangentSpace (𝓡 2) p), ‖dι p v‖ ^ 2 ≤ K * ‖v‖ ^ 2 := fun p v => by
    have h1 : ∀ j, (dι p v j) ^ 2 ≤ fr_q p j j * ‖v‖ ^ 2 := fun j => by
      have e : fr_q p j j = ‖fr_a p j‖ ^ 2 := by
        unfold fr_q; rw [← fr_a_inner, real_inner_self_eq_norm_sq]
      rw [e, ← fr_a_inner, ← mul_pow, sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ ‖fr_a p j‖ * ‖v‖)]
      exact abs_real_inner_le_norm _ _
    rw [← real_inner_self_eq_norm_sq, in3]
    have h2 := h1 0
    have h3 := h1 1
    have h4 := h1 2
    have h5 : ∑ j, fr_q p j j ≤ K := hK ⟨p, rfl⟩
    rw [Fin.sum_univ_three] at h5
    nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖v‖)]
  have hK0 : 0 ≤ K := by
    have p : S2 := ⟨basisVec3 0, by simp [basisVec3]⟩
    refine le_trans ?_ (hK ⟨p, rfl⟩)
    refine Finset.sum_nonneg fun j _ => ?_
    unfold fr_q; rw [← fr_a_inner]; exact real_inner_self_nonneg
  refine ⟨K, fun u p => ?_⟩
  set S := ∑ i, ∑ j, |u i j p| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hT : ∀ x z : E3, (inner ℝ (toC (fun i j => u i j p) x) z : ℝ) ≤ S * (‖x‖ * ‖z‖) := fun x z => by
    rw [toC_inner, hS, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, mul_assoc]
    have n1 : |x j| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x j
    have n2 : |z i| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z i
    gcongr
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK0 hS0) fun v => ?_
  set w := op u p v with hw
  have h1 : ‖w‖ ^ 2 ≤ S * (‖dι p v‖ * ‖dι p w‖) := by
    rw [← real_inner_self_eq_norm_sq]
    exact (op_inner u p v w).le.trans (hT _ _)
  have h2 : ‖dι p v‖ * ‖dι p w‖ ≤ K * (‖v‖ * ‖w‖) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have := mul_le_mul (hd p v) (hd p w) (sq_nonneg _) (by positivity)
    nlinarith
  rcases (norm_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    nlinarith [mul_le_mul_of_nonneg_left h2 hS0]

/-- (D3) Area density. -/
theorem areaDensity_cont (R : Realizes F N B) : Continuous (areaDensity : S2 → ℝ) ∧ ∀ p, 0 < areaDensity (p : S2) := by
  have h : (areaDensity : S2 → ℝ) = fun p => |ratio F N p| := by
    funext p
    set y := extChartAt (𝓡 2) p p with hy
    have hj : (roundMetricInChart p y).det = jac p ^ 2 := by
      have P := patch_round p
      have hn : ‖emb p y‖ = 1 := s2_norm _
      have hcr := cr_eq_smul hn (P.hNf y 0) (P.hNf y 1)
      have hj : (inner ℝ (cr (pd 0 (emb p) y) (pd 1 (emb p) y)) (emb p y) : ℝ) = jac p := by
        rw [emb_self]; rfl
      have h1 := norm_sq_cr (pd 0 (emb p) y) (pd 1 (emb p) y)
      rw [hcr, hj, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs] at h1
      rw [h1, Matrix.det_fin_two]
      change (inner ℝ (pd 0 (emb p) y) (pd 0 (emb p) y) : ℝ) * inner ℝ (pd 1 (emb p) y) (pd 1 (emb p) y) -
        inner ℝ (pd 0 (emb p) y) (pd 1 (emb p) y) * inner ℝ (pd 1 (emb p) y) (pd 0 (emb p) y) = _
      rw [real_inner_comm (pd 0 (emb p) y) (pd 1 (emb p) y)]
    unfold areaDensity
    simp only
    rw [← hy, hj, ← R.ratio_sq p, Real.sqrt_sq_eq_abs]
  rw [h]
  exact ⟨R.ratio_continuous.abs, fun p => abs_pos.2 (R.ratio_ne p)⟩

end Frame
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold

/-! ### Step G: the true shape operator as a smooth matrix field -/

section TrueField

/-- Cutoff: `0` near the origin. -/
noncomputable def cutf (x : E3) : ℝ := Real.smoothTransition (2 * ‖x‖ ^ 2 - 1)

lemma cutf_smooth {f : E3 → ℝ} (hf : ∀ y : E3, y ≠ 0 → ContDiffAt ℝ ∞ f y) :
    ContDiff ℝ ∞ (fun x => cutf x * f x) := by
  have hc : ContDiff ℝ ∞ cutf := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x = 0
  · subst hx
    have h0 : (fun x => cutf x * f x) =ᶠ[𝓝 0] fun _ => 0 := by
      have hb : ball (0 : E3) (1 / 2) ∈ 𝓝 (0 : E3) := ball_mem_nhds _ (by norm_num)
      filter_upwards [hb] with y hy
      rw [mem_ball_zero_iff] at hy
      have : cutf y = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg y])
      rw [this, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq h0
  · exact hc.contDiffAt.mul (hf x hx)

lemma cutf_coe (p : S2) : cutf p = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [s2_norm]; norm_num)

/-- Derivative of a component of a map `S² → ℝ³` through its radial extension. -/
lemma radial_deriv {F : S2 → E3} (hF : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F) (q : S2) (x : E2) (k : Fin 3) :
    fderiv ℝ (radialExtend fun s => F s k) q (dι q x) = (dfE F q x) k := by
  have hφ : ∀ p : S2, ContDiff ℝ 1 ((fun s => F s k) ∘ (extChartAt (𝓡 2) p).symm) := fun p =>
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff.comp ((comp_contDiff le_rfl hF p).of_le le_infty1)
  have hF1 := hF.of_le le_infty1
  set c := extChartAt (𝓡 2) q q with hc
  have h1 : HasFDerivAt (radialExtend fun s => F s k) (fderiv ℝ (radialExtend fun s => F s k) q)
      (emb q c) := by
    rw [emb_self]
    exact ((radialExtend_contDiffAt hφ (s2_ne q)).differentiableAt (by norm_num)).hasFDerivAt
  have h2 := h1.comp c ((emb_contDiff q).differentiable (by simp) c).hasFDerivAt
  have h3 : (radialExtend fun s => F s k) ∘ emb q =
      (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) ∘ (F ∘ (extChartAt (𝓡 2) q).symm) :=
    funext fun y => radialExtend_coe (fun s => F s k) _
  rw [h3] at h2
  have h4 := (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt.comp c
    ((comp_contDiff le_rfl hF q).differentiable (by simp) c).hasFDerivAt
  have h5 := DFunLike.congr_fun (h2.unique h4) (mfE q q x)
  have h6 : dι q x = fderiv ℝ (emb q) c (mfE q q x) := dfE_eq (coe_smooth.of_le le_infty1) q x
  rw [h6, dfE_eq hF1 q x]
  exact h5

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {F N : S2 → E3} {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

omit [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] in
lemma fld_alg (n f : Fin 3 → Fin 3 → ℝ) (a b : Fin 3 → ℝ) :
    ∑ i, ∑ j, (∑ k, (n k j * f k i + n k i * f k j) / 2) * a j * b i =
      ((∑ i, n 0 i * a i) * (∑ i, f 0 i * b i) + (∑ i, n 1 i * a i) * (∑ i, f 1 i * b i) +
        (∑ i, n 2 i * a i) * (∑ i, f 2 i * b i) + ((∑ i, n 0 i * b i) * (∑ i, f 0 i * a i) +
        (∑ i, n 1 i * b i) * (∑ i, f 1 i * a i) + (∑ i, n 2 i * b i) * (∑ i, f 2 i * a i))) / 2 := by
  simp only [Fin.sum_univ_three]
  ring

/-- The shape operator of a smooth realisation comes from a smooth symmetric matrix field. -/
theorem exists_fld (R : Realizes F N B) (hF : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F)
    (hN : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ N) :
    ∃ u : Fld, (∀ i j, ContDiff ℝ ∞ (u i j)) ∧ (∀ i j, u i j = u j i) ∧ op u = B := by
  let D : (S2 → E3) → Fin 3 → Fin 3 → E3 → ℝ := fun G k i x =>
    fderiv ℝ (radialExtend fun s => G s k) x (basisVec3 i)
  have hD : ∀ {G : S2 → E3}, ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ G → ∀ k i (y : E3), y ≠ 0 →
      ContDiffAt ℝ ∞ (D G k i) y := fun {G} hG k i y hy => by
    have h1 : ContDiffAt ℝ ∞ (radialExtend fun s => G s k) y := radialExtend_contDiffAt
      (fun p => (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff.comp (comp_contDiff le_rfl hG p)) hy
    exact (h1.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  let w : Fld := fun i j x => ∑ k, (D N k j x * D F k i x + D N k i x * D F k j x) / 2
  refine ⟨fun i j x => cutf x * w i j x, fun i j => cutf_smooth fun y hy => ?_, fun i j => ?_, ?_⟩
  · exact ContDiffAt.sum fun k _ => (((hD hN k j y hy).mul (hD hF k i y hy)).add
      ((hD hN k i y hy).mul (hD hF k j y hy))).div_const 2
  · funext x
    simp only [w]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  · funext p
    refine op_eq_of fun v v' => ?_
    have hG : ∀ {G : S2 → E3}, ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ G → ∀ k (x : E2),
        ∑ i, D G k i p * (dι p x) i = (dfE G p x) k := fun {G} hG k x => by
      rw [← radial_deriv hG p x k]
      have hb : dι p x = ∑ i, (dι p x) i • basisVec3 i := by
        ext i; fin_cases i <;> simp [basisVec3, Fin.sum_univ_three]
      conv_rhs => rw [hb, map_sum]
      simp only [map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have e1 : (inner ℝ (dfE N p v) (dfE F p v') : ℝ) = inner ℝ (B p v) v' := by
      have : dfE N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v) := R.shape p v
      rw [this]; exact R.iso p _ _
    have e2 : (inner ℝ (dfE N p v') (dfE F p v) : ℝ) = inner ℝ (B p v) v' := by
      have : dfE N p v' = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v') := R.shape p v'
      rw [this]
      refine (R.iso p _ _).trans ?_
      rw [R.selfAdjoint p v' v, real_inner_comm]
    have e3 : (inner ℝ (B p v) v' : ℝ) = (inner ℝ (dfE N p v) (dfE F p v') + inner ℝ (dfE N p v') (dfE F p v)) / 2 := by
      rw [e1, e2]; ring
    rw [toC_inner, e3, in3, in3]
    simp only [cutf_coe, one_mul, w]
    refine (fld_alg (fun k i => D N k i p) (fun k i => D F k i p) (fun i => (dι p v) i)
      fun i => (dι p v') i).trans ?_
    have a1 := fun k => hG hN k v
    have a2 := fun k => hG hN k v'
    have a3 := fun k => hG hF k v
    have a4 := fun k => hG hF k v'
    simp only [a1, a2, a3, a4]

end TrueField
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold

/-! ### Step G: uniform bounds, and linear algebra of self-adjoint fields -/

section Generic
variable {X E V : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A continuous function on `X × E`, homogeneous of degree `k ≥ 1` in `E`, is `O(‖J‖ᵏ)`. -/
lemma hom_bound {f : X × E → ℝ} (hf : Continuous f) {k : ℕ} (hk : k ≠ 0)
    (hh : ∀ p (t : ℝ) J, f (p, t • J) = t ^ k * f (p, J)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p J, |f (p, J)| ≤ M * ‖J‖ ^ k := by
  have hc : IsCompact ((Set.univ : Set X) ×ˢ closedBall (0 : E) 1) :=
    isCompact_univ.prod (isCompact_closedBall 0 1)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun p J => ?_⟩
  by_cases hJ : J = 0
  · have := hh p 0 J
    rw [zero_smul, zero_pow hk, zero_mul] at this
    rw [hJ, this, abs_zero, norm_zero, zero_pow hk, mul_zero]
  · have hn : 0 < ‖J‖ := norm_pos_iff.2 hJ
    have h1 := hM (p, ‖J‖⁻¹ • J) ⟨trivial, by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩
    have h2 := hh p ‖J‖ (‖J‖⁻¹ • J)
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul] at h2
    rw [h2, abs_mul, abs_of_nonneg (pow_nonneg hn.le k), mul_comm]
    exact mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) (pow_nonneg hn.le k)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Uniform convergence is preserved by continuous functions of the point and the value. -/
lemma unif_comp {f : X × E → ℝ} (hf : Continuous f) {J : ℕ → X → E} {J' : X → E} (hJ' : Continuous J')
    (h : TendstoUniformly J J' atTop) :
    ∀ δ : ℝ, 0 < δ → ∃ N, ∀ n, N ≤ n → ∀ p, |f (p, J n p) - f (p, J' p)| < δ := by
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn (f := J') hJ'.continuousOn
  let g : X × E → ℝ := fun q => f (q.1, J' q.1 + q.2) - f (q.1, J' q.1)
  have hg : Continuous g := (hf.comp (continuous_fst.prodMk ((hJ'.comp continuous_fst).add continuous_snd))).sub
    (hf.comp (continuous_fst.prodMk (hJ'.comp continuous_fst)))
  intro δ hδ
  have h1 : ∀ᶠ e in 𝓝 (0 : E), ∀ p ∈ (Set.univ : Set X), |g (p, e)| < δ := by
    have hU : IsOpen {q : E × X | |g (q.2, q.1)| < δ} :=
      isOpen_lt (hg.comp (continuous_snd.prodMk continuous_fst)).abs continuous_const
    refine isCompact_univ.eventually_forall_of_forall_eventually fun p _ => ?_
    refine hU.mem_nhds ?_
    simp [g, hδ]
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 h r hr)
  refine ⟨N, fun n hn p => ?_⟩
  have h2 := hb (y := J n p - J' p) (by
    rw [dist_zero_right, ← dist_eq_norm, dist_comm]; exact hN n hn p) p trivial
  simpa [g] using h2

end Generic

section Lin
variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {B C : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

/-- Eigenvalues of a self-adjoint field, and the trace and determinant of its chart matrix. -/
lemma eig_pair (hsa : IsSelfAdjointEndom C) (p : S2) :
    ∃ (e e' : TangentSpace (𝓡 2) p) (l l' : ℝ), (inner ℝ e e : ℝ) = 1 ∧ (inner ℝ e' e' : ℝ) = 1 ∧
      C p e = l • e ∧ C p e' = l' • e' ∧ (matAt C p).trace = l + l' ∧ (matAt C p).det = l * l' := by
  by_cases hp : p ∈ umbilicSet C
  · obtain ⟨c, hc⟩ := hp
    have hne : ∃ e : TangentSpace (𝓡 2) p, (inner ℝ e e : ℝ) = 1 := by
      have : Nontrivial (TangentSpace (𝓡 2) p) := inferInstanceAs (Nontrivial E2)
      obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace (𝓡 2) p)
      refine ⟨‖v‖⁻¹ • v, ?_⟩
      rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
      norm_num
    obtain ⟨e, he⟩ := hne
    have hv : ∀ v, C p v = c • v := fun v => by rw [hc]; rfl
    have hm : matAt C p = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have h1 : ∀ q' : S2, q' = p → ∀ v : E2, (C q' : E2 →L[ℝ] E2) v = c • v := by
        rintro _ rfl v; exact hv v
      ext k j
      unfold matAt
      rw [endom_apply]
      have h2 := h1 _ (extChartAt_to_inv (I := 𝓡 2) p) (dInv p (extChartAt (𝓡 2) p p) (basisVec2 j))
      refine (congrArg (fun z : E2 => (dFwd p (extChartAt (𝓡 2) p p) z) k) h2).trans ?_
      simp only [map_smul, dFwd_dInv]
      simp [basisVec2, Matrix.one_apply]
    refine ⟨e, e, c, c, he, he, hv e, hv e, ?_, ?_⟩
    · rw [hm]; simp; ring
    · rw [hm]; simp; ring
  · obtain ⟨e, e', l, l', h1, h2, h3, h4, h5, h6⟩ := exists_principal hsa p hp
    have hne : ∀ v : TangentSpace (𝓡 2) p, (inner ℝ v v : ℝ) = 1 → v ≠ 0 := by
      intro v hv h0
      rw [h0, inner_zero_left] at hv; exact zero_ne_one hv
    have c1 := eig_char (B := C) p (extChartAt (𝓡 2) p p) e l (hne e h1)
      (by rw [extChartAt_to_inv]; exact h4)
    have c2 := eig_char (B := C) p (extChartAt (𝓡 2) p p) e' l' (hne e' h3)
      (by rw [extChartAt_to_inv]; exact h5)
    have ht : (matAt C p).trace = l + l' := by
      have h0 : (l - l') * (l + l' - (matAt C p).trace) = 0 := by unfold matAt; linear_combination c1 - c2
      linarith [(mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 h6.ne')]
    refine ⟨e, e', l, l', h1, h3, h4, h5, ht, ?_⟩
    unfold matAt at ht ⊢
    rw [ht] at c1
    linear_combination c1

/-- The negative part functional in terms of trace and determinant. -/
noncomputable def npf (t d : ℝ) : ℝ :=
  (max (-((t - Real.sqrt (t ^ 2 - 4 * d)) / 2)) 0) ^ 2 + (max (-((t + Real.sqrt (t ^ 2 - 4 * d)) / 2)) 0) ^ 2

omit [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] in
lemma neg_eq (p : S2) : negPartNormSq C p = npf (matAt C p).trace (matAt C p).det := rfl

omit [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] in
lemma npf_eig (l l' : ℝ) : npf (l + l') (l * l') = (max (-l) 0) ^ 2 + (max (-l') 0) ^ 2 := by
  unfold npf
  rw [show (l + l') ^ 2 - 4 * (l * l') = (l - l') ^ 2 by ring, Real.sqrt_sq_eq_abs]
  rcases abs_cases (l - l') with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h, show (l + l' - (l - l')) / 2 = l' by ring, show (l + l' + (l - l')) / 2 = l by ring, add_comm]
  · rw [h, show (l + l' - -(l - l')) / 2 = l by ring, show (l + l' + -(l - l')) / 2 = l' by ring]

omit [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] in
lemma npf_continuous : Continuous fun q : ℝ × ℝ => npf q.1 q.2 := by
  unfold npf; fun_prop

lemma op_selfAdjoint {u : Fld} (hs : ∀ i j (p : S2), u i j p = u j i p) : IsSelfAdjointEndom (op u) := by
  intro p v w
  rw [real_inner_comm (op u p w) v, op_inner, op_inner, toC_inner, toC_inner, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs j i]; ring

/-- A self-adjoint field with vanishing negative part is positive semidefinite. -/
lemma psd_of_neg (hsa : IsSelfAdjointEndom C) {p : S2} (h : negPartNormSq C p = 0)
    (v : TangentSpace (𝓡 2) p) : 0 ≤ (inner ℝ (C p v) v : ℝ) := by
  have hfd : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) := inferInstanceAs (FiniteDimensional ℝ E2)
  have hn : Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2 := by
    change Module.finrank ℝ E2 = 2; simp
  have hT : (C p : TangentSpace (𝓡 2) p →ₗ[ℝ] TangentSpace (𝓡 2) p).IsSymmetric := fun u v => hsa p u v
  let b := hT.eigenvectorBasis hn
  have hb : ∀ i, C p (b i) = (hT.eigenvalues hn i : ℝ) • b i := fun i => hT.apply_eigenvectorBasis hn i
  obtain ⟨e, e', l, l', h1, h3, h4, h5, ht, hd⟩ := eig_pair hsa p
  rw [neg_eq, ht, hd, npf_eig] at h
  have hl : 0 ≤ l := by
    have : max (-l) 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (max (-l) 0), sq_nonneg (max (-l') 0)])
    linarith [le_max_left (-l) 0]
  have hl' : 0 ≤ l' := by
    have : max (-l') 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (max (-l) 0), sq_nonneg (max (-l') 0)])
    linarith [le_max_left (-l') 0]
  have hi : ∀ i, 0 ≤ hT.eigenvalues hn i := fun i => by
    have hne : (b i : TangentSpace (𝓡 2) p) ≠ 0 := b.orthonormal.ne_zero i
    have c1 := eig_char (B := C) p (extChartAt (𝓡 2) p p) (b i) (hT.eigenvalues hn i) hne
      (by rw [extChartAt_to_inv]; exact hb i)
    unfold matAt at ht hd
    rw [ht, hd] at c1
    have c2 : (hT.eigenvalues hn i - l) * (hT.eigenvalues hn i - l') = 0 := by linear_combination c1
    rcases mul_eq_zero.1 c2 with c | c <;> linarith
  have hv := b.sum_repr v
  rw [Fin.sum_univ_two] at hv
  have h0 : (inner ℝ (b 0) (b 1) : ℝ) = 0 := b.orthonormal.2 (by decide)
  have h11 : ∀ i, (inner ℝ (b i) (b i) : ℝ) = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; norm_num
  rw [← hv, map_add, map_smul, map_smul, hb, hb]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h11, h0,
    real_inner_comm (b 0) (b 1)]
  nlinarith [mul_nonneg (hi 0) (sq_nonneg (b.repr v 0)), mul_nonneg (hi 1) (sq_nonneg (b.repr v 1))]

/-- Vanishing of the Codazzi norm. -/
lemma cod_zero {p : S2} (h : codazziNormSq C p = 0) (k i j : Fin 2) :
    codazziInChart C p k i j (extChartAt (𝓡 2) p p) = 0 := by
  set y := extChartAt (𝓡 2) p p with hy
  have hanti : ∀ a i j, codazziInChart C p a i j y = -codazziInChart C p a j i y := by
    intro a i j; unfold codazziInChart; ring
  have h00 : ∀ a, codazziInChart C p a 0 0 y = 0 := fun a => by have := hanti a 0 0; linarith
  have h11 : ∀ a, codazziInChart C p a 1 1 y = 0 := fun a => by have := hanti a 1 1; linarith
  have hinv : 0 < (invMetricInChart p y).det := by
    unfold invMetricInChart
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.2 (metric_det_pos p y)
  have key : codazziNormSq C p = 2 * (invMetricInChart p y).det *
      (codazziInChart C p 0 0 1 y ^ 2 * metricInChart p y 0 0 +
        2 * codazziInChart C p 0 0 1 y * codazziInChart C p 1 0 1 y * metricInChart p y 0 1 +
        codazziInChart C p 1 0 1 y ^ 2 * metricInChart p y 1 1) := by
    unfold codazziNormSq
    simp only [← hy, Fin.sum_univ_two, h00, h11, hanti _ 1 0, Matrix.det_fin_two, metric_symm p y]
    ring
  rw [key] at h
  have h2 := (mul_eq_zero.1 h).resolve_left (by positivity)
  have hd := metric_det_pos p y
  rw [Matrix.det_fin_two, metric_symm p y] at hd
  have hg := metric_diag p y 0
  have hg1 := metric_diag p y 1
  set a := codazziInChart C p 0 0 1 y
  set b := codazziInChart C p 1 0 1 y
  set g00 := metricInChart p y 0 0
  set g01 := metricInChart p y 0 1
  set g11 := metricInChart p y 1 1
  have hb0 : b ^ 2 * (g00 * g11 - g01 * g01) = -(a * g00 + b * g01) ^ 2 := by linear_combination g00 * h2
  have ha0 : a ^ 2 * (g00 * g11 - g01 * g01) = -(a * g01 + b * g11) ^ 2 := by linear_combination g11 * h2
  have hb : b = 0 := by
    have : b ^ 2 ≤ 0 := by
      by_contra hc; push Not at hc
      nlinarith [mul_pos hc hd, sq_nonneg (a * g00 + b * g01)]
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  have ha : a = 0 := by
    have : a ^ 2 ≤ 0 := by
      by_contra hc; push Not at hc
      nlinarith [mul_pos hc hd, sq_nonneg (a * g01 + b * g11)]
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  fin_cases i <;> fin_cases j
  · exact h00 k
  · fin_cases k
    · exact ha
    · exact hb
  · change codazziInChart C p k 1 0 y = 0
    rw [hanti]
    fin_cases k
    · exact neg_eq_zero.2 ha
    · exact neg_eq_zero.2 hb
  · exact h11 k

end Lin
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold

/-! ### Step G: the integrand as a continuous function of the one-jet -/

section Frame

/-- `3 × 3` arrays. -/
abbrev M3 := Fin 3 → Fin 3 → ℝ

/-- Values of a field. -/
def mval (u : Fld) (p : S2) : M3 := fun i j => u i j p

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {F N : S2 → E3} {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

/-- Trace, determinant and Codazzi norm as continuous homogeneous functions of the jet. -/
theorem frame (R : Realizes F N B) : ∃ (T D : S2 × M3 → ℝ) (Q : S2 × Jet → ℝ),
    Continuous T ∧ Continuous D ∧ Continuous Q ∧
    (∀ p (t : ℝ) m, D (p, t • m) = t ^ 2 * D (p, m)) ∧
    (∀ p m e e', D (p, m + (e + e')) - D (p, m) - D (p, e + e') =
      (D (p, m + e) - D (p, m) - D (p, e)) + (D (p, m + e') - D (p, m) - D (p, e'))) ∧
    (∀ p m (t : ℝ) e, D (p, m + t • e) - D (p, m) - D (p, t • e) = t * (D (p, m + e) - D (p, m) - D (p, e))) ∧
    (∀ p (t : ℝ) J, Q (p, t • J) = t ^ 2 * Q (p, J)) ∧
    (∀ (u : Fld) p, (matAt (op u) p).trace = T (p, mval u p) ∧ (matAt (op u) p).det = D (p, mval u p)) ∧
    ∀ u : Fld, (∀ i j (y : E3), y ≠ 0 → ContDiffAt ℝ 1 (u i j) y) →
      ∀ p, codazziNormSq (op u) p = Q (p, jet u p) := by
  obtain ⟨q, hq, hu⟩ := trdet_frame R
  obtain ⟨Q, hQ, hQ2, hQu⟩ := codazzi_frame R
  have hq' : ∀ i j, Continuous fun z : S2 × M3 => q z.1 i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp (hq.comp continuous_fst))
  have hm : ∀ i j, Continuous fun z : S2 × M3 => z.2 i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
  refine ⟨fun z => ∑ i, ∑ j, q z.1 i j * z.2 i j, fun z => ((∑ i, ∑ j, q z.1 i j * z.2 i j) ^ 2 -
      ∑ i, ∑ j, (∑ k, q z.1 i k * z.2 k j) * (∑ k, q z.1 j k * z.2 k i)) / 2, Q, ?_, ?_, hQ, ?_, ?_, ?_, hQ2,
    fun u p => hu u p, hQu⟩
  · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hq' i j).mul (hm i j)
  · exact (((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hq' i j).mul (hm i j)).pow 2).sub (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (continuous_finsetSum _ fun k _ => (hq' i k).mul (hm k j)).mul
          (continuous_finsetSum _ fun k _ => (hq' j k).mul (hm k i)))).div_const 2
  · intro p t m
    simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  · intro p m e e'
    simp only [Pi.add_apply, Fin.sum_univ_three]
    ring
  · intro p m t e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring

/-- Sum of two fields. -/
def fadd (u e : Fld) : Fld := fun i j x => u i j x + e i j x

lemma op_add (u e : Fld) (p : S2) : op (fadd u e) p = op u p + op e p := by
  refine op_eq_of fun v w => ?_
  have h : (inner ℝ ((op u p + op e p) v) w : ℝ) = inner ℝ (op u p v) w + inner ℝ (op e p v) w :=
    inner_add_left _ _ _
  rw [h, op_inner, op_inner, toC_inner, toC_inner, toC_inner]
  simp only [fadd, Fin.sum_univ_three]
  ring

lemma endom_fadd (u e : Fld) (p : S2) (y : E2) (k j : Fin 2) : endomInChart (op (fadd u e)) p y k j =
    endomInChart (op u) p y k j + endomInChart (op e) p y k j := by
  simp only [endom_apply]
  have h := op_add u e ((extChartAt (𝓡 2) p).symm y)
  have h2 : (op (fadd u e) ((extChartAt (𝓡 2) p).symm y) : E2 →L[ℝ] E2) (dInv p y (basisVec2 j)) =
      (op u ((extChartAt (𝓡 2) p).symm y) : E2 →L[ℝ] E2) (dInv p y (basisVec2 j)) +
        (op e ((extChartAt (𝓡 2) p).symm y) : E2 →L[ℝ] E2) (dInv p y (basisVec2 j)) :=
    DFunLike.congr_fun h _
  exact (congrArg (fun z : E2 => (dFwd p y z) k) h2).trans
    (congrArg (fun z : E2 => z k) ((dFwd p y).map_add _ _))

/-- Adding a Codazzi field does not change the Codazzi norm. -/
lemma cod_fadd (R : Realizes F N B) {u e : Fld} (hu : ∀ i j (y : E3), y ≠ 0 → ContDiffAt ℝ 1 (u i j) y)
    (he : ∀ i j (y : E3), y ≠ 0 → ContDiffAt ℝ 1 (e i j) y) (p : S2)
    (h0 : ∀ k i j, codazziInChart (op u) p k i j (extChartAt (𝓡 2) p p) = 0) :
    codazziNormSq (op (fadd u e)) p = codazziNormSq (op e) p := by
  set y := extChartAt (𝓡 2) p p with hy
  have hd : ∀ k i j, partialDeriv2 (fun z => endomInChart (op (fadd u e)) p z k j) i y =
      partialDeriv2 (fun z => endomInChart (op u) p z k j) i y +
        partialDeriv2 (fun z => endomInChart (op e) p z k j) i y := fun k i j => by
    simp only [endom_fadd, partialDeriv2_eq]
    exact pd_add ((op_contDiff R hu p k j).differentiable (by norm_num) y)
      ((op_contDiff R he p k j).differentiable (by norm_num) y) i
  have hc : ∀ k i j, codazziInChart (op (fadd u e)) p k i j y = codazziInChart (op e) p k i j y := by
    intro k i j
    have h1 := h0 k i j
    unfold codazziInChart covDerivEndomInChart at h1 ⊢
    rw [hd, hd]
    simp only [endom_fadd, Fin.sum_univ_two] at h1 ⊢
    linear_combination h1
  unfold codazziNormSq
  simp only [← hy, hc]

end Frame
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold

/-! ### Step G: the regularised infimum is `O(1/n)` -/

section Upper
variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {F N : S2 → E3} {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

lemma Xa_sub {u v : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (a : Fin 3) (x : E3) :
    Xa a (fun x => v x - u x) x = Xa a v x - Xa a u x := by
  have h : ∀ i j, Xr i j (fun x => v x - u x) x = Xr i j v x - Xr i j u x := fun i j => by
    unfold Xr
    rw [fderiv_fun_sub (hv.differentiable (by simp) x) (hu.differentiable (by simp) x)]
    rfl
  fin_cases a
  · exact h 0 1
  · exact h 0 2
  · exact h 1 2

/-- Quadratic smallness of the integrand near the true shape operator. -/
theorem integrand_small (R : Realizes F N B) (hpsd : IsPosSemidefEndom B) {u₀ : Fld}
    (h0 : ∀ i j, ContDiff ℝ ∞ (u₀ i j)) (hs0 : ∀ i j, u₀ i j = u₀ j i) (hB : op u₀ = B) (c : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : Fld) (ε : ℝ), (∀ i j, ContDiff ℝ ∞ (v i j)) → (∀ i j, v i j = v j i) →
      0 ≤ ε → ε ≤ c → (∀ i j (p : S2), |v i j p - u₀ i j p| ≤ ε) →
      (∀ a i j (p : S2), |Xa a (v i j) p - Xa a (u₀ i j) p| ≤ ε) → ∀ p : S2,
      ((matAt (op v) p).det - gaussCurvature p) ^ 2 + codazziNormSq (op v) p + negPartNormSq (op v) p ≤
        K * ε ^ 2 := by
  obtain ⟨T, D, Q, hT, hD, hQ, hD2, hadd, hsm, hQ2, hTD, hcod⟩ := frame R
  obtain ⟨Cn, hCn⟩ := op_norm_le R
  have hmv : Continuous (mval u₀) := continuous_pi fun i => continuous_pi fun j =>
    (h0 i j).continuous.comp continuous_subtype_val
  let P : S2 × M3 → ℝ := fun z => D (z.1, mval u₀ z.1 + z.2) - D (z.1, mval u₀ z.1) - D (z.1, z.2)
  have hP : Continuous P := ((hD.comp (continuous_fst.prodMk ((hmv.comp continuous_fst).add continuous_snd))).sub
    (hD.comp (continuous_fst.prodMk (hmv.comp continuous_fst)))).sub hD
  obtain ⟨M1, hM1, hb1⟩ := hom_bound hP (k := 1) one_ne_zero fun p t J => by
    rw [pow_one]; exact hsm p _ t J
  obtain ⟨M2, hM2, hb2⟩ := hom_bound hD (k := 2) two_ne_zero hD2
  obtain ⟨M3', hM3, hb3⟩ := hom_bound hQ (k := 2) two_ne_zero hQ2
  refine ⟨(M1 + M2 * |c|) ^ 2 + M3' + 2 * (|Cn| * 9) ^ 2, by positivity, fun v ε hv hsv hε hεc h1 h2 p => ?_⟩
  let e : Fld := fun i j x => v i j x - u₀ i j x
  have hve : v = fadd u₀ e := by
    funext i j x; simp only [fadd, e]; ring
  have he : ∀ i j, ContDiff ℝ ∞ (e i j) := fun i j => (hv i j).sub (h0 i j)
  have hm1 : ‖mval e p‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε).2 fun i => (pi_norm_le_iff_of_nonneg hε).2
    fun j => h1 i j p
  have hj1 : ‖jet e p‖ ≤ ε := by
    refine max_le hm1 ((pi_norm_le_iff_of_nonneg hε).2 fun a => (pi_norm_le_iff_of_nonneg hε).2
      fun i => (pi_norm_le_iff_of_nonneg hε).2 fun j => ?_)
    change |Xa a (fun x => v i j x - u₀ i j x) p| ≤ ε
    rw [Xa_sub (h0 i j) (hv i j)]
    exact h2 a i j p
  -- determinant
  have hdet : |(matAt (op v) p).det - gaussCurvature p| ≤ (M1 + M2 * |c|) * ε := by
    have hg : gaussCurvature p = D (p, mval u₀ p) := by
      rw [← (hTD u₀ p).2, hB]; exact (R.gauss p).symm
    have hmv' : mval v p = mval u₀ p + mval e p := by rw [hve]; rfl
    rw [(hTD v p).2, hg, hmv']
    have e1 := hb1 p (mval e p)
    have e2 := hb2 p (mval e p)
    have e3 : D (p, mval u₀ p + mval e p) - D (p, mval u₀ p) = P (p, mval e p) + D (p, mval e p) := by
      simp only [P]; ring
    rw [e3]
    refine (abs_add_le _ _).trans ?_
    have e4 : M1 * ‖mval e p‖ ^ 1 ≤ M1 * ε := by
      rw [pow_one]; exact mul_le_mul_of_nonneg_left hm1 hM1
    have e5 : M2 * ‖mval e p‖ ^ 2 ≤ M2 * |c| * ε := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hM2
      calc ‖mval e p‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hm1 2
        _ = ε * ε := sq ε
        _ ≤ |c| * ε := mul_le_mul_of_nonneg_right (hεc.trans (le_abs_self c)) hε
    linarith
  have hdet2 : ((matAt (op v) p).det - gaussCurvature p) ^ 2 ≤ (M1 + M2 * |c|) ^ 2 * ε ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hdet 2
  -- Codazzi
  have hC1 : ∀ {w : Fld}, (∀ i j, ContDiff ℝ ∞ (w i j)) → ∀ i j (y : E3), y ≠ 0 → ContDiffAt ℝ 1 (w i j) y :=
    fun hw i j y _ => ((hw i j).of_le le_infty1).contDiffAt
  have hcd : codazziNormSq (op v) p ≤ M3' * ε ^ 2 := by
    rw [hve, cod_fadd R (hC1 h0) (hC1 he) p fun k i j => by rw [hB]; exact R.codazzi p k i j _,
      hcod e (hC1 he) p]
    exact (le_abs_self _).trans ((hb3 p _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hj1 2) hM3))
  -- negative part
  have hneg : negPartNormSq (op v) p ≤ 2 * (|Cn| * 9) ^ 2 * ε ^ 2 := by
    have hsa : IsSelfAdjointEndom (op v) := op_selfAdjoint fun i j p => by rw [hsv i j]
    obtain ⟨x, x', l, l', x1, x2, x3, x4, ht, hd⟩ := eig_pair hsa p
    have hop : ‖op e p‖ ≤ |Cn| * 9 * ε := by
      refine (hCn e p).trans ?_
      have hs : ∑ i, ∑ j, |e i j p| ≤ 9 * ε := by
        refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j p).trans (le_of_eq ?_)
        simp; ring
      have hs0 : 0 ≤ ∑ i, ∑ j, |e i j p| := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
      calc Cn * ∑ i, ∑ j, |e i j p| ≤ |Cn| * ∑ i, ∑ j, |e i j p| := mul_le_mul_of_nonneg_right (le_abs_self _) hs0
        _ ≤ |Cn| * (9 * ε) := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
        _ = _ := by ring
    have hl : ∀ (z : TangentSpace (𝓡 2) p) (r : ℝ), (inner ℝ z z : ℝ) = 1 → op v p z = r • z →
        -r ≤ |Cn| * 9 * ε := by
      intro z r hz hr
      have hzn : ‖z‖ = 1 := by
        rw [real_inner_self_eq_norm_sq] at hz
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hz
      have h3 : r = inner ℝ (op v p z) z := by rw [hr, real_inner_smul_left, hz, mul_one]
      have h4 : op v p z = B p z + op e p z := by
        rw [hve, op_add, hB]; rfl
      have h5 : |(inner ℝ (op e p z) z : ℝ)| ≤ |Cn| * 9 * ε := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [hzn, mul_one]
        have := (op e p).le_opNorm z
        rw [hzn, mul_one] at this
        exact this.trans hop
      rw [h4, inner_add_left] at h3
      have h6 := hpsd p z
      have h7 := (abs_le.1 h5).1
      linarith
    have hb : ∀ r : ℝ, -r ≤ |Cn| * 9 * ε → (max (-r) 0) ^ 2 ≤ (|Cn| * 9) ^ 2 * ε ^ 2 := fun r hr => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le hr (by positivity)) 2
    rw [neg_eq, ht, hd, npf_eig]
    have := hb l (hl x l x1 x3)
    have := hb l' (hl x' l' x2 x4)
    linarith
  calc _ ≤ (M1 + M2 * |c|) ^ 2 * ε ^ 2 + M3' * ε ^ 2 + 2 * (|Cn| * 9) ^ 2 * ε ^ 2 :=
        add_le_add (add_le_add hdet2 hcd) hneg
    _ = _ := by ring

/-- The regularised infimum decays like `1/n`. -/
theorem inf_le (R : Realizes F N B) (hpsd : IsPosSemidefEndom B) {u₀ : Fld}
    (h0 : ∀ i j, ContDiff ℝ ∞ (u₀ i j)) (hs0 : ∀ i j, u₀ i j = u₀ j i) (hB : op u₀ = B) :
    ∃ C : ℝ, ∀ n : ℕ, regularizedInf n ≤ C / (n + 1) := by
  obtain ⟨A, c, hA⟩ := poly_approx h0 hs0
  obtain ⟨K, hK, hsmall⟩ := integrand_small R hpsd h0 hs0 hB c
  obtain ⟨hac, hap⟩ := areaDensity_cont R
  obtain ⟨a, ha⟩ := isCompact_univ.exists_bound_of_continuousOn (f := (areaDensity : S2 → ℝ)) hac.continuousOn
  let p₀ : S2 := ⟨basisVec3 0, by simp [basisVec3]⟩
  have hc : 0 ≤ c := by
    have h1 := (hA 0).2.2.1 0 0 p₀
    have h2 := (abs_nonneg _).trans h1
    simpa using h2
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha p₀ trivial)
  set V := ((volume : Measure E3).toSphere).real Set.univ with hV
  refine ⟨V * (K * c ^ 2 * a) + c, fun n => ?_⟩
  obtain ⟨hP, hH, hv1, hv2⟩ := hA n
  have hn : (0 : ℝ) < n + 1 := by positivity
  set ε := c / Real.sqrt (n + 1) with hεd
  have hε : 0 ≤ ε := by positivity
  have hsq : 1 ≤ Real.sqrt (n + 1) := Real.one_le_sqrt.2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hεc : ε ≤ c := div_le_self hc hsq
  have hε2 : ε ^ 2 = c ^ 2 / (n + 1) := by rw [hεd, div_pow, Real.sq_sqrt hn.le]
  have hres : residualObj (A n) ≤ V * (K * ε ^ 2 * a) := by
    have h1 : residualObj (A n) ≤ ∫ _p : S2, K * ε ^ 2 * a ∂(volume : Measure E3).toSphere := by
      unfold residualObj
      refine integral_mono_of_nonneg (Eventually.of_forall fun p => ?_) (integrable_const _)
        (Eventually.of_forall fun p => ?_)
      · refine mul_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (codazziNormSq_nonneg _ p)) ?_) (Real.sqrt_nonneg _)
        unfold negPartNormSq
        positivity
      · have h2 := hsmall (fun i j => ev (A n i j)) ε (fun i j => ev_contDiff _)
          (fun i j => by rw [hP.1.apply j i]) hε hεc hv1 hv2 p
        have h3 : areaDensity p ≤ a := (le_abs_self _).trans (ha p trivial)
        exact mul_le_mul h2 h3 (hap p).le (by positivity)
    rw [integral_const, smul_eq_mul] at h1
    exact h1
  have hle : regularizedInf n ≤ regularizedObj n (A n) := by
    refine csInf_le ⟨0, ?_⟩ ⟨A n, hP, rfl⟩
    rintro r ⟨A', -, rfl⟩
    exact add_nonneg (residual_nonneg A') (mul_nonneg (inv_nonneg.2 hn.le) (tensorH4NormSq_nonneg _))
  refine hle.trans ?_
  unfold regularizedObj
  have h3 : ((n : ℝ) + 1)⁻¹ * tensorH4NormSq (A n) ≤ ((n : ℝ) + 1)⁻¹ * c :=
    mul_le_mul_of_nonneg_left hH (inv_nonneg.2 hn.le)
  refine (add_le_add hres h3).trans (le_of_eq ?_)
  rw [hε2]
  field_simp

end Upper
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold

/-! ### Step G: limits of almost solutions are the shape operator -/

section Limit

lemma tp_symm {A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)} (hA : A.IsSymm) (r s : Fin 3) (x : E3) :
    tp A r s x = tp A s r x := by
  unfold tp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hA.apply k l, if_congr (eq_comm (a := r) (b := l)) rfl rfl, if_congr (eq_comm (a := k) (b := s)) rfl rfl]
  ring

lemma h4_le_tensor (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) (r s : Fin 3) :
    sphereH4NormSq (fun q : S2 => tp A r s q) ≤ tensorH4NormSq A := by
  rw [tensorH4_tp]
  exact (Finset.single_le_sum (f := fun s => sphereH4NormSq (fun q : S2 => tp A r s q))
    (fun s _ => sphereH4NormSq_nonneg _) (Finset.mem_univ s)).trans
    (Finset.single_le_sum (f := fun r => ∑ s, sphereH4NormSq (fun q : S2 => tp A r s q))
      (fun r _ => Finset.sum_nonneg fun s _ => sphereH4NormSq_nonneg _) (Finset.mem_univ r))

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
variable {K : Set E3} {F N : S2 → E3} {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}

theorem limit_eq (h : IsSmoothConvexEmbedding K F) (R : Realizes F N B) (hN : IsOutwardUnitNormal K F N)
    (hpsd : IsPosSemidefEndom B) {u₀ : Fld} (h0 : ∀ i j, ContDiff ℝ ∞ (u₀ i j)) (hB : op u₀ = B)
    {A : ℕ → Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)} (hA : ∀ n, (A n).IsSymm) {M : ℝ}
    (hM : ∀ n, tensorH4NormSq (A n) ≤ M) (hres : Tendsto (fun n => residualObj (A n)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U : Fld, op U = B ∧ Continuous (mval U) ∧
      TendstoUniformly (fun n p => mval (tp (A (φ n))) p) (mval U) atTop := by
  obtain ⟨φ, hφ, U', hU1, hU2, hU3⟩ := sobolev_compact (ι := Fin 3 × Fin 3)
    (u := fun ij n => tp (A n) ij.1 ij.2) (fun ij n => tp_contDiff _ _ _) (M := M)
    fun ij n => (h4_le_tensor (A n) ij.1 ij.2).trans (hM n)
  let U : Fld := fun i j => U' (i, j)
  have hUc : ∀ i j (y : E3), y ≠ 0 → ContDiffAt ℝ 1 (U i j) y := fun i j => hU1 (i, j)
  have hjet : TendstoUniformly (fun n p => jet (tp (A (φ n))) p) (jet U) atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    have e1 : ∀ᶠ n in atTop, ∀ ij : Fin 3 × Fin 3, ∀ p : S2,
        dist (U' ij p) (tp (A (φ n)) ij.1 ij.2 p) < ε :=
      eventually_all.2 fun ij => Metric.tendstoUniformly_iff.1 (hU2 ij) ε hε
    have e2 : ∀ᶠ n in atTop, ∀ (ij : Fin 3 × Fin 3) (a : Fin 3), ∀ p : S2,
        dist (Xa a (U' ij) p) (Xa a (tp (A (φ n)) ij.1 ij.2) p) < ε :=
      eventually_all.2 fun ij => eventually_all.2 fun a => Metric.tendstoUniformly_iff.1 (hU3 ij a) ε hε
    filter_upwards [e1, e2] with n h1 h2 p
    refine max_lt ?_ ?_
    · exact (dist_pi_lt_iff hε).2 fun i => (dist_pi_lt_iff hε).2 fun j => h1 (i, j) p
    · exact (dist_pi_lt_iff hε).2 fun a => (dist_pi_lt_iff hε).2 fun i => (dist_pi_lt_iff hε).2 fun j =>
        h2 (i, j) a p
  have hjc : Continuous (jet U) := by
    refine hjet.continuous (Frequently.of_forall fun n => ?_)
    refine (continuous_pi fun i => continuous_pi fun j => ?_).prodMk
      (continuous_pi fun a => continuous_pi fun i => continuous_pi fun j => ?_)
    · exact (tp_contDiff _ _ _).continuous.comp continuous_subtype_val
    · exact (Xa_contDiff (tp_contDiff _ _ _) a).continuous.comp continuous_subtype_val
  have hmc : Continuous (mval U) := continuous_fst.comp hjc
  have hmu : TendstoUniformly (fun n p => mval (tp (A (φ n))) p) (mval U) atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.1 hjet ε hε] with n hn p
    exact lt_of_le_of_lt (le_max_left _ _) (hn p)
  refine ⟨φ, hφ, U, ?_, hmc, hmu⟩
  -- the integrand
  obtain ⟨T, D, Q, hT, hD, hQ, -, -, -, -, hTD, hcod⟩ := frame R
  obtain ⟨hac, hap⟩ := areaDensity_cont R
  have hm0 : Continuous (mval u₀) := continuous_pi fun i => continuous_pi fun j =>
    (h0 i j).continuous.comp continuous_subtype_val
  have hκ : ∀ p, gaussCurvature p = D (p, mval u₀ p) := fun p => by
    rw [← (hTD u₀ p).2, hB]; exact (R.gauss p).symm
  let q : S2 × Jet → ℝ := fun z => ((D (z.1, z.2.1) - D (z.1, mval u₀ z.1)) ^ 2 + Q z +
    npf (T (z.1, z.2.1)) (D (z.1, z.2.1))) * areaDensity z.1
  have hz : Continuous fun z : S2 × Jet => (z.1, z.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hq : Continuous q := ((((hD.comp hz).sub (hD.comp (continuous_fst.prodMk
    (hm0.comp continuous_fst)))).pow 2).add hQ |>.add
      (npf_continuous.comp ((hT.comp hz).prodMk (hD.comp hz)))).mul (hac.comp continuous_fst)
  have hqe : ∀ u : Fld, (∀ i j (y : E3), y ≠ 0 → ContDiffAt ℝ 1 (u i j) y) → ∀ p : S2,
      q (p, jet u p) = (((matAt (op u) p).det - gaussCurvature p) ^ 2 + codazziNormSq (op u) p +
        negPartNormSq (op u) p) * areaDensity p := fun u hu p => by
    rw [neg_eq, (hTD u p).1, (hTD u p).2, hcod u hu p, hκ]; rfl
  have hnn : ∀ (C : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (p : S2),
      0 ≤ negPartNormSq C p := fun C p => by unfold negPartNormSq; positivity
  have hresq : ∀ n, residualObj (A n) = ∫ p : S2, q (p, jet (tp (A n)) p) ∂(volume : Measure E3).toSphere := by
    intro n
    unfold residualObj
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have := hqe (tp (A n)) (fun i j y _ => ((tp_contDiff _ i j).of_le le_infty1).contDiffAt) p
    rw [← op_tp] at this
    exact this.symm
  have hjn : ∀ n, Continuous (jet (tp (A n))) := fun n =>
    (continuous_pi fun i => continuous_pi fun j =>
      (tp_contDiff _ _ _).continuous.comp continuous_subtype_val).prodMk
      (continuous_pi fun a => continuous_pi fun i => continuous_pi fun j =>
        (Xa_contDiff (tp_contDiff _ _ _) a).continuous.comp continuous_subtype_val)
  let W : S2 → ℝ := fun p => q (p, jet U p)
  have hWc : Continuous W := hq.comp (continuous_id.prodMk hjc)
  have hint : ∀ {f : S2 → ℝ}, Continuous f → Integrable f (volume : Measure E3).toSphere := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hW0 : ∀ p, 0 ≤ W p := fun p => by
    change 0 ≤ q (p, jet U p)
    rw [hqe U hUc p]
    exact mul_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (codazziNormSq_nonneg _ p)) (hnn _ p)) (hap p).le
  set V := ((volume : Measure E3).toSphere).real Set.univ with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hWi : ∫ p, W p ∂(volume : Measure E3).toSphere = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) (integral_nonneg hW0)
    have hδ : 0 < η / (1 + V) := by positivity
    obtain ⟨n₀, hn₀⟩ := unif_comp hq hjc hjet _ hδ
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ((hres.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hδ))
    have e1 := hn₀ (max n₀ n₁) (le_max_left _ _)
    have e2 : residualObj (A (φ (max n₀ n₁))) < η / (1 + V) := hn₁ _ (le_max_right _ _)
    set m := φ (max n₀ n₁) with hm
    have hcm : Continuous fun p : S2 => q (p, jet (tp (A m)) p) := hq.comp (continuous_id.prodMk (hjn m))
    have e3 : ∫ p, W p ∂(volume : Measure E3).toSphere ≤
        ∫ p, (q (p, jet (tp (A m)) p) + η / (1 + V)) ∂(volume : Measure E3).toSphere := by
      refine integral_mono (hint hWc) (hint (hcm.add continuous_const)) fun p => ?_
      have := (abs_lt.1 (e1 p)).1
      change q (p, jet U p) ≤ _
      linarith
    rw [integral_add (hint hcm) (integrable_const _), ← hresq, integral_const, smul_eq_mul, ← hV] at e3
    have e4 : η / (1 + V) + V * (η / (1 + V)) = η := by field_simp
    linarith
  have hall : ∀ p, (matAt (op U) p).det = gaussCurvature p ∧ codazziNormSq (op U) p = 0 ∧
      negPartNormSq (op U) p = 0 := fun p => by
    have e1 : q (p, jet U p) = 0 := zero_of_int hWc hW0 hWi p
    rw [hqe U hUc p] at e1
    have e2 := (mul_eq_zero.1 e1).resolve_right (hap p).ne'
    have a1 := sq_nonneg ((matAt (op U) p).det - gaussCurvature p)
    have a2 := codazziNormSq_nonneg (op U) p
    have a3 := hnn (op U) p
    refine ⟨?_, by linarith, by linarith⟩
    have : ((matAt (op U) p).det - gaussCurvature p) ^ 2 = 0 := by linarith
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have hsym : ∀ i j (p : S2), U i j p = U j i p := fun i j p => by
    refine tendsto_nhds_unique ((hU2 (i, j)).tendsto_at p) ?_
    refine ((hU2 (j, i)).tendsto_at p).congr fun n => ?_
    exact tp_symm (hA _) j i p
  have hsa := op_selfAdjoint hsym
  obtain ⟨F', N', R'⟩ := R.bonnet (B' := op U) (op_contDiff R hUc) hsa (fun p => (hall p).1)
    fun p k i j => cod_zero (hall p).2.1 k i j
  exact realizes_rigid h R hN hpsd R' fun p v => psd_of_neg hsa (hall p).2.2 v

end Limit
end M283568

namespace M283568
open OMA.S_mo_283568 Bundle Filter Topology Metric MeasureTheory
open scoped Bundle ContDiff Manifold

section Final
variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]

/-- Uniform convergence of the regularised approximants and of their defects. -/
theorem approx_converges {K : Set E3} {F : S2 → E3} (h : IsSmoothConvexEmbedding K F)
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (hE : IsExtrinsicShapeOperator K F B) (hI : IsIntrinsicShapeOperator B)
    (A : ℕ → Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) (hA : ∀ n, IsApproxMinimizer n (A n)) :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : S2, ‖polyShapeOp (A n) p - B p‖ < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : S2,
      |umbilicDefect (polyShapeOp (A n)) p - umbilicDefect B p| < ε) := by
  obtain ⟨N, hN, hshape⟩ := hE
  have R : Realizes F N B :=
    ⟨h.2.2.2.1.of_le le_infty3, hN.1.of_le le_infty2, h.2.2.2.2.2.2, fun p => (hN.2 p).1,
      fun p => (hN.2 p).2.1, hshape⟩
  have hpsd := hI.2.2.1
  obtain ⟨u₀, h0, hs0, hB⟩ := exists_fld R h.2.2.2.1 hN.1
  obtain ⟨C, hC⟩ := inf_le R hpsd h0 hs0 hB
  have hobj : ∀ n : ℕ, residualObj (A n) + ((n : ℝ) + 1)⁻¹ * tensorH4NormSq (A n) ≤ ((n : ℝ) + 1)⁻¹ * (C + 1) :=
    fun n => by
      refine ((hA n).2.trans (add_le_add (hC n) le_rfl)).trans (le_of_eq ?_)
      rw [div_eq_mul_inv]; ring
  have hinv : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := fun n => by positivity
  have hH : ∀ n, tensorH4NormSq (A n) ≤ C + 1 := fun n =>
    le_of_mul_le_mul_left (by linarith [hobj n, residual_nonneg (A n)]) (hinv n)
  have hres : Tendsto (fun n => residualObj (A n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (C + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (C + 1)
      simpa [one_div] using this
    refine squeeze_zero (fun n => residual_nonneg _) (fun n => ?_) h1
    have := mul_nonneg (hinv n).le (tensorH4NormSq_nonneg (A n))
    linarith [hobj n]
  obtain ⟨T, D, Q, hT, hD, -, -, -, -, -, hTD, -⟩ := frame R
  obtain ⟨Cn, hCn⟩ := op_norm_le R
  let Df : S2 × M3 → ℝ := fun z => Real.sqrt ((T z ^ 2 - 4 * D z) / 2)
  have hDf : Continuous Df := Real.continuous_sqrt.comp
    (((hT.pow 2).sub (continuous_const.mul hD)).div_const 2)
  have hdef : ∀ (u : Fld) p, umbilicDefect (op u) p = Df (p, mval u p) := fun u p => by
    simp only [Df]
    rw [← (hTD u p).1, ← (hTD u p).2]; rfl
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p : S2, ‖polyShapeOp (A n) p - B p‖ < ε ∧
      |umbilicDefect (polyShapeOp (A n)) p - umbilicDefect B p| < ε := by
    intro ε hε
    by_contra hcon
    obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    obtain ⟨φ, hφ, U, hU, hUc, hUu⟩ := limit_eq h R hN hpsd h0 hB (A := A ∘ ψ) (fun n => (hA _).1.1)
      (fun n => hH _) (hres.comp hψ.tendsto_atTop)
    obtain ⟨n₀, hn₀⟩ := unif_comp hDf hUc hUu ε hε
    have hη : 0 < ε / (|Cn| * 9 + 1) := by positivity
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hUu _ hη)
    refine hbad (φ (max n₀ n₁)) fun p => ?_
    have e1 := hn₀ (max n₀ n₁) (le_max_left _ _) p
    have e2 := hn₁ (max n₀ n₁) (le_max_right _ _) p
    set m := ψ (φ (max n₀ n₁)) with hm
    have e2' : dist (mval U p) (mval (tp (A m)) p) < ε / (|Cn| * 9 + 1) := e2
    have e1' : |Df (p, mval (tp (A m)) p) - Df (p, mval U p)| < ε := e1
    rw [op_tp]
    refine ⟨?_, by rw [← hU, hdef, hdef]; exact e1'⟩
    let e : Fld := fun i j x => tp (A m) i j x - U i j x
    have he : tp (A m) = fadd U e := by funext i j x; simp only [fadd, e]; ring
    have h3 : op (tp (A m)) p - B p = op e p := by
      rw [he, op_add, hU]; exact add_sub_cancel_left _ _
    rw [h3]
    have h4 : ∀ i j, |e i j p| ≤ ε / (|Cn| * 9 + 1) := fun i j => by
      have h5 : dist (mval U p i j) (mval (tp (A m)) p i j) ≤ dist (mval U p) (mval (tp (A m)) p) :=
        (dist_le_pi_dist (mval U p i) (mval (tp (A m)) p i) j).trans (dist_le_pi_dist _ _ i)
      rw [dist_comm, Real.dist_eq] at h5
      exact h5.trans e2'.le
    have hs : ∑ i, ∑ j, |e i j p| ≤ 9 * (ε / (|Cn| * 9 + 1)) := by
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h4 i j).trans (le_of_eq ?_)
      simp; ring
    have hs0 : 0 ≤ ∑ i, ∑ j, |e i j p| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    calc ‖op e p‖ ≤ Cn * ∑ i, ∑ j, |e i j p| := hCn e p
      _ ≤ |Cn| * ∑ i, ∑ j, |e i j p| := mul_le_mul_of_nonneg_right (le_abs_self _) hs0
      _ ≤ |Cn| * (9 * (ε / (|Cn| * 9 + 1))) := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      _ = ε * ((|Cn| * 9) / (|Cn| * 9 + 1)) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 (by linarith)) hε
      _ = ε := mul_one _
  constructor
  · intro ε hε
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (key ε hε)
    exact ⟨n₀, fun n hn p => (hn₀ n hn p).1⟩
  · intro ε hε
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (key ε hε)
    exact ⟨n₀, fun n hn p => (hn₀ n hn p).2⟩

end Final
end M283568

theorem OMA.solution : type_of% @OMA.S_mo_283568.main := by
  intro _ _ K F h
  exact M283568.main_of h M283568.residual_nonneg (M283568.shape_unique h)
    (M283568.approx_converges h)

