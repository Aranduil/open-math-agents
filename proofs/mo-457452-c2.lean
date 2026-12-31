import OMAStatements.S_mo_457452_c2
-- Upstream: lefttosolve statements/mo-457452-c2.lean (declaration OMA.S_mo_457452_c2.main)
-- Credit: @TataSatyaPratheek
-- Idea: `area` ignores `g` (Hausdorff measure needs an EMetricSpace, so the Euclidean one is used);
-- scaling the pulled-back round metric by a large constant makes the Cheeger constant exceed the bound.

namespace OMA.MO457452C2

open Bundle Manifold MeasureTheory Set ContinuousLinearMap
open scoped ContDiff ENNReal Manifold

open OMA.S_mo_457452_c2

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)

instance factE3 : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

noncomputable def D (x : Sphere) : E2 →L[ℝ] E3 :=
  mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : Sphere → E3) x

lemma D_injective (x : Sphere) : Function.Injective (D x) :=
  mfderiv_coe_sphere_injective (n := 2) x

noncomputable def B3 : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ

lemma B3_apply (a b : E3) : B3 a b = inner ℝ a b := rfl

noncomputable def Lc : (E2 →L[ℝ] E3) →L[ℝ] (E3 →L[ℝ] ℝ) →L[ℝ] (E2 →L[ℝ] ℝ) :=
  (compL ℝ E2 E3 ℝ).flip

noncomputable def Φ (c : ℝ) (P : E2 →L[ℝ] E3) : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  c • (Lc P).comp (B3.comp P)

lemma Φ_apply (c : ℝ) (P : E2 →L[ℝ] E3) (v w : E2) : Φ c P v w = c * inner ℝ (P v) (P w) := rfl

noncomputable def gin (c : ℝ) (x : Sphere) :
    TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ := Φ c (D x)

lemma gin_apply (c : ℝ) (x : Sphere) (v w : TangentSpace (𝓡 2) x) :
    gin c x v w = c * inner ℝ (D x v) (D x w) := rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
lemma Φ_contDiff (c : ℝ) : ContDiff ℝ ∞ (Φ c) := by
  rw [contDiff_clm_apply_iff]
  intro v
  rw [contDiff_clm_apply_iff]
  intro w
  have hv : ContDiff ℝ ∞ (fun P : E2 →L[ℝ] E3 => P v) := contDiff_id.clm_apply contDiff_const
  have hw : ContDiff ℝ ∞ (fun P : E2 →L[ℝ] E3 => P w) := contDiff_id.clm_apply contDiff_const
  simp only [Φ_apply]
  exact contDiff_const.mul (hv.inner ℝ hw)

lemma big_of_small {c : ℝ} (hc : 0 < c) {t : ℝ} (ht0 : 0 ≤ t) (ht : c * t ^ 2 < 1) :
    t ≤ 1 + c⁻¹ := by
  by_contra h
  push_neg at h
  have h1 : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  have h2 : c + 1 < c * t := by nlinarith
  nlinarith

noncomputable def gmet (c : ℝ) (hc : 0 < c) : SmoothMetric where
  inner x := gin c x
  symm x v w := by
    rw [gin_apply, gin_apply, real_inner_comm]
  pos x v hv := by
    have h1 : D x v ≠ 0 := by
      intro h
      apply hv
      apply D_injective x
      rw [h]; exact (map_zero (D x)).symm
    rw [gin_apply]
    exact mul_pos hc (real_inner_self_pos.2 h1)
  isVonNBounded x := by
    simp only [gin_apply]
    change Bornology.IsVonNBounded ℝ {v : E2 | c * inner ℝ (D x v) (D x v) < 1}
    obtain ⟨K, -, hK⟩ := (D x).toLinearMap.injective_iff_antilipschitz.mp
      (D_injective x)
    rw [NormedSpace.isVonNBounded_iff]
    refine (hK.isBounded_preimage (Metric.isBounded_closedBall (x := (0 : E3))
      (r := 1 + c⁻¹))).subset ?_
    intro v hv
    simp only [mem_setOf_eq, real_inner_self_eq_norm_sq] at hv
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact big_of_small hc (norm_nonneg _) hv
  contMDiff := by
    intro x₀
    rw [contMDiffAt_section]
    have hP := (contMDiff_coe_sphere (E := E3) (n := 2) (m := ω) x₀).mfderiv_const
      (m := ∞) le_top
    refine ((Φ_contDiff c).comp_contMDiffAt hP).congr_of_eventuallyEq ?_
    filter_upwards [chart_source_mem_nhds (EuclideanSpace ℝ (Fin 2)) x₀] with x hx
    ext v w
    simp [hom_trivializationAt_apply, inCoordinates, inTangentCoordinates, Φ_apply]
    rw [Trivialization.linearMapAt_apply, if_pos (by simpa [hom_trivializationAt_baseSet] using hx)]
    simp [hom_trivializationAt_apply, inCoordinates, gin_apply, Φ_apply, B3_apply, D]
    left; rfl

lemma norm_tangent (c : ℝ) (hc : 0 < c) (x : Sphere) (v : TangentSpace (𝓡 2) x) :
    letI : RiemannianBundle (fun x : Sphere ↦ TangentSpace (𝓡 2) x) :=
      ⟨(gmet c hc).toContinuousRiemannianMetric.toRiemannianMetric⟩
    ‖v‖ₑ = ENNReal.ofReal (√c) * ‖D x v‖ₑ := by
  letI : RiemannianBundle (fun x : Sphere ↦ TangentSpace (𝓡 2) x) :=
    ⟨(gmet c hc).toContinuousRiemannianMetric.toRiemannianMetric⟩
  rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  rw [norm_eq_sqrt_real_inner]
  have : inner ℝ v v = c * inner ℝ (D x v) (D x v) := rfl
  rw [this, real_inner_self_eq_norm_sq, Real.sqrt_mul hc.le, Real.sqrt_sq (norm_nonneg _)]

lemma edist_lower (c : ℝ) (hc : 0 < c) (x y : Sphere) :
    ENNReal.ofReal (√c) * edist (x : E3) (y : E3) ≤
      @edist Sphere (intrinsicMetric (gmet c hc)).toEDist x y := by
  letI : RiemannianBundle (fun x : Sphere ↦ TangentSpace (𝓡 2) x) :=
    ⟨(gmet c hc).toContinuousRiemannianMetric.toRiemannianMetric⟩
  show _ ≤ riemannianEDist (𝓡 2) x y
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨γ, hγ0, hγ1, hγs, hγl, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
  refine lt_of_le_of_lt ?_ hγl
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  have hη : ContDiffOn ℝ 1 (Subtype.val ∘ γ : ℝ → E3) (Icc 0 1) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact ((contMDiff_coe_sphere (n := 2)).comp hγs).contMDiffOn
  have key := enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hη zero_le_one
  have e1 : edist (x : E3) (y : E3) = ‖(Subtype.val ∘ γ) 1 - (Subtype.val ∘ γ) 0‖ₑ := by
    simp only [Function.comp_apply, hγ0, hγ1]
    rw [edist_comm, edist_eq_enorm_sub]
  rw [e1]
  calc ENNReal.ofReal √c * ‖(Subtype.val ∘ γ) 1 - (Subtype.val ∘ γ) 0‖ₑ
      ≤ ENNReal.ofReal √c * ∫⁻ t in Icc (0:ℝ) 1,
          ‖derivWithin (Subtype.val ∘ γ) (Icc 0 1) t‖ₑ := by gcongr
    _ = ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal √c *
          ‖derivWithin (Subtype.val ∘ γ) (Icc 0 1) t‖ₑ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ _ := by
      apply setLIntegral_mono' measurableSet_Icc (fun t ht => ?_)
      rw [norm_tangent c hc (γ t) (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc 0 1) t 1)]
      apply le_of_eq
      congr 2
      have hcomp : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) (Subtype.val ∘ γ) (Icc 0 1) t =
          (mfderiv (𝓡 2) 𝓘(ℝ, E3) Subtype.val (γ t)).comp
            (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc 0 1) t) := by
        apply mfderiv_comp_mfderivWithin
        · exact (contMDiff_coe_sphere (n := 2) (γ t)).mdifferentiableAt one_ne_zero
        · exact ((hγs.mdifferentiable one_ne_zero) t).mdifferentiableWithinAt
        · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
          exact uniqueDiffOn_Icc zero_lt_one t ht
      rw [← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin, hcomp]
      rfl

lemma length_lower (c : ℝ) (hc : 0 < c) (cut : Cut) (t : unitInterval) :
    2 * (ENNReal.ofReal √c * edist (cut.curve 0 : E3) (cut.curve t : E3)) ≤
      length (gmet c hc) cut := by
  unfold length
  letI : PseudoEMetricSpace Sphere := intrinsicMetric (gmet c hc)
  have h0 := edist_lower c hc (cut.curve 0) (cut.curve t)
  have h1 : ENNReal.ofReal √c * edist (cut.curve 0 : E3) (cut.curve t : E3) ≤
      @edist Sphere (intrinsicMetric (gmet c hc)).toEDist (cut.curve t) (cut.curve 1) := by
    rw [show (cut.curve 0 : E3) = cut.curve 1 from congrArg Subtype.val cut.closed,
      edist_comm (cut.curve 1 : E3)]
    exact edist_lower c hc (cut.curve t) (cut.curve 1)
  have hsum := eVariationOn.Icc_add_Icc (fun t => cut.curve t) (s := univ)
    (unitInterval.nonneg' (t := t)) (unitInterval.le_one' (t := t)) (mem_univ t)
  have hA := eVariationOn.edist_le (fun t => cut.curve t) (s := univ ∩ Icc 0 t) (x := 0) (y := t)
    ⟨trivial, le_rfl, unitInterval.nonneg'⟩ ⟨trivial, unitInterval.nonneg', le_rfl⟩
  have hB := eVariationOn.edist_le (fun t => cut.curve t) (s := univ ∩ Icc t 1) (x := t) (y := 1)
    ⟨trivial, le_rfl, unitInterval.le_one'⟩ ⟨trivial, unitInterval.le_one', le_rfl⟩
  have hM := eVariationOn.mono (fun t => cut.curve t) (inter_subset_left (s := univ)
    (t := Icc (0 : unitInterval) 1))
  calc 2 * (ENNReal.ofReal √c * edist (cut.curve 0 : E3) (cut.curve t : E3))
      = ENNReal.ofReal √c * edist (cut.curve 0 : E3) (cut.curve t : E3) +
        ENNReal.ofReal √c * edist (cut.curve 0 : E3) (cut.curve t : E3) := two_mul _
    _ ≤ @edist Sphere (intrinsicMetric (gmet c hc)).toEDist (cut.curve 0) (cut.curve t) +
        @edist Sphere (intrinsicMetric (gmet c hc)).toEDist (cut.curve t) (cut.curve 1) :=
        add_le_add h0 h1
    _ ≤ _ := (add_le_add hA hB).trans (hsum.le.trans hM)

/-! ### Geometry of the round sphere: caps, Lambert-type parametrisation -/

noncomputable def e3v : E3 := EuclideanSpace.single 2 1

lemma nsq3 (y : E3) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

lemma e3v0 : e3v 0 = 0 := by simp [e3v]
lemma e3v1 : e3v 1 = 0 := by simp [e3v]
lemma e3v2 : e3v 2 = 1 := by simp [e3v]
lemma norm_e3v : ‖e3v‖ = 1 := by simp [e3v]

def qf (w : Fin 2 → ℝ) : ℝ := w 0 ^ 2 + w 1 ^ 2

noncomputable def Lam (w : Fin 2 → ℝ) : E3 :=
  (√(1 - qf w / 4) * w 0) • EuclideanSpace.single 0 1 +
    (√(1 - qf w / 4) * w 1) • EuclideanSpace.single 1 1 + (1 - qf w / 2) • e3v

lemma Lam0 (w : Fin 2 → ℝ) : Lam w 0 = √(1 - qf w / 4) * w 0 := by simp [Lam, e3v]
lemma Lam1 (w : Fin 2 → ℝ) : Lam w 1 = √(1 - qf w / 4) * w 1 := by simp [Lam, e3v]
lemma Lam2 (w : Fin 2 → ℝ) : Lam w 2 = 1 - qf w / 2 := by simp [Lam, e3v]

lemma Lam_norm {w : Fin 2 → ℝ} (hq : qf w ≤ 4) : ‖Lam w‖ = 1 := by
  have hs : √(1 - qf w / 4) ^ 2 = 1 - qf w / 4 := Real.sq_sqrt (by linarith)
  have h : ‖Lam w‖ ^ 2 = 1 := by
    rw [nsq3, Lam0, Lam1, Lam2]
    unfold qf at hs ⊢
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * hs
  rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_one]

lemma Lam_dist_sq {w : Fin 2 → ℝ} (hq : qf w ≤ 4) : ‖Lam w - e3v‖ ^ 2 = qf w := by
  have hs : √(1 - qf w / 4) ^ 2 = 1 - qf w / 4 := Real.sq_sqrt (by linarith)
  rw [nsq3]
  simp only [PiLp.sub_apply, Lam0, Lam1, Lam2, e3v0, e3v1, e3v2]
  unfold qf at hs ⊢
  linear_combination (w 0 ^ 2 + w 1 ^ 2) * hs

lemma dist_e3_sq (y : E3) (hy : ‖y‖ = 1) : ‖y - e3v‖ ^ 2 = 2 - 2 * y 2 := by
  have h := nsq3 y
  rw [hy] at h
  rw [nsq3]
  simp only [PiLp.sub_apply, e3v0, e3v1, e3v2]
  linear_combination (-1 : ℝ) * h

lemma Lam_surj (y : E3) (hy : ‖y‖ = 1) (hy2 : -1 < y 2) :
    ∃ w, Lam w = y ∧ qf w = ‖y - e3v‖ ^ 2 := by
  have h := nsq3 y
  rw [hy] at h
  have hpos : 0 < 1 + y 2 := by linarith
  set k := √(2 / (1 + y 2)) with hk
  have hk2 : k ^ 2 = 2 / (1 + y 2) := Real.sq_sqrt (by positivity)
  have h01 : y 0 ^ 2 + y 1 ^ 2 = (1 - y 2) * (1 + y 2) := by linear_combination (-1 : ℝ) * h
  have hq : qf ![k * y 0, k * y 1] = 2 - 2 * y 2 := by
    simp only [qf, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_pow, mul_pow, ← mul_add, hk2, h01]
    field_simp <;> ring
  refine ⟨![k * y 0, k * y 1], ?_, ?_⟩
  · have hs : √(1 - qf ![k * y 0, k * y 1] / 4) = √((1 + y 2) / 2) := by
      rw [hq]; congr 1; ring
    have hsk : √((1 + y 2) / 2) * k = 1 := by
      rw [hk, ← Real.sqrt_mul (by positivity)]
      rw [show (1 + y 2) / 2 * (2 / (1 + y 2)) = 1 by field_simp]
      exact Real.sqrt_one
    have hz : ‖Lam ![k * y 0, k * y 1] - y‖ ^ 2 = 0 := by
      rw [nsq3]
      simp only [PiLp.sub_apply, Lam0, Lam1, Lam2]
      rw [hs, hq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have e0 : √((1 + y 2) / 2) * (k * y 0) = y 0 := by rw [← mul_assoc, hsk, one_mul]
      have e1 : √((1 + y 2) / 2) * (k * y 1) = y 1 := by rw [← mul_assoc, hsk, one_mul]
      rw [e0, e1]
      ring
    have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 hz
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  · rw [hq, dist_e3_sq y hy]

noncomputable def σ (q : E3) : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ (q - e3v))ᗮ.reflection

lemma σ_inv (q z : E3) : σ q (σ q z) = z := Submodule.reflection_reflection _ z

lemma σ_q {q : E3} (hq : ‖q‖ = 1) : σ q q = e3v :=
  Submodule.reflection_sub (by rw [hq, norm_e3v])

lemma σ_e3 {q : E3} (hq : ‖q‖ = 1) : σ q e3v = q := by
  have := σ_inv q q
  rw [σ_q hq] at this
  exact this

lemma norm_sphere (x : Sphere) : ‖(x : E3)‖ = 1 := norm_eq_of_mem_sphere x

lemma qf_le {w : Fin 2 → ℝ} {r : ℝ} (hr : 0 ≤ r) (hw : w ∈ Metric.closedBall (0 : Fin 2 → ℝ) r) :
    qf w ≤ 2 * r ^ 2 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr] at hw
  have h0 := abs_le.1 ((Real.norm_eq_abs _).symm ▸ hw 0)
  have h1 := abs_le.1 ((Real.norm_eq_abs _).symm ▸ hw 1)
  unfold qf
  nlinarith [h0.1, h0.2, h1.1, h1.2]

lemma cap_subset (p : Sphere) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) :
    Subtype.val '' {x : Sphere | ‖(x : E3) - p‖ ≤ r} ⊆
      (fun w => σ p (Lam w)) '' Metric.closedBall (0 : Fin 2 → ℝ) r := by
  rintro _ ⟨x, hx, rfl⟩
  simp only [mem_setOf_eq] at hx
  set y := σ p x with hy
  have hyn : ‖y‖ = 1 := by rw [hy, LinearIsometryEquiv.norm_map, norm_sphere]
  have hyd : ‖y - e3v‖ = ‖(x : E3) - p‖ := by
    rw [hy, ← σ_q (norm_sphere p), ← map_sub, LinearIsometryEquiv.norm_map]
  have hd2 := dist_e3_sq y hyn
  have hle : ‖y - e3v‖ ^ 2 ≤ r ^ 2 := by
    rw [hyd]; exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hy2 : -1 < y 2 := by nlinarith
  obtain ⟨w, hw, hqw⟩ := Lam_surj y hyn hy2
  refine ⟨w, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr0]
    have hq : qf w ≤ r ^ 2 := hqw ▸ hle
    unfold qf at hq
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨by nlinarith [sq_nonneg (w 1)], by nlinarith [sq_nonneg (w 1)]⟩
    · rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨by nlinarith [sq_nonneg (w 0)], by nlinarith [sq_nonneg (w 0)]⟩
  · simp only [hw, hy, σ_inv]

lemma Lam_contDiffOn : ContDiffOn ℝ 1 Lam (Metric.closedBall (0 : Fin 2 → ℝ) 1) := by
  have h0 : ContDiff ℝ 1 (fun w : Fin 2 → ℝ => w 0) := contDiff_apply ℝ ℝ 0
  have h1 : ContDiff ℝ 1 (fun w : Fin 2 → ℝ => w 1) := contDiff_apply ℝ ℝ 1
  have hq : ContDiff ℝ 1 qf := by
    unfold qf
    exact (h0.pow 2).add (h1.pow 2)
  have hs : ContDiffOn ℝ 1 (fun w => √(1 - qf w / 4)) (Metric.closedBall (0 : Fin 2 → ℝ) 1) := by
    refine ContDiffOn.sqrt (contDiffOn_const.sub (hq.contDiffOn.div_const 4)) (fun w hw => ?_)
    have := qf_le zero_le_one hw
    exact ne_of_gt (by linarith)
  unfold Lam
  exact (((hs.mul h0.contDiffOn).smul contDiffOn_const).add
    ((hs.mul h1.contDiffOn).smul contDiffOn_const)).add
    ((contDiffOn_const.sub (hq.contDiffOn.div_const 2)).smul contDiffOn_const)

lemma cap_measure : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (p : Sphere) (r : ℝ), 0 ≤ r → r ≤ 1 →
    μH[2] (Subtype.val '' {x : Sphere | ‖(x : E3) - p‖ ≤ r} : Set E3) ≤ K * ENNReal.ofReal r := by
  obtain ⟨K₀, hK₀⟩ := Lam_contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _)
    (isCompact_closedBall _ _)
  refine ⟨(K₀ : ℝ≥0∞) ^ (2:ℝ) * 4, ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)
      (by norm_num)
  intro p r hr0 hr1
  have hL : LipschitzOnWith K₀ (fun w => σ p (Lam w)) (Metric.closedBall (0 : Fin 2 → ℝ) r) := by
    have := ((σ (p : E3)).lipschitz.comp_lipschitzOnWith hK₀).mono
      (Metric.closedBall_subset_closedBall hr1)
    rw [one_mul] at this
    exact this
  have hH : (μH[2] : Measure (Fin 2 → ℝ)) = volume := by
    have := hausdorffMeasure_pi_real (ι := Fin 2)
    simpa using this
  calc μH[2] (Subtype.val '' {x : Sphere | ‖(x : E3) - p‖ ≤ r} : Set E3)
      ≤ μH[2] ((fun w => σ p (Lam w)) '' Metric.closedBall (0 : Fin 2 → ℝ) r) :=
        measure_mono (cap_subset p hr0 hr1)
    _ ≤ (K₀ : ℝ≥0∞) ^ (2:ℝ) * μH[2] (Metric.closedBall (0 : Fin 2 → ℝ) r) :=
        hL.hausdorffMeasure_image_le (by norm_num)
    _ = (K₀ : ℝ≥0∞) ^ (2:ℝ) * ENNReal.ofReal ((2 * r) ^ 2) := by
        rw [hH, Real.volume_pi_closedBall _ hr0]
        simp
    _ ≤ (K₀ : ℝ≥0∞) ^ (2:ℝ) * 4 * ENNReal.ofReal r := by
        rw [mul_assoc]
        gcongr
        rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)

lemma tot_measure : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
    μH[2] (Subtype.val '' (univ : Set Sphere) : Set E3) ≤ A := by
  obtain ⟨K, hKt, hK⟩ := cap_measure
  obtain ⟨t, ht⟩ := (isCompact_univ (X := Sphere)).elim_finite_subcover
    (fun p : Sphere => {x : Sphere | ‖(x : E3) - p‖ < 1})
    (fun p => isOpen_lt (by fun_prop) continuous_const)
    (fun x _ => mem_iUnion.2 ⟨x, by simp⟩)
  refine ⟨∑ p ∈ t, K * ENNReal.ofReal 1, ?_, ?_⟩
  · exact ENNReal.sum_ne_top.2 (fun _ _ => ENNReal.mul_ne_top hKt ENNReal.ofReal_ne_top)
  have hsub : Subtype.val '' (univ : Set Sphere) ⊆
      ⋃ p ∈ t, Subtype.val '' {x : Sphere | ‖(x : E3) - p‖ ≤ 1} := by
    rintro _ ⟨x, -, rfl⟩
    have := ht (mem_univ x)
    simp only [mem_iUnion] at this
    obtain ⟨p, hp, hx⟩ := this
    simp only [mem_iUnion]
    exact ⟨p, hp, x, le_of_lt (show ‖(x : E3) - p‖ < 1 from hx), rfl⟩
  calc μH[2] (Subtype.val '' (univ : Set Sphere) : Set E3)
      ≤ μH[2] (⋃ p ∈ t, Subtype.val '' {x : Sphere | ‖(x : E3) - p‖ ≤ 1}) := measure_mono hsub
    _ ≤ ∑ p ∈ t, μH[2] (Subtype.val '' {x : Sphere | ‖(x : E3) - p‖ ≤ 1} : Set E3) :=
        measure_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun p _ => hK p 1 zero_le_one le_rfl)

lemma B_starConvex (a : ℝ) : StarConvex ℝ (0 : Fin 2 → ℝ) {w | qf w < a} := by
  intro y hy s t hs ht hst
  simp only [mem_setOf_eq, qf, smul_zero, zero_add, Pi.smul_apply, smul_eq_mul] at hy ⊢
  have ht1 : t ≤ 1 := by linarith
  have htt : t * t ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

lemma conn (p : Sphere) {D : ℝ} (hD0 : 0 ≤ D) :
    IsPreconnected {x : Sphere | D < ‖(x : E3) - p‖} := by
  by_cases hD2 : D < 2
  swap
  · have : {x : Sphere | D < ‖(x : E3) - p‖} = ∅ := by
      ext x
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
      calc ‖(x : E3) - p‖ ≤ ‖(x : E3)‖ + ‖(p : E3)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_sphere, norm_sphere]; norm_num
        _ ≤ D := by linarith
    rw [this]
    exact isPreconnected_empty
  set m : E3 := -(p : E3) with hmdef
  have hm : ‖m‖ = 1 := by rw [hmdef, norm_neg, norm_sphere]
  have himg : Subtype.val '' {x : Sphere | D < ‖(x : E3) - p‖} =
      (fun w => σ m (Lam w)) '' {w | qf w < 4 - D ^ 2} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [mem_setOf_eq] at hx
      set y := σ m x with hy
      have hyn : ‖y‖ = 1 := by rw [hy, LinearIsometryEquiv.norm_map, norm_sphere]
      have hyd : ‖y - e3v‖ = ‖(x : E3) + p‖ := by
        rw [hy, ← σ_q hm, ← map_sub, LinearIsometryEquiv.norm_map, hmdef, sub_neg_eq_add]
      have hpar : ‖(x : E3) + p‖ ^ 2 + ‖(x : E3) - p‖ ^ 2 = 4 := by
        rw [norm_add_sq_real, norm_sub_sq_real, norm_sphere, norm_sphere]
        ring
      have hD : D ^ 2 < ‖(x : E3) - p‖ ^ 2 := by nlinarith
      have hd2 := dist_e3_sq y hyn
      have hy2 : -1 < y 2 := by
        rw [hyd] at hd2
        nlinarith [sq_nonneg ‖(x : E3) - p‖]
      obtain ⟨w, hw, hqw⟩ := Lam_surj y hyn hy2
      refine ⟨w, ?_, ?_⟩
      · simp only [mem_setOf_eq]
        rw [hqw, hyd]
        linarith
      · simp only [hw, hy, σ_inv]
    · rintro ⟨w, hw, rfl⟩
      simp only [mem_setOf_eq] at hw
      have hq4 : qf w ≤ 4 := by nlinarith [sq_nonneg D]
      have hzn : ‖σ m (Lam w)‖ = 1 := by rw [LinearIsometryEquiv.norm_map, Lam_norm hq4]
      refine ⟨⟨σ m (Lam w), mem_sphere_zero_iff_norm.2 hzn⟩, ?_, rfl⟩
      show D < ‖σ m (Lam w) - p‖
      have h1 : ‖σ m (Lam w) + p‖ ^ 2 = qf w := by
        rw [← Lam_dist_sq hq4, ← LinearIsometryEquiv.norm_map (σ m) (Lam w - e3v), map_sub,
          σ_e3 hm, hmdef, sub_neg_eq_add]
      have hpar : ‖σ m (Lam w) + p‖ ^ 2 + ‖σ m (Lam w) - p‖ ^ 2 = 4 := by
        rw [norm_add_sq_real, norm_sub_sq_real, hzn, norm_sphere]
        ring
      nlinarith [norm_nonneg (σ m (Lam w) - (p : E3))]
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
  have hcont : Continuous (fun w => σ m (Lam w)) := by
    apply (σ m).continuous.comp
    unfold Lam qf
    fun_prop
  have h0 : (0 : Fin 2 → ℝ) ∈ {w | qf w < 4 - D ^ 2} := by
    show qf 0 < 4 - D ^ 2
    simp only [qf, Pi.zero_apply]
    nlinarith
  exact ((StarConvex.isPathConnected (B_starConvex (4 - D ^ 2)) h0).isConnected.isPreconnected).image
    _ hcont.continuousOn

lemma area_eq (g : SmoothMetric) (s : Set Sphere) :
    area g s = ENNReal.ofReal (Real.pi / 4) * μH[2] (Subtype.val '' s : Set E3) := by
  unfold area
  letI : MeasurableSpace Sphere := borel Sphere
  haveI : BorelSpace Sphere := ⟨rfl⟩
  rw [isometry_subtype_coe.hausdorffMeasure_image (Or.inl (by norm_num : (0:ℝ) ≤ 2)) s]

end OMA.MO457452C2

open OMA.S_mo_457452_c2 OMA.MO457452C2 MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457452_c2.main) := by
  intro hmain
  obtain ⟨K, hKt, hK⟩ := cap_measure
  obtain ⟨A, hAt, hA⟩ := tot_measure
  set H := μH[2] (Subtype.val '' (univ : Set Sphere) : Set E3) with hH
  set R0 : ENNReal := ENNReal.ofReal (2 * √(Real.pi / (ENNReal.ofReal (Real.pi / 4) * H).toReal))
    with hR0
  set M : ENNReal := R0 + 1 with hM
  set Kt : ENNReal := ENNReal.ofReal (Real.pi / 4) * (K + A) with hKtdef
  have hMt : M ≠ ⊤ := by
    rw [hM]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
  have hKtt : Kt ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hKt, hAt⟩)
  set s : ℝ := (M * Kt).toReal / 2 + 1 with hsdef
  have hs : 0 < s := by
    have := ENNReal.toReal_nonneg (a := M * Kt)
    rw [hsdef]
    linarith
  set c : ℝ := s ^ 2 with hcdef
  have hc : 0 < c := by positivity
  have hsc : √c = s := Real.sqrt_sq hs.le
  have hMK : M * Kt ≤ ENNReal.ofReal (2 * √c) := by
    rw [hsc, ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hMt hKtt)]
    apply ENNReal.ofReal_le_ofReal
    have := ENNReal.toReal_nonneg (a := M * Kt)
    rw [hsdef]
    linarith
  have key : ∀ cut : Cut, M ≤ ratio (gmet c hc) cut := by
    intro cut
    unfold ratio
    set L := length (gmet c hc) cut with hLdef
    set b := min (area (gmet c hc) cut.left) (area (gmet c hc) cut.right) with hbdef
    have hb_top : b ≠ ⊤ := by
      have h1 : b ≤ area (gmet c hc) cut.left := min_le_left _ _
      have h2 : area (gmet c hc) cut.left ≤ ENNReal.ofReal (Real.pi / 4) * A := by
        rw [area_eq]
        gcongr
        exact (measure_mono (image_mono (subset_univ _))).trans hA
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAt) (h1.trans h2)
    by_cases hL : L = ⊤
    · rw [hL, ENNReal.top_div_of_ne_top hb_top]
      exact le_top
    set p := cut.curve 0 with hp
    set ρ := L.toReal / (2 * √c) with hρ
    have hsc0 : 0 < √c := Real.sqrt_pos.2 hc
    have hρ0 : 0 ≤ ρ := by positivity
    have hrange : ∀ t, ‖(cut.curve t : E3) - p‖ ≤ ρ := by
      intro t
      have h := length_lower c hc cut t
      rw [edist_dist, dist_eq_norm] at h
      have h' : ENNReal.ofReal (2 * (√c * ‖(p : E3) - cut.curve t‖)) ≤ L := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        simpa using h
      have h'' := (ENNReal.ofReal_le_iff_le_toReal hL).1 h'
      rw [norm_sub_rev, hρ, le_div_iff₀ (by positivity)]
      have : ‖(p : E3) - cut.curve t‖ * (2 * √c) = 2 * (√c * ‖(p : E3) - cut.curve t‖) := by ring
      linarith
    have hU : {x : Sphere | ρ < ‖(x : E3) - p‖} ⊆ cut.left ∪ cut.right := by
      intro x hx
      rw [cut.cover]
      rintro ⟨t, rfl⟩
      exact absurd (hrange t) (not_le.2 hx)
    have hsplit := (conn p hρ0).subset_or_subset cut.left_open cut.right_open cut.disjoint hU
    have hT : ∃ T : Set Sphere, (T = cut.left ∨ T = cut.right) ∧ T.Nonempty ∧
        T ⊆ (range cut.curve)ᶜ ∧ T ⊆ {x | ‖(x : E3) - p‖ ≤ ρ} := by
      rcases hsplit with h | h
      · refine ⟨cut.right, Or.inr rfl, cut.right_connected.nonempty, ?_, ?_⟩
        · rw [← cut.cover]
          exact subset_union_right
        · intro x hx
          by_contra hcon
          simp only [mem_setOf_eq, not_le] at hcon
          exact cut.disjoint.ne_of_mem (h hcon) hx rfl
      · refine ⟨cut.left, Or.inl rfl, cut.left_connected.nonempty, ?_, ?_⟩
        · rw [← cut.cover]
          exact subset_union_left
        · intro x hx
          by_contra hcon
          simp only [mem_setOf_eq, not_le] at hcon
          exact cut.disjoint.ne_of_mem hx (h hcon) rfl
    obtain ⟨T, hTlr, hTne, hTr, hTc⟩ := hT
    have hbT : b ≤ area (gmet c hc) T := by
      rcases hTlr with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hρpos : 0 < ρ := by
      rcases hρ0.lt_or_eq with h | h
      · exact h
      exfalso
      obtain ⟨x, hx⟩ := hTne
      have h1 : ‖(x : E3) - p‖ ≤ 0 := h ▸ hTc hx
      have hxp : x = p := Subtype.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h1))
      exact hTr hx ⟨0, hxp.symm⟩
    have hLρ : L = ENNReal.ofReal (2 * √c) * ENNReal.ofReal ρ := by
      rw [← ENNReal.ofReal_mul (by positivity), hρ]
      rw [show 2 * √c * (L.toReal / (2 * √c)) = L.toReal by field_simp]
      exact (ENNReal.ofReal_toReal hL).symm
    have hbK : b ≤ Kt * ENNReal.ofReal ρ := by
      refine hbT.trans ?_
      rw [area_eq, hKtdef]
      have hTimg : Subtype.val '' T ⊆ Subtype.val '' {x : Sphere | ‖(x : E3) - p‖ ≤ ρ} :=
        image_mono hTc
      rcases le_or_gt ρ 1 with h1 | h1
      · calc ENNReal.ofReal (Real.pi / 4) * μH[2] (Subtype.val '' T : Set E3)
            ≤ ENNReal.ofReal (Real.pi / 4) * (K * ENNReal.ofReal ρ) := by
              gcongr
              exact (measure_mono hTimg).trans (hK p ρ hρ0 h1)
          _ ≤ ENNReal.ofReal (Real.pi / 4) * (K + A) * ENNReal.ofReal ρ := by
              rw [← mul_assoc]
              gcongr
              exact le_self_add
      · calc ENNReal.ofReal (Real.pi / 4) * μH[2] (Subtype.val '' T : Set E3)
            ≤ ENNReal.ofReal (Real.pi / 4) * A := by
              gcongr
              exact (measure_mono (image_mono (subset_univ _))).trans hA
          _ ≤ ENNReal.ofReal (Real.pi / 4) * (A * ENNReal.ofReal ρ) := by
              gcongr
              refine le_mul_of_one_le_right' ?_
              simpa using ENNReal.ofReal_le_ofReal h1.le
          _ ≤ ENNReal.ofReal (Real.pi / 4) * (K + A) * ENNReal.ofReal ρ := by
              rw [← mul_assoc]
              gcongr
              exact le_add_self
    have hL0 : L ≠ 0 := by
      rw [hLρ]
      exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
        (ENNReal.ofReal_pos.2 hρpos).ne'
    rw [ENNReal.le_div_iff_mul_le (Or.inr hL0) (Or.inl hb_top)]
    calc M * b ≤ M * (Kt * ENNReal.ofReal ρ) := by gcongr
      _ = (M * Kt) * ENNReal.ofReal ρ := (mul_assoc _ _ _).symm
      _ ≤ ENNReal.ofReal (2 * √c) * ENNReal.ofReal ρ := by gcongr
      _ = L := hLρ.symm
  have hcheeger : M ≤ cheeger (gmet c hc) := le_iInf key
  have h1 := hmain (gmet c hc)
  have hR : ENNReal.ofReal (2 * √(Real.pi / (area (gmet c hc) Set.univ).toReal)) = R0 := by
    rw [area_eq]
  rw [hR] at h1
  have hlt : R0 < M := ENNReal.lt_add_right ENNReal.ofReal_ne_top one_ne_zero
  exact absurd (hcheeger.trans h1) (not_le.2 hlt)
