import OMAStatements.S_mo_109471_c2

namespace OMA.P_mo_109471_c2

open MeasureTheory ProbabilityTheory Matrix Filter Topology OMA.S_mo_109471_c2
open scoped RealInnerProductSpace

variable {n : ℕ}

lemma dot_eq (x y : EuclideanSpace ℝ (Fin n)) : x ⬝ᵥ y = ⟪y, x⟫ := rfl

lemma dot_mul_eq (S : Matrix (Fin n) (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    x ⬝ᵥ S *ᵥ y = ⟪x, WithLp.toLp 2 (S *ᵥ y)⟫ :=
  (dot_eq _ (WithLp.toLp 2 (S *ᵥ y))).trans (real_inner_comm _ _)

variable {S : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)}

lemma cov_eq (hS : S.PosSemidef) (hX : HasLaw X (multivariateGaussian 0 S) P)
    (u w : EuclideanSpace ℝ (Fin n)) :
    cov[fun ω ↦ ⟪u, X ω⟫, fun ω ↦ ⟪w, X ω⟫; P] = u ⬝ᵥ S *ᵥ w := by
  rw [← covarianceBilin_multivariateGaussian (μ := 0) hS,
    covarianceBilin_apply_eq_cov (IsGaussian.memLp_id _ 2 (by simp))]
  exact hX.covariance_fun_comp (by fun_prop) (by fun_prop)

lemma prob_part [IsProbabilityMeasure P] (hS : S.PosSemidef) (hb : 0 < b ⬝ᵥ S *ᵥ b) (hm : Measurable X) (hX : HasLaw X (multivariateGaussian 0 S) P) :
    P[X | MeasurableSpace.comap (fun ω ↦ X ω ⬝ᵥ b) inferInstance]
          =ᵐ[P] (fun ω ↦ closedForm S b (X ω ⬝ᵥ b)) := by
  have hG : HasGaussianLaw X P := hX.hasGaussianLaw
  simp only [dot_eq]
  let Y : Ω → ℝ := fun ω ↦ ⟪b, X ω⟫
  have hYm : Measurable Y := by fun_prop
  let G : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ closedForm S b (Y ω)
  have hRm : Measurable (X - G) := by unfold G closedForm; fun_prop
  have hind : IndepFun (X - G) Y P := by
    have h1 : HasGaussianLaw (fun ω ↦ ((X - G) ω, Y ω)) P :=
      hG.map_fun ((1 - ((innerSL ℝ b).smulRight (b ⬝ᵥ S *ᵥ b)⁻¹).smulRight
        (WithLp.toLp 2 (S *ᵥ b))).prod (innerSL ℝ b))
    refine h1.indepFun_of_covariance_inner fun u y ↦ ?_
    have e1 : (fun ω ↦ ⟪u, (X - G) ω⟫) = fun ω ↦ ⟪u - (u ⬝ᵥ S *ᵥ b / (b ⬝ᵥ S *ᵥ b)) • b, X ω⟫ := by
      ext ω
      simp [G, Y, closedForm, dot_mul_eq S u, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
      ring
    have e2 : (fun ω ↦ ⟪y, Y ω⟫) = fun ω ↦ ⟪y • b, X ω⟫ := by
      ext ω
      simp [Y, inner_smul_left, mul_comm]
    rw [e1, e2, cov_eq hS hX]
    simp [mulVec_smul, sub_dotProduct, hb.ne']
  have hXi : Integrable X P := hG.integrable
  have hGi : Integrable G P := ((hXi.const_inner b).div_const _).smul_const _
  have hR0 : ∫ ω, (X - G) ω ∂P = 0 := by
    have h0 : ∫ ω, X ω ∂P = 0 := by simp [hX.integral_eq]
    simp only [Pi.sub_apply, integral_sub hXi hGi]
    simp [G, Y, closedForm, integral_smul_const, integral_div, integral_inner hXi, h0]
  have hc2 := condExp_of_stronglyMeasurable (μ := P) hYm.comap_le (f := G)
    (((comap_measurable Y).div_const _).smul_const _).stronglyMeasurable hGi
  filter_upwards [condExp_indep_eq hRm.comap_le hYm.comap_le (comap_measurable (X - G)).stronglyMeasurable hind,
    condExp_add (hXi.sub hGi) hGi (MeasurableSpace.comap Y inferInstance)] with ω h1 h3
  rw [sub_add_cancel] at h3
  rw [h3, Pi.add_apply, h1, hc2, hR0, zero_add]

lemma pos_part (hS : S.PosSemidef) (hb : 0 < b ⬝ᵥ S *ᵥ b) (hX : HasLaw X (multivariateGaussian 0 S) P)
    (c ε : ℝ) (hε : 0 < ε) : 0 < P {ω | |X ω ⬝ᵥ b - c| < ε} := by
  have hY : HasGaussianLaw (fun ω ↦ X ω ⬝ᵥ b) P := hX.hasGaussianLaw.map_fun (innerSL ℝ b)
  have hmap := hY.map_eq_gaussianReal
  have hvar : Var[fun ω ↦ X ω ⬝ᵥ b; P] = b ⬝ᵥ S *ᵥ b :=
    (covariance_self hY.aemeasurable).symm.trans (cov_eq hS hX b b)
  rw [hvar] at hmap
  change 0 < P ((fun ω ↦ X ω ⬝ᵥ b) ⁻¹' Metric.ball c ε)
  rw [← Measure.map_apply_of_aemeasurable hY.aemeasurable measurableSet_ball, hmap, pos_iff_ne_zero]
  exact fun h ↦ (Metric.measure_ball_pos volume c hε).ne'
    (gaussianReal_absolutelyContinuous' _ (by simpa using hb) h)

lemma lim_part [IsProbabilityMeasure P] (hS : S.PosSemidef) (hb : 0 < b ⬝ᵥ S *ᵥ b) (hm : Measurable X) (hX : HasLaw X (multivariateGaussian 0 S) P)
    (c : ℝ) : Tendsto (fun ε : ℝ ↦ ∫ ω, X ω ∂(cond P {ω | |X ω ⬝ᵥ b - c| < ε})) (𝓝[>] 0)
          (𝓝 (closedForm S b c)) := by
  have hXi : Integrable X P := hX.hasGaussianLaw.integrable
  have hYm : Measurable (fun ω ↦ X ω ⬝ᵥ b) := by simp only [dot_eq]; fun_prop
  have hYi : Integrable (fun ω ↦ X ω ⬝ᵥ b) P := hXi.const_inner b
  have key : ∀ ε : ℝ, 0 < ε → let A := {ω | |X ω ⬝ᵥ b - c| < ε}
      ‖∫ ω, X ω ⬝ᵥ b ∂(cond P A) - c‖ ≤ ε ∧
        ∫ ω, X ω ∂(cond P A) = closedForm S b (∫ ω, X ω ⬝ᵥ b ∂(cond P A)) := by
    intro ε hε A
    have hA : P A ≠ 0 := (pos_part hS hb hX c ε hε).ne'
    have hAm : MeasurableSet[MeasurableSpace.comap (fun ω ↦ X ω ⬝ᵥ b) inferInstance] A :=
      ⟨Metric.ball c ε, measurableSet_ball, rfl⟩
    have := cond_isProbabilityMeasure (μ := P) hA
    have hi : Integrable (fun ω ↦ X ω ⬝ᵥ b) (cond P A) := hYi.restrict.smul_measure (by simpa using hA)
    constructor
    · have h := norm_integral_le_of_norm_le_const (μ := cond P A) (f := fun ω ↦ X ω ⬝ᵥ b - c) (C := ε) ?_
      · simpa [integral_sub hi (integrable_const c)] using h
      · filter_upwards [ae_cond_mem (hYm.comap_le _ hAm)] with ω hω using le_of_lt hω
    · unfold closedForm
      rw [← integral_div, ← integral_smul_const, ProbabilityTheory.cond, integral_smul_measure,
        integral_smul_measure, ← setIntegral_condExp hYm.comap_le hXi hAm]
      congr 1
      exact integral_congr_ae (ae_restrict_of_ae (prob_part hS hb hm hX))
  have h : Tendsto (fun ε : ℝ ↦ ∫ ω, X ω ⬝ᵥ b ∂(cond P {ω | |X ω ⬝ᵥ b - c| < ε})) (𝓝[>] 0) (𝓝 c) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_of_forall fun ε hε ↦ (key ε hε).1) (tendsto_id.mono_left nhdsWithin_le_nhds)
  exact ((h.div_const _).smul_const _).congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ (key ε hε).2.symm)

/-! ### The plane integral -/

lemma gauss_int {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (Fin k → ℝ) →L[ℝ] F) (hL : Function.Injective L) (m : ℕ) :
    Integrable (fun s ↦ ‖s‖ ^ m * Real.exp (-‖L s‖ ^ 2 / 2)) := by
  obtain ⟨K, hK, hA⟩ := L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
  have hK' : (0 : ℝ) < K := hK
  have base : Integrable (fun s : Fin k → ℝ ↦ ‖s‖ ^ m * Real.exp (-(K ^ 2 * 2 : ℝ)⁻¹ * ‖s‖ ^ 2)) := by
    cases k
    · exact .of_finite
    refine (integrable_fun_norm_addHaar volume
      (f := fun y ↦ y ^ m * Real.exp (-(K ^ 2 * 2 : ℝ)⁻¹ * y ^ 2))).2 ?_
    simp only [smul_eq_mul, ← mul_assoc, ← pow_add, ← Real.rpow_natCast _ (_ + m)]
    exact integrableOn_rpow_mul_exp_neg_mul_sq (by positivity) (neg_one_lt_zero.trans_le (Nat.cast_nonneg _))
  refine base.mono' (by fun_prop) (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), neg_mul, neg_div]
  gcongr
  rw [inv_mul_le_iff₀ (by positivity)]
  have := pow_le_pow_left₀ (norm_nonneg s) (by simpa using hA.le_mul_dist s 0 : ‖s‖ ≤ K * ‖L s‖) 2
  linarith

lemma plane_part (hS : S.PosDef)
    (hb : 0 < b ⬝ᵥ S *ᵥ b) (c : ℝ) (a₀ : EuclideanSpace ℝ (Fin n))
    (a : Fin (n - 1) → EuclideanSpace ℝ (Fin n))
    (h0 : a₀ ⬝ᵥ b = c) (hli : LinearIndependent ℝ a) (ha : ∀ i, a i ⬝ᵥ b = 0) :
    0 < ∫ t, density S (planePoint a₀ a t) ∧
      (∫ t, density S (planePoint a₀ a t))⁻¹ • ∫ t, density S (planePoint a₀ a t) • planePoint a₀ a t
        = closedForm S b c := by
  set m := closedForm S b c with hm
  have hbne : b ≠ 0 := by rintro rfl; simp at hb
  let A := (Fintype.linearCombination ℝ a).toContinuousLinearMap
  have hAa : ∀ s, A s = ∑ i, s i • a i := Fintype.linearCombination_apply ℝ a
  have hAinj : Function.Injective A := linearIndependent_iff_injective_fintypeLinearCombination.1 hli
  have hAb : ∀ s, ⟪b, A s⟫ = 0 := fun s ↦ by simp [hAa, inner_sum, inner_smul_right, ← dot_eq, ha]
  have hmb : ⟪b, m⟫ = c := by
    rw [hm, closedForm, inner_smul_right, ← dot_mul_eq]
    field_simp
  -- the plane passes through `m`
  obtain ⟨t₀, ht₀⟩ : m - a₀ ∈ LinearMap.range A.toLinearMap := by
    rw [show LinearMap.range A.toLinearMap = (ℝ ∙ b)ᗮ from Submodule.eq_of_le_of_finrank_eq ?_ ?_,
      Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hmb, ← dot_eq, h0, sub_self]
    · rintro _ ⟨s, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hAb s)
    · have h1 := (ℝ ∙ b).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton hbne, finrank_euclideanSpace_fin] at h1
      rw [LinearMap.finrank_range_of_inj hAinj, Module.finrank_fin_fun]
      omega
  change A t₀ = _ at ht₀
  have hpt : ∀ s, planePoint a₀ a (s + t₀) = m + A s := fun s ↦ by
    rw [planePoint, ← hAa, map_add, ht₀]; abel
  have hSi : S⁻¹.PosDef := hS.inv
  open scoped MatrixOrder in
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hSi.posSemidef.nonneg
  let M := toEuclideanCLM (𝕜 := ℝ) B
  have hMi : ∀ x y : EuclideanSpace ℝ (Fin n), ⟪M x, M y⟫ = x ⬝ᵥ S⁻¹ *ᵥ y := fun x y ↦ by
    rw [hB, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rfl
  have hMinj : Function.Injective M := (injective_iff_map_eq_zero M).2 fun x hx ↦ by
    by_contra hne
    simpa [← hMi, hx] using hSi.dotProduct_mulVec_pos (x := x.ofLp) (by simpa using hne)
  have hcross : ∀ s, ⟪M m, M (A s)⟫ = 0 := fun s ↦ by
    have hsymm : Sᵀ = S := hS.isHermitian.eq
    rw [hMi, hm, closedForm, WithLp.ofLp_smul, WithLp.ofLp_toLp, smul_dotProduct, ← vecMul_transpose, hsymm,
      ← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det S).1 hS.isUnit),
      one_mulVec]
    exact smul_eq_zero_of_right _ ((real_inner_comm b (A s)).trans (hAb s))
  let g : (Fin (n - 1) → ℝ) → ℝ := fun s ↦ Real.exp (-‖M (A s)‖ ^ 2 / 2)
  have hd : ∀ s, density S (m + A s) = density S m * g s := fun s ↦ by
    simp only [density, g, ← hMi, real_inner_self_eq_norm_sq, map_add, norm_add_sq_real, hcross,
      mul_assoc, ← Real.exp_add]
    ring_nf
  have hg := gauss_int (M.comp A) (hMinj.comp hAinj)
  have hg1 : Integrable g := by simpa [g] using hg 0
  have hgA : Integrable (fun s ↦ g s • A s) := by
    refine ((hg 1).const_mul ‖A‖).mono' (by unfold g; fun_prop) (ae_of_all _ fun s ↦ ?_)
    have h : 0 ≤ g s := (Real.exp_pos _).le
    rw [norm_smul, Real.norm_of_nonneg h, pow_one, ← mul_assoc, mul_comm (g s)]
    exact mul_le_mul_of_nonneg_right (A.le_opNorm s) h
  have hodd : ∫ s, g s • A s = 0 := by
    have := IsAddTorsionFree.of_isTorsionFree ℝ (EuclideanSpace ℝ (Fin n))
    simpa [g, integral_neg, neg_eq_self] using integral_neg_eq_self (fun s ↦ g s • A s) volume
  have hI1 : ∫ t, density S (planePoint a₀ a t) = density S m * ∫ s, g s := by
    rw [← integral_add_right_eq_self _ t₀]
    simp only [hpt, hd, integral_const_mul]
  have hI2 : ∫ t, density S (planePoint a₀ a t) • planePoint a₀ a t = (density S m * ∫ s, g s) • m := by
    rw [← integral_add_right_eq_self _ t₀]
    simp only [hpt, hd, mul_smul]
    rw [integral_smul]
    simp only [smul_add, integral_add (hg1.smul_const m) hgA, hodd, add_zero, integral_smul_const]
  have hpos : 0 < density S m * ∫ s, g s :=
    mul_pos (by have := hS.det_pos; unfold density; positivity) (integral_exp_pos hg1)
  rw [hI1, hI2]
  exact ⟨hpos, inv_smul_smul₀ hpos.ne' m⟩

end OMA.P_mo_109471_c2

theorem OMA.solution : type_of% @OMA.S_mo_109471_c2.main := by
  intro n S b hS hb
  exact ⟨fun Ω _ P _ X hm hX ↦ ⟨OMA.P_mo_109471_c2.prob_part hS hb hm hX, fun c ↦
    ⟨OMA.P_mo_109471_c2.pos_part hS hb hX c, OMA.P_mo_109471_c2.lim_part hS hb hm hX c⟩⟩,
    fun hS' ↦ OMA.P_mo_109471_c2.plane_part hS' hb⟩
