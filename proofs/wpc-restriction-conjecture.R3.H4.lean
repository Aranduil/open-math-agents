import OMAReductions.R_wpc_restriction_conjecture_R3

/-
部分证明改编自 OpenAI 的 Local smoothing for the Euclidean wave equation，
来源 https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI
Apache-2.0。已裁剪依赖并按本题的假设调整表述。
-/

section
open MeasureTheory Metric
open scoped ENNReal

theorem continuous_wave {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h μ) :
    Continuous fun y : EuclideanSpace ℝ (Fin n) =>
      ∫ x, Complex.exp (Complex.I * (inner ℝ y x : ℝ)) * h x ∂μ :=
  continuous_of_dominated (bound := fun x => ‖h x‖)
    (fun y => (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
      Complex.exp (Complex.I * (inner ℝ y x : ℝ))).aestronglyMeasurable.mul hh.1)
    (fun y => .of_forall fun x => by simp [Complex.norm_exp]) hh.norm
    (.of_forall fun x => by fun_prop)

theorem OMA.solution : OMA.R_wpc_restriction_conjecture_R3.H4 := by
  intro hglo n hn p hp
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpn : 2 * (n : ℝ) < p * ((n : ℝ) - 1) :=
    (div_lt_iff₀ (by linarith : 0 < (n : ℝ) - 1)).mp hp
  have hp2 : 2 < p := by nlinarith
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq : 1 ≤ p / (p - 1) := (le_div_iff₀ hp1).mpr (by linarith)
  obtain ⟨C, hC, H⟩ := hglo n hn _ hq (by
    apply (div_lt_div_iff₀ hp1 (by positivity : (0 : ℝ) < n + 1)).mpr
    nlinarith)
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val with hσ
  have hB : C * σ Set.univ ^ p⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
  refine ⟨(C * σ Set.univ ^ p⁻¹).toReal + 1, by positivity, fun g hg => ?_⟩
  have hgi : Integrable g σ := hg.integrable le_top
  have hc := continuous_wave hgi
  set G := fun y : EuclideanSpace ℝ (Fin n) => ∫ x, Complex.exp (Complex.I * (inner ℝ y x : ℝ)) * g x ∂σ with hG
  have key : ∀ j : ℕ, ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) j, ‖G x‖ₑ ^ p ≤
      (C * σ Set.univ ^ p⁻¹ * eLpNorm g ⊤ σ) ^ p := by
    intro j
    have hr := hc.norm.rpow_const (p := p - 2) fun _ => Or.inr (by linarith)
    set φ := (closedBall (0 : EuclideanSpace ℝ (Fin n)) j).indicator
      fun x => ‖G x‖ ^ (p - 2) • star (G x) with hφ
    have hφi : Integrable φ :=
      (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (Continuous.continuousOn (by fun_prop))).integrable_indicator
        measurableSet_closedBall
    set I := ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) j, ‖G x‖ₑ ^ p with hI
    have hpair : ‖∫ x, φ x * G x‖ₑ = I := by
      have : ∀ z : ℂ, ‖z‖ ^ (p - 2) • star z * z = ((‖z‖ ^ p : ℝ) : ℂ) := fun z => by
        rw [smul_mul_assoc, Complex.star_def, Complex.conj_mul', Complex.real_smul, ← Complex.ofReal_pow,
          ← Complex.ofReal_mul, ← Real.rpow_add_natCast' (norm_nonneg _) (by norm_num; linarith),
          Nat.cast_ofNat, sub_add_cancel]
      simp only [hφ, ← Set.indicator_mul_left (g := G), this, integral_indicator measurableSet_closedBall,
        integral_complex_ofReal]
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun x => by positivity),
        ofReal_integral_eq_lintegral_ofReal
          ((hc.norm.rpow_const fun _ => Or.inr hp0.le).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
          (.of_forall fun x => by positivity)]
      simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm, hI]
    have hItop : I ≠ ⊤ := hpair ▸ enorm_ne_top
    have hN : eLpNorm φ (.ofReal (p / (p - 1))) volume = I ^ (1 - p⁻¹) := by
      have hq0 : 0 < p / (p - 1) := by positivity
      have : ∀ z : ℂ, ‖‖z‖ ^ (p - 2) • star z‖ₑ ^ (p / (p - 1)) = ‖z‖ₑ ^ p := fun z => by
        rw [enorm_smul, ← enorm_norm (star _), norm_star, enorm_norm z,
          Real.enorm_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ p - 2), enorm_norm]
        nth_rw 2 [← ENNReal.rpow_one ‖z‖ₑ]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ← ENNReal.rpow_mul]
        congr 1
        field_simp
        ring
      have : ∀ x, ‖φ x‖ₑ ^ (p / (p - 1)) = (closedBall (0 : EuclideanSpace ℝ (Fin n)) j).indicator
          (fun x => ‖G x‖ₑ ^ p) x := fun x => by
        by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) j <;>
          simp only [hφ, Set.indicator_of_mem, Set.indicator_of_notMem, hx, not_false_eq_true, this, enorm_zero,
            ENNReal.zero_rpow_of_pos hq0]
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq0.le]
      simp_rw [this]
      rw [lintegral_indicator measurableSet_closedBall, ← hI]
      congr 1
      field_simp
    have hΦ := continuous_wave hφi
    have hr := H _ hφi.comp_neg
    have hF : ∀ w : EuclideanSpace ℝ (Fin n), (∫ x, Complex.exp (-Complex.I * (inner ℝ x w : ℂ)) * φ (-x)) =
        ∫ x, Complex.exp (Complex.I * (inner ℝ w x : ℂ)) * φ x := fun w => by
      rw [← integral_neg_eq_self]
      simp [real_inner_comm]
    simp_rw [hF] at hr
    rw [show (fun x => φ (-x)) = φ ∘ Neg.neg from rfl,
      eLpNorm_comp_measurePreserving hφi.1 (Measure.measurePreserving_neg _), hN] at hr
    have hi : Integrable (Function.uncurry fun x w => φ x * (Complex.exp (Complex.I * (inner ℝ x w : ℝ)) * g w))
        (volume.prod σ) := by
      refine ((hφi.mul_prod hgi).bdd_mul (c := 1) (f := fun z => Complex.exp (Complex.I * (inner ℝ z.1 z.2 : ℝ)))
        (by fun_prop) (.of_forall fun z => by simp [Complex.norm_exp])).congr (.of_forall fun z => ?_)
      simp only [Function.uncurry_def]
      ring
    have hsw : ∫ x, φ x * G x = ∫ w, g w * (∫ x, Complex.exp (Complex.I * (inner ℝ w x : ℝ)) * φ x) ∂σ := by
      simp_rw [hG, ← integral_const_mul]
      rw [integral_integral_swap hi]
      congr 1
      funext w
      congr 1
      funext x
      rw [real_inner_comm]
      ring
    have hle : I ≤ C * σ Set.univ ^ p⁻¹ * eLpNorm g ⊤ σ * I ^ (1 - p⁻¹) := by
      conv_lhs => rw [← hpair, hsw]
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← eLpNorm_one_eq_lintegral_enorm]
      refine (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 1 hΦ.aestronglyMeasurable g).trans ?_
      refine (mul_le_mul' le_rfl ((eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := .ofReal (p / (p - 1)))
        (by simpa using ENNReal.ofReal_le_ofReal hq) hΦ.aestronglyMeasurable).trans (mul_le_mul' hr le_rfl))).trans_eq ?_
      rw [ENNReal.toReal_ofReal (by positivity),
        show 1 / (1 : ℝ≥0∞).toReal - 1 / (p / (p - 1)) = p⁻¹ by simp; field_simp; ring]
      ring
    rcases eq_or_ne I 0 with h0 | h0
    · simp [h0]
    refine (ENNReal.rpow_inv_le_iff hp0).1 ((ENNReal.mul_le_mul_iff_left (c := I ^ (1 - p⁻¹)) ?_ ?_).1 ?_)
    · simp [h0, hItop]
    · exact ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith))) hItop
    · rwa [← ENNReal.rpow_add _ _ h0 hItop, add_sub_cancel, ENNReal.rpow_one]
  have hA : ∫⁻ x, ‖G x‖ₑ ^ p ≤ (C * σ Set.univ ^ p⁻¹ * eLpNorm g ⊤ σ) ^ p := by
    conv_lhs => rw [← setLIntegral_univ, ← iUnion_closedBall_nat (0 : EuclideanSpace ℝ (Fin n))]
    rw [setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun _ _ h => closedBall_subset_closedBall (Nat.cast_le.2 h))]
    exact iSup_le key
  change eLpNorm G (.ofReal p) volume ≤ _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le, one_div]
  refine ((ENNReal.rpow_inv_le_iff hp0).2 hA).trans (mul_le_mul' ?_ le_rfl)
  exact (ENNReal.le_ofReal_iff_toReal_le hB (by positivity)).2 (by linarith)

end
