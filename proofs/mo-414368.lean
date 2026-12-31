import OMAStatements.S_mo_414368

open MeasureTheory Filter Topology
open scoped BigOperators ContDiff ENNReal MeasureTheory RealInnerProductSpace Matrix

namespace MO414368Disproof

open OMA.S_mo_414368

noncomputable section

/-! ## Section 1a: Spherical shell geometry and Hausdorff measure bounds -/

def e0 : Space 3 := EuclideanSpace.single 0 1

lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

def shell (R₁ R₂ : ℝ) : Set (Space 3) := {x | R₁ < ‖x‖ ∧ ‖x‖ < R₂}

lemma isOpen_shell (R₁ R₂ : ℝ) : IsOpen (shell R₁ R₂) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma nonempty_shell {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ < R₂) : (shell R₁ R₂).Nonempty := by
  refine ⟨((R₁ + R₂) / 2) • e0, ?_⟩
  simp only [shell, Set.mem_setOf_eq, norm_smul, norm_e0, mul_one, Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < (R₁ + R₂) / 2)]
  constructor <;> linarith

lemma isBounded_shell (R₁ R₂ : ℝ) : Bornology.IsBounded (shell R₁ R₂) := by
  refine (Metric.isBounded_ball (x := (0 : Space 3)) (r := R₂)).subset ?_
  intro x hx
  simpa [Metric.mem_ball, dist_zero_right] using hx.2

lemma closure_shell {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ < R₂) :
    closure (shell R₁ R₂) = {x | R₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₂} := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    intro x hx
    exact ⟨hx.1.le, hx.2.le⟩
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hxpos : 0 < ‖x‖ := lt_of_lt_of_le h1 hx.1
    by_cases hlt : ‖x‖ < R₂
    · by_cases hgt : R₁ < ‖x‖
      · exact ⟨x, ⟨hgt, hlt⟩, by simpa using hε⟩
      · have hnorm : ‖x‖ = R₁ := le_antisymm (not_lt.mp hgt) hx.1
        set δ := min (ε / 2) ((R₂ - R₁) / 2)
        have hδpos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr h12))
        have hδle1 : δ ≤ ε / 2 := min_le_left _ _
        have hδle2 : δ ≤ (R₂ - R₁) / 2 := min_le_right _ _
        have hpos_fac : 0 < (R₁ + δ) / R₁ := div_pos (by linarith) h1
        refine ⟨((R₁ + δ) / R₁) • x, ?_, ?_⟩
        · have hn : ‖((R₁ + δ) / R₁) • x‖ = R₁ + δ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos_fac, hnorm, div_mul_cancel₀ _ h1.ne']
          exact ⟨by linarith, by linarith⟩
        · have hsub : x - ((R₁ + δ) / R₁) • x = (-(δ / R₁)) • x := by
            calc x - ((R₁ + δ) / R₁) • x
                = (1 : ℝ) • x - ((R₁ + δ) / R₁) • x := by rw [one_smul]
              _ = (1 - (R₁ + δ) / R₁) • x := (sub_smul _ _ _).symm
              _ = (-(δ / R₁)) • x := by congr 1; field_simp [h1.ne']; ring
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_pos (div_pos hδpos h1), hnorm, div_mul_cancel₀ _ h1.ne']
          linarith
    · have hnorm : ‖x‖ = R₂ := le_antisymm hx.2 (not_lt.mp hlt)
      set δ := min (ε / 2) ((R₂ - R₁) / 2)
      have hδpos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr h12))
      have hδle1 : δ ≤ ε / 2 := min_le_left _ _
      have hδle2 : δ ≤ (R₂ - R₁) / 2 := min_le_right _ _
      have hR2pos : 0 < R₂ := lt_trans h1 h12
      have hsubpos : 0 < R₂ - δ := by linarith
      have hpos_fac : 0 < (R₂ - δ) / R₂ := div_pos hsubpos hR2pos
      refine ⟨((R₂ - δ) / R₂) • x, ?_, ?_⟩
      · have hn : ‖((R₂ - δ) / R₂) • x‖ = R₂ - δ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos_fac, hnorm, div_mul_cancel₀ _ hR2pos.ne']
        exact ⟨by linarith, by linarith⟩
      · have hsub : x - ((R₂ - δ) / R₂) • x = (δ / R₂) • x := by
          calc x - ((R₂ - δ) / R₂) • x
              = (1 : ℝ) • x - ((R₂ - δ) / R₂) • x := by rw [one_smul]
            _ = (1 - (R₂ - δ) / R₂) • x := (sub_smul _ _ _).symm
            _ = (δ / R₂) • x := by congr 1; field_simp [hR2pos.ne']; ring
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hδpos hR2pos), hnorm, div_mul_cancel₀ _ hR2pos.ne']
        linarith

lemma frontier_shell {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ < R₂) :
    frontier (shell R₁ R₂) = Metric.sphere 0 R₁ ∪ Metric.sphere 0 R₂ := by
  rw [frontier, (isOpen_shell R₁ R₂).interior_eq, closure_shell h1 h12]
  ext x
  simp only [Set.mem_diff, Set.mem_setOf_eq, shell, Set.mem_union, Metric.mem_sphere,
    dist_zero_right]
  constructor
  · rintro ⟨⟨h1x, hx2⟩, hnot⟩
    by_cases h : R₁ < ‖x‖
    · right; linarith [not_and.mp hnot h]
    · left; linarith
  · rintro (h | h)
    · exact ⟨⟨h.ge, (h.trans_lt h12).le⟩, fun ⟨hgt, _⟩ => hgt.ne' h⟩
    · exact ⟨⟨(h12.trans_eq h.symm).le, h.le⟩, fun ⟨_, hlt⟩ => hlt.ne h⟩

lemma norm_sq_eq_sum (x : Space 3) : ‖x‖ ^ 2 = ∑ i : Fin 3, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

lemma contDiff_norm_sq : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Space 3 => ‖x‖ ^ 2) := by
  have heq : (fun x : Space 3 => ‖x‖ ^ 2) =
      fun x => ∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i x) ^ 2 := by
    ext x; exact norm_sq_eq_sum x
  rw [heq]
  exact ContDiff.sum fun i _ => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2

lemma hasFDerivAt_norm_sq (y : Space 3) :
    HasFDerivAt (fun x : Space 3 => ‖x‖ ^ 2)
      (∑ i : Fin 3, (2 * y i) • EuclideanSpace.proj (𝕜 := ℝ) i) y := by
  have heq : (fun x : Space 3 => ‖x‖ ^ 2) =
      fun x => ∑ i : Fin 3, EuclideanSpace.proj (𝕜 := ℝ) i x * EuclideanSpace.proj (𝕜 := ℝ) i x := by
    ext x; rw [norm_sq_eq_sum]; refine Finset.sum_congr rfl fun i _ => by rw [sq]; rfl
  rw [heq]
  refine HasFDerivAt.fun_sum fun i _ => ?_
  have h1 : HasFDerivAt (fun x : Space 3 => EuclideanSpace.proj (𝕜 := ℝ) i x)
      (EuclideanSpace.proj (𝕜 := ℝ) i) y := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have h2 := h1.fun_mul h1
  have hlin : (2 * y i) • EuclideanSpace.proj (𝕜 := ℝ) i =
      (EuclideanSpace.proj (𝕜 := ℝ) i y) • EuclideanSpace.proj (𝕜 := ℝ) i +
      (EuclideanSpace.proj (𝕜 := ℝ) i y) • EuclideanSpace.proj (𝕜 := ℝ) i := by
    ext v; simp [EuclideanSpace.proj]; ring
  rw [hlin]
  exact h2

lemma fderiv_norm_sq (y : Space 3) :
    fderiv ℝ (fun x : Space 3 => ‖x‖ ^ 2) y y = 2 * ‖y‖ ^ 2 := by
  rw [(hasFDerivAt_norm_sq y).fderiv, norm_sq_eq_sum]
  simp [Finset.mul_sum, sq, mul_assoc]

lemma pderiv_norm_sq (i : Fin 3) (y : Space 3) :
    pderiv i (fun x : Space 3 => ‖x‖ ^ 2) y = 2 * y i := by
  unfold pderiv
  rw [(hasFDerivAt_norm_sq y).fderiv]
  simp [EuclideanSpace.proj, PiLp.single_apply]

lemma isBoundedSmoothDomain_shell {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ < R₂) :
    IsBoundedSmoothDomain 3 (shell R₁ R₂) := by
  refine ⟨isOpen_shell R₁ R₂, nonempty_shell h1 h12, isBounded_shell R₁ R₂, ?_⟩
  intro x hx
  rw [frontier_shell h1 h12] at hx
  rcases hx with hx1 | hx2
  · refine ⟨{y | ‖y‖ < R₂}, fun y => R₁ ^ 2 - ‖y‖ ^ 2,
      isOpen_lt continuous_norm continuous_const, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Set.mem_setOf_eq, Metric.mem_sphere, dist_zero_right] at hx1 ⊢; linarith
    · exact (contDiff_const.sub contDiff_norm_sq).contDiffOn
    · ext y
      simp only [Set.mem_inter_iff, shell, Set.mem_setOf_eq, sub_lt_zero]
      constructor
      · rintro ⟨⟨h1y, hy2⟩, _⟩
        exact ⟨hy2, by nlinarith [norm_nonneg y]⟩
      · rintro ⟨hy2, hsq⟩
        exact ⟨⟨by nlinarith [norm_nonneg y], hy2⟩, hy2⟩
    · ext y
      rw [frontier_shell h1 h12]
      simp only [Set.mem_inter_iff, Set.mem_union, Metric.mem_sphere, dist_zero_right,
        Set.mem_setOf_eq, sub_eq_zero]
      constructor
      · rintro ⟨hy | hy, hy2⟩
        · exact ⟨hy2, by rw [hy]⟩
        · exact absurd hy (ne_of_lt hy2)
      · rintro ⟨hy2, hsq⟩
        exact ⟨Or.inl (by nlinarith [norm_nonneg y]), hy2⟩
    · intro y _ hy0 hfd
      have hfd' : HasFDerivAt (fun z : Space 3 => R₁ ^ 2 - ‖z‖ ^ 2)
          (-(∑ i : Fin 3, (2 * y i) • EuclideanSpace.proj (𝕜 := ℝ) i)) y := by
        simpa using (hasFDerivAt_const (R₁ ^ 2) y).fun_sub (hasFDerivAt_norm_sq y)
      have h0 : fderiv ℝ (fun z : Space 3 => R₁ ^ 2 - ‖z‖ ^ 2) y y = 0 := by rw [hfd]; rfl
      rw [hfd'.fderiv] at h0
      have hval : (-(∑ i : Fin 3, (2 * y i) • EuclideanSpace.proj (𝕜 := ℝ) i)) y = -(2 * ‖y‖ ^ 2) := by
        rw [norm_sq_eq_sum]
        simp [Finset.mul_sum, sq, mul_assoc]
      rw [hval] at h0
      have hsq : ‖y‖ ^ 2 = R₁ ^ 2 := by linarith
      nlinarith [sq_pos_of_pos h1]
  · refine ⟨{y | R₁ < ‖y‖}, fun y => ‖y‖ ^ 2 - R₂ ^ 2,
      isOpen_lt continuous_const continuous_norm, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Set.mem_setOf_eq, Metric.mem_sphere, dist_zero_right] at hx2 ⊢; linarith
    · exact (contDiff_norm_sq.sub contDiff_const).contDiffOn
    · ext y
      simp only [Set.mem_inter_iff, shell, Set.mem_setOf_eq, sub_lt_zero]
      constructor
      · rintro ⟨⟨h1y, hy2⟩, _⟩
        exact ⟨h1y, by nlinarith [norm_nonneg y]⟩
      · rintro ⟨h1y, hsq⟩
        exact ⟨⟨h1y, by nlinarith [norm_nonneg y, lt_trans h1 h12]⟩, h1y⟩
    · ext y
      rw [frontier_shell h1 h12]
      simp only [Set.mem_inter_iff, Set.mem_union, Metric.mem_sphere, dist_zero_right,
        Set.mem_setOf_eq, sub_eq_zero]
      constructor
      · rintro ⟨hy | hy, h1y⟩
        · exact absurd hy (ne_of_gt h1y)
        · exact ⟨h1y, by rw [hy]⟩
      · rintro ⟨h1y, hsq⟩
        exact ⟨Or.inr (by nlinarith [norm_nonneg y, lt_trans h1 h12]), h1y⟩
    · intro y _ hy0 hfd
      have hfd' : HasFDerivAt (fun z : Space 3 => ‖z‖ ^ 2 - R₂ ^ 2)
          (∑ i : Fin 3, (2 * y i) • EuclideanSpace.proj (𝕜 := ℝ) i) y := by
        simpa using (hasFDerivAt_norm_sq y).fun_sub (hasFDerivAt_const (R₂ ^ 2) y)
      have h0 : fderiv ℝ (fun z : Space 3 => ‖z‖ ^ 2 - R₂ ^ 2) y y = 0 := by rw [hfd]; rfl
      rw [hfd'.fderiv] at h0
      have hval : (∑ i : Fin 3, (2 * y i) • EuclideanSpace.proj (𝕜 := ℝ) i) y = 2 * ‖y‖ ^ 2 := by
        rw [norm_sq_eq_sum]
        simp [Finset.mul_sum, sq, mul_assoc]
      rw [hval] at h0
      have hsq : ‖y‖ ^ 2 = R₂ ^ 2 := by linarith
      nlinarith [sq_pos_of_pos (lt_trans h1 h12)]

lemma hausdorffMeasure_two_sphere_scale {R : ℝ} (hR : 0 < R) :
    μH[(2 : ℝ)] (Metric.sphere (0 : Space 3) R) =
      ENNReal.ofReal (R ^ 2) * μH[(2 : ℝ)] (Metric.sphere (0 : Space 3) 1) := by
  have h1 : (fun x : Space 3 => R • x) '' Metric.sphere 0 1 = Metric.sphere 0 R := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hR] at hx ⊢
      rw [hx, mul_one]
    · intro hy
      refine ⟨R⁻¹ • y, ?_, by simp [hR.ne']⟩
      simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hR)] at hy ⊢
      rw [hy, inv_mul_cancel₀ hR.ne']
  have h2 : (fun x : Space 3 => R⁻¹ • x) '' Metric.sphere 0 R = Metric.sphere 0 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hR)] at hx ⊢
      rw [hx, inv_mul_cancel₀ hR.ne']
    · intro hy
      refine ⟨R • y, ?_, by simp [hR.ne']⟩
      simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hR] at hy ⊢
      rw [hy, mul_one]
  set k1 : NNReal := ⟨R, hR.le⟩
  set k2 : NNReal := ⟨R⁻¹, (inv_pos.mpr hR).le⟩
  have hlip1 : LipschitzWith k1 (fun x : Space 3 => R • x) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact le_rfl
  have hlip2 : LipschitzWith k2 (fun x : Space 3 => R⁻¹ • x) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
    exact le_rfl
  have hle1 : μH[(2 : ℝ)] (Metric.sphere (0 : Space 3) R) ≤
      ENNReal.ofReal (R ^ 2) * μH[(2 : ℝ)] (Metric.sphere (0 : Space 3) 1) := by
    rw [← h1]
    have h := hlip1.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) (Metric.sphere 0 1)
    have hrpow : (k1 : ENNReal) ^ (2 : ℝ) = ENNReal.ofReal (R ^ 2) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow hR.le]
      rfl
    rwa [hrpow] at h
  have hle2 : μH[(2 : ℝ)] (Metric.sphere (0 : Space 3) 1) ≤
      ENNReal.ofReal ((R⁻¹) ^ 2) * μH[(2 : ℝ)] (Metric.sphere (0 : Space 3) R) := by
    rw [← h2]
    have h := hlip2.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) (Metric.sphere 0 R)
    have hrpow : (k2 : ENNReal) ^ (2 : ℝ) = ENNReal.ofReal ((R⁻¹) ^ 2) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow (inv_pos.mpr hR).le]
      rfl
    rwa [hrpow] at h
  apply le_antisymm hle1
  have hmul : ENNReal.ofReal (R ^ 2) * μH[(2 : ℝ)] (Metric.sphere (0 : Space 3) 1) ≤
      ENNReal.ofReal (R ^ 2) * (ENNReal.ofReal ((R⁻¹) ^ 2) * μH[(2 : ℝ)] (Metric.sphere (0 : Space 3) R)) := by
    gcongr
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg R),
    show R ^ 2 * (R⁻¹) ^ 2 = 1 by field_simp [hR.ne'], ENNReal.ofReal_one, one_mul] at hmul
  exact hmul

lemma hausdorffMeasure_two_box_pos :
    0 < μH[(2 : ℝ)] (Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (0 : ℝ) (1 / 2))) := by
  set B : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (0 : ℝ) (1 / 2))
  have hvolB : volume B = ENNReal.ofReal (1 / 4) := by
    rw [show (volume : Measure (Fin 2 → ℝ)) = Measure.pi (fun _ : Fin 2 => volume) from rfl,
      Measure.pi_pi]
    simp only [Real.volume_Icc, sub_zero, Fin.prod_univ_two,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hbound : (ENNReal.ofReal (1 / 4)) / 4 ≤ μH[(2 : ℝ)] B := by
    rw [Measure.hausdorffMeasure_apply]
    refine le_iSup_of_le (1 : ENNReal) (le_iSup_of_le (by norm_num) ?_)
    refine le_iInf fun t => le_iInf fun hcov => le_iInf fun hdiam => ?_
    have h1 : volume B ≤ ∑' n, volume (t n) :=
      (measure_mono hcov).trans (measure_iUnion_le t)
    have h2 : ∀ n, volume (t n) ≤ 4 * (⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ (2 : ℝ)) := by
      intro n
      by_cases hne : (t n).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        rw [ciSup_pos ⟨x₀, hx₀⟩]
        have hd_fin : Metric.ediam (t n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hdiam n)
        set d : ℝ := (Metric.ediam (t n)).toReal
        have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
        have hsub : t n ⊆ Set.pi Set.univ (fun i : Fin 2 => Set.Icc (x₀ i - d) (x₀ i + d)) := by
          intro y hy i _
          have hdist : dist y x₀ ≤ d := by
            rw [← ENNReal.toReal_ofReal (dist_nonneg (x := y) (y := x₀)), ← edist_dist]
            exact ENNReal.toReal_mono hd_fin (Metric.edist_le_ediam_of_mem hy hx₀)
          have hcoord : |y i - x₀ i| ≤ d := (norm_le_pi_norm (y - x₀) i).trans (by
            simpa [dist_eq_norm] using hdist)
          rw [abs_le] at hcoord
          constructor <;> linarith
        have hbox : volume (Set.pi Set.univ (fun i : Fin 2 => Set.Icc (x₀ i - d) (x₀ i + d))) =
            ENNReal.ofReal ((2 * d) ^ 2) := by
          rw [show (volume : Measure (Fin 2 → ℝ)) = Measure.pi (fun _ : Fin 2 => volume) from rfl,
            Measure.pi_pi, Fin.prod_univ_two]
          simp only [Real.volume_Icc]
          rw [show x₀ 0 + d - (x₀ 0 - d) = 2 * d by ring,
            show x₀ 1 + d - (x₀ 1 - d) = 2 * d by ring,
            ← ENNReal.ofReal_mul (by linarith), sq]
        calc volume (t n)
            ≤ volume (Set.pi Set.univ (fun i : Fin 2 => Set.Icc (x₀ i - d) (x₀ i + d))) :=
              measure_mono hsub
          _ = ENNReal.ofReal ((2 * d) ^ 2) := hbox
          _ = 4 * Metric.ediam (t n) ^ (2 : ℝ) := by
              rw [show (2 * d) ^ 2 = 4 * d ^ 2 by ring, ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hd0, ENNReal.ofReal_toReal hd_fin,
                show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
        exact bot_le
    have hsum : volume B ≤ 4 * ∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ (2 : ℝ) := by
      calc volume B ≤ ∑' n, volume (t n) := h1
        _ ≤ ∑' n, (4 * ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ (2 : ℝ)) :=
            ENNReal.tsum_le_tsum h2
        _ = 4 * ∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ (2 : ℝ) :=
            ENNReal.tsum_mul_left
    rw [hvolB] at hsum
    exact ENNReal.div_le_of_le_mul' hsum
  refine lt_of_lt_of_le ?_ hbound
  exact ENNReal.div_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' (by norm_num)

lemma hausdorffMeasure_two_sphere_pos :
    0 < μH[(2 : ℝ)] (Metric.sphere (0 : Space 3) 1) := by
  let proj : Space 3 → (Fin 2 → ℝ) := fun x i => x ⟨i.val, by omega⟩
  have hlip : LipschitzWith 1 proj := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    have hcoord := PiLp.norm_apply_le (x - y) ⟨i.val, by omega⟩
    simpa [proj] using hcoord
  have hsub : Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (0 : ℝ) (1 / 2)) ⊆
      proj '' Metric.sphere (0 : Space 3) 1 := by
    intro u hu
    have hu0 : 0 ≤ u 0 ∧ u 0 ≤ 1 / 2 := hu 0 (Set.mem_univ _)
    have hu1 : 0 ≤ u 1 ∧ u 1 ≤ 1 / 2 := hu 1 (Set.mem_univ _)
    have hsq : 0 ≤ 1 - (u 0) ^ 2 - (u 1) ^ 2 := by nlinarith
    let x : Space 3 := WithLp.toLp 2 fun k : Fin 3 =>
      if k = 0 then u 0 else if k = 1 then u 1 else Real.sqrt (1 - (u 0) ^ 2 - (u 1) ^ 2)
    refine ⟨x, ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [x, Real.norm_eq_abs, sq_abs, ↓reduceIte, Fin.isValue, Fin.reduceEq]
      rw [Real.sq_sqrt hsq]
      ring_nf
      exact Real.sqrt_one
    · ext i
      fin_cases i <;> simp [proj, x]
  have h := (measure_mono hsub).trans (hlip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) _)
  simp only [NNReal.coe_one, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h
  exact lt_of_lt_of_le hausdorffMeasure_two_box_pos h

lemma hausdorffMeasure_two_unitSquare_le :
    μH[(2 : ℝ)] (Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-1 : ℝ) 1)) ≤ 4 := by
  set S : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-1 : ℝ) 1)
  rw [Measure.hausdorffMeasure_apply]
  refine iSup_le fun r => iSup_le fun hr => ?_
  obtain ⟨k, hkpos, hkr⟩ : ∃ k : ℕ, 0 < k ∧ ENNReal.ofReal (2 / (k : ℝ)) ≤ r := by
    by_cases htop : r = ⊤
    · exact ⟨1, Nat.one_pos, htop ▸ le_top⟩
    · have hpos : 0 < min r.toReal 1 := lt_min (ENNReal.toReal_pos hr.ne' htop) one_pos
      obtain ⟨k, hk⟩ := exists_nat_gt (2 / min r.toReal 1)
      have hkpos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0
        have : 0 < 2 / min r.toReal 1 := div_pos two_pos hpos
        linarith
      refine ⟨k, hkpos, ?_⟩
      have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
      have hle : 2 / (k : ℝ) ≤ min r.toReal 1 := by
        rw [div_le_iff₀ hkR]
        have := (div_lt_iff₀ hpos).mp hk
        linarith
      calc ENNReal.ofReal (2 / (k : ℝ))
          ≤ ENNReal.ofReal (min r.toReal 1) := ENNReal.ofReal_le_ofReal hle
        _ ≤ ENNReal.ofReal r.toReal := ENNReal.ofReal_le_ofReal (min_le_left _ _)
        _ ≤ r := ENNReal.ofReal_toReal_le
  let cell (n : ℕ) : Set (Fin 2 → ℝ) :=
    if n < k * k then
      let a := n / k
      let b := n % k
      Set.pi Set.univ fun i : Fin 2 =>
        if i = 0 then Set.Icc (-1 + 2 * (a : ℝ) / k) (-1 + 2 * ((a + 1 : ℕ) : ℝ) / k)
        else Set.Icc (-1 + 2 * (b : ℝ) / k) (-1 + 2 * ((b + 1 : ℕ) : ℝ) / k)
    else ∅
  have hcov : S ⊆ ⋃ n, cell n := by
    intro x hx
    have hx0 := hx 0 (Set.mem_univ _)
    have hx1 := hx 1 (Set.mem_univ _)
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
    let a := min (k - 1) ⌊(x 0 + 1) * (k : ℝ) / 2⌋₊
    let b := min (k - 1) ⌊(x 1 + 1) * (k : ℝ) / 2⌋₊
    have ha : a < k := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hkpos Nat.one_pos)
    have hb : b < k := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hkpos Nat.one_pos)
    have hn : a * k + b < k * k := by nlinarith
    refine Set.mem_iUnion.mpr ⟨a * k + b, ?_⟩
    simp only [cell, if_pos hn]
    have hdiv : (a * k + b) / k = a := by
      rw [mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hb, add_zero]
    have hmod : (a * k + b) % k = b := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    rw [hdiv, hmod]
    have hcoord : ∀ t : ℝ, -1 ≤ t → t ≤ 1 →
        -1 + 2 * ((min (k - 1) ⌊(t + 1) * (k : ℝ) / 2⌋₊ : ℕ) : ℝ) / k ≤ t ∧
        t ≤ -1 + 2 * ((min (k - 1) ⌊(t + 1) * (k : ℝ) / 2⌋₊ + 1 : ℕ) : ℝ) / k := by
      intro t ht1 ht2
      set m := min (k - 1) ⌊(t + 1) * (k : ℝ) / 2⌋₊
      have hnn : 0 ≤ (t + 1) * (k : ℝ) / 2 :=
        div_nonneg (mul_nonneg (by linarith) hkR.le) (by norm_num)
      constructor
      · have hmle : (m : ℝ) ≤ (t + 1) * (k : ℝ) / 2 := by
          calc (m : ℝ) ≤ (⌊(t + 1) * (k : ℝ) / 2⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
            _ ≤ (t + 1) * (k : ℝ) / 2 := Nat.floor_le hnn
        have : 2 * (m : ℝ) / k ≤ t + 1 := by
          rw [div_le_iff₀ hkR]; linarith
        linarith
      · by_cases hcase : k - 1 ≤ ⌊(t + 1) * (k : ℝ) / 2⌋₊
        · have hm : m = k - 1 := min_eq_left hcase
          have hmk : ((m + 1 : ℕ) : ℝ) = (k : ℝ) := by
            rw [hm, Nat.sub_add_cancel hkpos]
          rw [hmk, mul_div_cancel_right₀ _ hkR.ne']
          linarith
        · have hm : m = ⌊(t + 1) * (k : ℝ) / 2⌋₊ := min_eq_right (le_of_not_ge hcase)
          have hlt := Nat.lt_floor_add_one ((t + 1) * (k : ℝ) / 2)
          rw [hm]
          have : t + 1 ≤ 2 * ((⌊(t + 1) * (k : ℝ) / 2⌋₊ + 1 : ℕ) : ℝ) / k := by
            rw [le_div_iff₀ hkR]
            push_cast at hlt ⊢
            linarith
          linarith
    intro i _
    fin_cases i
    · dsimp; exact hcoord (x 0) hx0.1 hx0.2
    · dsimp; exact hcoord (x 1) hx1.1 hx1.2
  have hdiam_cell : ∀ n, Metric.ediam (cell n) ≤ ENNReal.ofReal (2 / (k : ℝ)) := by
    intro n
    by_cases hn : n < k * k
    · refine Metric.ediam_le_of_forall_dist_le fun x hx y hy => ?_
      simp only [cell, if_pos hn, Set.mem_pi, Set.mem_univ, true_implies] at hx hy
      rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have hxi := hx i; have hyi := hy i
      fin_cases i
      · dsimp at hxi hyi ⊢
        simp only [↓reduceIte, Set.mem_Icc] at hxi hyi
        change |x 0 - y 0| ≤ 2 / (k : ℝ)
        rw [abs_le]
        have hstep : 2 * (((n / k + 1 : ℕ) : ℝ)) / k = 2 * ((n / k : ℕ) : ℝ) / k + 2 / k := by
          push_cast; ring
        rw [hstep] at hxi hyi
        constructor <;> linarith
      · dsimp at hxi hyi ⊢
        simp only [Fin.one_eq_zero_iff, OfNat.one_ne_ofNat, ↓reduceIte, Set.mem_Icc] at hxi hyi
        change |x 1 - y 1| ≤ 2 / (k : ℝ)
        rw [abs_le]
        have hstep : 2 * (((n % k + 1 : ℕ) : ℝ)) / k = 2 * ((n % k : ℕ) : ℝ) / k + 2 / k := by
          push_cast; ring
        rw [hstep] at hxi hyi
        constructor <;> linarith
    · simp [cell, if_neg hn]
  refine iInf_le_of_le cell (iInf_le_of_le hcov (iInf_le_of_le (fun n => (hdiam_cell n).trans hkr) ?_))
  have htsum : (∑' n, ⨆ (_ : (cell n).Nonempty), Metric.ediam (cell n) ^ (2 : ℝ)) ≤
      ∑ n ∈ Finset.range (k * k), ENNReal.ofReal (2 / (k : ℝ)) ^ (2 : ℝ) := by
    rw [tsum_eq_sum (s := Finset.range (k * k))]
    · refine Finset.sum_le_sum fun n _ => ?_
      refine iSup_le fun _ => ?_
      exact ENNReal.rpow_le_rpow (hdiam_cell n) (by norm_num)
    · intro n hn
      simp only [Finset.mem_range, not_lt] at hn
      have hemp : cell n = ∅ := by simp [cell, if_neg (not_lt.mpr hn)]
      simp [hemp]
  refine htsum.trans ?_
  have hk2 : ((k * k : ℕ) : ENNReal) = ENNReal.ofReal ((k : ℝ) ^ 2) := by
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg k), sq, ENNReal.ofReal_natCast, Nat.cast_mul]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow (by positivity), hk2, ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
  have h4 : (k : ℝ) ^ 2 * ((2 : ℝ) / (k : ℝ)) ^ 2 = 4 := by field_simp [hkR]; ring
  have h4' : (k : ℝ) ^ 2 * (((2 : ℕ) : ℝ) / (k : ℝ)) ^ 2 = 4 := by push_cast; exact h4
  rw [h4']
  simp

lemma hausdorffMeasure_two_sphere_lt_top :
    μH[(2 : ℝ)] (Metric.sphere (0 : Space 3) 1) < ⊤ := by
  set D : Set (Fin 2 → ℝ) := {u | (u 0) ^ 2 + (u 1) ^ 2 ≤ 3 / 4}
  have hDsub : D ⊆ Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-1 : ℝ) 1) := by
    intro u hu i _
    have h01 : (u 0) ^ 2 + (u 1) ^ 2 ≤ 3 / 4 := hu
    fin_cases i
    · dsimp; constructor <;> nlinarith
    · dsimp; constructor <;> nlinarith
  have hDfin : μH[(2 : ℝ)] D ≤ 4 :=
    (measure_mono hDsub).trans hausdorffMeasure_two_unitSquare_le
  let chart (j : Fin 3) (s : ℝ) (u : Fin 2 → ℝ) : Space 3 :=
    WithLp.toLp 2 fun k : Fin 3 =>
      if h : k = j then s * Real.sqrt (1 - (u 0) ^ 2 - (u 1) ^ 2)
      else u (if hk : k.val < j.val then ⟨k.val, by omega⟩
        else ⟨k.val - 1, by
          have hne : k.val ≠ j.val := fun he => h (Fin.ext he)
          omega⟩)
  have hlip_chart : ∀ (j : Fin 3) (s : ℝ), |s| = 1 → LipschitzOnWith 5 (chart j s) D := by
    intro j s hs
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
    have huD : (u 0) ^ 2 + (u 1) ^ 2 ≤ 3 / 4 := hu
    have hvD : (v 0) ^ 2 + (v 1) ^ 2 ≤ 3 / 4 := hv
    have hru : 1 / 2 ≤ Real.sqrt (1 - (u 0) ^ 2 - (u 1) ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hrv : 1 / 2 ≤ Real.sqrt (1 - (v 0) ^ 2 - (v 1) ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsqrt_diff :
        |Real.sqrt (1 - (u 0) ^ 2 - (u 1) ^ 2) - Real.sqrt (1 - (v 0) ^ 2 - (v 1) ^ 2)| ≤
          4 * dist u v := by
      set a := Real.sqrt (1 - (u 0) ^ 2 - (u 1) ^ 2)
      set b := Real.sqrt (1 - (v 0) ^ 2 - (v 1) ^ 2)
      have hab : 1 ≤ a + b := by linarith
      have ha2 : a ^ 2 = 1 - (u 0) ^ 2 - (u 1) ^ 2 := Real.sq_sqrt (by linarith)
      have hb2 : b ^ 2 = 1 - (v 0) ^ 2 - (v 1) ^ 2 := Real.sq_sqrt (by linarith)
      have hmul : |a - b| * (a + b) = |a ^ 2 - b ^ 2| := by
        rw [← abs_of_pos (by linarith : 0 < a + b), ← abs_mul]
        congr 1; ring
      have hu0 : |u 0| ≤ 1 := by
        have := hDsub hu 0 (Set.mem_univ _); rw [abs_le]; exact this
      have hu1 : |u 1| ≤ 1 := by
        have := hDsub hu 1 (Set.mem_univ _); rw [abs_le]; exact this
      have hv0 : |v 0| ≤ 1 := by
        have := hDsub hv 0 (Set.mem_univ _); rw [abs_le]; exact this
      have hv1 : |v 1| ≤ 1 := by
        have := hDsub hv 1 (Set.mem_univ _); rw [abs_le]; exact this
      have hd0 : |u 0 - v 0| ≤ dist u v := by
        simpa [dist_eq_norm] using norm_le_pi_norm (u - v) 0
      have hd1 : |u 1 - v 1| ≤ dist u v := by
        simpa [dist_eq_norm] using norm_le_pi_norm (u - v) 1
      have hsqdiff : |a ^ 2 - b ^ 2| ≤ 4 * dist u v := by
        rw [ha2, hb2]
        have hrew : (1 - (u 0) ^ 2 - (u 1) ^ 2) - (1 - (v 0) ^ 2 - (v 1) ^ 2) =
            -((u 0 - v 0) * (u 0 + v 0) + (u 1 - v 1) * (u 1 + v 1)) := by ring
        rw [hrew, abs_neg]
        calc |(u 0 - v 0) * (u 0 + v 0) + (u 1 - v 1) * (u 1 + v 1)|
            ≤ |(u 0 - v 0) * (u 0 + v 0)| + |(u 1 - v 1) * (u 1 + v 1)| := abs_add_le _ _
          _ = |u 0 - v 0| * |u 0 + v 0| + |u 1 - v 1| * |u 1 + v 1| := by
              rw [abs_mul, abs_mul]
          _ ≤ dist u v * 2 + dist u v * 2 := by
              gcongr
              · exact (abs_add_le _ _).trans (by linarith)
              · exact (abs_add_le _ _).trans (by linarith)
          _ = 4 * dist u v := by ring
      nlinarith [abs_nonneg (a - b)]
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hcoord : ∀ k : Fin 3,
        |(chart j s u - chart j s v) k| ≤ if k = j then 4 * dist u v else dist u v := by
      intro k
      change |chart j s u k - chart j s v k| ≤ _
      by_cases hkj : k = j
      · subst hkj
        simp only [chart, ↓reduceDIte, ↓reduceIte, ← mul_sub, abs_mul, hs, one_mul]
        exact hsqrt_diff
      · simp only [chart, dif_neg hkj, if_neg hkj]
        simpa [dist_eq_norm] using norm_le_pi_norm (u - v) _
    have hsum : ∑ k : Fin 3, ‖(chart j s u - chart j s v) k‖ ^ 2 ≤ (5 * dist u v) ^ 2 := by
      have hsq_le : ∀ a b : ℝ, 0 ≤ a → a ≤ b → a ^ 2 ≤ b ^ 2 := fun a b ha hab => by nlinarith
      have h0 : |chart j s u 0 - chart j s v 0| ^ 2 ≤
          (if (0 : Fin 3) = j then 4 * dist u v else dist u v) ^ 2 :=
        hsq_le _ _ (abs_nonneg _) (hcoord 0)
      have h1 : |chart j s u 1 - chart j s v 1| ^ 2 ≤
          (if (1 : Fin 3) = j then 4 * dist u v else dist u v) ^ 2 :=
        hsq_le _ _ (abs_nonneg _) (hcoord 1)
      have h2 : |chart j s u 2 - chart j s v 2| ^ 2 ≤
          (if (2 : Fin 3) = j then 4 * dist u v else dist u v) ^ 2 :=
        hsq_le _ _ (abs_nonneg _) (hcoord 2)
      rw [Fin.sum_univ_three]
      change |chart j s u 0 - chart j s v 0| ^ 2 + |chart j s u 1 - chart j s v 1| ^ 2 +
        |chart j s u 2 - chart j s v 2| ^ 2 ≤ (5 * dist u v) ^ 2
      match j with
      | 0 =>
        have h0' : |chart 0 s u 0 - chart 0 s v 0| ^ 2 ≤ (4 * dist u v) ^ 2 := by simpa using h0
        have h1' : |chart 0 s u 1 - chart 0 s v 1| ^ 2 ≤ (dist u v) ^ 2 := by simpa using h1
        have h2' : |chart 0 s u 2 - chart 0 s v 2| ^ 2 ≤ (dist u v) ^ 2 := by simpa using h2
        nlinarith [sq_nonneg (dist u v)]
      | 1 =>
        have h0' : |chart 1 s u 0 - chart 1 s v 0| ^ 2 ≤ (dist u v) ^ 2 := by simpa using h0
        have h1' : |chart 1 s u 1 - chart 1 s v 1| ^ 2 ≤ (4 * dist u v) ^ 2 := by simpa using h1
        have h2' : |chart 1 s u 2 - chart 1 s v 2| ^ 2 ≤ (dist u v) ^ 2 := by simpa using h2
        nlinarith [sq_nonneg (dist u v)]
      | 2 =>
        have h0' : |chart 2 s u 0 - chart 2 s v 0| ^ 2 ≤ (dist u v) ^ 2 := by simpa using h0
        have h1' : |chart 2 s u 1 - chart 2 s v 1| ^ 2 ≤ (dist u v) ^ 2 := by simpa using h1
        have h2' : |chart 2 s u 2 - chart 2 s v 2| ^ 2 ≤ (4 * dist u v) ^ 2 := by simpa using h2
        nlinarith [sq_nonneg (dist u v)]
    calc Real.sqrt (∑ k : Fin 3, ‖(chart j s u - chart j s v) k‖ ^ 2)
        ≤ Real.sqrt ((5 * dist u v) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = 5 * dist u v := Real.sqrt_sq (by positivity)
      _ = (5 : NNReal) * dist u v := by norm_num
  have hcov : Metric.sphere (0 : Space 3) 1 ⊆
      ⋃ (j : Fin 3), (chart j 1 '' D ∪ chart j (-1) '' D) := by
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    have hsq : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = 1 := by
      have := congrArg (· ^ 2) hx
      rw [norm_sq_eq_sum, Fin.sum_univ_three] at this
      simpa using this
    have hex : ∃ j : Fin 3, 1 / 4 ≤ (x j) ^ 2 := by
      by_contra hall
      push_neg at hall
      linarith [hall 0, hall 1, hall 2]
    obtain ⟨j, hj⟩ := hex
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    let u : Fin 2 → ℝ := fun i =>
      if i.val < j.val then x ⟨i.val, by omega⟩ else x ⟨i.val + 1, by omega⟩
    have huD : u ∈ D := by
      show (u 0) ^ 2 + (u 1) ^ 2 ≤ 3 / 4
      fin_cases j
      · have h0 : u 0 = x 1 := rfl; have h1 : u 1 = x 2 := rfl
        rw [h0, h1]; dsimp at hj; linarith
      · have h0 : u 0 = x 0 := rfl; have h1 : u 1 = x 2 := rfl
        rw [h0, h1]; dsimp at hj; linarith
      · have h0 : u 0 = x 0 := rfl; have h1 : u 1 = x 1 := rfl
        rw [h0, h1]; dsimp at hj; linarith
    have hsq_u : 1 - (u 0) ^ 2 - (u 1) ^ 2 = (x j) ^ 2 := by
      fin_cases j
      · have h0 : u 0 = x 1 := rfl; have h1 : u 1 = x 2 := rfl
        rw [h0, h1]; dsimp; linarith
      · have h0 : u 0 = x 0 := rfl; have h1 : u 1 = x 2 := rfl
        rw [h0, h1]; dsimp; linarith
      · have h0 : u 0 = x 0 := rfl; have h1 : u 1 = x 1 := rfl
        rw [h0, h1]; dsimp; linarith
    by_cases hpos : 0 ≤ x j
    · left
      refine ⟨u, huD, ?_⟩
      ext k
      by_cases hkj : k = j
      · subst hkj
        simp [chart, hsq_u, Real.sqrt_sq hpos]
      · fin_cases j <;> fin_cases k <;> simp [chart, u] at hkj ⊢
    · right
      refine ⟨u, huD, ?_⟩
      ext k
      by_cases hkj : k = j
      · subst hkj
        have hneg : x k ≤ 0 := le_of_not_ge hpos
        simp [chart, hsq_u, Real.sqrt_sq_eq_abs, abs_of_nonpos hneg]
      · fin_cases j <;> fin_cases k <;> simp [chart, u] at hkj ⊢
  have hchart_le : ∀ (j : Fin 3) (s : ℝ), |s| = 1 →
      μH[(2 : ℝ)] (chart j s '' D) ≤ 100 := by
    intro j s hs
    have h := (hlip_chart j s hs).hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2)
    calc μH[(2 : ℝ)] (chart j s '' D)
        ≤ (5 : ENNReal) ^ (2 : ℝ) * μH[(2 : ℝ)] D := by simpa using h
      _ ≤ 25 * 4 := by
          gcongr
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
          norm_num
      _ = 100 := by norm_num
  have htot : μH[(2 : ℝ)] (Metric.sphere (0 : Space 3) 1) ≤ 600 := by
    calc μH[(2 : ℝ)] (Metric.sphere (0 : Space 3) 1)
        ≤ μH[(2 : ℝ)] (⋃ j : Fin 3, (chart j 1 '' D ∪ chart j (-1) '' D)) := measure_mono hcov
      _ ≤ ∑ j : Fin 3, μH[(2 : ℝ)] (chart j 1 '' D ∪ chart j (-1) '' D) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ j : Fin 3, (μH[(2 : ℝ)] (chart j 1 '' D) + μH[(2 : ℝ)] (chart j (-1) '' D)) :=
          Finset.sum_le_sum fun j _ => measure_union_le _ _
      _ ≤ ∑ _j : Fin 3, ((100 : ENNReal) + 100) :=
          Finset.sum_le_sum fun j _ => add_le_add (hchart_le j 1 (by norm_num)) (hchart_le j (-1) (by norm_num))
      _ = 600 := by simp; norm_num
  exact lt_of_le_of_lt htot (by norm_num)

def mS : ℝ := (μH[(2 : ℝ)] (Metric.sphere (0 : Space 3) 1)).toReal
def volS : ℝ := (3 : ℝ) * volume.real (Metric.ball (0 : Space 3) 1)
def κ : ℝ := mS / volS

lemma mS_pos : 0 < mS :=
  ENNReal.toReal_pos hausdorffMeasure_two_sphere_pos.ne' hausdorffMeasure_two_sphere_lt_top.ne

lemma volS_pos : 0 < volS := by
  refine mul_pos (by norm_num) ?_
  rw [Measure.real]
  exact ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self one_pos⟩).ne'
    measure_ball_lt_top.ne

lemma κ_pos : 0 < κ := div_pos mS_pos volS_pos

/-! ## Section 1b: O(3) Haar averaging, radial IBP, weak gradients, and trace -/

abbrev O3 := Matrix.orthogonalGroup (Fin 3) ℝ

lemma mem_O3_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A ∈ Matrix.orthogonalGroup (Fin 3) ℝ ↔ A * Aᵀ = 1 ∧ Aᵀ * A = 1 := by
  change A ∈ Matrix.unitaryGroup (Fin 3) ℝ ↔ _
  rw [Unitary.mem_iff]
  have hstar : star A = Aᵀ := by ext i j; simp [Matrix.star_eq_conjTranspose]
  rw [hstar, and_comm]

lemma isClosed_O3_set : IsClosed (Matrix.orthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
  have h1 : IsClosed {A : Matrix (Fin 3) (Fin 3) ℝ | A * Aᵀ = 1} :=
    isClosed_eq (continuous_id.mul continuous_id.matrix_transpose) continuous_const
  have h2 : IsClosed {A : Matrix (Fin 3) (Fin 3) ℝ | Aᵀ * A = 1} :=
    isClosed_eq (continuous_id.matrix_transpose.mul continuous_id) continuous_const
  convert h1.inter h2 using 1
  ext A
  exact mem_O3_iff A

instance instCompactSpaceO3 : CompactSpace O3 := by
  have hcomp_box : IsCompact (Set.pi Set.univ fun _ : Fin 3 =>
      Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1 : Set (Matrix (Fin 3) (Fin 3) ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine isCompact_iff_compactSpace.mp (hcomp_box.of_isClosed_subset isClosed_O3_set ?_)
  intro (A : Matrix (Fin 3) (Fin 3) ℝ) hA i _ j _
  have hmul : (Aᵀ * A) j j = 1 := by
    simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M j j) ((mem_O3_iff A).mp hA).2
  have hsq : (A i j) ^ 2 ≤ 1 := by
    have hle : (A i j) ^ 2 ≤ ∑ k : Fin 3, (A k j) ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (A k j)) (Finset.mem_univ i)
    have hsum : ∑ k : Fin 3, (A k j) ^ 2 = (Aᵀ * A) j j := by
      simp [Matrix.mul_apply, sq]
    linarith
  exact ⟨by nlinarith, by nlinarith⟩

instance instIsTopologicalGroupO3 : IsTopologicalGroup O3 where
  continuous_mul := continuous_mul
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    have hinv : (fun g : O3 => (g⁻¹ : O3).1) = fun g => g.1ᵀ := by
      ext g i j
      change (star g.1) i j = g.1ᵀ i j
      simp [Matrix.star_eq_conjTranspose]
    exact continuous_subtype_val.matrix_transpose.congr fun g => (congrFun hinv g).symm

instance instMeasurableSpaceO3 : MeasurableSpace O3 := borel O3
instance instBorelSpaceO3 : BorelSpace O3 := ⟨rfl⟩

def posCompUnivO3 : TopologicalSpace.PositiveCompacts O3 :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

def μO3 : Measure O3 := Measure.haarMeasure posCompUnivO3

instance instIsProbabilityMeasureμO3 : IsProbabilityMeasure μO3 := by
  constructor
  exact Measure.haarMeasure_self (K₀ := posCompUnivO3)

instance instIsMulLeftInvariantμO3 : μO3.IsMulLeftInvariant :=
  Measure.isMulLeftInvariant_haarMeasure _

def toIso (g : O3) : Space 3 ≃ₗᵢ[ℝ] Space 3 where
  toFun x := WithLp.toLp 2 (g.1.mulVec x.ofLp)
  map_add' x y := by
    ext i; simp [Matrix.mulVec_add]
  map_smul' c x := by
    ext i; simp [Matrix.mulVec_smul]
  invFun x := WithLp.toLp 2 (g.1ᵀ.mulVec x.ofLp)
  left_inv x := by
    ext i
    have h := ((mem_O3_iff g.1).mp g.2).2
    show (g.1ᵀ.mulVec (g.1.mulVec x.ofLp)) i = x.ofLp i
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  right_inv x := by
    ext i
    have h := ((mem_O3_iff g.1).mp g.2).1
    show (g.1.mulVec (g.1ᵀ.mulVec x.ofLp)) i = x.ofLp i
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 (g.1.mulVec x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_eq_sum, norm_sq_eq_sum]
      have h := ((mem_O3_iff g.1).mp g.2).2
      have hcalc : ∑ i : Fin 3, (g.1.mulVec x.ofLp i) ^ 2 =
          ∑ j : Fin 3, ∑ k : Fin 3, (g.1ᵀ * g.1) j k * (x j * x k) := by
        simp only [Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum,
          Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [show (∑ i : Fin 3, (WithLp.toLp 2 (g.1.mulVec x.ofLp) i) ^ 2) =
        ∑ i : Fin 3, (g.1.mulVec x.ofLp i) ^ 2 from rfl, hcalc, h]
      simp [Matrix.one_apply, sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma toIso_mul (g h : O3) (x : Space 3) : toIso (g * h) x = toIso g (toIso h x) := by
  ext i
  show ((g.1 * h.1).mulVec x.ofLp) i = (g.1.mulVec (h.1.mulVec x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

lemma toIso_one (x : Space 3) : toIso 1 x = x := by
  ext i
  show ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec x.ofLp) i = x.ofLp i
  rw [Matrix.one_mulVec]

lemma toIso_inv (g : O3) (x : Space 3) : toIso g⁻¹ x = (toIso g).symm x := by
  ext i
  change ((star g.1).mulVec x.ofLp) i = (g.1ᵀ.mulVec x.ofLp) i
  have hstar : star g.1 = g.1ᵀ := by ext a b; simp [Matrix.star_eq_conjTranspose]
  rw [hstar]

lemma continuous_toIso_apply : Continuous (fun p : O3 × Space 3 => toIso p.1 p.2) := by
  have heq : (fun p : O3 × Space 3 => toIso p.1 p.2) =
      fun p => WithLp.toLp 2 (fun i : Fin 3 => ∑ j : Fin 3, p.1.1 i j * p.2 j) := by
    ext p i; rfl
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
  refine continuous_finset_sum _ fun j _ => ?_
  have hsub : Continuous (fun g : O3 => (g.1 : Fin 3 → Fin 3 → ℝ)) := continuous_subtype_val
  have h1 : Continuous (fun p : O3 × Space 3 => p.1.1 i j) :=
    ((continuous_apply j).comp ((continuous_apply i).comp hsub)).comp continuous_fst
  have h2 : Continuous (fun p : O3 × Space 3 => p.2 j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd
  exact h1.mul h2

/-- Householder reflection transitivity: any `x : Space 3` is in the `O3`-orbit of `‖x‖ • e0`. -/
lemma exists_orth_eq (x : Space 3) : ∃ g : O3, toIso g (‖x‖ • e0) = x := by
  by_cases hx : x = ‖x‖ • e0
  · exact ⟨1, by rw [toIso_one, ← hx]⟩
  · set y : Space 3 := ‖x‖ • e0
    set a : Space 3 := y - x
    have ha0 : a ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    have hanorm : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    set u : Space 3 := ‖a‖⁻¹ • a
    have hunorm : ∑ k : Fin 3, (u k) ^ 2 = 1 := by
      rw [← norm_sq_eq_sum, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hanorm),
        inv_mul_cancel₀ hanorm.ne', one_pow]
    let H : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (if i = j then 1 else 0) - 2 * u i * u j
    have hHsymm : Hᵀ = H := by
      ext i j
      change H j i = H i j
      simp only [H]
      by_cases hij : i = j
      · subst hij; rfl
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte]; ring
    have hHsq : H * H = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hcalc : ∑ k : Fin 3, H i k * H k j =
          (if i = j then 1 else 0) - 4 * u i * u j + 4 * u i * u j * ∑ k : Fin 3, (u k) ^ 2 := by
        simp only [H]
        have hstep : ∀ k : Fin 3,
            ((if i = k then (1 : ℝ) else 0) - 2 * u i * u k) *
              ((if k = j then (1 : ℝ) else 0) - 2 * u k * u j) =
            (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) -
              (if i = k then 2 * u k * u j else 0) -
              (if k = j then 2 * u i * u k else 0) +
              4 * u i * u j * (u k) ^ 2 := by
          intro k; split_ifs <;> ring
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hs1 : ∑ k : Fin 3, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) =
            if i = j then 1 else 0 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki; simp [hki.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hs2 : ∑ k : Fin 3, (if i = k then 2 * u k * u j else 0) = 2 * u i * u j := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki; simp [hki.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hs3 : ∑ k : Fin 3, (if k = j then 2 * u i * u k else 0) = 2 * u i * u j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hs1, hs2, hs3]; ring
      rw [hcalc, hunorm]; ring
    have hHmem : H ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
      rw [mem_O3_iff, hHsymm]; exact ⟨hHsq, hHsq⟩
    refine ⟨⟨H, hHmem⟩, ?_⟩
    have hny : ‖y‖ = ‖x‖ := by
      simp [y, norm_smul, norm_e0, abs_of_nonneg (norm_nonneg x)]
    have hdot : 2 * ∑ j : Fin 3, u j * y j = ‖a‖ := by
      have ha2 : ‖a‖ ^ 2 = 2 * (‖y‖ ^ 2 - ⟪y, x⟫) := by
        have h := norm_sub_sq_real y x
        rw [hny] at h ⊢
        linarith
      have hinner : ⟪a, y⟫ = ‖y‖ ^ 2 - ⟪y, x⟫ := by
        simp [a, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm]
      have hsum : ∑ j : Fin 3, u j * y j = ‖a‖⁻¹ * ⟪a, y⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp only [u, PiLp.smul_apply, smul_eq_mul, star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum, hinner]
      field_simp [hanorm.ne']
      linarith
    ext i
    show (H.mulVec y.ofLp) i = x i
    rw [Matrix.mulVec, dotProduct]
    have hstep : ∀ j : Fin 3, H i j * y j =
        (if i = j then y j else 0) - 2 * u i * (u j * y j) := by
      intro j; simp only [H]; split_ifs <;> ring
    simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs1 : ∑ j : Fin 3, (if i = j then y j else 0) = y i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hs1, show 2 * u i * ∑ j : Fin 3, u j * y j = u i * (2 * ∑ j : Fin 3, u j * y j) by ring,
      hdot]
    simp only [u, PiLp.smul_apply, smul_eq_mul, a, PiLp.sub_apply]
    have hne : ‖y - x‖ ≠ 0 := hanorm.ne'
    field_simp [hne]
    ring

def avgPhi (φ : Space 3 → ℝ) (r : ℝ) : ℝ :=
  ∫ g : O3, φ (toIso g⁻¹ (r • e0)) ∂μO3

lemma integral_O3_eq_avgPhi (φ : Space 3 → ℝ) (x : Space 3) :
    ∫ g : O3, φ (toIso g⁻¹ x) ∂μO3 = avgPhi φ ‖x‖ := by
  obtain ⟨h, hh⟩ := exists_orth_eq x
  have heq : (fun g : O3 => φ (toIso g⁻¹ x)) =
      fun g : O3 => φ (toIso (h⁻¹ * g)⁻¹ (‖x‖ • e0)) := by
    ext g
    rw [mul_inv_rev, inv_inv, toIso_mul, hh]
  rw [heq]
  exact integral_mul_left_eq_self (fun g : O3 => φ (toIso g⁻¹ (‖x‖ • e0))) h⁻¹

lemma fderiv_apply_eq_sum {φ : Space 3 → ℝ} (x v : Space 3) :
    fderiv ℝ φ x v = ∑ i : Fin 3, pderiv i φ x * v i := by
  have hv : v = ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [WithLp.ofLp_sum, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]; rfl

lemma continuous_pderiv {φ : Space 3 → ℝ} (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) (i : Fin 3) :
    Continuous (pderiv i φ) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp
    (hφ.continuous_fderiv (by simp))

lemma continuous_fderiv_eval {φ : Space 3 → ℝ} (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) :
    Continuous (fun p : Space 3 × Space 3 => fderiv ℝ φ p.1 p.2) := by
  have heq : (fun p : Space 3 × Space 3 => fderiv ℝ φ p.1 p.2) =
      fun p => ∑ i : Fin 3, pderiv i φ p.1 * p.2 i := by
    ext p; exact fderiv_apply_eq_sum p.1 p.2
  rw [heq]
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_pderiv hφ i).comp continuous_fst).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd)

lemma hasDerivAt_avgPhi {φ : Space 3 → ℝ} (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) (r : ℝ) :
    HasDerivAt (avgPhi φ)
      (∫ g : O3, fderiv ℝ φ (toIso g⁻¹ (r • e0)) (toIso g⁻¹ e0) ∂μO3) r := by
  set F : ℝ → O3 → ℝ := fun t g => φ (toIso g⁻¹ (t • e0))
  set F' : ℝ → O3 → ℝ := fun t g => fderiv ℝ φ (toIso g⁻¹ (t • e0)) (toIso g⁻¹ e0)
  have hcomp_cont : Continuous (fun p : ℝ × O3 => toIso p.2⁻¹ (p.1 • e0)) := by
    have h1 : Continuous (fun p : ℝ × O3 => p.2⁻¹) := continuous_inv.comp continuous_snd
    have h2 : Continuous (fun p : ℝ × O3 => p.1 • e0) := continuous_fst.smul continuous_const
    exact continuous_toIso_apply.comp (h1.prodMk h2)
  have hFcont : ∀ t, Continuous (F t) := fun t =>
    hφ.continuous.comp (hcomp_cont.comp (continuous_const.prodMk continuous_id))
  have hF'cont : Continuous (fun p : ℝ × O3 => F' p.1 p.2) := by
    have h2 : Continuous (fun p : ℝ × O3 => toIso p.2⁻¹ e0) :=
      continuous_toIso_apply.comp ((continuous_inv.comp continuous_snd).prodMk continuous_const)
    exact (continuous_fderiv_eval hφ).comp (hcomp_cont.prodMk h2)
  have hK : IsCompact (Set.Icc (r - 1) (r + 1) ×ˢ (Set.univ : Set O3)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'cont.continuousOn
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μO3)
    (F := F) (F' := F') (x₀ := r) (s := Set.Icc (r - 1) (r + 1)) (bound := fun _ => M)
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun t => (hFcont t).aestronglyMeasurable)
    ((hFcont r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hF'cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun g t ht => hM (t, g) ⟨ht, Set.mem_univ g⟩)
    (integrable_const M)
    (Eventually.of_forall fun g t _ => by
      have h1 : HasDerivAt (fun s : ℝ => toIso g⁻¹ (s • e0)) (toIso g⁻¹ e0) t := by
        have hlin : HasDerivAt (fun s : ℝ => s • e0) e0 t := by
          simpa using (hasDerivAt_id t).smul_const e0
        exact (toIso g⁻¹).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hlin
      exact (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h1)
  exact h.2

lemma continuous_deriv_avgPhi {φ : Space 3 → ℝ} (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) :
    Continuous (deriv (avgPhi φ)) := by
  have heq : deriv (avgPhi φ) = fun r => ∫ g : O3, fderiv ℝ φ (toIso g⁻¹ (r • e0)) (toIso g⁻¹ e0) ∂μO3 := by
    ext r; exact (hasDerivAt_avgPhi hφ r).deriv
  rw [heq]
  have hcomp_cont : Continuous (fun p : ℝ × O3 => toIso p.2⁻¹ (p.1 • e0)) :=
    continuous_toIso_apply.comp
      ((continuous_inv.comp continuous_snd).prodMk (continuous_fst.smul continuous_const))
  have hF'cont : Continuous (fun p : ℝ × O3 => fderiv ℝ φ (toIso p.2⁻¹ (p.1 • e0)) (toIso p.2⁻¹ e0)) :=
    (continuous_fderiv_eval hφ).comp (hcomp_cont.prodMk
      (continuous_toIso_apply.comp ((continuous_inv.comp continuous_snd).prodMk continuous_const)))
  rw [continuous_iff_continuousAt]
  intro r
  have hK : IsCompact (Set.Icc (r - 1) (r + 1) ×ˢ (Set.univ : Set O3)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'cont.continuousOn
  refine continuousAt_of_dominated
    (Eventually.of_forall fun t => (hF'cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ (integrable_const M)
    (Eventually.of_forall fun g => (hF'cont.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [Icc_mem_nhds (by linarith : r - 1 < r) (by linarith : r < r + 1)] with t ht
  exact Eventually.of_forall fun g => hM (t, g) ⟨ht, Set.mem_univ g⟩

lemma integral_O3_radial_deriv_eq {φ : Space 3 → ℝ} (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    {x : Space 3} (hx : x ≠ 0) :
    ∫ g : O3, fderiv ℝ φ (toIso g⁻¹ x) (toIso g⁻¹ (‖x‖⁻¹ • x)) ∂μO3 = deriv (avgPhi φ) ‖x‖ := by
  obtain ⟨h, hh⟩ := exists_orth_eq x
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hh2 : toIso h e0 = ‖x‖⁻¹ • x := by
    calc toIso h e0 = ‖x‖⁻¹ • toIso h (‖x‖ • e0) := by
          rw [map_smul, smul_smul, inv_mul_cancel₀ hxnorm, one_smul]
      _ = ‖x‖⁻¹ • x := by rw [hh]
  have heq : (fun g : O3 => fderiv ℝ φ (toIso g⁻¹ x) (toIso g⁻¹ (‖x‖⁻¹ • x))) =
      fun g : O3 => fderiv ℝ φ (toIso (h⁻¹ * g)⁻¹ (‖x‖ • e0)) (toIso (h⁻¹ * g)⁻¹ e0) := by
    ext g
    rw [mul_inv_rev, inv_inv, toIso_mul, toIso_mul, hh, hh2]
  rw [heq, integral_mul_left_eq_self
    (fun g : O3 => fderiv ℝ φ (toIso g⁻¹ (‖x‖ • e0)) (toIso g⁻¹ e0)) h⁻¹,
    (hasDerivAt_avgPhi hφ ‖x‖).deriv]

lemma isometry_toIso (g : O3) : Isometry (toIso g) := (toIso g).isometry

lemma sphere_preimage_toIso (g : O3) (R : ℝ) :
    (toIso g) ⁻¹' Metric.sphere (0 : Space 3) R = Metric.sphere 0 R := by
  ext x; simp [Metric.mem_sphere, dist_zero_right]

lemma shell_preimage_toIso (g : O3) (R₁ R₂ : ℝ) :
    (toIso g) ⁻¹' shell R₁ R₂ = shell R₁ R₂ := by
  ext x; simp [shell]

lemma measurePreserving_hausdorff_toIso (g : O3) :
    MeasurePreserving (toIso g) μH[(2 : ℝ)] μH[(2 : ℝ)] := by
  refine ⟨(toIso g).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (toIso g).continuous.measurable hs]
  have h := (isometry_toIso g).hausdorffMeasure_preimage (d := 2) (Or.inl (by norm_num)) s
  rw [(toIso g).surjective.range_eq, Set.inter_univ] at h
  exact h

lemma integral_sphere_eq_avg {φ : Space 3 → ℝ} (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    {R : ℝ} (hR : 0 < R) :
    ∫ x in Metric.sphere (0 : Space 3) R, φ x ∂μH[(2 : ℝ)] =
      (mS * R ^ 2) * avgPhi φ R := by
  have hfin : μH[(2 : ℝ)] (Metric.sphere (0 : Space 3) R) < ⊤ := by
    rw [hausdorffMeasure_two_sphere_scale hR]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hausdorffMeasure_two_sphere_lt_top
  haveI : IsFiniteMeasure (μH[(2 : ℝ)].restrict (Metric.sphere (0 : Space 3) R)) :=
    ⟨by simpa using hfin⟩
  have hsph_meas : MeasurableSet (Metric.sphere (0 : Space 3) R) := Metric.isClosed_sphere.measurableSet
  have hinv : ∀ g : O3,
      ∫ x in Metric.sphere (0 : Space 3) R, φ (toIso g⁻¹ x) ∂μH[(2 : ℝ)] =
      ∫ x in Metric.sphere (0 : Space 3) R, φ x ∂μH[(2 : ℝ)] := by
    intro g
    have hmp : MeasurePreserving (toIso g⁻¹)
        (μH[(2 : ℝ)].restrict (Metric.sphere (0 : Space 3) R))
        (μH[(2 : ℝ)].restrict (Metric.sphere (0 : Space 3) R)) := by
      have h1' := (measurePreserving_hausdorff_toIso g⁻¹).restrict_preimage
        (s := Metric.sphere (0 : Space 3) R) hsph_meas
      rwa [sphere_preimage_toIso] at h1'
    exact hmp.integral_comp' (f := (toIso g⁻¹).toHomeomorph.toMeasurableEquiv) φ
  have hswap : ∫ x in Metric.sphere (0 : Space 3) R, φ x ∂μH[(2 : ℝ)] =
      ∫ x in Metric.sphere (0 : Space 3) R, (∫ g : O3, φ (toIso g⁻¹ x) ∂μO3) ∂μH[(2 : ℝ)] := by
    calc ∫ x in Metric.sphere (0 : Space 3) R, φ x ∂μH[(2 : ℝ)]
        = ∫ g : O3, (∫ x in Metric.sphere (0 : Space 3) R, φ x ∂μH[(2 : ℝ)]) ∂μO3 := by
            simp [integral_const]
      _ = ∫ g : O3, (∫ x in Metric.sphere (0 : Space 3) R, φ (toIso g⁻¹ x) ∂μH[(2 : ℝ)]) ∂μO3 := by
            congr 1; ext g; exact (hinv g).symm
      _ = ∫ x in Metric.sphere (0 : Space 3) R, (∫ g : O3, φ (toIso g⁻¹ x) ∂μO3) ∂μH[(2 : ℝ)] := by
            refine integral_integral_swap ?_
            have hcont : Continuous (fun p : O3 × Space 3 => φ (toIso p.1⁻¹ p.2)) :=
              hφ.continuous.comp (continuous_toIso_apply.comp
                ((continuous_inv.comp continuous_fst).prodMk continuous_snd))
            have hK : IsCompact ((Set.univ : Set O3) ×ˢ Metric.sphere (0 : Space 3) R) :=
              isCompact_univ.prod (isCompact_sphere 0 R)
            obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
            refine Integrable.mono' (integrable_const M) hcont.aestronglyMeasurable ?_
            have hae : ∀ᵐ p : O3 × Space 3 ∂(μO3.prod (μH[(2 : ℝ)].restrict (Metric.sphere (0 : Space 3) R))),
                p.2 ∈ Metric.sphere (0 : Space 3) R :=
              Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hsph_meas)
            filter_upwards [hae] with p hp
            exact hM p ⟨Set.mem_univ _, hp⟩
  rw [hswap]
  have hconst : ∫ x in Metric.sphere (0 : Space 3) R, (∫ g : O3, φ (toIso g⁻¹ x) ∂μO3) ∂μH[(2 : ℝ)] =
      ∫ _x in Metric.sphere (0 : Space 3) R, avgPhi φ R ∂μH[(2 : ℝ)] := by
    refine setIntegral_congr_fun hsph_meas fun x hx => ?_
    rw [integral_O3_eq_avgPhi]
    simp only [Metric.mem_sphere, dist_zero_right] at hx
    rw [hx]
  rw [hconst, setIntegral_const, smul_eq_mul, Measure.real,
    hausdorffMeasure_two_sphere_scale hR, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg R)]
  change R ^ 2 * mS * avgPhi φ R = mS * R ^ 2 * avgPhi φ R
  ring

lemma integral_shell_radial {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ < R₂) (f : ℝ → ℝ) :
    ∫ x in shell R₁ R₂, f ‖x‖ = volS * ∫ r in R₁..R₂, r ^ 2 * f r := by
  let g : ℝ → ℝ := fun r => if R₁ < r ∧ r < R₂ then f r else 0
  have hrew : ∫ x in shell R₁ R₂, f ‖x‖ = ∫ x : Space 3, g ‖x‖ := by
    rw [← integral_indicator (isOpen_shell R₁ R₂).measurableSet]
    congr 1; ext x
    by_cases h : R₁ < ‖x‖ ∧ ‖x‖ < R₂
    · simp [Set.indicator, shell, g, h]
    · simp [Set.indicator, shell, g, h]
  rw [hrew, integral_fun_norm_addHaar (μ := volume) g]
  have hdim : Module.finrank ℝ (Space 3) = 3 := by simp [finrank_euclideanSpace_fin]
  rw [hdim]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, show (3 : ℕ) - 1 = 2 by rfl]
  rw [← mul_assoc]
  change volS * ∫ y in Set.Ioi (0 : ℝ), y ^ 2 * g y = volS * ∫ r in R₁..R₂, r ^ 2 * f r
  congr 1
  rw [intervalIntegral.integral_of_le h12.le, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
  congr 1; ext r
  by_cases hr : r ∈ Set.Ioo R₁ R₂
  · have hrpos : r ∈ Set.Ioi (0 : ℝ) := lt_trans h1 hr.1
    simp [Set.indicator, hr, hrpos, g, hr.1, hr.2]
  · simp only [Set.indicator, hr, ↓reduceIte]
    split_ifs with hpos
    · have hnot : ¬ (R₁ < r ∧ r < R₂) := hr
      simp [g, hnot]
    · rfl

lemma integral_shell_mul_eq_avg {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ < R₂)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc R₁ R₂))
    {φ : Space 3 → ℝ} (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) :
    ∫ x in shell R₁ R₂, f ‖x‖ * φ x =
      volS * ∫ r in R₁..R₂, r ^ 2 * f r * avgPhi φ r := by
  haveI : IsFiniteMeasure (volume.restrict (shell R₁ R₂)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono fun x hx => show x ∈ Metric.ball (0 : Space 3) R₂ by
      simpa [Metric.mem_ball, dist_zero_right] using hx.2) measure_ball_lt_top
  have hinv : ∀ g : O3,
      ∫ x in shell R₁ R₂, f ‖x‖ * φ (toIso g⁻¹ x) =
      ∫ x in shell R₁ R₂, f ‖x‖ * φ x := by
    intro g
    have hmp : MeasurePreserving (toIso g⁻¹)
        (volume.restrict (shell R₁ R₂)) (volume.restrict (shell R₁ R₂)) := by
      have h1' := (toIso g⁻¹).measurePreserving.restrict_preimage
        (s := shell R₁ R₂) (isOpen_shell R₁ R₂).measurableSet
      rwa [shell_preimage_toIso] at h1'
    have hcomp := hmp.integral_comp' (f := (toIso g⁻¹).toHomeomorph.toMeasurableEquiv)
      (fun x : Space 3 => f ‖x‖ * φ x)
    rw [← hcomp]
    congr 1; ext x
    change f ‖x‖ * φ (toIso g⁻¹ x) = f ‖toIso g⁻¹ x‖ * φ (toIso g⁻¹ x)
    rw [(toIso g⁻¹).norm_map]
  have hswap : ∫ x in shell R₁ R₂, f ‖x‖ * φ x =
      ∫ x in shell R₁ R₂, f ‖x‖ * (∫ g : O3, φ (toIso g⁻¹ x) ∂μO3) := by
    calc ∫ x in shell R₁ R₂, f ‖x‖ * φ x
        = ∫ g : O3, (∫ x in shell R₁ R₂, f ‖x‖ * φ x) ∂μO3 := by simp [integral_const]
      _ = ∫ g : O3, (∫ x in shell R₁ R₂, f ‖x‖ * φ (toIso g⁻¹ x)) ∂μO3 := by
            congr 1; ext g; exact (hinv g).symm
      _ = ∫ x in shell R₁ R₂, (∫ g : O3, f ‖x‖ * φ (toIso g⁻¹ x) ∂μO3) := by
            refine integral_integral_swap ?_
            obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
            have hcont2 : Continuous (fun p : O3 × Space 3 => φ (toIso p.1⁻¹ p.2)) :=
              hφ.continuous.comp (continuous_toIso_apply.comp
                ((continuous_inv.comp continuous_fst).prodMk continuous_snd))
            have hK2 : IsCompact ((Set.univ : Set O3) ×ˢ Metric.closedBall (0 : Space 3) R₂) :=
              isCompact_univ.prod (isCompact_closedBall 0 R₂)
            obtain ⟨M2, hM2⟩ := hK2.exists_bound_of_continuousOn hcont2.continuousOn
            have hM1nn : 0 ≤ max M1 0 := le_max_right _ _
            have hf_meas : AEStronglyMeasurable (fun x : Space 3 => f ‖x‖) (volume.restrict (shell R₁ R₂)) :=
              (hf.comp continuous_norm.continuousOn fun x hx => ⟨hx.1.le, hx.2.le⟩).aestronglyMeasurable
                (isOpen_shell R₁ R₂).measurableSet
            have hmeas : AEStronglyMeasurable
                (Function.uncurry fun g x => f ‖x‖ * φ (toIso g⁻¹ x))
                (μO3.prod (volume.restrict (shell R₁ R₂))) :=
              (hf_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
                hcont2.aestronglyMeasurable
            refine Integrable.mono' (integrable_const (max M1 0 * max M2 0)) hmeas ?_
            have hae : ∀ᵐ p : O3 × Space 3 ∂(μO3.prod (volume.restrict (shell R₁ R₂))),
                p.2 ∈ shell R₁ R₂ :=
              Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (isOpen_shell R₁ R₂).measurableSet)
            filter_upwards [hae] with p hp
            dsimp only [Function.uncurry]
            rw [norm_mul]
            exact mul_le_mul ((hM1 ‖p.2‖ ⟨hp.1.le, hp.2.le⟩).trans (le_max_left _ _))
              ((hM2 p ⟨Set.mem_univ _, by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2.le⟩).trans
                (le_max_left _ _)) (norm_nonneg _) hM1nn
      _ = ∫ x in shell R₁ R₂, f ‖x‖ * (∫ g : O3, φ (toIso g⁻¹ x) ∂μO3) := by
            congr 1; ext x; exact integral_const_mul _ _
  rw [hswap]
  have heq : (fun x : Space 3 => f ‖x‖ * ∫ g : O3, φ (toIso g⁻¹ x) ∂μO3) =
      fun x => (fun r => f r * avgPhi φ r) ‖x‖ := by
    ext x; rw [integral_O3_eq_avgPhi]
  rw [heq]
  rw [integral_shell_radial h1 h12 (fun r => f r * avgPhi φ r)]
  congr 1
  refine intervalIntegral.integral_congr fun r _ => by ring

lemma sum_coord_pderiv_eq_fderiv {φ : Space 3 → ℝ} (x : Space 3) :
    ∑ i : Fin 3, (x i / ‖x‖) * pderiv i φ x = fderiv ℝ φ x (‖x‖⁻¹ • x) := by
  rw [fderiv_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (x i / ‖x‖) * pderiv i φ x = pderiv i φ x * (‖x‖⁻¹ * x i)
  rw [div_eq_inv_mul]; ring

lemma integral_shell_radial_grad_eq_avg {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ < R₂)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc R₁ R₂))
    {φ : Space 3 → ℝ} (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) :
    ∫ x in shell R₁ R₂, (∑ i : Fin 3, f ‖x‖ * (x i / ‖x‖) * pderiv i φ x) =
      volS * ∫ r in R₁..R₂, r ^ 2 * f r * deriv (avgPhi φ) r := by
  haveI : IsFiniteMeasure (volume.restrict (shell R₁ R₂)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono fun x hx => show x ∈ Metric.ball (0 : Space 3) R₂ by
      simpa [Metric.mem_ball, dist_zero_right] using hx.2) measure_ball_lt_top
  have hsum : ∀ x : Space 3,
      ∑ i : Fin 3, f ‖x‖ * (x i / ‖x‖) * pderiv i φ x =
      f ‖x‖ * fderiv ℝ φ x (‖x‖⁻¹ • x) := by
    intro x
    rw [← sum_coord_pderiv_eq_fderiv x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hsum]
  have hinv : ∀ g : O3,
      ∫ x in shell R₁ R₂, f ‖x‖ * fderiv ℝ φ (toIso g⁻¹ x) (toIso g⁻¹ (‖x‖⁻¹ • x)) =
      ∫ x in shell R₁ R₂, f ‖x‖ * fderiv ℝ φ x (‖x‖⁻¹ • x) := by
    intro g
    have hmp : MeasurePreserving (toIso g⁻¹)
        (volume.restrict (shell R₁ R₂)) (volume.restrict (shell R₁ R₂)) := by
      have h1' := (toIso g⁻¹).measurePreserving.restrict_preimage
        (s := shell R₁ R₂) (isOpen_shell R₁ R₂).measurableSet
      rwa [shell_preimage_toIso] at h1'
    have hcomp := hmp.integral_comp' (f := (toIso g⁻¹).toHomeomorph.toMeasurableEquiv)
      (fun x : Space 3 => f ‖x‖ * fderiv ℝ φ x (‖x‖⁻¹ • x))
    rw [← hcomp]
    congr 1; ext x
    change f ‖x‖ * fderiv ℝ φ (toIso g⁻¹ x) (toIso g⁻¹ (‖x‖⁻¹ • x)) =
      f ‖toIso g⁻¹ x‖ * fderiv ℝ φ (toIso g⁻¹ x) (‖toIso g⁻¹ x‖⁻¹ • toIso g⁻¹ x)
    rw [(toIso g⁻¹).norm_map, map_smul]
  have hswap : ∫ x in shell R₁ R₂, f ‖x‖ * fderiv ℝ φ x (‖x‖⁻¹ • x) =
      ∫ x in shell R₁ R₂, f ‖x‖ * (∫ g : O3, fderiv ℝ φ (toIso g⁻¹ x) (toIso g⁻¹ (‖x‖⁻¹ • x)) ∂μO3) := by
    calc ∫ x in shell R₁ R₂, f ‖x‖ * fderiv ℝ φ x (‖x‖⁻¹ • x)
        = ∫ g : O3, (∫ x in shell R₁ R₂, f ‖x‖ * fderiv ℝ φ x (‖x‖⁻¹ • x)) ∂μO3 := by
            simp [integral_const]
      _ = ∫ g : O3, (∫ x in shell R₁ R₂, f ‖x‖ * fderiv ℝ φ (toIso g⁻¹ x) (toIso g⁻¹ (‖x‖⁻¹ • x))) ∂μO3 := by
            congr 1; ext g; exact (hinv g).symm
      _ = ∫ x in shell R₁ R₂, (∫ g : O3, f ‖x‖ * fderiv ℝ φ (toIso g⁻¹ x) (toIso g⁻¹ (‖x‖⁻¹ • x)) ∂μO3) := by
            refine integral_integral_swap ?_
            obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
            have hfd_cont : Continuous (fun x : Space 3 => fderiv ℝ φ x) :=
              hφ.continuous_fderiv (by simp)
            have hK2 : IsCompact (Metric.closedBall (0 : Space 3) R₂) := isCompact_closedBall 0 R₂
            obtain ⟨M2, hM2⟩ := hK2.exists_bound_of_continuousOn hfd_cont.continuousOn
            have hM1nn : 0 ≤ max M1 0 := le_max_right _ _
            have hf_meas : AEStronglyMeasurable (fun x : Space 3 => f ‖x‖) (volume.restrict (shell R₁ R₂)) :=
              (hf.comp continuous_norm.continuousOn fun x hx => ⟨hx.1.le, hx.2.le⟩).aestronglyMeasurable
                (isOpen_shell R₁ R₂).measurableSet
            have hinv_meas : AEStronglyMeasurable (fun x : Space 3 => ‖x‖⁻¹) (volume.restrict (shell R₁ R₂)) :=
              (ContinuousOn.inv₀ continuous_norm.continuousOn fun x hx => (lt_trans h1 hx.1).ne').aestronglyMeasurable
                (isOpen_shell R₁ R₂).measurableSet
            have hbase_cont : Continuous (fun p : O3 × Space 3 =>
                fderiv ℝ φ (toIso p.1⁻¹ p.2) (toIso p.1⁻¹ p.2)) :=
              (continuous_fderiv_eval hφ).comp
                ((continuous_toIso_apply.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd)).prodMk
                  (continuous_toIso_apply.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd)))
            have hmeas : AEStronglyMeasurable
                (Function.uncurry fun g x => f ‖x‖ * fderiv ℝ φ (toIso g⁻¹ x) (toIso g⁻¹ (‖x‖⁻¹ • x)))
                (μO3.prod (volume.restrict (shell R₁ R₂))) := by
              have heq : (Function.uncurry fun g x => f ‖x‖ * fderiv ℝ φ (toIso g⁻¹ x) (toIso g⁻¹ (‖x‖⁻¹ • x))) =
                  fun p : O3 × Space 3 =>
                    (f ‖p.2‖ * ‖p.2‖⁻¹) * fderiv ℝ φ (toIso p.1⁻¹ p.2) (toIso p.1⁻¹ p.2) := by
                ext p; dsimp only [Function.uncurry]; rw [map_smul, map_smul, smul_eq_mul]; ring
              rw [heq]
              exact ((hf_meas.mul hinv_meas).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
                hbase_cont.aestronglyMeasurable
            refine Integrable.mono' (integrable_const (max M1 0 * max M2 0)) hmeas ?_
            have hae : ∀ᵐ p : O3 × Space 3 ∂(μO3.prod (volume.restrict (shell R₁ R₂))),
                p.2 ∈ shell R₁ R₂ :=
              Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (isOpen_shell R₁ R₂).measurableSet)
            filter_upwards [hae] with p hp
            dsimp only [Function.uncurry]
            have hxpos : 0 < ‖p.2‖ := lt_trans h1 hp.1
            have hunit : ‖toIso p.1⁻¹ (‖p.2‖⁻¹ • p.2)‖ = 1 := by
              rw [(toIso p.1⁻¹).norm_map, norm_smul, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne']
            rw [norm_mul]
            refine mul_le_mul ((hM1 ‖p.2‖ ⟨hp.1.le, hp.2.le⟩).trans (le_max_left _ _)) ?_
              (norm_nonneg _) hM1nn
            calc ‖fderiv ℝ φ (toIso p.1⁻¹ p.2) (toIso p.1⁻¹ (‖p.2‖⁻¹ • p.2))‖
                ≤ ‖fderiv ℝ φ (toIso p.1⁻¹ p.2)‖ * ‖toIso p.1⁻¹ (‖p.2‖⁻¹ • p.2)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ = ‖fderiv ℝ φ (toIso p.1⁻¹ p.2)‖ := by rw [hunit, mul_one]
              _ ≤ max M2 0 := (hM2 (toIso p.1⁻¹ p.2) (by
                  simp [Metric.mem_closedBall, dist_zero_right, hp.2.le])).trans (le_max_left _ _)
      _ = ∫ x in shell R₁ R₂, f ‖x‖ * (∫ g : O3, fderiv ℝ φ (toIso g⁻¹ x) (toIso g⁻¹ (‖x‖⁻¹ • x)) ∂μO3) := by
            congr 1; ext x; exact integral_const_mul _ _
  rw [hswap]
  have hcongr : ∫ x in shell R₁ R₂, f ‖x‖ * (∫ g : O3, fderiv ℝ φ (toIso g⁻¹ x) (toIso g⁻¹ (‖x‖⁻¹ • x)) ∂μO3) =
      ∫ x in shell R₁ R₂, (fun r => f r * deriv (avgPhi φ) r) ‖x‖ := by
    refine setIntegral_congr_fun (isOpen_shell R₁ R₂).measurableSet fun x hx => ?_
    have hxne : x ≠ 0 := norm_pos_iff.mp (lt_trans h1 hx.1)
    rw [integral_O3_radial_deriv_eq hφ hxne]
  rw [hcongr]
  rw [integral_shell_radial h1 h12 (fun r => f r * deriv (avgPhi φ) r)]
  congr 1
  refine intervalIntegral.integral_congr fun r _ => by ring

/-- Weak integration by parts for a `C¹` function on an open set `Ω ⊆ Space 3`. -/
lemma weak_ibp_of_c1 {Ω : Set (Space 3)} (hΩ : IsOpen Ω)
    {F : Space 3 → ℝ} {dF : Space 3 → Fin 3 → ℝ}
    (hF : ∀ x ∈ Ω, HasFDerivAt F (∑ j : Fin 3, dF x j • EuclideanSpace.proj (𝕜 := ℝ) j) x)
    (hFcont : ContinuousOn F Ω) (hdFcont : ∀ i, ContinuousOn (fun x => dF x i) Ω)
    (i : Fin 3) {ψ : Space 3 → ℝ} (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ)
    (hsupp : HasCompactSupport ψ) (htsupp : tsupport ψ ⊆ Ω) :
    ∫ x in Ω, ψ x * dF x i = - ∫ x in Ω, pderiv i ψ x * F x := by
  classical
  let G : Space 3 → ℝ := fun x => if x ∈ Ω then ψ x * F x else 0
  let dGi : Space 3 → ℝ := fun x => if x ∈ Ω then pderiv i ψ x * F x + ψ x * dF x i else 0
  have hG_deriv : ∀ x : Space 3,
      HasDerivAt (fun t : ℝ => G (x + t • EuclideanSpace.single i (1 : ℝ))) (dGi x) 0 := by
    intro x
    by_cases hx : x ∈ Ω
    · have hev : ∀ᶠ t : ℝ in nhds 0, x + t • EuclideanSpace.single i (1 : ℝ) ∈ Ω :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
          (by simpa using hΩ.mem_nhds hx)
      have hGeq : (fun t : ℝ => G (x + t • EuclideanSpace.single i (1 : ℝ))) =ᶠ[nhds 0]
          fun t => ψ (x + t • EuclideanSpace.single i (1 : ℝ)) * F (x + t • EuclideanSpace.single i (1 : ℝ)) := by
        filter_upwards [hev] with t ht
        simp [G, ht]
      have hpath : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ)))
      have h0eq : x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = x := by simp
      have h1 : HasDerivAt (fun t : ℝ => ψ (x + t • EuclideanSpace.single i (1 : ℝ))) (pderiv i ψ x) 0 := by
        have hfd := (hψ.differentiable (by simp) x).hasFDerivAt
        rw [← h0eq] at hfd
        exact (hfd.comp_hasDerivAt (0 : ℝ) hpath).congr_deriv (by simp [pderiv, h0eq])
      have h2 : HasDerivAt (fun t : ℝ => F (x + t • EuclideanSpace.single i (1 : ℝ))) (dF x i) 0 := by
        have hfd := hF x hx
        rw [← h0eq] at hfd
        exact (hfd.comp_hasDerivAt (0 : ℝ) hpath).congr_deriv (by
          simp [h0eq, EuclideanSpace.proj, PiLp.single_apply])
      have hmul := h1.fun_mul h2
      simpa [dGi, hx, mul_comm] using hmul.congr_of_eventuallyEq hGeq
    · have hnot : x ∉ tsupport ψ := fun h => hx (htsupp h)
      have hopen_c : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
      have hev : ∀ᶠ t : ℝ in nhds 0, x + t • EuclideanSpace.single i (1 : ℝ) ∈ (tsupport ψ)ᶜ :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
          (by simpa using hopen_c.mem_nhds hnot)
      have hGeq : (fun t : ℝ => G (x + t • EuclideanSpace.single i (1 : ℝ))) =ᶠ[nhds 0] fun _ => 0 := by
        filter_upwards [hev] with t ht
        have hψ0 : ψ (x + t • EuclideanSpace.single i (1 : ℝ)) = 0 := image_eq_zero_of_notMem_tsupport ht
        simp [G, hψ0]
      simpa [dGi, hx] using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hGeq
  have hG_supp : HasCompactSupport G := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp ?_
    intro x hx
    simp only [Function.mem_support, G] at hx
    split_ifs at hx with h
    · exact subset_tsupport ψ (left_ne_zero_of_mul hx)
    · exact absurd rfl hx
  have hdGi_supp : HasCompactSupport dGi := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp ?_
    intro x hx
    simp only [Function.mem_support, dGi] at hx
    split_ifs at hx with h
    · by_contra hnot
      have h1 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      have h2 : pderiv i ψ x = 0 := by
        have hev : ψ =ᶠ[nhds x] 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        unfold pderiv
        rw [hev.fderiv_eq]; simp
      simp [h1, h2] at hx
    · exact absurd rfl hx
  have hdGi_cont : Continuous dGi := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ω
    · have hev : dGi =ᶠ[nhds x] fun y => pderiv i ψ y * F y + ψ y * dF y i := by
        filter_upwards [hΩ.mem_nhds hx] with y hy; simp [dGi, hy]
      have hpc : Continuous (pderiv i ψ) :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
          (hψ.continuous_fderiv (by simp))
      exact ((hpc.continuousAt.mul (hFcont.continuousAt (hΩ.mem_nhds hx))).add
        (hψ.continuous.continuousAt.mul ((hdFcont i).continuousAt (hΩ.mem_nhds hx)))).congr hev.symm
    · have hnot : x ∉ tsupport ψ := fun h => hx (htsupp h)
      have hev : dGi =ᶠ[nhds x] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
        have h1 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
        have h2 : pderiv i ψ y = 0 := by
          have hev' : ψ =ᶠ[nhds y] 0 := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with z hz
            exact image_eq_zero_of_notMem_tsupport hz
          unfold pderiv; rw [hev'.fderiv_eq]; simp
        simp [dGi, h1, h2]
      exact continuousAt_const.congr hev.symm
  -- Show ∫ x, dGi x = 0 via Fubini splitting off coordinate i and 1D FTC
  have hint_zero : ∫ x : Space 3, dGi x = 0 := by
    let eLp : (Fin 3 → ℝ) ≃ᵐ Space 3 := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
    have hmp1 : MeasurePreserving eLp volume volume := PiLp.volume_preserving_toLp (Fin 3)
    rw [← hmp1.integral_comp' (f := eLp)]
    have hmp2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
        (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
    rw [← hmp2.integral_comp' (f := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm)]
    have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
        dGi (eLp ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm p)))
        (volume.prod volume) := by
      have hint0 : Integrable dGi volume := hdGi_cont.integrable_of_hasCompactSupport hdGi_supp
      exact ((hmp1.comp hmp2).integrable_comp_emb
        (eLp.measurableEmbedding.comp
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm.measurableEmbedding)).mpr hint0
    rw [integral_prod_symm _ hint_prod]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    -- Compact support radius covering both G and dGi
    obtain ⟨M', hM'⟩ := (hG_supp.isCompact.union hdGi_supp.isCompact).isBounded.subset_closedBall (0 : Space 3)
    set R' := max M' 1 + 1
    have hR'pos : 0 < R' := by positivity
    let line : ℝ → Space 3 := fun t => eLp (i.insertNth (α := fun _ : Fin 3 => ℝ) t y)
    have hline_add : ∀ t s : ℝ, line (t + s) = line t + s • EuclideanSpace.single i (1 : ℝ) := by
      intro t s
      ext j
      show (i.insertNth (α := fun _ : Fin 3 => ℝ) (t + s) y) j =
        (i.insertNth (α := fun _ : Fin 3 => ℝ) t y) j + s * (EuclideanSpace.single i (1 : ℝ) j)
      by_cases hji : j = i
      · subst hji; simp [Fin.insertNth_apply_same, PiLp.single_apply]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simp [Fin.insertNth_apply_succAbove, PiLp.single_apply, Fin.succAbove_ne]
    have hderiv_line : ∀ t : ℝ, HasDerivAt (fun s => G (line s)) (dGi (line t)) t := by
      intro t
      have h0 : HasDerivAt (fun r : ℝ => G (line t + r • EuclideanSpace.single i (1 : ℝ)))
          (dGi (line t)) (t - t) := by
        simpa using hG_deriv (line t)
      have hst : HasDerivAt (fun s : ℝ => s - t) 1 t := by
        simpa using (hasDerivAt_id t).sub_const t
      have hcomp : HasDerivAt
          ((fun r : ℝ => G (line t + r • EuclideanSpace.single i (1 : ℝ))) ∘ (fun s : ℝ => s - t))
          (dGi (line t) * 1) t :=
        HasDerivAt.comp t h0 hst
      have hshift : HasDerivAt (fun s : ℝ => G (line t + (s - t) • EuclideanSpace.single i (1 : ℝ)))
          (dGi (line t)) t :=
        hcomp.congr_deriv (mul_one _)
      have heq : (fun s : ℝ => G (line s)) =
          fun s : ℝ => G (line t + (s - t) • EuclideanSpace.single i (1 : ℝ)) := by
        ext s; rw [← hline_add, add_sub_cancel]
      rwa [heq]
    have hsupp_line : ∀ t : ℝ, R' ≤ |t| → G (line t) = 0 ∧ dGi (line t) = 0 := by
      intro t ht
      have hnorm : R' ≤ ‖line t‖ := by
        have hc := PiLp.norm_apply_le (line t) i
        have hli : (line t) i = t := Fin.insertNth_apply_same (α := fun _ : Fin 3 => ℝ) i t y
        rw [hli, Real.norm_eq_abs] at hc
        exact ht.trans hc
      have hnot_u : line t ∉ tsupport G ∪ tsupport dGi := fun hm => by
        have hle : ‖line t‖ ≤ M' := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hM' hm
        linarith [le_max_left M' 1]
      exact ⟨image_eq_zero_of_notMem_tsupport (fun h => hnot_u (Or.inl h)),
             image_eq_zero_of_notMem_tsupport (fun h => hnot_u (Or.inr h))⟩
    have hline_cont : Continuous (fun t => dGi (line t)) := by
      have hline : Continuous line := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => ?_)
        by_cases hji : j = i
        · subst hji
          simp only [Fin.insertNth_apply_same]
          exact continuous_id
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          simp only [Fin.insertNth_apply_succAbove]
          exact continuous_const
      exact hdGi_cont.comp hline
    have hint_eq : ∫ t : ℝ, dGi (line t) = ∫ t in (-R')..R', dGi (line t) := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
      congr 1; ext t
      by_cases ht : t ∈ Set.Ioc (-R') R'
      · simp [Set.indicator, ht]
      · simp only [Set.indicator, ht, ↓reduceIte]
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h1 | h2
        · exact (hsupp_line t (by rw [abs_of_nonpos (by linarith)]; linarith)).2
        · exact (hsupp_line t (by rw [abs_of_pos (by linarith)]; linarith)).2
    have hftc : ∫ t in (-R')..R', dGi (line t) = G (line R') - G (line (-R')) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv_line t)
        (hline_cont.intervalIntegrable _ _)
    change ∫ t : ℝ, dGi (line t) = 0
    rw [hint_eq, hftc,
      (hsupp_line R' (by rw [abs_of_pos hR'pos])).1,
      (hsupp_line (-R') (by rw [abs_neg, abs_of_pos hR'pos])).1]
    simp
  have hint_split : ∫ x in Ω, (pderiv i ψ x * F x + ψ x * dF x i) = 0 := by
    rw [← integral_indicator hΩ.measurableSet, ← hint_zero]
    congr 1
  have hint1 : IntegrableOn (fun x => pderiv i ψ x * F x) Ω volume := by
    let g1 : Space 3 → ℝ := fun x => if x ∈ Ω then pderiv i ψ x * F x else 0
    have hg1_cont : Continuous g1 := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ Ω
      · have hev : g1 =ᶠ[nhds x] fun y => pderiv i ψ y * F y := by
          filter_upwards [hΩ.mem_nhds hx] with y hy; simp [g1, hy]
        have hpc : Continuous (pderiv i ψ) :=
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
            (hψ.continuous_fderiv (by simp))
        exact (hpc.continuousAt.mul (hFcont.continuousAt (hΩ.mem_nhds hx))).congr hev.symm
      · have hnot : x ∉ tsupport ψ := fun h => hx (htsupp h)
        have hev : g1 =ᶠ[nhds x] 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
          have h2 : pderiv i ψ y = 0 := by
            have hev' : ψ =ᶠ[nhds y] 0 := by
              filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with z hz
              exact image_eq_zero_of_notMem_tsupport hz
            unfold pderiv; rw [hev'.fderiv_eq]; simp
          simp [g1, h2]
        exact continuousAt_const.congr hev.symm
    have hg1_supp : HasCompactSupport g1 := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp ?_
      intro x hx
      simp only [Function.mem_support, g1] at hx
      split_ifs at hx with h
      · by_contra hnot
        have h2 : pderiv i ψ x = 0 := by
          have hev' : ψ =ᶠ[nhds x] 0 := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with z hz
            exact image_eq_zero_of_notMem_tsupport hz
          unfold pderiv; rw [hev'.fderiv_eq]; simp
        simp [h2] at hx
      · exact absurd rfl hx
    have hg1_int : Integrable g1 volume := hg1_cont.integrable_of_hasCompactSupport hg1_supp
    exact (hg1_int.integrableOn (s := Ω)).congr_fun (fun x hx => by simp [g1, hx]) hΩ.measurableSet
  have hint2 : IntegrableOn (fun x => ψ x * dF x i) Ω volume := by
    let g2 : Space 3 → ℝ := fun x => if x ∈ Ω then ψ x * dF x i else 0
    have hg2_cont : Continuous g2 := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ Ω
      · have hev : g2 =ᶠ[nhds x] fun y => ψ y * dF y i := by
          filter_upwards [hΩ.mem_nhds hx] with y hy; simp [g2, hy]
        exact (hψ.continuous.continuousAt.mul ((hdFcont i).continuousAt (hΩ.mem_nhds hx))).congr hev.symm
      · have hnot : x ∉ tsupport ψ := fun h => hx (htsupp h)
        have hev : g2 =ᶠ[nhds x] 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
          have h1 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
          simp [g2, h1]
        exact continuousAt_const.congr hev.symm
    have hg2_supp : HasCompactSupport g2 := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp ?_
      intro x hx
      simp only [Function.mem_support, g2] at hx
      split_ifs at hx with h
      · exact subset_tsupport ψ (left_ne_zero_of_mul hx)
      · exact absurd rfl hx
    have hg2_int : Integrable g2 volume := hg2_cont.integrable_of_hasCompactSupport hg2_supp
    exact (hg2_int.integrableOn (s := Ω)).congr_fun (fun x hx => by simp [g2, hx]) hΩ.measurableSet
  rw [integral_add hint1 hint2] at hint_split
  linarith

/-- Divergence-theorem trace condition for a radial `C¹` function on `shell R₁ R₂`, proved by
Weierstrass polynomial approximation on `[R₁², R₂²]` without computing `μH[2]`. -/
lemma trace_of_radial_c1 {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ < R₂)
    {W W' : ℝ → ℝ}
    (hW : ∀ r ∈ Set.Icc R₁ R₂, HasDerivWithinAt W (W' r) (Set.Icc R₁ R₂) r)
    (hWcont : ContinuousOn W (Set.Icc R₁ R₂))
    (hW'cont : ContinuousOn W' (Set.Icc R₁ R₂))
    (i : Fin 3) {φ : Space 3 → ℝ} (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    {ν : Space 3 → Space 3} (hν : ∀ x ∈ frontier (shell R₁ R₂), ‖ν x‖ = 1)
    (hdiv : ∀ ψ : Space 3 → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) ψ →
      ∫ x in shell R₁ R₂, pderiv i ψ x =
        ∫ x in frontier (shell R₁ R₂), ψ x * ν x i ∂μH[(2 : ℝ)]) :
    ∫ x in shell R₁ R₂, (pderiv i φ x * W ‖x‖ + φ x * (W' ‖x‖ * (x i / ‖x‖))) =
      ∫ x in frontier (shell R₁ R₂), φ x * W ‖x‖ * ν x i ∂μH[(2 : ℝ)] := by
  set a : ℝ := R₁ ^ 2
  set b : ℝ := R₂ ^ 2
  have hab : a < b := by nlinarith
  have ha0 : 0 < a := sq_pos_of_pos h1
  -- Set g(s) = W(√s), g'(s) = W'(√s) / (2 √s) on [a, b]
  let g : ℝ → ℝ := fun s => W (Real.sqrt s)
  let g' : ℝ → ℝ := fun s => W' (Real.sqrt s) / (2 * Real.sqrt s)
  have hsqrt_mem : ∀ s ∈ Set.Icc a b, Real.sqrt s ∈ Set.Icc R₁ R₂ := by
    intro s hs
    exact ⟨by rw [← Real.sqrt_sq h1.le]; exact Real.sqrt_le_sqrt hs.1,
           by rw [← Real.sqrt_sq (lt_trans h1 h12).le]; exact Real.sqrt_le_sqrt hs.2⟩
  have hg_deriv : ∀ s ∈ Set.Icc a b, HasDerivWithinAt g (g' s) (Set.Icc a b) s := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le ha0 hs.1
    have h1' := hW (Real.sqrt s) (hsqrt_mem s hs)
    have h2' := (Real.hasDerivAt_sqrt hspos.ne').hasDerivWithinAt (s := Set.Icc a b)
    have hcomp := h1'.comp s h2' (fun t ht => hsqrt_mem t ht)
    exact hcomp.congr_deriv (by dsimp [g']; ring)
  have hg'_cont : ContinuousOn g' (Set.Icc a b) := by
    refine (hW'cont.comp Real.continuous_sqrt.continuousOn (fun s hs => hsqrt_mem s hs)).div
      (continuousOn_const.mul Real.continuous_sqrt.continuousOn) fun s hs => ?_
    have hspos : 0 < s := lt_of_lt_of_le ha0 hs.1
    exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hspos).ne'
  -- Measure finiteness of shell and frontier
  have hvol_fin : volume (shell R₁ R₂) < ⊤ :=
    lt_of_le_of_lt (measure_mono fun x hx => show x ∈ Metric.ball (0 : Space 3) R₂ by
      simpa [Metric.mem_ball, dist_zero_right] using hx.2) measure_ball_lt_top
  haveI : IsFiniteMeasure (volume.restrict (shell R₁ R₂)) := ⟨by simpa using hvol_fin⟩
  have hfr_fin : μH[(2 : ℝ)] (frontier (shell R₁ R₂)) < ⊤ := by
    rw [frontier_shell h1 h12]
    refine lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · rw [hausdorffMeasure_two_sphere_scale h1]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hausdorffMeasure_two_sphere_lt_top
    · rw [hausdorffMeasure_two_sphere_scale (lt_trans h1 h12)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hausdorffMeasure_two_sphere_lt_top
  haveI : IsFiniteMeasure (μH[(2 : ℝ)].restrict (frontier (shell R₁ R₂))) := ⟨by simpa using hfr_fin⟩
  -- Bounds for φ, pderiv i φ on closedBall 0 R₂
  have hK : IsCompact (Metric.closedBall (0 : Space 3) R₂) := isCompact_closedBall 0 R₂
  obtain ⟨Mφ, hMφ⟩ := hK.exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hpφ_cont : Continuous (pderiv i φ) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
      (hφ.continuous_fderiv (by simp))
  obtain ⟨Mdφ, hMdφ⟩ := hK.exists_bound_of_continuousOn hpφ_cont.continuousOn
  set M1 : ℝ := max Mφ 0
  set M2 : ℝ := max Mdφ 0
  set C : ℝ := (M2 * (b - a) + M1 * (2 * R₂)) * volume.real (shell R₁ R₂) +
      M1 * (b - a) * (μH[(2 : ℝ)].real (frontier (shell R₁ R₂))) + 1
  have hCpos : 0 < C := by
    have : 0 ≤ (M2 * (b - a) + M1 * (2 * R₂)) * volume.real (shell R₁ R₂) +
        M1 * (b - a) * (μH[(2 : ℝ)].real (frontier (shell R₁ R₂))) := by
      have hM1 : 0 ≤ M1 := le_max_right _ _
      have hM2 : 0 ≤ M2 := le_max_right _ _
      have hR2 : 0 ≤ R₂ := (lt_trans h1 h12).le
      have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
      positivity
    linarith
  -- Show |LHS - RHS| ≤ C * ε for all ε > 0
  refine eq_of_abs_sub_le_all fun ε hε => ?_
  set η : ℝ := ε / C
  have hη : 0 < η := div_pos hε hCpos
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn a b g' hg'_cont η hη
  -- Build polynomial P with P' = q and P(a) = g(a)
  let P₀ : Polynomial ℝ :=
    ∑ n ∈ q.support, Polynomial.monomial (n + 1) (q.coeff n / ((n + 1 : ℕ) : ℝ))
  let P : Polynomial ℝ := P₀ + Polynomial.C (g a - P₀.eval a)
  have hP₀_deriv : P₀.derivative = q := by
    have h1' : P₀.derivative =
        ∑ n ∈ q.support, Polynomial.monomial n (q.coeff n) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Polynomial.derivative_monomial]
      congr 1
      have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hne]
    rw [h1', ← Polynomial.as_sum_support q]
  have hP_deriv : ∀ s : ℝ, HasDerivAt (fun t => P.eval t) (q.eval s) s := by
    intro s
    have h1' : HasDerivAt (fun t => P₀.eval t) (P₀.derivative.eval s) s := P₀.hasDerivAt s
    have h2' : HasDerivAt (fun _ : ℝ => g a - P₀.eval a) 0 s := hasDerivAt_const s _
    have hsum := h1'.fun_add h2'
    have hPeq : (fun t => P.eval t) = fun t => P₀.eval t + (g a - P₀.eval a) := by
      ext t; simp [P]
    rw [hPeq]
    simpa [hP₀_deriv] using hsum
  have hP_a : P.eval a = g a := by simp [P]
  have hP_bound : ∀ s ∈ Set.Icc a b, |P.eval s - g s| ≤ (b - a) * η := by
    intro s hs
    have hdiff_deriv : ∀ t ∈ Set.uIcc a s,
        HasDerivWithinAt (fun u => P.eval u - g u) (q.eval t - g' t) (Set.Icc a b) t := by
      intro t ht
      rw [Set.uIcc_of_le hs.1] at ht
      exact (hP_deriv t).hasDerivWithinAt.fun_sub (hg_deriv t ⟨ht.1, ht.2.trans hs.2⟩)
    have hftc : ∫ t in a..s, (q.eval t - g' t) = (P.eval s - g s) - (P.eval a - g a) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun u => P.eval u - g u) (f' := fun u => q.eval u - g' u) hs.1 ?_ ?_ ?_
      · exact (P.continuous.continuousOn.sub
          (hWcont.comp Real.continuous_sqrt.continuousOn (fun t ht => hsqrt_mem t ht))).mono
            (Set.Icc_subset_Icc_right hs.2)
      · intro t ht
        have hmem : t ∈ Set.Ioo a b := ⟨ht.1, lt_of_lt_of_le ht.2 hs.2⟩
        exact (hdiff_deriv t (by rw [Set.uIcc_of_le hs.1]; exact ⟨ht.1.le, ht.2.le⟩)).hasDerivAt
          (Icc_mem_nhds hmem.1 hmem.2)
      · exact ((q.continuous.continuousOn.sub hg'_cont).mono
          (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    rw [hP_a, sub_self, sub_zero] at hftc
    rw [← hftc]
    calc |∫ t in a..s, (q.eval t - g' t)|
        = ‖∫ t in a..s, (q.eval t - g' t)‖ := rfl
      _ ≤ η * |s - a| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
          rw [Set.uIoc_of_le hs.1] at ht
          exact (hq t ⟨ht.1.le, ht.2.trans hs.2⟩).le
      _ ≤ (b - a) * η := by
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
          nlinarith [hs.2]
  -- Define smooth approximation wP(x) = P(‖x‖²)
  let wP : Space 3 → ℝ := fun x => P.eval (‖x‖ ^ 2)
  have hwP_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) wP := by
    have heq : wP = fun x : Space 3 => ∑ n ∈ P.support, P.coeff n * (‖x‖ ^ 2) ^ n := by
      ext x; simp [wP, Polynomial.eval_eq_sum, Polynomial.sum_def]
    rw [heq]
    exact ContDiff.sum fun n _ => contDiff_const.mul (contDiff_norm_sq.pow n)
  have hpderiv_wP : ∀ x : Space 3, pderiv i wP x = q.eval (‖x‖ ^ 2) * (2 * x i) := by
    intro x
    unfold pderiv
    have hcomp := (hP_deriv (‖x‖ ^ 2)).comp_hasFDerivAt x (hasFDerivAt_norm_sq x)
    change (fderiv ℝ ((fun t => P.eval t) ∘ fun z : Space 3 => ‖z‖ ^ 2) x) (EuclideanSpace.single i 1) = _
    rw [hcomp.fderiv]
    simp [EuclideanSpace.proj, PiLp.single_apply]
  have hpderiv_prod : ∀ x : Space 3,
      pderiv i (fun y => φ y * wP y) x = pderiv i φ x * wP x + φ x * pderiv i wP x := by
    intro x
    unfold pderiv
    have h1' := (hφ.differentiable (by simp) x).hasFDerivAt
    have h2' := (hwP_smooth.differentiable (by simp) x).hasFDerivAt
    have hmul := h1'.fun_mul h2'
    rw [hmul.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hdivP := hdiv (fun y => φ y * wP y) (hφ.mul hwP_smooth)
  simp_rw [hpderiv_prod] at hdivP
  -- Bound the difference between the target and hdivP
  have hnorm_sq_shell : ∀ x ∈ shell R₁ R₂, ‖x‖ ^ 2 ∈ Set.Icc a b := fun x hx =>
    ⟨by nlinarith [hx.1, norm_nonneg x], by nlinarith [hx.2, norm_nonneg x]⟩
  have hnorm_sq_fr : ∀ x ∈ frontier (shell R₁ R₂), ‖x‖ ^ 2 ∈ Set.Icc a b := by
    intro x hx
    rw [frontier_shell h1 h12] at hx
    rcases hx with hx1 | hx2
    · simp only [Metric.mem_sphere, dist_zero_right] at hx1
      rw [hx1]; exact ⟨le_rfl, hab.le⟩
    · simp only [Metric.mem_sphere, dist_zero_right] at hx2
      rw [hx2]; exact ⟨hab.le, le_rfl⟩
  have hbulk_diff :
      |(∫ x in shell R₁ R₂, (pderiv i φ x * W ‖x‖ + φ x * (W' ‖x‖ * (x i / ‖x‖)))) -
       (∫ x in shell R₁ R₂, (pderiv i φ x * wP x + φ x * pderiv i wP x))| ≤
      (M2 * (b - a) + M1 * (2 * R₂)) * volume.real (shell R₁ R₂) * η := by
    have hcont_lhs : ContinuousOn
        (fun x : Space 3 => pderiv i φ x * W ‖x‖ + φ x * (W' ‖x‖ * (x i / ‖x‖)))
        (shell R₁ R₂) := by
      have hcW : ContinuousOn (fun x : Space 3 => W ‖x‖) (shell R₁ R₂) :=
        hWcont.comp continuous_norm.continuousOn fun x hx => ⟨hx.1.le, hx.2.le⟩
      have hcW' : ContinuousOn (fun x : Space 3 => W' ‖x‖) (shell R₁ R₂) :=
        hW'cont.comp continuous_norm.continuousOn fun x hx => ⟨hx.1.le, hx.2.le⟩
      have hcx : ContinuousOn (fun x : Space 3 => x i / ‖x‖) (shell R₁ R₂) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn.div continuous_norm.continuousOn
          fun x hx => (lt_trans h1 hx.1).ne'
      exact (hpφ_cont.continuousOn.mul hcW).add (hφ.continuous.continuousOn.mul (hcW'.mul hcx))
    have hint_lhs : IntegrableOn
        (fun x : Space 3 => pderiv i φ x * W ‖x‖ + φ x * (W' ‖x‖ * (x i / ‖x‖)))
        (shell R₁ R₂) volume := by
      obtain ⟨MW, hMW⟩ := isCompact_Icc.exists_bound_of_continuousOn hWcont
      obtain ⟨MW', hMW'⟩ := isCompact_Icc.exists_bound_of_continuousOn hW'cont
      refine Integrable.mono' (integrable_const (M2 * max MW 0 + M1 * max MW' 0))
        (hcont_lhs.aestronglyMeasurable (isOpen_shell R₁ R₂).measurableSet) ?_
      filter_upwards [ae_restrict_mem (isOpen_shell R₁ R₂).measurableSet] with x hx
      have hxi : |x i / ‖x‖| ≤ 1 := by
        rw [abs_div, abs_of_pos (lt_trans h1 hx.1), div_le_one (lt_trans h1 hx.1)]
        exact PiLp.norm_apply_le x i
      have hxb : x ∈ Metric.closedBall (0 : Space 3) R₂ := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2.le
      have h1' : ‖pderiv i φ x * W ‖x‖‖ ≤ M2 * max MW 0 := by
        rw [norm_mul]
        exact mul_le_mul ((hMdφ x hxb).trans (le_max_left _ _))
          ((hMW ‖x‖ ⟨hx.1.le, hx.2.le⟩).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
      have h2' : ‖φ x * (W' ‖x‖ * (x i / ‖x‖))‖ ≤ M1 * max MW' 0 := by
        rw [norm_mul, norm_mul]
        have hW'x : ‖W' ‖x‖‖ * ‖x i / ‖x‖‖ ≤ max MW' 0 := by
          calc ‖W' ‖x‖‖ * ‖x i / ‖x‖‖ ≤ max MW' 0 * 1 :=
                mul_le_mul ((hMW' ‖x‖ ⟨hx.1.le, hx.2.le⟩).trans (le_max_left _ _))
                  hxi (norm_nonneg _) (le_max_right _ _)
            _ = max MW' 0 := mul_one _
        exact mul_le_mul ((hMφ x hxb).trans (le_max_left _ _)) hW'x (by positivity) (le_max_right _ _)
      exact (norm_add_le _ _).trans (add_le_add h1' h2')
    have hint_rhs : IntegrableOn
        (fun x : Space 3 => pderiv i φ x * wP x + φ x * pderiv i wP x)
        (shell R₁ R₂) volume :=
      (((hpφ_cont.mul hwP_smooth.continuous).add (hφ.continuous.mul
        (continuous_pderiv hwP_smooth i))).continuousOn.integrableOn_compact hK).mono_set
        (fun x hx => by simp [Metric.mem_closedBall, dist_zero_right, hx.2.le])
    rw [← integral_sub hint_lhs hint_rhs]
    calc |∫ x in shell R₁ R₂,
            ((pderiv i φ x * W ‖x‖ + φ x * (W' ‖x‖ * (x i / ‖x‖))) -
             (pderiv i φ x * wP x + φ x * pderiv i wP x))|
        = ‖∫ x in shell R₁ R₂,
            ((pderiv i φ x * W ‖x‖ + φ x * (W' ‖x‖ * (x i / ‖x‖))) -
             (pderiv i φ x * wP x + φ x * pderiv i wP x))‖ := rfl
      _ ≤ ((M2 * (b - a) + M1 * (2 * R₂)) * η) * (volume.restrict (shell R₁ R₂)).real Set.univ := by
          refine norm_integral_le_of_norm_le_const ?_
          filter_upwards [ae_restrict_mem (isOpen_shell R₁ R₂).measurableSet] with x hx
          have hsq := hnorm_sq_shell x hx
          have hxpos : 0 < ‖x‖ := lt_trans h1 hx.1
          have hxb : x ∈ Metric.closedBall (0 : Space 3) R₂ := by
            simp [Metric.mem_closedBall, dist_zero_right, hx.2.le]
          have hg_eq : g (‖x‖ ^ 2) = W ‖x‖ := by simp [g, Real.sqrt_sq (norm_nonneg x)]
          have hg'_eq : g' (‖x‖ ^ 2) * (2 * x i) = W' ‖x‖ * (x i / ‖x‖) := by
            simp only [g', Real.sqrt_sq (norm_nonneg x)]
            field_simp [hxpos.ne']
          rw [hpderiv_wP x]
          have hrew : (pderiv i φ x * W ‖x‖ + φ x * (W' ‖x‖ * (x i / ‖x‖))) -
              (pderiv i φ x * wP x + φ x * (q.eval (‖x‖ ^ 2) * (2 * x i))) =
              pderiv i φ x * (g (‖x‖ ^ 2) - P.eval (‖x‖ ^ 2)) +
              φ x * ((g' (‖x‖ ^ 2) - q.eval (‖x‖ ^ 2)) * (2 * x i)) := by
            rw [hg_eq, ← hg'_eq]; dsimp [wP]; ring
          rw [hrew]
          have hterm1 : ‖pderiv i φ x * (g (‖x‖ ^ 2) - P.eval (‖x‖ ^ 2))‖ ≤ M2 * ((b - a) * η) := by
            rw [norm_mul]
            have h1' : ‖g (‖x‖ ^ 2) - P.eval (‖x‖ ^ 2)‖ ≤ (b - a) * η := by
              rw [Real.norm_eq_abs, abs_sub_comm]; exact hP_bound (‖x‖ ^ 2) hsq
            exact mul_le_mul ((hMdφ x hxb).trans (le_max_left _ _)) h1' (norm_nonneg _) (le_max_right _ _)
          have hterm2 : ‖φ x * ((g' (‖x‖ ^ 2) - q.eval (‖x‖ ^ 2)) * (2 * x i))‖ ≤
              M1 * (η * (2 * R₂)) := by
            rw [norm_mul, norm_mul]
            have h2x : ‖2 * x i‖ ≤ 2 * R₂ := by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
              have hle : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
              linarith [hx.2]
            have hq' : ‖g' (‖x‖ ^ 2) - q.eval (‖x‖ ^ 2)‖ ≤ η := by
              rw [Real.norm_eq_abs, abs_sub_comm]; exact (hq (‖x‖ ^ 2) hsq).le
            have hinner : ‖g' (‖x‖ ^ 2) - q.eval (‖x‖ ^ 2)‖ * ‖2 * x i‖ ≤ η * (2 * R₂) :=
              mul_le_mul hq' h2x (norm_nonneg _) hη.le
            exact mul_le_mul ((hMφ x hxb).trans (le_max_left _ _)) hinner (by positivity)
              (le_max_right _ _)
          calc ‖pderiv i φ x * (g (‖x‖ ^ 2) - P.eval (‖x‖ ^ 2)) +
                  φ x * ((g' (‖x‖ ^ 2) - q.eval (‖x‖ ^ 2)) * (2 * x i))‖
              ≤ _ + _ := norm_add_le _ _
            _ ≤ M2 * ((b - a) * η) + M1 * (η * (2 * R₂)) := add_le_add hterm1 hterm2
            _ = (M2 * (b - a) + M1 * (2 * R₂)) * η := by ring
      _ = (M2 * (b - a) + M1 * (2 * R₂)) * volume.real (shell R₁ R₂) * η := by
          simp [Measure.real]; ring
  have hfr_diff :
      |(∫ x in frontier (shell R₁ R₂), φ x * wP x * ν x i ∂μH[(2 : ℝ)]) -
       (∫ x in frontier (shell R₁ R₂), φ x * W ‖x‖ * ν x i ∂μH[(2 : ℝ)])| ≤
      M1 * (b - a) * μH[(2 : ℝ)].real (frontier (shell R₁ R₂)) * η := by
    have hfr_meas : MeasurableSet (frontier (shell R₁ R₂)) := isClosed_frontier.measurableSet
    -- Deduce AEStronglyMeasurable (fun x => ν x i) on frontier Ω from hdiv with ψ(x) = x i + R₂ + 1!
    have hν_meas : AEStronglyMeasurable (fun x : Space 3 => ν x i)
        (μH[(2 : ℝ)].restrict (frontier (shell R₁ R₂))) := by
      let ψ0 : Space 3 → ℝ := fun x => x i + (R₂ + 1)
      have hψ0_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) ψ0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.add contDiff_const
      have hpψ0 : ∀ x : Space 3, pderiv i ψ0 x = 1 := by
        intro x
        unfold pderiv
        have hfd : HasFDerivAt ψ0 (EuclideanSpace.proj (𝕜 := ℝ) i) x := by
          simpa [ψ0] using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.fun_add (hasFDerivAt_const (R₂ + 1) x)
        rw [hfd.fderiv]
        simp [EuclideanSpace.proj]
      have hdiv0 := hdiv ψ0 hψ0_smooth
      simp_rw [hpψ0] at hdiv0
      have hvol_pos : 0 < ∫ _x in shell R₁ R₂, (1 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
        exact ENNReal.toReal_pos
          ((isOpen_shell R₁ R₂).measure_pos volume (nonempty_shell h1 h12)).ne' hvol_fin.ne
      have hint_ψν : Integrable (fun x : Space 3 => ψ0 x * ν x i)
          (μH[(2 : ℝ)].restrict (frontier (shell R₁ R₂))) := by
        by_contra hnot
        have h0 := integral_undef hnot
        linarith
      have hψ0_pos : ∀ x ∈ frontier (shell R₁ R₂), ψ0 x ≠ 0 := by
        intro x hx
        have hle : ‖x‖ ≤ R₂ := by
          rw [frontier_shell h1 h12] at hx
          rcases hx with hx1 | hx2
          · simp only [Metric.mem_sphere, dist_zero_right] at hx1; linarith
          · simp only [Metric.mem_sphere, dist_zero_right] at hx2; linarith
        have hxi : |x i| ≤ R₂ := (PiLp.norm_apply_le x i).trans hle
        have : -R₂ ≤ x i := (abs_le.mp hxi).1
        dsimp [ψ0]; linarith
      have hinv_meas : AEStronglyMeasurable (fun x : Space 3 => (ψ0 x)⁻¹)
          (μH[(2 : ℝ)].restrict (frontier (shell R₁ R₂))) :=
        (ContinuousOn.inv₀ hψ0_smooth.continuous.continuousOn hψ0_pos).aestronglyMeasurable hfr_meas
      have hmeas_div : AEStronglyMeasurable (fun x : Space 3 => (ψ0 x * ν x i) * (ψ0 x)⁻¹)
          (μH[(2 : ℝ)].restrict (frontier (shell R₁ R₂))) :=
        hint_ψν.aestronglyMeasurable.mul hinv_meas
      refine hmeas_div.congr ?_
      filter_upwards [ae_restrict_mem hfr_meas] with x hx
      rw [mul_comm (ψ0 x), mul_assoc, mul_inv_cancel₀ (hψ0_pos x hx), mul_one]
    have hW_meas : AEStronglyMeasurable (fun x : Space 3 => W ‖x‖)
        (μH[(2 : ℝ)].restrict (frontier (shell R₁ R₂))) := by
      have hcontOn : ContinuousOn (fun x : Space 3 => W ‖x‖) (frontier (shell R₁ R₂)) := by
        refine hWcont.comp continuous_norm.continuousOn fun x hx => ?_
        rw [frontier_shell h1 h12] at hx
        rcases hx with hx1 | hx2
        · simp only [Metric.mem_sphere, dist_zero_right] at hx1; rw [hx1]; exact ⟨le_rfl, h12.le⟩
        · simp only [Metric.mem_sphere, dist_zero_right] at hx2; rw [hx2]; exact ⟨h12.le, le_rfl⟩
      exact hcontOn.aestronglyMeasurable hfr_meas
    have hfr_cb : ∀ x ∈ frontier (shell R₁ R₂), x ∈ Metric.closedBall (0 : Space 3) R₂ := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [frontier_shell h1 h12] at hx
      rcases hx with hx1 | hx2
      · simp only [Metric.mem_sphere, dist_zero_right] at hx1; linarith
      · simp only [Metric.mem_sphere, dist_zero_right] at hx2; linarith
    obtain ⟨MW, hMW⟩ := isCompact_Icc.exists_bound_of_continuousOn hWcont
    obtain ⟨MwP, hMwP⟩ := hK.exists_bound_of_continuousOn hwP_smooth.continuous.continuousOn
    have hint_wP : Integrable (fun x : Space 3 => φ x * wP x * ν x i)
        (μH[(2 : ℝ)].restrict (frontier (shell R₁ R₂))) := by
      refine Integrable.mono' (integrable_const (M1 * max MwP 0))
        ((hφ.continuous.aestronglyMeasurable.mul hwP_smooth.continuous.aestronglyMeasurable).mul hν_meas) ?_
      filter_upwards [ae_restrict_mem hfr_meas] with x hx
      have hxb := hfr_cb x hx
      have hνi : ‖ν x i‖ ≤ 1 := by
        have := PiLp.norm_apply_le (ν x) i; rwa [hν x hx] at this
      rw [norm_mul, norm_mul]
      calc ‖φ x‖ * ‖wP x‖ * ‖ν x i‖
          ≤ M1 * max MwP 0 * 1 := by
            refine mul_le_mul (mul_le_mul ((hMφ x hxb).trans (le_max_left _ _))
              ((hMwP x hxb).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
              hνi (norm_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _))
        _ = M1 * max MwP 0 := mul_one _
    have hint_W : Integrable (fun x : Space 3 => φ x * W ‖x‖ * ν x i)
        (μH[(2 : ℝ)].restrict (frontier (shell R₁ R₂))) := by
      refine Integrable.mono' (integrable_const (M1 * max MW 0))
        ((hφ.continuous.aestronglyMeasurable.mul hW_meas).mul hν_meas) ?_
      filter_upwards [ae_restrict_mem hfr_meas] with x hx
      have hxb := hfr_cb x hx
      have hνi : ‖ν x i‖ ≤ 1 := by
        have := PiLp.norm_apply_le (ν x) i; rwa [hν x hx] at this
      have hnormIcc : ‖x‖ ∈ Set.Icc R₁ R₂ := by
        rw [frontier_shell h1 h12] at hx
        rcases hx with hx1 | hx2
        · simp only [Metric.mem_sphere, dist_zero_right] at hx1; rw [hx1]; exact ⟨le_rfl, h12.le⟩
        · simp only [Metric.mem_sphere, dist_zero_right] at hx2; rw [hx2]; exact ⟨h12.le, le_rfl⟩
      rw [norm_mul, norm_mul]
      calc ‖φ x‖ * ‖W ‖x‖‖ * ‖ν x i‖
          ≤ M1 * max MW 0 * 1 := by
            refine mul_le_mul (mul_le_mul ((hMφ x hxb).trans (le_max_left _ _))
              ((hMW ‖x‖ hnormIcc).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
              hνi (norm_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _))
        _ = M1 * max MW 0 := mul_one _
    rw [← integral_sub hint_wP hint_W]
    calc |∫ x in frontier (shell R₁ R₂), (φ x * wP x * ν x i - φ x * W ‖x‖ * ν x i) ∂μH[(2 : ℝ)]|
        = ‖∫ x in frontier (shell R₁ R₂), (φ x * wP x * ν x i - φ x * W ‖x‖ * ν x i) ∂μH[(2 : ℝ)]‖ := rfl
      _ ≤ (M1 * ((b - a) * η)) * (μH[(2 : ℝ)].restrict (frontier (shell R₁ R₂))).real Set.univ := by
          refine norm_integral_le_of_norm_le_const ?_
          filter_upwards [ae_restrict_mem hfr_meas] with x hx
          have hxb := hfr_cb x hx
          have hsq := hnorm_sq_fr x hx
          have hνi : ‖ν x i‖ ≤ 1 := by
            have := PiLp.norm_apply_le (ν x) i; rwa [hν x hx] at this
          have hg_eq : g (‖x‖ ^ 2) = W ‖x‖ := by simp [g, Real.sqrt_sq (norm_nonneg x)]
          have hrew : φ x * wP x * ν x i - φ x * W ‖x‖ * ν x i =
              φ x * (P.eval (‖x‖ ^ 2) - g (‖x‖ ^ 2)) * ν x i := by
            rw [hg_eq]; dsimp [wP]; ring
          rw [hrew, norm_mul, norm_mul]
          calc ‖φ x‖ * ‖P.eval (‖x‖ ^ 2) - g (‖x‖ ^ 2)‖ * ‖ν x i‖
              ≤ M1 * ((b - a) * η) * 1 := by
                refine mul_le_mul (mul_le_mul ((hMφ x hxb).trans (le_max_left _ _))
                  (hP_bound (‖x‖ ^ 2) hsq) (norm_nonneg _) (le_max_right _ _))
                  hνi (norm_nonneg _) (mul_nonneg (le_max_right _ _) (by nlinarith [hab, hη]))
            _ = M1 * ((b - a) * η) := mul_one _
      _ = M1 * (b - a) * μH[(2 : ℝ)].real (frontier (shell R₁ R₂)) * η := by
          simp [Measure.real]; ring
  rw [show (∫ x in shell R₁ R₂, (pderiv i φ x * W ‖x‖ + φ x * (W' ‖x‖ * (x i / ‖x‖)))) -
        (∫ x in frontier (shell R₁ R₂), φ x * W ‖x‖ * ν x i ∂μH[(2 : ℝ)]) =
      ((∫ x in shell R₁ R₂, (pderiv i φ x * W ‖x‖ + φ x * (W' ‖x‖ * (x i / ‖x‖)))) -
        (∫ x in shell R₁ R₂, (pderiv i φ x * wP x + φ x * pderiv i wP x))) +
      ((∫ x in frontier (shell R₁ R₂), φ x * wP x * ν x i ∂μH[(2 : ℝ)]) -
        (∫ x in frontier (shell R₁ R₂), φ x * W ‖x‖ * ν x i ∂μH[(2 : ℝ)])) by linarith [hdivP]]
  calc |(_ - _) + (_ - _)|
      ≤ |_ - _| + |_ - _| := abs_add_le _ _
    _ ≤ (M2 * (b - a) + M1 * (2 * R₂)) * volume.real (shell R₁ R₂) * η +
        M1 * (b - a) * μH[(2 : ℝ)].real (frontier (shell R₁ R₂)) * η :=
        add_le_add hbulk_diff hfr_diff
    _ ≤ C * η := by
        have : 0 ≤ η := hη.le
        dsimp [C]; nlinarith
    _ = ε := mul_div_cancel₀ ε hCpos.ne'

/-! ## Section 2: Unperturbed ODE profile `ρ₀`, fundamental solutions `u₁, u₂`, and Green's operator -/

def ρMin : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 12)
def ρMax : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4)

lemma ρMin_pos : 0 < ρMin := Real.rpow_pos_of_pos two_pos _
lemma ρMax_pos : 0 < ρMax := Real.rpow_pos_of_pos two_pos _

lemma ρMin_pow_six : ρMin ^ 6 = (Real.sqrt 2)⁻¹ := by
  unfold ρMin
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  have h1 : (-(1 : ℝ) / 12) * (6 : ℕ) = -((1 : ℝ) / 2) := by norm_num
  rw [h1, Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow]

lemma ρMin_pow_twelve : ρMin ^ 12 = (2 : ℝ)⁻¹ := by
  have h1 : ρMin ^ 12 = (ρMin ^ 6) ^ 2 := by ring
  rw [h1, ρMin_pow_six, inv_pow, Real.sq_sqrt two_pos.le]

lemma ρMax_pow_four : ρMax ^ 4 = 2 := by
  unfold ρMax
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  norm_num

lemma ρMax_pow_eight : ρMax ^ 8 = 4 := by
  have h1 : ρMax ^ 8 = (ρMax ^ 4) ^ 2 := by ring
  rw [h1, ρMax_pow_four]; norm_num

lemma ρMax_pow_two : ρMax ^ 2 = Real.sqrt 2 := by
  symm
  refine (Real.sqrt_eq_iff_eq_sq two_pos.le (sq_nonneg ρMax)).mpr ?_
  calc (2 : ℝ) = ρMax ^ 4 := ρMax_pow_four.symm
    _ = (ρMax ^ 2) ^ 2 := by ring

lemma ρMax_pow_six : ρMax ^ 6 = 2 * Real.sqrt 2 := by
  calc ρMax ^ 6 = ρMax ^ 4 * ρMax ^ 2 := by ring
    _ = 2 * Real.sqrt 2 := by rw [ρMax_pow_four, ρMax_pow_two]

lemma ρMin_gt : (4 : ℝ) / 5 < ρMin := by
  by_contra h
  push Not at h
  have h12 : ρMin ^ 12 ≤ ((4 : ℝ) / 5) ^ 12 := pow_le_pow_left₀ ρMin_pos.le h 12
  rw [ρMin_pow_twelve] at h12
  norm_num at h12

lemma ρMin_lt_one : ρMin < 1 := by
  by_contra h
  push Not at h
  have h12 : (1 : ℝ) ^ 12 ≤ ρMin ^ 12 := pow_le_pow_left₀ zero_le_one h 12
  rw [ρMin_pow_twelve] at h12
  norm_num at h12

lemma one_lt_ρMax : 1 < ρMax := by
  by_contra h
  push Not at h
  have h4 : ρMax ^ 4 ≤ (1 : ℝ) ^ 4 := pow_le_pow_left₀ ρMax_pos.le h 4
  rw [ρMax_pow_four] at h4
  norm_num at h4

lemma ρMax_lt : ρMax < (5 : ℝ) / 4 := by
  by_contra h
  push Not at h
  have h4 : ((5 : ℝ) / 4) ^ 4 ≤ ρMax ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
  rw [ρMax_pow_four] at h4
  norm_num at h4

lemma ρMin_lt_ρMax : ρMin < ρMax := lt_trans ρMin_lt_one one_lt_ρMax

lemma ρMin_pow_eight_gt : (1 : ℝ) / 2 < ρMin ^ 8 := by
  by_contra h
  push Not at h
  have h3 : (ρMin ^ 8) ^ 3 ≤ ((1 : ℝ) / 2) ^ 3 := pow_le_pow_left₀ (by positivity) h 3
  have h24 : (ρMin ^ 8) ^ 3 = (ρMin ^ 12) ^ 2 := by ring
  rw [h24, ρMin_pow_twelve] at h3
  norm_num at h3

def Fpot (x : ℝ) : ℝ := x ^ 2 / 4 + (3 * x ^ 6)⁻¹ - Real.sqrt 2 / 3
def Fpot' (x : ℝ) : ℝ := x / 2 - 2 / x ^ 7
def Fpot'' (x : ℝ) : ℝ := 1 / 2 + 14 / x ^ 8

lemma hasDerivAt_Fpot {x : ℝ} (hx : x ≠ 0) : HasDerivAt Fpot (Fpot' x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 4) (2 * x / 4) x := by
    simpa using ((hasDerivAt_pow 2 x).div_const 4)
  have h2a : HasDerivAt (fun t : ℝ => 3 * t ^ 6) (3 * (6 * x ^ 5)) x := by
    simpa using ((hasDerivAt_pow 6 x).const_mul 3)
  have h2 : HasDerivAt (fun t : ℝ => (3 * t ^ 6)⁻¹) (-(3 * (6 * x ^ 5)) / (3 * x ^ 6) ^ 2) x :=
    h2a.inv (mul_ne_zero (by norm_num) (pow_ne_zero 6 hx))
  have hsum := (h1.fun_add h2).fun_sub (hasDerivAt_const x (Real.sqrt 2 / 3))
  exact hsum.congr_deriv (by unfold Fpot'; field_simp [hx]; ring)

lemma hasDerivAt_Fpot' {x : ℝ} (hx : x ≠ 0) : HasDerivAt Fpot' (Fpot'' x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := by
    simpa using (hasDerivAt_id x).div_const 2
  have h2a : HasDerivAt (fun t : ℝ => t ^ 7) (7 * x ^ 6) x := by
    simpa using (hasDerivAt_pow 7 x)
  have h2 : HasDerivAt (fun t : ℝ => 2 / t ^ 7) (-(2 * (7 * x ^ 6)) / (x ^ 7) ^ 2) x := by
    have hi := (h2a.inv (pow_ne_zero 7 hx)).const_mul 2
    have heq : (fun t : ℝ => 2 / t ^ 7) = fun t => 2 * (t ^ 7)⁻¹ := by ext t; rw [div_eq_mul_inv]
    rw [heq]
    exact hi.congr_deriv (by ring)
  exact (h1.fun_sub h2).congr_deriv (by unfold Fpot''; field_simp [hx]; ring)

lemma Fpot_ρMax : Fpot ρMax = 0 := by
  unfold Fpot
  rw [ρMax_pow_two, ρMax_pow_six]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [hne]
  nlinarith [hsq]

lemma Fpot'_ρMax : Fpot' ρMax = 0 := by
  unfold Fpot'
  have hne : ρMax ≠ 0 := ρMax_pos.ne'
  field_simp [hne]
  rw [ρMax_pow_eight]; norm_num

lemma Fpot_ρMin : Fpot ρMin = ρMin ^ 2 / 4 := by
  unfold Fpot
  rw [ρMin_pow_six]
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [hne]
  ring

lemma Fpot''_ge_four {x : ℝ} (hx0 : 0 < x) (hxM : x ≤ ρMax) : 4 ≤ Fpot'' x := by
  unfold Fpot''
  have h8 : x ^ 8 ≤ 4 := by
    calc x ^ 8 ≤ ρMax ^ 8 := pow_le_pow_left₀ hx0.le hxM 8
      _ = 4 := ρMax_pow_eight
  have hdiv : (14 : ℝ) / 4 ≤ 14 / x ^ 8 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hx0 8) h8
  linarith

lemma Fpot''_le_thirty {x : ℝ} (hxm : ρMin ≤ x) : Fpot'' x ≤ 30 := by
  unfold Fpot''
  have h8 : (1 : ℝ) / 2 < x ^ 8 :=
    lt_of_lt_of_le ρMin_pow_eight_gt (pow_le_pow_left₀ ρMin_pos.le hxm 8)
  have hdiv : 14 / x ^ 8 ≤ 14 / ((1 : ℝ) / 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h8.le
  linarith

lemma neg_Fpot'_ge {x : ℝ} (hx0 : 0 < x) (hxM : x ≤ ρMax) :
    4 * (ρMax - x) ≤ -Fpot' x := by
  let g : ℝ → ℝ := fun t => Fpot' t - 4 * t
  have hmono : MonotoneOn g (Set.Icc x ρMax) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x ρMax) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (continuous_const.mul continuous_id).continuousOn
      intro t ht
      exact (hasDerivAt_Fpot' (lt_of_lt_of_le hx0 ht.1).ne').continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hasDerivAt_Fpot' (lt_trans hx0 ht.1).ne').fun_sub
        ((hasDerivAt_id t).const_mul 4)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hd : HasDerivAt g (Fpot'' t - 4) t := by
        simpa [g] using (hasDerivAt_Fpot' (lt_trans hx0 ht.1).ne').fun_sub
          ((hasDerivAt_id t).const_mul 4)
      rw [hd.deriv]
      linarith [Fpot''_ge_four (lt_trans hx0 ht.1) ht.2.le]
  have hle := hmono ⟨le_rfl, hxM⟩ ⟨hxM, le_rfl⟩ hxM
  dsimp [g] at hle
  rw [Fpot'_ρMax] at hle
  linarith

lemma Fpot'_nonpos {x : ℝ} (hx0 : 0 < x) (hxM : x ≤ ρMax) : Fpot' x ≤ 0 := by
  linarith [neg_Fpot'_ge hx0 hxM]

lemma neg_Fpot'_le {x : ℝ} (hxm : ρMin ≤ x) (hxM : x ≤ ρMax) :
    -Fpot' x ≤ 30 * (ρMax - x) := by
  have hx0 : 0 < x := lt_of_lt_of_le ρMin_pos hxm
  let g : ℝ → ℝ := fun t => Fpot' t - 30 * t
  have hanti : AntitoneOn g (Set.Icc x ρMax) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x ρMax) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (continuous_const.mul continuous_id).continuousOn
      intro t ht
      exact (hasDerivAt_Fpot' (lt_of_lt_of_le hx0 ht.1).ne').continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hasDerivAt_Fpot' (lt_trans hx0 ht.1).ne').fun_sub
        ((hasDerivAt_id t).const_mul 30)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hd : HasDerivAt g (Fpot'' t - 30) t := by
        simpa [g] using (hasDerivAt_Fpot' (lt_trans hx0 ht.1).ne').fun_sub
          ((hasDerivAt_id t).const_mul 30)
      rw [hd.deriv]
      linarith [Fpot''_le_thirty (le_trans hxm ht.1.le)]
  have hle := hanti ⟨le_rfl, hxM⟩ ⟨hxM, le_rfl⟩ hxM
  dsimp [g] at hle
  rw [Fpot'_ρMax] at hle
  linarith

lemma Fpot_ge {x : ℝ} (hx0 : 0 < x) (hxM : x ≤ ρMax) :
    2 * (ρMax - x) ^ 2 ≤ Fpot x := by
  let g : ℝ → ℝ := fun t => Fpot t - 2 * (ρMax - t) ^ 2
  have hderiv : ∀ t, 0 < t → HasDerivAt g (Fpot' t + 4 * (ρMax - t)) t := by
    intro t ht
    have h1 := hasDerivAt_Fpot ht.ne'
    have h2a : HasDerivAt (fun s : ℝ => ρMax - s) (-1) t := by
      simpa using (hasDerivAt_const t ρMax).fun_sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ => 2 * (ρMax - s) ^ 2) (2 * (2 * (ρMax - t) ^ 1 * (-1))) t :=
      (h2a.pow 2).const_mul 2
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hanti : AntitoneOn g (Set.Icc x ρMax) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x ρMax) ?_ ?_ ?_
    · intro t ht
      exact (hderiv t (lt_of_lt_of_le hx0 ht.1)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (lt_trans hx0 ht.1)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t (lt_trans hx0 ht.1)).deriv]
      linarith [neg_Fpot'_ge (lt_trans hx0 ht.1) ht.2.le]
  have hle := hanti ⟨le_rfl, hxM⟩ ⟨hxM, le_rfl⟩ hxM
  dsimp [g] at hle
  rw [Fpot_ρMax] at hle
  linarith

lemma Fpot_pos {x : ℝ} (hx0 : 0 < x) (hxM : x < ρMax) : 0 < Fpot x := by
  have h := Fpot_ge hx0 hxM.le
  have hpos : 0 < 2 * (ρMax - x) ^ 2 := by positivity
  linarith

lemma Fpot_le {x : ℝ} (hxm : ρMin ≤ x) (hxM : x ≤ ρMax) :
    Fpot x ≤ 15 * (ρMax - x) ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le ρMin_pos hxm
  let g : ℝ → ℝ := fun t => Fpot t - 15 * (ρMax - t) ^ 2
  have hderiv : ∀ t, 0 < t → HasDerivAt g (Fpot' t + 30 * (ρMax - t)) t := by
    intro t ht
    have h1 := hasDerivAt_Fpot ht.ne'
    have h2a : HasDerivAt (fun s : ℝ => ρMax - s) (-1) t := by
      simpa using (hasDerivAt_const t ρMax).fun_sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ => 15 * (ρMax - s) ^ 2) (15 * (2 * (ρMax - t) ^ 1 * (-1))) t :=
      (h2a.pow 2).const_mul 15
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Icc x ρMax) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x ρMax) ?_ ?_ ?_
    · intro t ht
      exact (hderiv t (lt_of_lt_of_le hx0 ht.1)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (lt_trans hx0 ht.1)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t (lt_trans hx0 ht.1)).deriv]
      linarith [neg_Fpot'_le (le_trans hxm ht.1.le) ht.2.le]
  have hle := hmono ⟨le_rfl, hxM⟩ ⟨hxM, le_rfl⟩ hxM
  dsimp [g] at hle
  rw [Fpot_ρMax] at hle
  linarith

lemma Fpot'_sq_ge_eight_Fpot {x : ℝ} (hx0 : 0 < x) (hxM : x ≤ ρMax) :
    8 * Fpot x ≤ (Fpot' x) ^ 2 := by
  let g : ℝ → ℝ := fun t => (Fpot' t) ^ 2 - 8 * Fpot t
  have hderiv : ∀ t, 0 < t → HasDerivAt g (2 * Fpot' t * (Fpot'' t - 4)) t := by
    intro t ht
    have h1 := (hasDerivAt_Fpot' ht.ne').pow 2
    have h2 := (hasDerivAt_Fpot ht.ne').const_mul 8
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hanti : AntitoneOn g (Set.Icc x ρMax) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x ρMax) ?_ ?_ ?_
    · intro t ht
      exact (hderiv t (lt_of_lt_of_le hx0 ht.1)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (lt_trans hx0 ht.1)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t (lt_trans hx0 ht.1)).deriv]
      have h1 : Fpot' t ≤ 0 := Fpot'_nonpos (lt_trans hx0 ht.1) ht.2.le
      have h2 : 0 ≤ Fpot'' t - 4 := sub_nonneg.mpr (Fpot''_ge_four (lt_trans hx0 ht.1) ht.2.le)
      nlinarith
  have hle := hanti ⟨le_rfl, hxM⟩ ⟨hxM, le_rfl⟩ hxM
  dsimp [g] at hle
  rw [Fpot_ρMax, Fpot'_ρMax] at hle
  linarith

lemma neg_Fpot'_half_ge {x : ℝ} (hx0 : 0 < x) (hxM : x ≤ ρMax) :
    Real.sqrt 2 * Real.sqrt (Fpot x) ≤ -Fpot' x / 2 := by
  have hnn : 0 ≤ -Fpot' x / 2 := by linarith [Fpot'_nonpos hx0 hxM]
  have hsq : (Real.sqrt 2 * Real.sqrt (Fpot x)) ^ 2 ≤ (-Fpot' x / 2) ^ 2 := by
    have hFnn : 0 ≤ Fpot x := le_trans (by positivity) (Fpot_ge hx0 hxM)
    rw [mul_pow, Real.sq_sqrt two_pos.le, Real.sq_sqrt hFnn]
    have := Fpot'_sq_ge_eight_Fpot hx0 hxM
    nlinarith
  nlinarith [sq_nonneg (Real.sqrt 2 * Real.sqrt (Fpot x) - (-Fpot' x / 2)),
    mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg (Fpot x))]

lemma neg_Fpot'_half_le {x : ℝ} (hxm : ρMin ≤ x) (hxM : x ≤ ρMax) :
    -Fpot' x / 2 ≤ 15 * Real.sqrt (Fpot x) := by
  have hx0 : 0 < x := lt_of_lt_of_le ρMin_pos hxm
  have h1 : -Fpot' x / 2 ≤ 15 * (ρMax - x) := by linarith [neg_Fpot'_le hxm hxM]
  have h2 : ρMax - x ≤ Real.sqrt (Fpot x) := by
    have hsq : (ρMax - x) ^ 2 ≤ Fpot x := by
      have := Fpot_ge hx0 hxM; nlinarith [sq_nonneg (ρMax - x)]
    calc ρMax - x = Real.sqrt ((ρMax - x) ^ 2) := (Real.sqrt_sq (sub_nonneg.mpr hxM)).symm
      _ ≤ Real.sqrt (Fpot x) := Real.sqrt_le_sqrt hsq
  linarith

def Tmap (x : ℝ) : ℝ := - ∫ t in ρMin..x, (Real.sqrt (Fpot t))⁻¹

lemma measurable_indicator_of_continuousOn {U : Set ℝ} (hU : IsOpen U) {g : ℝ → ℝ}
    (hg : ContinuousOn g U) : Measurable (Set.indicator U g) := by
  classical
  refine measurable_of_isOpen fun s hs => ?_
  have heq : (Set.indicator U g) ⁻¹' s = (g ⁻¹' s ∩ U) ∪ (if (0 : ℝ) ∈ s then Uᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ U <;> simp [Set.indicator, hx]
  rw [heq]
  have hopen : IsOpen (g ⁻¹' s ∩ U) := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hx1, hx2⟩
    exact Filter.inter_mem ((hg.continuousAt (hU.mem_nhds hx2)).preimage_mem_nhds (hs.mem_nhds hx1))
      (hU.mem_nhds hx2)
  refine hopen.measurableSet.union ?_
  split_ifs
  · exact hU.measurableSet.compl
  · exact MeasurableSet.empty

lemma continuousOn_inv_sqrt_Fpot :
    ContinuousOn (fun t : ℝ => (Real.sqrt (Fpot t))⁻¹) (Set.Ioo (1 / 2 : ℝ) ρMax) := by
  refine ContinuousOn.inv₀ ?_ ?_
  · refine Real.continuous_sqrt.comp_continuousOn ?_
    intro t ht
    exact (hasDerivAt_Fpot (x := t) (by linarith [ht.1])).continuousAt.continuousWithinAt
  · intro t ht
    exact (Real.sqrt_pos.mpr (Fpot_pos (by linarith [ht.1]) ht.2)).ne'

lemma hasDerivAt_Tmap {x : ℝ} (hx1 : (1 / 2 : ℝ) < x) (hx2 : x < ρMax) :
    HasDerivAt Tmap (-(Real.sqrt (Fpot x))⁻¹) x := by
  let f : ℝ → ℝ := fun t => (Real.sqrt (Fpot t))⁻¹
  let fi : ℝ → ℝ := Set.indicator (Set.Ioo (1 / 2 : ℝ) ρMax) f
  have hsub : Set.uIcc ρMin x ⊆ Set.Ioo (1 / 2 : ℝ) ρMax := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith [ρMin_gt], lt_of_le_of_lt h2 hx2⟩
    · exact ⟨lt_of_lt_of_le hx1 h1, lt_of_le_of_lt h2 ρMin_lt_ρMax⟩
  have hfi_meas : Measurable fi :=
    measurable_indicator_of_continuousOn isOpen_Ioo continuousOn_inv_sqrt_Fpot
  have hfi_cont : ContinuousAt fi x := by
    have hev : fi =ᶠ[𝓝 x] f := by
      filter_upwards [Ioo_mem_nhds hx1 hx2] with t ht
      exact Set.indicator_of_mem ht f
    exact (continuousOn_inv_sqrt_Fpot.continuousAt (Ioo_mem_nhds hx1 hx2)).congr hev.symm
  have hint_fi : IntervalIntegrable fi volume ρMin x := by
    refine ((continuousOn_inv_sqrt_Fpot.mono hsub).intervalIntegrable).congr fun t ht => ?_
    have hmem : t ∈ Set.Ioo (1 / 2 : ℝ) ρMax := hsub (Set.uIoc_subset_uIcc ht)
    exact (Set.indicator_of_mem hmem f).symm
  have hd_fi := intervalIntegral.integral_hasDerivAt_right hint_fi
    hfi_meas.stronglyMeasurable.stronglyMeasurableAtFilter hfi_cont
  have hd_neg : HasDerivAt (fun u => (-1 : ℝ) * ∫ t in ρMin..u, fi t) ((-1) * fi x) x :=
    hd_fi.const_mul (-1)
  have hev_int : (fun u => (-1 : ℝ) * ∫ t in ρMin..u, fi t) =ᶠ[𝓝 x] Tmap := by
    filter_upwards [Ioo_mem_nhds hx1 hx2] with u hu
    have hsub_u : Set.uIcc ρMin u ⊆ Set.Ioo (1 / 2 : ℝ) ρMax := by
      intro t ht
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [ρMin_gt], lt_of_le_of_lt h2 hu.2⟩
      · exact ⟨lt_of_lt_of_le hu.1 h1, lt_of_le_of_lt h2 ρMin_lt_ρMax⟩
    have hcongr : ∫ t in ρMin..u, fi t = ∫ t in ρMin..u, f t :=
      intervalIntegral.integral_congr fun t ht => Set.indicator_of_mem (hsub_u ht) f
    rw [hcongr]
    simp [Tmap, f]
  have hfix : (-1 : ℝ) * fi x = -(Real.sqrt (Fpot x))⁻¹ := by
    have hmem : x ∈ Set.Ioo (1 / 2 : ℝ) ρMax := ⟨hx1, hx2⟩
    rw [show fi x = f x from Set.indicator_of_mem hmem f]
    simp [f]
  exact (hd_neg.congr_of_eventuallyEq hev_int.symm).congr_deriv hfix

lemma Tmap_ρMin : Tmap ρMin = 0 := by
  simp [Tmap]

lemma strictAntiOn_Tmap : StrictAntiOn Tmap (Set.Ioo (1 / 2 : ℝ) ρMax) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) ?_ ?_
  · intro x hx
    exact (hasDerivAt_Tmap hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_Tmap hx.1 hx.2).deriv]
    exact neg_lt_zero.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (Fpot_pos (by linarith [hx.1]) hx.2)))

def τMax : ℝ := Tmap (3 / 4 : ℝ)

lemma τMax_pos : 0 < τMax := by
  rw [← Tmap_ρMin]
  exact strictAntiOn_Tmap ⟨by norm_num, by linarith [one_lt_ρMax]⟩
    ⟨by linarith [ρMin_gt], ρMin_lt_ρMax⟩ (by linarith [ρMin_gt])

lemma Tmap_le_of_gt {x : ℝ} (hxm : ρMin < x) (hxM : x < ρMax) :
    Tmap x ≤ -(1 / 4 : ℝ) * (Real.log (ρMax - ρMin) - Real.log (ρMax - x)) := by
  have hsub : Set.Icc ρMin x ⊆ Set.Ioo (1 / 2 : ℝ) ρMax := fun t ht =>
    ⟨by linarith [ρMin_gt, ht.1], lt_of_le_of_lt ht.2 hxM⟩
  have hlog : ∫ t in ρMin..x, (ρMax - t)⁻¹ = Real.log (ρMax - ρMin) - Real.log (ρMax - x) := by
    have hd : ∀ t ∈ Set.uIcc ρMin x,
        HasDerivAt (fun s => -Real.log (ρMax - s)) ((ρMax - t)⁻¹) t := by
      intro t ht
      rw [Set.uIcc_of_le hxm.le] at ht
      have hne : ρMax - t ≠ 0 := (sub_pos.mpr (lt_of_le_of_lt ht.2 hxM)).ne'
      have h1 : HasDerivAt (fun s => ρMax - s) (-1) t := by
        simpa using (hasDerivAt_const t ρMax).fun_sub (hasDerivAt_id t)
      have h2 := (h1.log hne).neg
      exact h2.congr_deriv (by field_simp [hne])
    have hc : ContinuousOn (fun t => (ρMax - t)⁻¹) (Set.Icc ρMin x) :=
      ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id)
        (fun t ht => (sub_pos.mpr (lt_of_le_of_lt ht.2 hxM)).ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hxm.le)
    linarith
  have hle : ∫ t in ρMin..x, (1 / 4 : ℝ) * (ρMax - t)⁻¹ ≤
      ∫ t in ρMin..x, (Real.sqrt (Fpot t))⁻¹ := by
    refine intervalIntegral.integral_mono_on hxm.le ?_ ?_ ?_
    · exact ((continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id)
        (fun t ht => (sub_pos.mpr (lt_of_le_of_lt ht.2 hxM)).ne')))).intervalIntegrable_of_Icc hxm.le
    · exact (continuousOn_inv_sqrt_Fpot.mono (by rwa [Set.uIcc_of_le hxm.le])).intervalIntegrable
    · intro t ht
      have hFt : Fpot t ≤ 16 * (ρMax - t) ^ 2 := by
        have := Fpot_le ht.1 (lt_of_le_of_lt ht.2 hxM).le
        nlinarith [sq_nonneg (ρMax - t)]
      have hsq : Real.sqrt (Fpot t) ≤ 4 * (ρMax - t) := by
        calc Real.sqrt (Fpot t) ≤ Real.sqrt ((4 * (ρMax - t)) ^ 2) :=
              Real.sqrt_le_sqrt (by linarith)
          _ = 4 * (ρMax - t) := Real.sqrt_sq (by linarith [ht.2, hxM])
      have hpos1 : 0 < Real.sqrt (Fpot t) :=
        Real.sqrt_pos.mpr (Fpot_pos (lt_of_lt_of_le ρMin_pos ht.1) (lt_of_le_of_lt ht.2 hxM))
      have hpos2 : 0 < ρMax - t := sub_pos.mpr (lt_of_le_of_lt ht.2 hxM)
      have hinv : (4 * (ρMax - t))⁻¹ ≤ (Real.sqrt (Fpot t))⁻¹ :=
        inv_anti₀ hpos1 hsq
      calc (1 / 4 : ℝ) * (ρMax - t)⁻¹ = (4 * (ρMax - t))⁻¹ := by rw [mul_inv]; ring
        _ ≤ (Real.sqrt (Fpot t))⁻¹ := hinv
  rw [intervalIntegral.integral_const_mul, hlog] at hle
  unfold Tmap
  linarith

lemma exists_unique_Tmap {τ : ℝ} (hτ : τ < τMax) :
    ∃! x, x ∈ Set.Ioo (3 / 4 : ℝ) ρMax ∧ Tmap x = τ := by
  -- Find x_hi ∈ (ρMin, ρMax) with Tmap x_hi ≤ τ
  set K : ℝ := max (4 * (1 - τ)) 1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set xHi : ℝ := ρMax - (ρMax - ρMin) * Real.exp (-K)
  have hexp_lt : Real.exp (-K) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hxHi_gt : ρMin < xHi := by
    have hdiff : 0 < ρMax - ρMin := sub_pos.mpr ρMin_lt_ρMax
    dsimp [xHi]; nlinarith
  have hxHi_lt : xHi < ρMax := by
    have hdiff : 0 < ρMax - ρMin := sub_pos.mpr ρMin_lt_ρMax
    have hexp_pos : 0 < Real.exp (-K) := Real.exp_pos _
    dsimp [xHi]; nlinarith
  have hT_hi : Tmap xHi ≤ τ := by
    have h1 := Tmap_le_of_gt hxHi_gt hxHi_lt
    have hsub : ρMax - xHi = (ρMax - ρMin) * Real.exp (-K) := by dsimp [xHi]; ring
    rw [hsub, Real.log_mul (sub_pos.mpr ρMin_lt_ρMax).ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    have hKge : 4 * (1 - τ) ≤ K := le_max_left _ _
    linarith
  have h34_lt : (3 / 4 : ℝ) < xHi := lt_trans (by linarith [ρMin_gt]) hxHi_gt
  have hcont : ContinuousOn Tmap (Set.Icc (3 / 4 : ℝ) xHi) := by
    intro x hx
    exact (hasDerivAt_Tmap (by linarith [hx.1]) (lt_of_le_of_lt hx.2 hxHi_lt)).continuousAt.continuousWithinAt
  have hmem : τ ∈ Set.Icc (Tmap xHi) (Tmap (3 / 4 : ℝ)) := ⟨hT_hi, hτ.le⟩
  obtain ⟨x, hxIcc, hxEq⟩ := intermediate_value_Icc' h34_lt.le hcont hmem
  have hx_gt : (3 / 4 : ℝ) < x := by
    refine lt_of_le_of_ne hxIcc.1 ?_
    intro heq
    rw [← heq] at hxEq
    exact hτ.ne hxEq.symm
  refine ⟨x, ⟨⟨hx_gt, lt_of_le_of_lt hxIcc.2 hxHi_lt⟩, hxEq⟩, ?_⟩
  rintro y ⟨hy, hyEq⟩
  exact strictAntiOn_Tmap.injOn ⟨by linarith [hy.1], hy.2⟩ ⟨by linarith [hx_gt], lt_of_le_of_lt hxIcc.2 hxHi_lt⟩
    (hyEq.trans hxEq.symm)

def ρ₀ (τ : ℝ) : ℝ :=
  if h : τ < τMax then (exists_unique_Tmap h).choose else ρMin

lemma ρ₀_mem {τ : ℝ} (hτ : τ < τMax) : ρ₀ τ ∈ Set.Ioo (3 / 4 : ℝ) ρMax := by
  simp only [ρ₀, hτ, ↓reduceDIte]
  exact (exists_unique_Tmap hτ).choose_spec.1.1

lemma Tmap_ρ₀ {τ : ℝ} (hτ : τ < τMax) : Tmap (ρ₀ τ) = τ := by
  simp only [ρ₀, hτ, ↓reduceDIte]
  exact (exists_unique_Tmap hτ).choose_spec.1.2

lemma ρ₀_eq_of_Tmap {τ x : ℝ} (hτ : τ < τMax) (hx : x ∈ Set.Ioo (3 / 4 : ℝ) ρMax) (heq : Tmap x = τ) :
    ρ₀ τ = x := by
  have hspec := (exists_unique_Tmap hτ).choose_spec
  simp only [ρ₀, hτ, ↓reduceDIte]
  exact (hspec.2 x ⟨hx, heq⟩).symm

lemma ρ₀_zero : ρ₀ 0 = ρMin :=
  ρ₀_eq_of_Tmap τMax_pos ⟨by linarith [ρMin_gt], ρMin_lt_ρMax⟩ Tmap_ρMin

lemma strictAntiOn_ρ₀ : StrictAntiOn ρ₀ (Set.Iio τMax) := by
  intro τ₁ h₁ τ₂ h₂ hlt
  have hm1 := ρ₀_mem h₁
  have hm2 := ρ₀_mem h₂
  by_contra h
  push Not at h
  rcases eq_or_lt_of_le h with heq | hgt
  · have := congrArg Tmap heq
    rw [Tmap_ρ₀ h₁, Tmap_ρ₀ h₂] at this
    linarith
  · have := strictAntiOn_Tmap ⟨by linarith [hm1.1], hm1.2⟩ ⟨by linarith [hm2.1], hm2.2⟩ hgt
    rw [Tmap_ρ₀ h₁, Tmap_ρ₀ h₂] at this
    linarith

lemma ρ₀_mem_Ico {τ : ℝ} (hτ : τ ≤ 0) : ρMin ≤ ρ₀ τ ∧ ρ₀ τ < ρMax := by
  have hlt : τ < τMax := lt_of_le_of_lt hτ τMax_pos
  refine ⟨?_, (ρ₀_mem hlt).2⟩
  rw [← ρ₀_zero]
  exact strictAntiOn_ρ₀.antitoneOn hlt τMax_pos hτ

lemma continuousAt_ρ₀ {τ : ℝ} (hτ : τ < τMax) : ContinuousAt ρ₀ τ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hm := ρ₀_mem hτ
  set a : ℝ := max ((3 / 4 + ρ₀ τ) / 2) (ρ₀ τ - ε / 2)
  set b : ℝ := min ((ρ₀ τ + ρMax) / 2) (ρ₀ τ + ε / 2)
  have ha1 : (3 / 4 : ℝ) < a := lt_of_lt_of_le (by linarith [hm.1]) (le_max_left _ _)
  have ha2 : a < ρ₀ τ := max_lt (by linarith [hm.1]) (by linarith)
  have hb1 : ρ₀ τ < b := lt_min (by linarith [hm.2]) (by linarith)
  have hb2 : b < ρMax := lt_of_le_of_lt (min_le_left _ _) (by linarith [hm.2])
  have hTa : τ < Tmap a := by
    rw [← Tmap_ρ₀ hτ]
    exact strictAntiOn_Tmap ⟨by linarith, lt_trans ha2 hm.2⟩ ⟨by linarith [hm.1], hm.2⟩ ha2
  have hTb : Tmap b < τ := by
    rw [← Tmap_ρ₀ hτ]
    exact strictAntiOn_Tmap ⟨by linarith [hm.1], hm.2⟩ ⟨by linarith [hm.1], hb2⟩ hb1
  have hTa_lt : Tmap a < τMax := by
    exact strictAntiOn_Tmap ⟨by norm_num, by linarith [one_lt_ρMax]⟩
      ⟨by linarith, lt_trans ha2 hm.2⟩ ha1
  set δ : ℝ := min (Tmap a - τ) (τ - Tmap b)
  refine ⟨δ, lt_min (sub_pos.mpr hTa) (sub_pos.mpr hTb), fun τ' hτ' => ?_⟩
  rw [Real.dist_eq] at hτ' ⊢
  have h1 : Tmap b < τ' := by linarith [(abs_lt.mp hτ').1, min_le_right (Tmap a - τ) (τ - Tmap b)]
  have h2 : τ' < Tmap a := by linarith [(abs_lt.mp hτ').2, min_le_left (Tmap a - τ) (τ - Tmap b)]
  have hτ'_lt : τ' < τMax := lt_trans h2 hTa_lt
  have hρa : ρ₀ (Tmap a) = a := ρ₀_eq_of_Tmap hTa_lt ⟨ha1, lt_trans ha2 hm.2⟩ rfl
  have hρb : ρ₀ (Tmap b) = b := ρ₀_eq_of_Tmap (lt_trans hTb hτ) ⟨lt_trans hm.1 hb1, hb2⟩ rfl
  have hgt : a < ρ₀ τ' := by
    rw [← hρa]
    exact strictAntiOn_ρ₀ hτ'_lt hTa_lt h2
  have hlt : ρ₀ τ' < b := by
    rw [← hρb]
    exact strictAntiOn_ρ₀ (lt_trans hTb hτ) hτ'_lt h1
  have ha_ge : ρ₀ τ - ε / 2 ≤ a := le_max_right _ _
  have hb_le : b ≤ ρ₀ τ + ε / 2 := min_le_right _ _
  rw [abs_lt]; constructor <;> linarith

def u₁ (τ : ℝ) : ℝ := Real.sqrt (Fpot (ρ₀ τ))
def u₁' (τ : ℝ) : ℝ := -Fpot' (ρ₀ τ) / 2
def q₀ (τ : ℝ) : ℝ := 1 / 4 + 7 / (ρ₀ τ) ^ 8

lemma u₁_pos {τ : ℝ} (hτ : τ < τMax) : 0 < u₁ τ :=
  Real.sqrt_pos.mpr (Fpot_pos (by linarith [(ρ₀_mem hτ).1]) (ρ₀_mem hτ).2)

lemma hasDerivAt_ρ₀ {τ : ℝ} (hτ : τ < τMax) : HasDerivAt ρ₀ (-u₁ τ) τ := by
  have hm := ρ₀_mem hτ
  have hTd := hasDerivAt_Tmap (by linarith [hm.1]) hm.2
  have hTslope : Tendsto (slope Tmap (ρ₀ τ)) (𝓝[≠] (ρ₀ τ)) (𝓝 (-(u₁ τ)⁻¹)) := by
    simpa [u₁] using hasDerivAt_iff_tendsto_slope.mp hTd
  have hcont : ContinuousAt ρ₀ τ := continuousAt_ρ₀ hτ
  have hmap : Tendsto ρ₀ (𝓝[≠] τ) (𝓝[≠] (ρ₀ τ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hcont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hτ), self_mem_nhdsWithin] with τ' hτ' hne
    intro heq
    have := congrArg Tmap heq
    rw [Tmap_ρ₀ hτ', Tmap_ρ₀ hτ] at this
    exact hne this
  have hcomp := hTslope.comp hmap
  have hinv_ne : -(u₁ τ)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (u₁_pos hτ).ne')
  have hinv := hcomp.inv₀ hinv_ne
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim_eq : (-(u₁ τ)⁻¹)⁻¹ = -u₁ τ := by simp
  rw [← hlim_eq]
  refine hinv.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hτ), self_mem_nhdsWithin] with τ' hτ' hne
  simp only [Function.comp_apply, slope_def_field, Tmap_ρ₀ hτ', Tmap_ρ₀ hτ, inv_div]

lemma hasDerivAt_u₁ {τ : ℝ} (hτ : τ < τMax) : HasDerivAt u₁ (u₁' τ) τ := by
  have hm := ρ₀_mem hτ
  have h1 := hasDerivAt_ρ₀ hτ
  have h2 := hasDerivAt_Fpot (x := ρ₀ τ) (by linarith [hm.1])
  have h3 := Real.hasDerivAt_sqrt (Fpot_pos (by linarith [hm.1]) hm.2).ne'
  have hcomp := h3.comp τ (h2.comp τ h1)
  have hu1 : u₁ τ ≠ 0 := (u₁_pos hτ).ne'
  have heq : (Real.sqrt ∘ Fpot ∘ ρ₀) = u₁ := rfl
  rw [heq] at hcomp
  exact hcomp.congr_deriv (by unfold u₁' u₁ at *; field_simp [hu1])

lemma hasDerivAt_u₁' {τ : ℝ} (hτ : τ < τMax) : HasDerivAt u₁' (q₀ τ * u₁ τ) τ := by
  have hm := ρ₀_mem hτ
  have h1 := hasDerivAt_ρ₀ hτ
  have h2 := hasDerivAt_Fpot' (x := ρ₀ τ) (by linarith [hm.1])
  have hcomp := ((h2.comp τ h1).const_mul (-1)).div_const 2
  have heq : (fun t => (-1 : ℝ) * (Fpot' ∘ ρ₀) t / 2) = u₁' := by
    ext t; simp [u₁']
  rw [heq] at hcomp
  exact hcomp.congr_deriv (by unfold q₀ Fpot''; ring)

lemma u₁_zero : u₁ 0 = ρMin / 2 := by
  unfold u₁
  rw [ρ₀_zero, Fpot_ρMin]
  calc Real.sqrt (ρMin ^ 2 / 4) = Real.sqrt ((ρMin / 2) ^ 2) := by ring_nf
    _ = ρMin / 2 := Real.sqrt_sq (by linarith [ρMin_pos])

lemma u₁'_zero : u₁' 0 = -ρMin / 4 + 1 / ρMin ^ 7 := by
  unfold u₁' Fpot'
  rw [ρ₀_zero]; ring

lemma u₁'_ge {τ : ℝ} (hτ : τ ≤ 0) : Real.sqrt 2 * u₁ τ ≤ u₁' τ :=
  neg_Fpot'_half_ge (by linarith [(ρ₀_mem_Ico hτ).1, ρMin_pos]) (ρ₀_mem_Ico hτ).2.le

lemma u₁'_le {τ : ℝ} (hτ : τ ≤ 0) : u₁' τ ≤ 15 * u₁ τ :=
  neg_Fpot'_half_le (ρ₀_mem_Ico hτ).1 (ρ₀_mem_Ico hτ).2.le

lemma u₁_decay {s τ : ℝ} (hsτ : s ≤ τ) (hτ : τ ≤ 0) :
    u₁ s ≤ u₁ τ * Real.exp (Real.sqrt 2 * (s - τ)) := by
  let g : ℝ → ℝ := fun t => u₁ t * Real.exp (-Real.sqrt 2 * t)
  have hderiv : ∀ t, t < τMax →
      HasDerivAt g ((u₁' t - Real.sqrt 2 * u₁ t) * Real.exp (-Real.sqrt 2 * t)) t := by
    intro t ht
    have h1 := hasDerivAt_u₁ ht
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-Real.sqrt 2 * x))
        (Real.exp (-Real.sqrt 2 * t) * (-Real.sqrt 2)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-Real.sqrt 2)).exp
    exact (h1.fun_mul h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Icc s τ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s τ) ?_ ?_ ?_
    · intro t ht
      exact (hderiv t (lt_of_le_of_lt (le_trans ht.2 hτ) τMax_pos)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (lt_of_le_of_lt (le_trans ht.2.le hτ) τMax_pos)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t (lt_of_le_of_lt (le_trans ht.2.le hτ) τMax_pos)).deriv]
      have hge := u₁'_ge (le_trans ht.2.le hτ)
      have hexp := (Real.exp_pos (-Real.sqrt 2 * t)).le
      nlinarith
  have hle := hmono ⟨le_rfl, hsτ⟩ ⟨hsτ, le_rfl⟩ hsτ
  dsimp [g] at hle
  have hpos := Real.exp_pos (Real.sqrt 2 * s)
  calc u₁ s = (u₁ s * Real.exp (-Real.sqrt 2 * s)) * Real.exp (Real.sqrt 2 * s) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ (u₁ τ * Real.exp (-Real.sqrt 2 * τ)) * Real.exp (Real.sqrt 2 * s) :=
        mul_le_mul_of_nonneg_right hle hpos.le
    _ = u₁ τ * Real.exp (Real.sqrt 2 * (s - τ)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma u₁_le_u₁_zero {τ : ℝ} (hτ : τ ≤ 0) : u₁ τ ≤ ρMin / 2 := by
  have h := u₁_decay hτ le_rfl
  have hexp : Real.exp (Real.sqrt 2 * (τ - 0)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg 2])
  calc u₁ τ ≤ u₁ 0 * Real.exp (Real.sqrt 2 * (τ - 0)) := h
    _ ≤ u₁ 0 * 1 := mul_le_mul_of_nonneg_left hexp (u₁_pos τMax_pos).le
    _ = ρMin / 2 := by rw [mul_one, u₁_zero]

def u₂ (τ : ℝ) : ℝ := u₁ τ * (Real.sqrt 2 + ∫ s in τ..0, (u₁ s)⁻¹ ^ 2)
def u₂' (τ : ℝ) : ℝ := u₁' τ * (Real.sqrt 2 + ∫ s in τ..0, (u₁ s)⁻¹ ^ 2) - (u₁ τ)⁻¹

lemma continuousOn_inv_u₁_sq :
    ContinuousOn (fun s : ℝ => (u₁ s)⁻¹ ^ 2) (Set.Iio τMax) := by
  refine (ContinuousOn.inv₀ ?_ (fun s hs => (u₁_pos hs).ne')).pow 2
  intro s hs
  exact (hasDerivAt_u₁ hs).continuousAt.continuousWithinAt

lemma u₁'_nonneg {τ : ℝ} (hτ : τ ≤ 0) : 0 ≤ u₁' τ :=
  le_trans (mul_nonneg (Real.sqrt_nonneg 2) (u₁_pos (lt_of_le_of_lt hτ τMax_pos)).le) (u₁'_ge hτ)

lemma hasDerivAt_intervalIntegral_left_of_continuousOn_Iio {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Iio τMax)) {τ : ℝ} (hτ : τ < τMax) :
    HasDerivAt (fun t => ∫ s in t..0, g s) (-g τ) τ := by
  let gi : ℝ → ℝ := Set.indicator (Set.Iio τMax) g
  have hgi_meas : Measurable gi := measurable_indicator_of_continuousOn isOpen_Iio hg
  have hgi_cont : ContinuousAt gi τ := by
    have hev : gi =ᶠ[𝓝 τ] g := by
      filter_upwards [isOpen_Iio.mem_nhds hτ] with s hs
      simp [gi, Set.indicator, hs]
    exact (hg.continuousAt (isOpen_Iio.mem_nhds hτ)).congr hev.symm
  have hsub : Set.uIcc τ 0 ⊆ Set.Iio τMax := by
    intro s hs
    rw [Set.mem_uIcc] at hs
    rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact lt_of_le_of_lt h2 τMax_pos
    · exact lt_of_le_of_lt h2 hτ
  have hint : IntervalIntegrable gi volume τ 0 := by
    refine ((hg.mono hsub).intervalIntegrable).congr fun s hs => ?_
    simp [gi, Set.indicator, hsub (Set.uIoc_subset_uIcc hs)]
  have hd := intervalIntegral.integral_hasDerivAt_left hint
    hgi_meas.stronglyMeasurable.stronglyMeasurableAtFilter hgi_cont
  have hev : (fun t => ∫ s in t..0, gi s) =ᶠ[𝓝 τ] (fun t => ∫ s in t..0, g s) := by
    filter_upwards [isOpen_Iio.mem_nhds hτ] with t ht
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hsub_t : Set.uIcc t 0 ⊆ Set.Iio τMax := by
      intro r hr
      rw [Set.mem_uIcc] at hr
      rcases hr with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact lt_of_le_of_lt h2 τMax_pos
      · exact lt_of_le_of_lt h2 ht
    simp [gi, Set.indicator, hsub_t hs]
  have hgi_eq : -gi τ = -g τ := by simp [gi, Set.indicator, hτ]
  exact (hd.congr_of_eventuallyEq hev.symm).congr_deriv hgi_eq

lemma hasDerivAt_u₂ {τ : ℝ} (hτ : τ < τMax) : HasDerivAt u₂ (u₂' τ) τ := by
  have hI : HasDerivAt (fun t => Real.sqrt 2 + ∫ s in t..0, (u₁ s)⁻¹ ^ 2)
      (-((u₁ τ)⁻¹ ^ 2)) τ := by
    have hd := hasDerivAt_intervalIntegral_left_of_continuousOn_Iio continuousOn_inv_u₁_sq hτ
    simpa using (hasDerivAt_const τ (Real.sqrt 2)).fun_add hd
  have hmul := (hasDerivAt_u₁ hτ).fun_mul hI
  have hu1 : u₁ τ ≠ 0 := (u₁_pos hτ).ne'
  exact hmul.congr_deriv (by unfold u₂'; field_simp [hu1]; ring)

lemma hasDerivAt_u₂' {τ : ℝ} (hτ : τ < τMax) : HasDerivAt u₂' (q₀ τ * u₂ τ) τ := by
  have hI : HasDerivAt (fun t => Real.sqrt 2 + ∫ s in t..0, (u₁ s)⁻¹ ^ 2)
      (-((u₁ τ)⁻¹ ^ 2)) τ := by
    have hd := hasDerivAt_intervalIntegral_left_of_continuousOn_Iio continuousOn_inv_u₁_sq hτ
    simpa using (hasDerivAt_const τ (Real.sqrt 2)).fun_add hd
  have h1 := (hasDerivAt_u₁' hτ).fun_mul hI
  have h2 := (hasDerivAt_u₁ hτ).inv (u₁_pos hτ).ne'
  have hu1 : u₁ τ ≠ 0 := (u₁_pos hτ).ne'
  exact (h1.fun_sub h2).congr_deriv (by unfold u₂; field_simp [hu1]; ring)

lemma wronskian_u₁_u₂ {τ : ℝ} (hτ : τ < τMax) :
    u₁ τ * u₂' τ - u₁' τ * u₂ τ = -1 := by
  unfold u₂ u₂'
  have hu1 : u₁ τ ≠ 0 := (u₁_pos hτ).ne'
  field_simp [hu1]; ring

lemma robin_u₂_zero : u₂' 0 + u₂ 0 / 2 = 0 := by
  unfold u₂ u₂'
  simp only [intervalIntegral.integral_same, add_zero]
  rw [u₁_zero, u₁'_zero]
  have hne : ρMin ≠ 0 := ρMin_pos.ne'
  have hsqne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hkey : (1 / ρMin ^ 7) * Real.sqrt 2 = 2 / ρMin := by
    have h7 : ρMin ^ 7 = ρMin * ρMin ^ 6 := by ring
    rw [h7, ρMin_pow_six]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
    field_simp [hne, hsqne]
    nlinarith [hsq]
  have hinv : (ρMin / 2)⁻¹ = 2 / ρMin := by field_simp [hne]
  rw [hinv]
  linarith [show (-ρMin / 4 + 1 / ρMin ^ 7) * Real.sqrt 2 - 2 / ρMin +
      ρMin / 2 * Real.sqrt 2 / 2 = (1 / ρMin ^ 7) * Real.sqrt 2 - 2 / ρMin by ring]

lemma u₂_pos {τ : ℝ} (hτ : τ ≤ 0) : 0 < u₂ τ := by
  unfold u₂
  have h1 : 0 < u₁ τ := u₁_pos (lt_of_le_of_lt hτ τMax_pos)
  have h2 : 0 ≤ ∫ s in τ..0, (u₁ s)⁻¹ ^ 2 :=
    intervalIntegral.integral_nonneg hτ (fun s _ => sq_nonneg _)
  have h3 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  positivity

lemma u₁_mul_u₂_le_one {τ : ℝ} (hτ : τ ≤ 0) : u₁ τ * u₂ τ ≤ 1 := by
  have hlt : τ < τMax := lt_of_le_of_lt hτ τMax_pos
  unfold u₂
  have hrew : u₁ τ * (u₁ τ * (Real.sqrt 2 + ∫ s in τ..0, (u₁ s)⁻¹ ^ 2)) =
      (u₁ τ) ^ 2 * Real.sqrt 2 + ∫ s in τ..0, (u₁ τ) ^ 2 * (u₁ s)⁻¹ ^ 2 := by
    rw [intervalIntegral.integral_const_mul]; ring
  rw [hrew]
  have hterm1 : (u₁ τ) ^ 2 * Real.sqrt 2 ≤ 1 / 2 := by
    have h1 : u₁ τ ≤ 1 / 2 := by linarith [u₁_le_u₁_zero hτ, ρMin_lt_one]
    have h2 : (u₁ τ) ^ 2 ≤ 1 / 4 := by nlinarith [u₁_pos hlt]
    have h3 : Real.sqrt 2 ≤ 2 := by
      have : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
      linarith
    nlinarith [Real.sqrt_nonneg 2]
  have hterm2 : ∫ s in τ..0, (u₁ τ) ^ 2 * (u₁ s)⁻¹ ^ 2 ≤ 1 / 2 := by
    have hmono : ∫ s in τ..0, (u₁ τ) ^ 2 * (u₁ s)⁻¹ ^ 2 ≤
        ∫ s in τ..0, Real.exp (2 * Real.sqrt 2 * (τ - s)) := by
      refine intervalIntegral.integral_mono_on hτ ?_ ?_ ?_
      · have hsub : Set.uIcc τ 0 ⊆ Set.Iio τMax := by
          rw [Set.uIcc_of_le hτ]
          exact fun s hs => lt_of_le_of_lt hs.2 τMax_pos
        exact ((continuousOn_const.mul (continuousOn_inv_u₁_sq.mono hsub))).intervalIntegrable
      · exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _
      · intro s hs
        have hdec := u₁_decay hs.1 hs.2
        have hus : 0 < u₁ s := u₁_pos (lt_of_le_of_lt hs.2 τMax_pos)
        have hdiv : u₁ τ * (u₁ s)⁻¹ ≤ Real.exp (Real.sqrt 2 * (τ - s)) := by
          calc u₁ τ * (u₁ s)⁻¹ ≤ (u₁ s * Real.exp (Real.sqrt 2 * (τ - s))) * (u₁ s)⁻¹ :=
                mul_le_mul_of_nonneg_right hdec (inv_nonneg.mpr hus.le)
            _ = Real.exp (Real.sqrt 2 * (τ - s)) := by field_simp [hus.ne']
        have hsq : (u₁ τ * (u₁ s)⁻¹) ^ 2 ≤ (Real.exp (Real.sqrt 2 * (τ - s))) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (u₁_pos hlt).le (inv_nonneg.mpr hus.le)) hdiv 2
        calc (u₁ τ) ^ 2 * (u₁ s)⁻¹ ^ 2 = (u₁ τ * (u₁ s)⁻¹) ^ 2 := by ring
          _ ≤ (Real.exp (Real.sqrt 2 * (τ - s))) ^ 2 := hsq
          _ = Real.exp (2 * Real.sqrt 2 * (τ - s)) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
    have heval : ∫ s in τ..0, Real.exp (2 * Real.sqrt 2 * (τ - s)) =
        (1 - Real.exp (2 * Real.sqrt 2 * τ)) / (2 * Real.sqrt 2) := by
      set c : ℝ := 2 * Real.sqrt 2
      have hc : c ≠ 0 := mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr two_pos).ne'
      have hd : ∀ s ∈ Set.uIcc τ 0,
          HasDerivAt (fun x => -Real.exp (c * (τ - x)) / c) (Real.exp (c * (τ - s))) s := by
        intro s _
        have h1 : HasDerivAt (fun x => c * (τ - x)) (-c) s := by
          simpa using ((hasDerivAt_const s τ).fun_sub (hasDerivAt_id s)).const_mul c
        have h2 := ((h1.exp).neg).div_const c
        exact h2.congr_deriv (by field_simp [hc])
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)
      rw [hftc]
      simp only [sub_zero, sub_self, mul_zero, Real.exp_zero]
      ring
    rw [heval] at hmono
    have hsqrt_gt : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hexp_pos : 0 < Real.exp (2 * Real.sqrt 2 * τ) := Real.exp_pos _
    have hbd : (1 - Real.exp (2 * Real.sqrt 2 * τ)) / (2 * Real.sqrt 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    exact hmono.trans hbd
  linarith

lemma u₂_mul_u₁_le {s τ : ℝ} (hsτ : s ≤ τ) (hτ : τ ≤ 0) :
    u₂ τ * u₁ s ≤ Real.exp (Real.sqrt 2 * (s - τ)) := by
  have hu1 : 0 < u₁ τ := u₁_pos (lt_of_le_of_lt hτ τMax_pos)
  have hdec := u₁_decay hsτ hτ
  have h12 := u₁_mul_u₂_le_one hτ
  calc u₂ τ * u₁ s ≤ u₂ τ * (u₁ τ * Real.exp (Real.sqrt 2 * (s - τ))) :=
        mul_le_mul_of_nonneg_left hdec (u₂_pos hτ).le
    _ = (u₁ τ * u₂ τ) * Real.exp (Real.sqrt 2 * (s - τ)) := by ring
    _ ≤ 1 * Real.exp (Real.sqrt 2 * (s - τ)) :=
        mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le
    _ = Real.exp (Real.sqrt 2 * (s - τ)) := one_mul _

lemma u₁_mul_u₂_le_exp {τ s : ℝ} (hτs : τ ≤ s) (hs : s ≤ 0) :
    u₁ τ * u₂ s ≤ Real.exp (Real.sqrt 2 * (τ - s)) := by
  have hdec := u₁_decay hτs hs
  have h12 := u₁_mul_u₂_le_one hs
  calc u₁ τ * u₂ s ≤ (u₁ s * Real.exp (Real.sqrt 2 * (τ - s))) * u₂ s :=
        mul_le_mul_of_nonneg_right hdec (u₂_pos hs).le
    _ = (u₁ s * u₂ s) * Real.exp (Real.sqrt 2 * (τ - s)) := by ring
    _ ≤ 1 * Real.exp (Real.sqrt 2 * (τ - s)) :=
        mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le
    _ = Real.exp (Real.sqrt 2 * (τ - s)) := one_mul _

lemma abs_u₂'_mul_u₁_le {s τ : ℝ} (hsτ : s ≤ τ) (hτ : τ ≤ 0) :
    |u₂' τ * u₁ s| ≤ 16 * Real.exp (Real.sqrt 2 * (s - τ)) := by
  have hu1 : 0 < u₁ τ := u₁_pos (lt_of_le_of_lt hτ τMax_pos)
  have hus : 0 < u₁ s := u₁_pos (lt_of_le_of_lt (le_trans hsτ hτ) τMax_pos)
  have hrew : u₂' τ * u₁ s = (u₁' τ / u₁ τ) * (u₂ τ * u₁ s) - u₁ s / u₁ τ := by
    unfold u₂ u₂'; field_simp [hu1.ne']
  rw [hrew]
  have hr1 : 0 ≤ u₁' τ / u₁ τ := div_nonneg (u₁'_nonneg hτ) hu1.le
  have hr2 : u₁' τ / u₁ τ ≤ 15 := (div_le_iff₀ hu1).mpr (u₁'_le hτ)
  have hterm1 : |(u₁' τ / u₁ τ) * (u₂ τ * u₁ s)| ≤ 15 * Real.exp (Real.sqrt 2 * (s - τ)) := by
    rw [abs_of_nonneg (mul_nonneg hr1 (mul_nonneg (u₂_pos hτ).le hus.le))]
    exact mul_le_mul hr2 (u₂_mul_u₁_le hsτ hτ) (mul_nonneg (u₂_pos hτ).le hus.le) (by norm_num)
  have hterm2 : |u₁ s / u₁ τ| ≤ Real.exp (Real.sqrt 2 * (s - τ)) := by
    rw [abs_of_nonneg (div_nonneg hus.le hu1.le)]
    exact (div_le_iff₀ hu1).mpr (by linarith [u₁_decay hsτ hτ])
  calc |(u₁' τ / u₁ τ) * (u₂ τ * u₁ s) - u₁ s / u₁ τ|
      ≤ |(u₁' τ / u₁ τ) * (u₂ τ * u₁ s)| + |u₁ s / u₁ τ| := abs_sub _ _
    _ ≤ 15 * Real.exp (Real.sqrt 2 * (s - τ)) + Real.exp (Real.sqrt 2 * (s - τ)) :=
        add_le_add hterm1 hterm2
    _ = 16 * Real.exp (Real.sqrt 2 * (s - τ)) := by ring

lemma abs_u₁'_mul_u₂_le {τ s : ℝ} (hτs : τ ≤ s) (hs : s ≤ 0) :
    |u₁' τ * u₂ s| ≤ 15 * Real.exp (Real.sqrt 2 * (τ - s)) := by
  have hτ : τ ≤ 0 := le_trans hτs hs
  have hu1 : 0 < u₁ τ := u₁_pos (lt_of_le_of_lt hτ τMax_pos)
  have hu1'_nn : 0 ≤ u₁' τ := u₁'_nonneg hτ
  rw [abs_of_nonneg (mul_nonneg hu1'_nn (u₂_pos hs).le)]
  calc u₁' τ * u₂ s ≤ (15 * u₁ τ) * u₂ s := mul_le_mul_of_nonneg_right (u₁'_le hτ) (u₂_pos hs).le
    _ = 15 * (u₁ τ * u₂ s) := by ring
    _ ≤ 15 * Real.exp (Real.sqrt 2 * (τ - s)) := mul_le_mul_of_nonneg_left (u₁_mul_u₂_le_exp hτs hs) (by norm_num)

lemma integrableOn_and_integral_exp_mul_Iic {α : ℝ} (hα : 0 < α) (τ : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (α * s)) (Set.Iic τ) volume ∧
    ∫ s in Set.Iic τ, Real.exp (α * s) = Real.exp (α * τ) / α := by
  let S : ℕ → Set ℝ := fun n => Set.Ioc (τ - ((n + 1 : ℕ) : ℝ)) τ
  have hIic : Set.Iic τ = ⋃ n : ℕ, S n := by
    ext s
    simp only [Set.mem_Iic, Set.mem_iUnion, S, Set.mem_Ioc]
    constructor
    · intro hs
      obtain ⟨n, hn⟩ := exists_nat_gt (τ - s)
      exact ⟨n, by push_cast; linarith, hs⟩
    · rintro ⟨_, _, h2⟩; exact h2
  have hS_int : ∀ n : ℕ, ∫ s in S n, Real.exp (α * s) =
      (Real.exp (α * τ) - Real.exp (α * (τ - ((n + 1 : ℕ) : ℝ)))) / α := by
    intro n
    have hle : τ - ((n + 1 : ℕ) : ℝ) ≤ τ := by linarith
    rw [← intervalIntegral.integral_of_le hle]
    have hd : ∀ s ∈ Set.uIcc (τ - ((n + 1 : ℕ) : ℝ)) τ,
        HasDerivAt (fun x => Real.exp (α * x) / α) (Real.exp (α * s)) s := by
      intro s _
      have h1 : HasDerivAt (fun x => α * x) α s := by simpa using (hasDerivAt_id s).const_mul α
      exact (h1.exp.div_const α).congr_deriv (by field_simp [hα.ne'])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    rw [hftc]; ring
  have hlint_S : ∀ n : ℕ, ∫⁻ s in S n, ENNReal.ofReal (Real.exp (α * s)) =
      ENNReal.ofReal ((Real.exp (α * τ) - Real.exp (α * (τ - ((n + 1 : ℕ) : ℝ)))) / α) := by
    intro n
    have hint : IntegrableOn (fun s => Real.exp (α * s)) (S n) volume := by
      have hle : τ - ((n + 1 : ℕ) : ℝ) ≤ τ := by linarith
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun s => (Real.exp_pos _).le), hS_int n]
  have hlint_eq : ∫⁻ s in Set.Iic τ, ENNReal.ofReal (Real.exp (α * s)) =
      ENNReal.ofReal (Real.exp (α * τ) / α) := by
    have hmono : Monotone fun n : ℕ => Set.indicator (S n) (fun s => ENNReal.ofReal (Real.exp (α * s))) := by
      intro m n hmn s
      by_cases hm : s ∈ S m
      · have hcast : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hmn
        have hn : s ∈ S n := ⟨by linarith [hm.1], hm.2⟩
        simp [Set.indicator, hm, hn]
      · simp [Set.indicator, hm]
    have hiSup_ind : (fun s => Set.indicator (Set.Iic τ) (fun s => ENNReal.ofReal (Real.exp (α * s))) s) =
        fun s => ⨆ n : ℕ, Set.indicator (S n) (fun s => ENNReal.ofReal (Real.exp (α * s))) s := by
      ext s
      by_cases hs : s ∈ Set.Iic τ
      · rw [Set.indicator_of_mem hs]
        rw [hIic, Set.mem_iUnion] at hs
        obtain ⟨n0, hn0⟩ := hs
        refine le_antisymm ?_ (iSup_le fun n => ?_)
        · exact le_iSup_of_le n0 (by simp [Set.indicator, hn0])
        · by_cases hn : s ∈ S n <;> simp [Set.indicator, hn]
      · rw [Set.indicator_of_notMem hs]
        symm
        refine le_antisymm (iSup_le fun n => ?_) bot_le
        have hnot : s ∉ S n := fun hn => hs (hIic ▸ Set.mem_iUnion.mpr ⟨n, hn⟩)
        simp [Set.indicator, hnot]
    have hmeas_ind : ∀ n : ℕ, Measurable ((S n).indicator fun s => ENNReal.ofReal (Real.exp (α * s))) :=
      fun n => (ENNReal.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable.indicator measurableSet_Ioc
    have h1 : ∫⁻ s in Set.Iic τ, ENNReal.ofReal (Real.exp (α * s)) =
        ⨆ n : ℕ, ∫⁻ s in S n, ENNReal.ofReal (Real.exp (α * s)) := by
      rw [← lintegral_indicator measurableSet_Iic, hiSup_ind, lintegral_iSup hmeas_ind hmono]
      congr 1; ext n; rw [lintegral_indicator measurableSet_Ioc]
    rw [h1]
    simp_rw [hlint_S]
    refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal ?_) ?_
    · have := Real.exp_pos (α * (τ - ((n + 1 : ℕ) : ℝ)))
      exact div_le_div_of_nonneg_right (by linarith) hα.le
    · have hlim : Tendsto (fun n : ℕ => (Real.exp (α * τ) - Real.exp (α * (τ - ((n + 1 : ℕ) : ℝ)))) / α)
          atTop (𝓝 (Real.exp (α * τ) / α)) := by
        have h0 : Tendsto (fun n : ℕ => Real.exp (α * (τ - ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
          refine Real.tendsto_exp_atBot.comp ?_
          rw [tendsto_atBot]
          intro b
          rw [Filter.eventually_atTop]
          obtain ⟨N, hN⟩ := exists_nat_gt (τ - b / α)
          refine ⟨N, fun n hn => ?_⟩
          have h1' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          have h2' : τ - b / α < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
          have h3' : τ - ((n + 1 : ℕ) : ℝ) < b / α := by linarith
          have := mul_lt_mul_of_pos_left h3' hα
          rw [mul_div_cancel₀ _ hα.ne'] at this
          linarith
        simpa using ((tendsto_const_nhds.sub h0).div_const α)
      have hlimE := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
      have hle_sup : ∀ n : ℕ, ENNReal.ofReal ((Real.exp (α * τ) - Real.exp (α * (τ - ((n + 1 : ℕ) : ℝ)))) / α) ≤
          ⨆ k : ℕ, ENNReal.ofReal ((Real.exp (α * τ) - Real.exp (α * (τ - ((k + 1 : ℕ) : ℝ)))) / α) :=
        fun n => le_iSup (fun k : ℕ => ENNReal.ofReal ((Real.exp (α * τ) - Real.exp (α * (τ - ((k + 1 : ℕ) : ℝ)))) / α)) n
      simpa using le_of_tendsto hlimE (Eventually.of_forall hle_sup)
  have hint : IntegrableOn (fun s : ℝ => Real.exp (α * s)) (Set.Iic τ) volume := by
    refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∀ s, ‖Real.exp (α * s)‖ₑ = ENNReal.ofReal (Real.exp (α * s)) := fun s => by
      rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
    simp_rw [hnorm]
    rw [hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have heq := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun s => (Real.exp_pos _).le)
  rw [hlint_eq] at heq
  have hnn1 : 0 ≤ ∫ s in Set.Iic τ, Real.exp (α * s) :=
    setIntegral_nonneg measurableSet_Iic fun s _ => (Real.exp_pos _).le
  have hnn2 : 0 ≤ Real.exp (α * τ) / α := div_nonneg (Real.exp_pos _).le hα.le
  exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp heq

lemma integral_Iic_add_intervalIntegral {g : ℝ → ℝ} {τ : ℝ} (hτ : τ ≤ 0)
    (hg : IntegrableOn g (Set.Iic 0) volume) :
    (∫ s in Set.Iic τ, g s) + (∫ s in τ..0, g s) = ∫ s in Set.Iic 0, g s := by
  rw [intervalIntegral.integral_of_le hτ]
  have hunion : Set.Iic τ ∪ Set.Ioc τ 0 = Set.Iic (0 : ℝ) := Set.Iic_union_Ioc_eq_Iic hτ
  have hdisj : Disjoint (Set.Iic τ) (Set.Ioc τ 0) := Set.Iic_disjoint_Ioc le_rfl
  rw [← setIntegral_union hdisj measurableSet_Ioc (hg.mono_set (Set.Iic_subset_Iic.mpr hτ))
    (hg.mono_set Set.Ioc_subset_Iic_self), hunion]

/-- Continuous constant extension of a function on `(-∞, 0]` to all of `ℝ`. -/
def extZero (f : ℝ → ℝ) (s : ℝ) : ℝ := if s ≤ 0 then f s else f 0

lemma continuous_extZero {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Iic 0)) :
    Continuous (extZero f) := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have hev : extZero f =ᶠ[𝓝 s] f := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
      simp [extZero, (Set.mem_Iio.mp ht).le]
    exact (hf.continuousAt (Iic_mem_nhds hlt)).congr hev.symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hc := Metric.continuousWithinAt_iff.mp (hf 0 (Set.mem_Iic.mpr le_rfl)) ε hε
    obtain ⟨δ, hδ, hball⟩ := hc
    refine ⟨δ, hδ, fun t ht => ?_⟩
    by_cases ht0 : t ≤ 0
    · simpa [extZero, ht0] using hball ht0 ht
    · simpa [extZero, ht0] using hε
  · have hev : extZero f =ᶠ[𝓝 s] fun _ => f 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
      simp [extZero, not_le.mpr (Set.mem_Ioi.mp ht)]
    exact continuousAt_const.congr hev.symm

def greenOp (f : ℝ → ℝ) (τ : ℝ) : ℝ :=
  - u₂ τ * (∫ s in Set.Iic τ, u₁ s * f s) - u₁ τ * (∫ s in τ..0, u₂ s * f s)

def greenOp' (f : ℝ → ℝ) (τ : ℝ) : ℝ :=
  - u₂' τ * (∫ s in Set.Iic τ, u₁ s * f s) - u₁' τ * (∫ s in τ..0, u₂ s * f s)

lemma greenOp_integrableOn_Iic {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Iic 0))
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ s ≤ 0, |f s| ≤ M * Real.exp s) (τ : ℝ) (hτ : τ ≤ 0) :
    IntegrableOn (fun s => u₁ s * f s) (Set.Iic τ) volume := by
  have hcont : ContinuousOn (fun s => u₁ s * f s) (Set.Iic τ) := by
    refine ContinuousOn.mul ?_ (hf_cont.mono (Set.Iic_subset_Iic.mpr hτ))
    intro s hs
    exact (hasDerivAt_u₁ (lt_of_le_of_lt (le_trans hs hτ) τMax_pos)).continuousAt.continuousWithinAt
  have hα : 0 < Real.sqrt 2 + 1 := by positivity
  have hdom := ((integrableOn_and_integral_exp_mul_Iic hα τ).1).const_mul
    (u₁ τ * Real.exp (-Real.sqrt 2 * τ) * M)
  refine Integrable.mono' hdom (hcont.aestronglyMeasurable measurableSet_Iic) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (u₁_pos (lt_of_le_of_lt (le_trans hs hτ) τMax_pos))]
  have hdec := u₁_decay hs hτ
  have hfb := hf_bd s (le_trans hs hτ)
  calc u₁ s * |f s| ≤ (u₁ τ * Real.exp (Real.sqrt 2 * (s - τ))) * (M * Real.exp s) :=
        mul_le_mul hdec hfb (abs_nonneg _) (mul_nonneg (u₁_pos (lt_of_le_of_lt hτ τMax_pos)).le (Real.exp_pos _).le)
    _ = u₁ τ * Real.exp (-Real.sqrt 2 * τ) * M * Real.exp ((Real.sqrt 2 + 1) * s) := by
        have h : Real.exp (Real.sqrt 2 * (s - τ)) * Real.exp s =
            Real.exp (-Real.sqrt 2 * τ) * Real.exp ((Real.sqrt 2 + 1) * s) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc (u₁ τ * Real.exp (Real.sqrt 2 * (s - τ))) * (M * Real.exp s)
            = u₁ τ * M * (Real.exp (Real.sqrt 2 * (s - τ)) * Real.exp s) := by ring
          _ = u₁ τ * M * (Real.exp (-Real.sqrt 2 * τ) * Real.exp ((Real.sqrt 2 + 1) * s)) := by rw [h]
          _ = u₁ τ * Real.exp (-Real.sqrt 2 * τ) * M * Real.exp ((Real.sqrt 2 + 1) * s) := by ring

lemma greenOp_ext_eq {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Iic 0))
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ s ≤ 0, |f s| ≤ M * Real.exp s) {τ : ℝ} (hτ : τ ≤ 0) :
    greenOp f τ =
      - u₂ τ * ((∫ s in Set.Iic 0, u₁ s * f s) - ∫ s in τ..0, u₁ s * extZero f s) -
      u₁ τ * (∫ s in τ..0, u₂ s * extZero f s) ∧
    greenOp' f τ =
      - u₂' τ * ((∫ s in Set.Iic 0, u₁ s * f s) - ∫ s in τ..0, u₁ s * extZero f s) -
      u₁' τ * (∫ s in τ..0, u₂ s * extZero f s) := by
  have hint0 := greenOp_integrableOn_Iic hf_cont hM hf_bd 0 le_rfl
  have hsplit := integral_Iic_add_intervalIntegral hτ hint0
  have heq1 : ∫ s in τ..0, u₁ s * f s = ∫ s in τ..0, u₁ s * extZero f s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hτ] at hs
    simp [extZero, hs.2]
  have heq2 : ∫ s in τ..0, u₂ s * f s = ∫ s in τ..0, u₂ s * extZero f s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hτ] at hs
    simp [extZero, hs.2]
  have hI1 : ∫ s in Set.Iic τ, u₁ s * f s =
      (∫ s in Set.Iic 0, u₁ s * f s) - ∫ s in τ..0, u₁ s * extZero f s := by
    linarith [hsplit, heq1]
  unfold greenOp greenOp'
  rw [hI1, heq2]
  exact ⟨rfl, rfl⟩

lemma hasDerivWithinAt_greenOp {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Iic 0))
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ s ≤ 0, |f s| ≤ M * Real.exp s) {τ : ℝ} (hτ : τ ≤ 0) :
    HasDerivWithinAt (greenOp f) (greenOp' f τ) (Set.Iic 0) τ ∧
    HasDerivWithinAt (greenOp' f) (q₀ τ * greenOp f τ + f τ) (Set.Iic 0) τ := by
  set I0 : ℝ := ∫ s in Set.Iic 0, u₁ s * f s
  let Gext : ℝ → ℝ := fun t =>
    - u₂ t * (I0 - ∫ s in t..0, u₁ s * extZero f s) - u₁ t * (∫ s in t..0, u₂ s * extZero f s)
  let G'ext : ℝ → ℝ := fun t =>
    - u₂' t * (I0 - ∫ s in t..0, u₁ s * extZero f s) - u₁' t * (∫ s in t..0, u₂ s * extZero f s)
  have hlt : τ < τMax := lt_of_le_of_lt hτ τMax_pos
  have hc_ext := continuous_extZero hf_cont
  have hsub : Set.uIcc τ 0 ⊆ Set.Iio τMax := by
    rw [Set.uIcc_of_le hτ]; exact fun s hs => lt_of_le_of_lt hs.2 τMax_pos
  have hc1 : ContinuousOn (fun s => u₁ s * extZero f s) (Set.Iio τMax) :=
    ContinuousOn.mul (fun s hs => (hasDerivAt_u₁ hs).continuousAt.continuousWithinAt) hc_ext.continuousOn
  have hc2 : ContinuousOn (fun s => u₂ s * extZero f s) (Set.Iio τMax) :=
    ContinuousOn.mul (fun s hs => (hasDerivAt_u₂ hs).continuousAt.continuousWithinAt) hc_ext.continuousOn
  have hJ1 : HasDerivAt (fun t => I0 - ∫ s in t..0, u₁ s * extZero f s) (u₁ τ * extZero f τ) τ := by
    have hd := hasDerivAt_intervalIntegral_left_of_continuousOn_Iio hc1 hlt
    simpa using (hasDerivAt_const τ I0).fun_sub hd
  have hJ2 : HasDerivAt (fun t => ∫ s in t..0, u₂ s * extZero f s) (-(u₂ τ * extZero f τ)) τ :=
    hasDerivAt_intervalIntegral_left_of_continuousOn_Iio hc2 hlt
  have hGext : HasDerivAt Gext (G'ext τ) τ := by
    have h1 := ((hasDerivAt_u₂ hlt).neg).fun_mul hJ1
    have h2 := (hasDerivAt_u₁ hlt).fun_mul hJ2
    exact (h1.fun_sub h2).congr_deriv (by dsimp [G'ext]; ring)
  have hG'ext : HasDerivAt G'ext (q₀ τ * Gext τ + f τ) τ := by
    have h1 := ((hasDerivAt_u₂' hlt).neg).fun_mul hJ1
    have h2 := (hasDerivAt_u₁' hlt).fun_mul hJ2
    have hW := wronskian_u₁_u₂ hlt
    have hfτ : extZero f τ = f τ := by simp [extZero, hτ]
    exact (h1.fun_sub h2).congr_deriv (by
      dsimp [Gext]; rw [hfτ]
      calc -(q₀ τ * u₂ τ) * (I0 - ∫ s in τ..0, u₁ s * extZero f s) +
              -u₂' τ * (u₁ τ * f τ) -
              (q₀ τ * u₁ τ * (∫ s in τ..0, u₂ s * extZero f s) +
                u₁' τ * -(u₂ τ * f τ))
          = q₀ τ * (-u₂ τ * (I0 - ∫ s in τ..0, u₁ s * extZero f s) -
              u₁ τ * (∫ s in τ..0, u₂ s * extZero f s)) -
            (u₁ τ * u₂' τ - u₁' τ * u₂ τ) * f τ := by ring
        _ = q₀ τ * (-u₂ τ * (I0 - ∫ s in τ..0, u₁ s * extZero f s) -
              u₁ τ * (∫ s in τ..0, u₂ s * extZero f s)) + f τ := by rw [hW]; ring)
  have heqG : Set.EqOn (greenOp f) Gext (Set.Iic 0) :=
    fun t ht => (greenOp_ext_eq hf_cont hM hf_bd ht).1
  have heqG' : Set.EqOn (greenOp' f) G'ext (Set.Iic 0) :=
    fun t ht => (greenOp_ext_eq hf_cont hM hf_bd ht).2
  refine ⟨?_, ?_⟩
  · rw [heqG' hτ]
    exact (hGext.hasDerivWithinAt (s := Set.Iic 0)).congr heqG (heqG hτ)
  · rw [heqG hτ]
    exact (hG'ext.hasDerivWithinAt (s := Set.Iic 0)).congr heqG' (heqG' hτ)

lemma hasDerivAt_greenOp {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Iic 0))
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ s ≤ 0, |f s| ≤ M * Real.exp s) {τ : ℝ} (hτ : τ < 0) :
    HasDerivAt (greenOp f) (greenOp' f τ) τ ∧
    HasDerivAt (greenOp' f) (q₀ τ * greenOp f τ + f τ) τ := by
  have h := hasDerivWithinAt_greenOp hf_cont hM hf_bd hτ.le
  exact ⟨h.1.hasDerivAt (Iic_mem_nhds hτ), h.2.hasDerivAt (Iic_mem_nhds hτ)⟩

lemma continuousOn_greenOp {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Iic 0))
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ s ≤ 0, |f s| ≤ M * Real.exp s) :
    ContinuousOn (greenOp f) (Set.Iic 0) ∧ ContinuousOn (greenOp' f) (Set.Iic 0) :=
  ⟨fun τ hτ => (hasDerivWithinAt_greenOp hf_cont hM hf_bd hτ).1.continuousWithinAt,
   fun τ hτ => (hasDerivWithinAt_greenOp hf_cont hM hf_bd hτ).2.continuousWithinAt⟩

lemma greenOp_robin_zero (f : ℝ → ℝ) : greenOp' f 0 + greenOp f 0 / 2 = 0 := by
  unfold greenOp greenOp'
  simp only [intervalIntegral.integral_same, mul_zero, sub_zero]
  calc -u₂' 0 * (∫ s in Set.Iic 0, u₁ s * f s) + -u₂ 0 * (∫ s in Set.Iic 0, u₁ s * f s) / 2
      = -(u₂' 0 + u₂ 0 / 2) * (∫ s in Set.Iic 0, u₁ s * f s) := by ring
    _ = 0 := by rw [robin_u₂_zero]; ring

lemma abs_greenOp_le {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Iic 0))
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ s ≤ 0, |f s| ≤ M * Real.exp s) {τ : ℝ} (hτ : τ ≤ 0) :
    |greenOp f τ| ≤ 3 * M * Real.exp τ := by
  have hlt : τ < τMax := lt_of_le_of_lt hτ τMax_pos
  have hint1 := greenOp_integrableOn_Iic hf_cont hM hf_bd τ hτ
  have hα : 0 < Real.sqrt 2 + 1 := by positivity
  have hβ : 0 < Real.sqrt 2 - 1 := by
    have : 1 < Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  have hterm1 : |u₂ τ * ∫ s in Set.Iic τ, u₁ s * f s| ≤ M * Real.exp τ / (Real.sqrt 2 + 1) := by
    rw [abs_mul, abs_of_pos (u₂_pos hτ)]
    have hnorm : |∫ s in Set.Iic τ, u₁ s * f s| ≤
        ∫ s in Set.Iic τ, u₁ τ * Real.exp (-Real.sqrt 2 * τ) * M * Real.exp ((Real.sqrt 2 + 1) * s) := by
      calc |∫ s in Set.Iic τ, u₁ s * f s|
          = ‖∫ s in Set.Iic τ, u₁ s * f s‖ := rfl
        _ ≤ ∫ s in Set.Iic τ, ‖u₁ s * f s‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Iic τ, u₁ τ * Real.exp (-Real.sqrt 2 * τ) * M * Real.exp ((Real.sqrt 2 + 1) * s) := by
            refine setIntegral_mono_on hint1.norm
              (((integrableOn_and_integral_exp_mul_Iic hα τ).1).const_mul _) measurableSet_Iic fun s hs => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (u₁_pos (lt_of_le_of_lt (le_trans hs hτ) τMax_pos))]
            calc u₁ s * |f s| ≤ (u₁ τ * Real.exp (Real.sqrt 2 * (s - τ))) * (M * Real.exp s) :=
                  mul_le_mul (u₁_decay hs hτ) (hf_bd s (le_trans hs hτ)) (abs_nonneg _)
                    (mul_nonneg (u₁_pos hlt).le (Real.exp_pos _).le)
              _ = u₁ τ * Real.exp (-Real.sqrt 2 * τ) * M * Real.exp ((Real.sqrt 2 + 1) * s) := by
                  have h : Real.exp (Real.sqrt 2 * (s - τ)) * Real.exp s =
                      Real.exp (-Real.sqrt 2 * τ) * Real.exp ((Real.sqrt 2 + 1) * s) := by
                    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                  calc (u₁ τ * Real.exp (Real.sqrt 2 * (s - τ))) * (M * Real.exp s)
                      = u₁ τ * M * (Real.exp (Real.sqrt 2 * (s - τ)) * Real.exp s) := by ring
                    _ = u₁ τ * M * (Real.exp (-Real.sqrt 2 * τ) * Real.exp ((Real.sqrt 2 + 1) * s)) := by rw [h]
                    _ = u₁ τ * Real.exp (-Real.sqrt 2 * τ) * M * Real.exp ((Real.sqrt 2 + 1) * s) := by ring
    rw [integral_const_mul, (integrableOn_and_integral_exp_mul_Iic hα τ).2] at hnorm
    have hexp : Real.exp (-Real.sqrt 2 * τ) * Real.exp ((Real.sqrt 2 + 1) * τ) = Real.exp τ := by
      rw [← Real.exp_add]; congr 1; ring
    have h12 := u₁_mul_u₂_le_one hτ
    calc u₂ τ * |∫ s in Set.Iic τ, u₁ s * f s|
        ≤ u₂ τ * (u₁ τ * Real.exp (-Real.sqrt 2 * τ) * M * (Real.exp ((Real.sqrt 2 + 1) * τ) / (Real.sqrt 2 + 1))) :=
          mul_le_mul_of_nonneg_left hnorm (u₂_pos hτ).le
      _ = (u₁ τ * u₂ τ) * (M * (Real.exp (-Real.sqrt 2 * τ) * Real.exp ((Real.sqrt 2 + 1) * τ)) / (Real.sqrt 2 + 1)) := by ring
      _ = (u₁ τ * u₂ τ) * (M * Real.exp τ / (Real.sqrt 2 + 1)) := by rw [hexp]
      _ ≤ 1 * (M * Real.exp τ / (Real.sqrt 2 + 1)) :=
          mul_le_mul_of_nonneg_right h12 (by positivity)
      _ = M * Real.exp τ / (Real.sqrt 2 + 1) := one_mul _
  have hterm2 : |u₁ τ * ∫ s in τ..0, u₂ s * f s| ≤ M * Real.exp τ / (Real.sqrt 2 - 1) := by
    rw [abs_mul, abs_of_pos (u₁_pos hlt)]
    have hbd : |∫ s in τ..0, u₂ s * f s| ≤
        ∫ s in τ..0, (u₁ τ)⁻¹ * M * Real.exp (Real.sqrt 2 * τ) * Real.exp (-(Real.sqrt 2 - 1) * s) := by
      have hsub : Set.uIcc τ 0 ⊆ Set.Iic 0 := by rw [Set.uIcc_of_le hτ]; exact fun _ hs => hs.2
      have hc2 : ContinuousOn (fun s => u₂ s * f s) (Set.Icc τ 0) :=
        ContinuousOn.mul (fun s hs => (hasDerivAt_u₂ (lt_of_le_of_lt hs.2 τMax_pos)).continuousAt.continuousWithinAt)
          (hf_cont.mono (fun _ hs => hs.2))
      calc |∫ s in τ..0, u₂ s * f s|
          = ‖∫ s in τ..0, u₂ s * f s‖ := rfl
        _ ≤ ∫ s in τ..0, ‖u₂ s * f s‖ := intervalIntegral.norm_integral_le_integral_norm hτ
        _ ≤ ∫ s in τ..0, (u₁ τ)⁻¹ * M * Real.exp (Real.sqrt 2 * τ) * Real.exp (-(Real.sqrt 2 - 1) * s) := by
            refine intervalIntegral.integral_mono_on hτ (hc2.norm.intervalIntegrable_of_Icc hτ)
              (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable _ _) ?_
            intro s hs
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (u₂_pos hs.2)]
            have hu12 := u₁_mul_u₂_le_exp hs.1 hs.2
            have hu1_pos : 0 < u₁ τ := u₁_pos hlt
            have hu2 : u₂ s ≤ (u₁ τ)⁻¹ * Real.exp (Real.sqrt 2 * (τ - s)) := by
              calc u₂ s = (u₁ τ)⁻¹ * (u₁ τ * u₂ s) := by field_simp [hu1_pos.ne']
                _ ≤ (u₁ τ)⁻¹ * Real.exp (Real.sqrt 2 * (τ - s)) :=
                    mul_le_mul_of_nonneg_left hu12 (inv_nonneg.mpr hu1_pos.le)
            calc u₂ s * |f s| ≤ ((u₁ τ)⁻¹ * Real.exp (Real.sqrt 2 * (τ - s))) * (M * Real.exp s) :=
                  mul_le_mul hu2 (hf_bd s hs.2) (abs_nonneg _) (by positivity)
              _ = (u₁ τ)⁻¹ * M * Real.exp (Real.sqrt 2 * τ) * Real.exp (-(Real.sqrt 2 - 1) * s) := by
                  have h : Real.exp (Real.sqrt 2 * (τ - s)) * Real.exp s =
                      Real.exp (Real.sqrt 2 * τ) * Real.exp (-(Real.sqrt 2 - 1) * s) := by
                    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                  calc ((u₁ τ)⁻¹ * Real.exp (Real.sqrt 2 * (τ - s))) * (M * Real.exp s)
                      = (u₁ τ)⁻¹ * M * (Real.exp (Real.sqrt 2 * (τ - s)) * Real.exp s) := by ring
                    _ = (u₁ τ)⁻¹ * M * (Real.exp (Real.sqrt 2 * τ) * Real.exp (-(Real.sqrt 2 - 1) * s)) := by rw [h]
                    _ = (u₁ τ)⁻¹ * M * Real.exp (Real.sqrt 2 * τ) * Real.exp (-(Real.sqrt 2 - 1) * s) := by ring
    have heval : ∫ s in τ..0, Real.exp (-(Real.sqrt 2 - 1) * s) =
        (Real.exp (-(Real.sqrt 2 - 1) * τ) - 1) / (Real.sqrt 2 - 1) := by
      have hd : ∀ s ∈ Set.uIcc τ 0,
          HasDerivAt (fun x => -Real.exp (-(Real.sqrt 2 - 1) * x) / (Real.sqrt 2 - 1))
            (Real.exp (-(Real.sqrt 2 - 1) * s)) s := by
        intro s _
        have h1 : HasDerivAt (fun x => -(Real.sqrt 2 - 1) * x) (-(Real.sqrt 2 - 1)) s := by
          simpa using (hasDerivAt_id s).const_mul (-(Real.sqrt 2 - 1))
        exact ((h1.exp).neg.div_const (Real.sqrt 2 - 1)).congr_deriv (by field_simp [hβ.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      simp only [mul_zero, Real.exp_zero]; ring
    rw [intervalIntegral.integral_const_mul, heval] at hbd
    have hexp : Real.exp (Real.sqrt 2 * τ) * Real.exp (-(Real.sqrt 2 - 1) * τ) = Real.exp τ := by
      rw [← Real.exp_add]; congr 1; ring
    have hsub_le : Real.exp (Real.sqrt 2 * τ) * (Real.exp (-(Real.sqrt 2 - 1) * τ) - 1) ≤ Real.exp τ := by
      have := Real.exp_pos (Real.sqrt 2 * τ)
      nlinarith [hexp]
    calc u₁ τ * |∫ s in τ..0, u₂ s * f s|
        ≤ u₁ τ * ((u₁ τ)⁻¹ * M * Real.exp (Real.sqrt 2 * τ) *
            ((Real.exp (-(Real.sqrt 2 - 1) * τ) - 1) / (Real.sqrt 2 - 1))) :=
          mul_le_mul_of_nonneg_left hbd (u₁_pos hlt).le
      _ = M * (Real.exp (Real.sqrt 2 * τ) * (Real.exp (-(Real.sqrt 2 - 1) * τ) - 1)) / (Real.sqrt 2 - 1) := by
          field_simp [(u₁_pos hlt).ne']
      _ ≤ M * Real.exp τ / (Real.sqrt 2 - 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_le hM) hβ.le
  have hsum_coeff : (Real.sqrt 2 + 1)⁻¹ + (Real.sqrt 2 - 1)⁻¹ ≤ 3 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
    have heq : (Real.sqrt 2 + 1)⁻¹ + (Real.sqrt 2 - 1)⁻¹ = 2 * Real.sqrt 2 := by
      field_simp [hα.ne', hβ.ne']
      nlinarith [hsq]
    rw [heq]
    have h3 : 2 * Real.sqrt 2 ≤ 3 := by
      nlinarith [hsq, Real.sqrt_nonneg 2]
    exact h3
  calc |greenOp f τ|
      = |-u₂ τ * (∫ s in Set.Iic τ, u₁ s * f s) - u₁ τ * (∫ s in τ..0, u₂ s * f s)| := rfl
    _ ≤ |-u₂ τ * (∫ s in Set.Iic τ, u₁ s * f s)| + |u₁ τ * (∫ s in τ..0, u₂ s * f s)| := abs_sub _ _
    _ = |u₂ τ * (∫ s in Set.Iic τ, u₁ s * f s)| + |u₁ τ * (∫ s in τ..0, u₂ s * f s)| := by
        rw [neg_mul, abs_neg]
    _ ≤ M * Real.exp τ / (Real.sqrt 2 + 1) + M * Real.exp τ / (Real.sqrt 2 - 1) :=
        add_le_add hterm1 hterm2
    _ = ((Real.sqrt 2 + 1)⁻¹ + (Real.sqrt 2 - 1)⁻¹) * (M * Real.exp τ) := by ring
    _ ≤ 3 * (M * Real.exp τ) := mul_le_mul_of_nonneg_right hsum_coeff (by positivity)
    _ = 3 * M * Real.exp τ := by ring

lemma abs_greenOp'_le {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Iic 0))
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ s ≤ 0, |f s| ≤ M * Real.exp s) {τ : ℝ} (hτ : τ ≤ 0) :
    |greenOp' f τ| ≤ 48 * M * Real.exp τ := by
  have hlt : τ < τMax := lt_of_le_of_lt hτ τMax_pos
  have hint1 := greenOp_integrableOn_Iic hf_cont hM hf_bd τ hτ
  have hα : 0 < Real.sqrt 2 + 1 := by positivity
  have hβ : 0 < Real.sqrt 2 - 1 := by
    have : 1 < Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  have hu2'_bd : |u₂' τ| * u₁ τ ≤ 16 := by
    have h1 := abs_u₂'_mul_u₁_le (s := τ) le_rfl hτ
    simpa [abs_mul, abs_of_pos (u₁_pos hlt)] using h1
  have hterm1 : |u₂' τ * ∫ s in Set.Iic τ, u₁ s * f s| ≤ 16 * M * Real.exp τ / (Real.sqrt 2 + 1) := by
    rw [abs_mul]
    have hnorm : |∫ s in Set.Iic τ, u₁ s * f s| ≤
        ∫ s in Set.Iic τ, u₁ τ * Real.exp (-Real.sqrt 2 * τ) * M * Real.exp ((Real.sqrt 2 + 1) * s) := by
      calc |∫ s in Set.Iic τ, u₁ s * f s|
          = ‖∫ s in Set.Iic τ, u₁ s * f s‖ := rfl
        _ ≤ ∫ s in Set.Iic τ, ‖u₁ s * f s‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Iic τ, u₁ τ * Real.exp (-Real.sqrt 2 * τ) * M * Real.exp ((Real.sqrt 2 + 1) * s) := by
            refine setIntegral_mono_on hint1.norm
              (((integrableOn_and_integral_exp_mul_Iic hα τ).1).const_mul _) measurableSet_Iic fun s hs => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (u₁_pos (lt_of_le_of_lt (le_trans hs hτ) τMax_pos))]
            calc u₁ s * |f s| ≤ (u₁ τ * Real.exp (Real.sqrt 2 * (s - τ))) * (M * Real.exp s) :=
                  mul_le_mul (u₁_decay hs hτ) (hf_bd s (le_trans hs hτ)) (abs_nonneg _)
                    (mul_nonneg (u₁_pos hlt).le (Real.exp_pos _).le)
              _ = u₁ τ * Real.exp (-Real.sqrt 2 * τ) * M * Real.exp ((Real.sqrt 2 + 1) * s) := by
                  have h : Real.exp (Real.sqrt 2 * (s - τ)) * Real.exp s =
                      Real.exp (-Real.sqrt 2 * τ) * Real.exp ((Real.sqrt 2 + 1) * s) := by
                    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                  calc (u₁ τ * Real.exp (Real.sqrt 2 * (s - τ))) * (M * Real.exp s)
                      = u₁ τ * M * (Real.exp (Real.sqrt 2 * (s - τ)) * Real.exp s) := by ring
                    _ = u₁ τ * M * (Real.exp (-Real.sqrt 2 * τ) * Real.exp ((Real.sqrt 2 + 1) * s)) := by rw [h]
                    _ = u₁ τ * Real.exp (-Real.sqrt 2 * τ) * M * Real.exp ((Real.sqrt 2 + 1) * s) := by ring
    rw [integral_const_mul, (integrableOn_and_integral_exp_mul_Iic hα τ).2] at hnorm
    have hexp : Real.exp (-Real.sqrt 2 * τ) * Real.exp ((Real.sqrt 2 + 1) * τ) = Real.exp τ := by
      rw [← Real.exp_add]; congr 1; ring
    calc |u₂' τ| * |∫ s in Set.Iic τ, u₁ s * f s|
        ≤ |u₂' τ| * (u₁ τ * Real.exp (-Real.sqrt 2 * τ) * M * (Real.exp ((Real.sqrt 2 + 1) * τ) / (Real.sqrt 2 + 1))) :=
          mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)
      _ = (|u₂' τ| * u₁ τ) * (M * (Real.exp (-Real.sqrt 2 * τ) * Real.exp ((Real.sqrt 2 + 1) * τ)) / (Real.sqrt 2 + 1)) := by ring
      _ = (|u₂' τ| * u₁ τ) * (M * Real.exp τ / (Real.sqrt 2 + 1)) := by rw [hexp]
      _ ≤ 16 * (M * Real.exp τ / (Real.sqrt 2 + 1)) :=
          mul_le_mul_of_nonneg_right hu2'_bd (by positivity)
      _ = 16 * M * Real.exp τ / (Real.sqrt 2 + 1) := by ring
  have hterm2 : |u₁' τ * ∫ s in τ..0, u₂ s * f s| ≤ 16 * M * Real.exp τ / (Real.sqrt 2 - 1) := by
    have hu1'_nn : 0 ≤ u₁' τ := u₁'_nonneg hτ
    rw [abs_mul, abs_of_nonneg hu1'_nn]
    have hbd : |∫ s in τ..0, u₂ s * f s| ≤
        ∫ s in τ..0, (u₁ τ)⁻¹ * M * Real.exp (Real.sqrt 2 * τ) * Real.exp (-(Real.sqrt 2 - 1) * s) := by
      have hc2 : ContinuousOn (fun s => u₂ s * f s) (Set.Icc τ 0) :=
        ContinuousOn.mul (fun s hs => (hasDerivAt_u₂ (lt_of_le_of_lt hs.2 τMax_pos)).continuousAt.continuousWithinAt)
          (hf_cont.mono (fun _ hs => hs.2))
      calc |∫ s in τ..0, u₂ s * f s|
          = ‖∫ s in τ..0, u₂ s * f s‖ := rfl
        _ ≤ ∫ s in τ..0, ‖u₂ s * f s‖ := intervalIntegral.norm_integral_le_integral_norm hτ
        _ ≤ ∫ s in τ..0, (u₁ τ)⁻¹ * M * Real.exp (Real.sqrt 2 * τ) * Real.exp (-(Real.sqrt 2 - 1) * s) := by
            refine intervalIntegral.integral_mono_on hτ (hc2.norm.intervalIntegrable_of_Icc hτ)
              (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable _ _) ?_
            intro s hs
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (u₂_pos hs.2)]
            have hu12 := u₁_mul_u₂_le_exp hs.1 hs.2
            have hu1_pos : 0 < u₁ τ := u₁_pos hlt
            have hu2 : u₂ s ≤ (u₁ τ)⁻¹ * Real.exp (Real.sqrt 2 * (τ - s)) := by
              calc u₂ s = (u₁ τ)⁻¹ * (u₁ τ * u₂ s) := by field_simp [hu1_pos.ne']
                _ ≤ (u₁ τ)⁻¹ * Real.exp (Real.sqrt 2 * (τ - s)) :=
                    mul_le_mul_of_nonneg_left hu12 (inv_nonneg.mpr hu1_pos.le)
            calc u₂ s * |f s| ≤ ((u₁ τ)⁻¹ * Real.exp (Real.sqrt 2 * (τ - s))) * (M * Real.exp s) :=
                  mul_le_mul hu2 (hf_bd s hs.2) (abs_nonneg _) (by positivity)
              _ = (u₁ τ)⁻¹ * M * Real.exp (Real.sqrt 2 * τ) * Real.exp (-(Real.sqrt 2 - 1) * s) := by
                  have h : Real.exp (Real.sqrt 2 * (τ - s)) * Real.exp s =
                      Real.exp (Real.sqrt 2 * τ) * Real.exp (-(Real.sqrt 2 - 1) * s) := by
                    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                  calc ((u₁ τ)⁻¹ * Real.exp (Real.sqrt 2 * (τ - s))) * (M * Real.exp s)
                      = (u₁ τ)⁻¹ * M * (Real.exp (Real.sqrt 2 * (τ - s)) * Real.exp s) := by ring
                    _ = (u₁ τ)⁻¹ * M * (Real.exp (Real.sqrt 2 * τ) * Real.exp (-(Real.sqrt 2 - 1) * s)) := by rw [h]
                    _ = (u₁ τ)⁻¹ * M * Real.exp (Real.sqrt 2 * τ) * Real.exp (-(Real.sqrt 2 - 1) * s) := by ring
    have heval : ∫ s in τ..0, Real.exp (-(Real.sqrt 2 - 1) * s) =
        (Real.exp (-(Real.sqrt 2 - 1) * τ) - 1) / (Real.sqrt 2 - 1) := by
      have hd : ∀ s ∈ Set.uIcc τ 0,
          HasDerivAt (fun x => -Real.exp (-(Real.sqrt 2 - 1) * x) / (Real.sqrt 2 - 1))
            (Real.exp (-(Real.sqrt 2 - 1) * s)) s := by
        intro s _
        have h1 : HasDerivAt (fun x => -(Real.sqrt 2 - 1) * x) (-(Real.sqrt 2 - 1)) s := by
          simpa using (hasDerivAt_id s).const_mul (-(Real.sqrt 2 - 1))
        exact ((h1.exp).neg.div_const (Real.sqrt 2 - 1)).congr_deriv (by field_simp [hβ.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      simp only [mul_zero, Real.exp_zero]; ring
    rw [intervalIntegral.integral_const_mul, heval] at hbd
    have hexp : Real.exp (Real.sqrt 2 * τ) * Real.exp (-(Real.sqrt 2 - 1) * τ) = Real.exp τ := by
      rw [← Real.exp_add]; congr 1; ring
    have hsub_le : Real.exp (Real.sqrt 2 * τ) * (Real.exp (-(Real.sqrt 2 - 1) * τ) - 1) ≤ Real.exp τ := by
      have := Real.exp_pos (Real.sqrt 2 * τ)
      nlinarith [hexp]
    have hu1_pos : 0 < u₁ τ := u₁_pos hlt
    have h16 : u₁' τ ≤ 16 * u₁ τ := by linarith [u₁'_le hτ, hu1_pos]
    calc u₁' τ * |∫ s in τ..0, u₂ s * f s|
        ≤ (16 * u₁ τ) * ((u₁ τ)⁻¹ * M * Real.exp (Real.sqrt 2 * τ) *
            ((Real.exp (-(Real.sqrt 2 - 1) * τ) - 1) / (Real.sqrt 2 - 1))) :=
          mul_le_mul h16 hbd (abs_nonneg _) (by positivity)
      _ = 16 * M * (Real.exp (Real.sqrt 2 * τ) * (Real.exp (-(Real.sqrt 2 - 1) * τ) - 1)) / (Real.sqrt 2 - 1) := by
          field_simp [(u₁_pos hlt).ne']
      _ ≤ 16 * M * Real.exp τ / (Real.sqrt 2 - 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_le (by positivity)) hβ.le
  have hsum_coeff : (Real.sqrt 2 + 1)⁻¹ + (Real.sqrt 2 - 1)⁻¹ ≤ 3 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
    have heq : (Real.sqrt 2 + 1)⁻¹ + (Real.sqrt 2 - 1)⁻¹ = 2 * Real.sqrt 2 := by
      field_simp [hα.ne', hβ.ne']
      nlinarith [hsq]
    rw [heq]; nlinarith [hsq, Real.sqrt_nonneg 2]
  calc |greenOp' f τ|
      = |-u₂' τ * (∫ s in Set.Iic τ, u₁ s * f s) - u₁' τ * (∫ s in τ..0, u₂ s * f s)| := rfl
    _ ≤ |-u₂' τ * (∫ s in Set.Iic τ, u₁ s * f s)| + |u₁' τ * (∫ s in τ..0, u₂ s * f s)| := abs_sub _ _
    _ = |u₂' τ * (∫ s in Set.Iic τ, u₁ s * f s)| + |u₁' τ * (∫ s in τ..0, u₂ s * f s)| := by
        rw [neg_mul, abs_neg]
    _ ≤ 16 * M * Real.exp τ / (Real.sqrt 2 + 1) + 16 * M * Real.exp τ / (Real.sqrt 2 - 1) :=
        add_le_add hterm1 hterm2
    _ = 16 * ((Real.sqrt 2 + 1)⁻¹ + (Real.sqrt 2 - 1)⁻¹) * (M * Real.exp τ) := by ring
    _ ≤ 16 * 3 * (M * Real.exp τ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 48 * M * Real.exp τ := by ring

lemma greenOp_sub {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Set.Iic 0)) (hf₂ : ContinuousOn f₂ (Set.Iic 0))
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hbd₁ : ∀ s ≤ 0, |f₁ s| ≤ M₁ * Real.exp s) (hbd₂ : ∀ s ≤ 0, |f₂ s| ≤ M₂ * Real.exp s)
    {τ : ℝ} (hτ : τ ≤ 0) :
    greenOp (fun s => f₁ s - f₂ s) τ = greenOp f₁ τ - greenOp f₂ τ ∧
    greenOp' (fun s => f₁ s - f₂ s) τ = greenOp' f₁ τ - greenOp' f₂ τ := by
  have hint1 := greenOp_integrableOn_Iic hf₁ hM₁ hbd₁ τ hτ
  have hint2 := greenOp_integrableOn_Iic hf₂ hM₂ hbd₂ τ hτ
  have hc1 : ContinuousOn (fun s => u₂ s * f₁ s) (Set.Icc τ 0) :=
    ContinuousOn.mul (fun s hs => (hasDerivAt_u₂ (lt_of_le_of_lt hs.2 τMax_pos)).continuousAt.continuousWithinAt)
      (hf₁.mono fun _ hs => hs.2)
  have hc2 : ContinuousOn (fun s => u₂ s * f₂ s) (Set.Icc τ 0) :=
    ContinuousOn.mul (fun s hs => (hasDerivAt_u₂ (lt_of_le_of_lt hs.2 τMax_pos)).continuousAt.continuousWithinAt)
      (hf₂.mono fun _ hs => hs.2)
  have hI1 : ∫ s in Set.Iic τ, u₁ s * (f₁ s - f₂ s) =
      (∫ s in Set.Iic τ, u₁ s * f₁ s) - (∫ s in Set.Iic τ, u₁ s * f₂ s) := by
    have hrew : (fun s => u₁ s * (f₁ s - f₂ s)) = fun s => u₁ s * f₁ s - u₁ s * f₂ s := by ext s; ring
    rw [hrew, integral_sub hint1 hint2]
  have hI2 : ∫ s in τ..0, u₂ s * (f₁ s - f₂ s) =
      (∫ s in τ..0, u₂ s * f₁ s) - (∫ s in τ..0, u₂ s * f₂ s) := by
    have hrew : (fun s => u₂ s * (f₁ s - f₂ s)) = fun s => u₂ s * f₁ s - u₂ s * f₂ s := by ext s; ring
    rw [hrew, intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc hτ)
      (hc2.intervalIntegrable_of_Icc hτ)]
  unfold greenOp greenOp'
  rw [hI1, hI2]
  constructor <;> ring

/-! ## Section 3: Banach contraction fixed point for each branch `σ ∈ {-1, +1}` -/

lemma hasDerivWithinAt_integral_Iic {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Iic 0))
    (hg_int : IntegrableOn g (Set.Iic 0) volume) {τ : ℝ} (hτ : τ ≤ 0) :
    HasDerivWithinAt (fun t => ∫ s in Set.Iic t, g s) (g τ) (Set.Iic 0) τ := by
  set I0 : ℝ := ∫ s in Set.Iic 0, g s
  let Fext : ℝ → ℝ := fun t => I0 - ∫ s in t..0, extZero g s
  have hc_ext := continuous_extZero hg_cont
  have hFext : HasDerivAt Fext (extZero g τ) τ := by
    have hd := intervalIntegral.integral_hasDerivAt_left
      (hc_ext.intervalIntegrable τ 0)
      hc_ext.stronglyMeasurable.stronglyMeasurableAtFilter
      hc_ext.continuousAt
    simpa [Fext] using (hasDerivAt_const τ I0).fun_sub hd
  have heq : Set.EqOn (fun t => ∫ s in Set.Iic t, g s) Fext (Set.Iic 0) := by
    intro t ht
    have hsplit := integral_Iic_add_intervalIntegral ht hg_int
    have hcongr : ∫ s in t..0, g s = ∫ s in t..0, extZero g s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht] at hs
      simp [extZero, hs.2]
    dsimp [Fext]; linarith
  have hgτ : extZero g τ = g τ := by simp [extZero, hτ]
  rw [hgτ] at hFext
  exact (hFext.hasDerivWithinAt (s := Set.Iic 0)).congr heq (heq hτ)

lemma hasDerivAt_integral_Iic {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Iic 0))
    (hg_int : IntegrableOn g (Set.Iic 0) volume) {τ : ℝ} (hτ : τ < 0) :
    HasDerivAt (fun t => ∫ s in Set.Iic t, g s) (g τ) τ :=
  (hasDerivWithinAt_integral_Iic hg_cont hg_int hτ.le).hasDerivAt (Iic_mem_nhds hτ)

lemma abs_pow_six_sub_le {a b : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 2) :
    |a ^ 6 - b ^ 6| ≤ 192 * |a - b| := by
  have hfac : a ^ 6 - b ^ 6 =
      (a - b) * (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5) := by ring
  rw [hfac, abs_mul]
  have hp : ∀ k : ℕ, k ≤ 5 → |a| ^ k * |b| ^ (5 - k) ≤ 32 := fun k hk => by
    calc |a| ^ k * |b| ^ (5 - k) ≤ 2 ^ k * 2 ^ (5 - k) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha k)
            (pow_le_pow_left₀ (abs_nonneg _) hb (5 - k)) (by positivity) (by positivity)
      _ = 2 ^ (k + (5 - k)) := (pow_add 2 k (5 - k)).symm
      _ = 2 ^ 5 := by rw [Nat.add_sub_cancel' hk]
      _ = 32 := by norm_num
  have hsum : |a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5| ≤ 192 := by
    have h1 : |a ^ 5| ≤ 32 := by simpa [abs_pow] using hp 5 (by omega)
    have h2 : |a ^ 4 * b| ≤ 32 := by simpa [abs_mul, abs_pow] using hp 4 (by omega)
    have h3 : |a ^ 3 * b ^ 2| ≤ 32 := by simpa [abs_mul, abs_pow] using hp 3 (by omega)
    have h4 : |a ^ 2 * b ^ 3| ≤ 32 := by simpa [abs_mul, abs_pow] using hp 2 (by omega)
    have h5 : |a * b ^ 4| ≤ 32 := by simpa [abs_mul, abs_pow] using hp 1 (by omega)
    have h6 : |b ^ 5| ≤ 32 := by simpa [abs_pow] using hp 0 (by omega)
    have htri := abs_add_le (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4) (b ^ 5)
    have htri2 := abs_add_le (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3) (a * b ^ 4)
    have htri3 := abs_add_le (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2) (a ^ 2 * b ^ 3)
    have htri4 := abs_add_le (a ^ 5 + a ^ 4 * b) (a ^ 3 * b ^ 2)
    have htri5 := abs_add_le (a ^ 5) (a ^ 4 * b)
    linarith
  calc |a - b| * |a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5|
      ≤ |a - b| * 192 := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = 192 * |a - b| := mul_comm _ _

lemma abs_inv_pow_seven_sub_le {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    |a⁻¹ ^ 7 - b⁻¹ ^ 7| ≤ 1792 * |a - b| := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hai : |a⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr ha0)]
    exact (inv_le_comm₀ ha0 two_pos).mpr (by linarith)
  have hbi : |b⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr hb0)]
    exact (inv_le_comm₀ hb0 two_pos).mpr (by linarith)
  have hdiff : |a⁻¹ - b⁻¹| ≤ 4 * |a - b| := by
    have heq : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp [ha0.ne', hb0.ne']
    rw [heq, abs_div, abs_sub_comm, abs_of_pos (mul_pos ha0 hb0)]
    have hab : 1 / 4 ≤ a * b := by nlinarith
    rw [div_le_iff₀ (mul_pos ha0 hb0)]
    nlinarith [abs_nonneg (a - b)]
  set x : ℝ := a⁻¹
  set y : ℝ := b⁻¹
  have hfac : x ^ 7 - y ^ 7 =
      (x - y) * (x ^ 6 + x ^ 5 * y + x ^ 4 * y ^ 2 + x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 + x * y ^ 5 + y ^ 6) := by
    ring
  rw [hfac, abs_mul]
  have hterm : ∀ k : ℕ, k ≤ 6 → |x| ^ k * |y| ^ (6 - k) ≤ 64 := fun k hk => by
    calc |x| ^ k * |y| ^ (6 - k) ≤ 2 ^ k * 2 ^ (6 - k) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hai k)
            (pow_le_pow_left₀ (abs_nonneg _) hbi (6 - k)) (by positivity) (by positivity)
      _ = 2 ^ (k + (6 - k)) := (pow_add 2 k (6 - k)).symm
      _ = 2 ^ 6 := by rw [Nat.add_sub_cancel' hk]
      _ = 64 := by norm_num
  have hsum : |x ^ 6 + x ^ 5 * y + x ^ 4 * y ^ 2 + x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 + x * y ^ 5 + y ^ 6| ≤ 448 := by
    have h0 : |y ^ 6| ≤ 64 := by simpa [abs_pow] using hterm 0 (by omega)
    have h1 : |x * y ^ 5| ≤ 64 := by simpa [abs_mul, abs_pow] using hterm 1 (by omega)
    have h2 : |x ^ 2 * y ^ 4| ≤ 64 := by simpa [abs_mul, abs_pow] using hterm 2 (by omega)
    have h3 : |x ^ 3 * y ^ 3| ≤ 64 := by simpa [abs_mul, abs_pow] using hterm 3 (by omega)
    have h4 : |x ^ 4 * y ^ 2| ≤ 64 := by simpa [abs_mul, abs_pow] using hterm 4 (by omega)
    have h5 : |x ^ 5 * y| ≤ 64 := by simpa [abs_mul, abs_pow] using hterm 5 (by omega)
    have h6 : |x ^ 6| ≤ 64 := by simpa [abs_pow] using hterm 6 (by omega)
    have t1 := abs_add_le (x ^ 6 + x ^ 5 * y + x ^ 4 * y ^ 2 + x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 + x * y ^ 5) (y ^ 6)
    have t2 := abs_add_le (x ^ 6 + x ^ 5 * y + x ^ 4 * y ^ 2 + x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4) (x * y ^ 5)
    have t3 := abs_add_le (x ^ 6 + x ^ 5 * y + x ^ 4 * y ^ 2 + x ^ 3 * y ^ 3) (x ^ 2 * y ^ 4)
    have t4 := abs_add_le (x ^ 6 + x ^ 5 * y + x ^ 4 * y ^ 2) (x ^ 3 * y ^ 3)
    have t5 := abs_add_le (x ^ 6 + x ^ 5 * y) (x ^ 4 * y ^ 2)
    have t6 := abs_add_le (x ^ 6) (x ^ 5 * y)
    linarith
  calc |x - y| * |x ^ 6 + x ^ 5 * y + x ^ 4 * y ^ 2 + x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 + x * y ^ 5 + y ^ 6|
      ≤ (4 * |a - b|) * 448 := mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)
    _ = 1792 * |a - b| := by ring

lemma abs_inv_pow_eight_sub_le {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    |a⁻¹ ^ 8 - b⁻¹ ^ 8| ≤ 4096 * |a - b| := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hai : |a⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr ha0)]
    exact (inv_le_comm₀ ha0 two_pos).mpr (by linarith)
  have hbi : |b⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr hb0)]
    exact (inv_le_comm₀ hb0 two_pos).mpr (by linarith)
  have hdiff : |a⁻¹ - b⁻¹| ≤ 4 * |a - b| := by
    have heq : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp [ha0.ne', hb0.ne']
    rw [heq, abs_div, abs_sub_comm, abs_of_pos (mul_pos ha0 hb0)]
    have hab : 1 / 4 ≤ a * b := by nlinarith
    rw [div_le_iff₀ (mul_pos ha0 hb0)]
    nlinarith [abs_nonneg (a - b)]
  set x : ℝ := a⁻¹
  set y : ℝ := b⁻¹
  have hfac : x ^ 8 - y ^ 8 =
      (x - y) * (x ^ 7 + x ^ 6 * y + x ^ 5 * y ^ 2 + x ^ 4 * y ^ 3 +
        x ^ 3 * y ^ 4 + x ^ 2 * y ^ 5 + x * y ^ 6 + y ^ 7) := by ring
  rw [hfac, abs_mul]
  have hterm : ∀ k : ℕ, k ≤ 7 → |x| ^ k * |y| ^ (7 - k) ≤ 128 := fun k hk => by
    calc |x| ^ k * |y| ^ (7 - k) ≤ 2 ^ k * 2 ^ (7 - k) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hai k)
            (pow_le_pow_left₀ (abs_nonneg _) hbi (7 - k)) (by positivity) (by positivity)
      _ = 2 ^ (k + (7 - k)) := (pow_add 2 k (7 - k)).symm
      _ = 2 ^ 7 := by rw [Nat.add_sub_cancel' hk]
      _ = 128 := by norm_num
  have hsum : |x ^ 7 + x ^ 6 * y + x ^ 5 * y ^ 2 + x ^ 4 * y ^ 3 +
      x ^ 3 * y ^ 4 + x ^ 2 * y ^ 5 + x * y ^ 6 + y ^ 7| ≤ 1024 := by
    have h0 : |y ^ 7| ≤ 128 := by simpa [abs_pow] using hterm 0 (by omega)
    have h1 : |x * y ^ 6| ≤ 128 := by simpa [abs_mul, abs_pow] using hterm 1 (by omega)
    have h2 : |x ^ 2 * y ^ 5| ≤ 128 := by simpa [abs_mul, abs_pow] using hterm 2 (by omega)
    have h3 : |x ^ 3 * y ^ 4| ≤ 128 := by simpa [abs_mul, abs_pow] using hterm 3 (by omega)
    have h4 : |x ^ 4 * y ^ 3| ≤ 128 := by simpa [abs_mul, abs_pow] using hterm 4 (by omega)
    have h5 : |x ^ 5 * y ^ 2| ≤ 128 := by simpa [abs_mul, abs_pow] using hterm 5 (by omega)
    have h6 : |x ^ 6 * y| ≤ 128 := by simpa [abs_mul, abs_pow] using hterm 6 (by omega)
    have h7 : |x ^ 7| ≤ 128 := by simpa [abs_pow] using hterm 7 (by omega)
    have t1 := abs_add_le (x ^ 7 + x ^ 6 * y + x ^ 5 * y ^ 2 + x ^ 4 * y ^ 3 + x ^ 3 * y ^ 4 + x ^ 2 * y ^ 5 + x * y ^ 6) (y ^ 7)
    have t2 := abs_add_le (x ^ 7 + x ^ 6 * y + x ^ 5 * y ^ 2 + x ^ 4 * y ^ 3 + x ^ 3 * y ^ 4 + x ^ 2 * y ^ 5) (x * y ^ 6)
    have t3 := abs_add_le (x ^ 7 + x ^ 6 * y + x ^ 5 * y ^ 2 + x ^ 4 * y ^ 3 + x ^ 3 * y ^ 4) (x ^ 2 * y ^ 5)
    have t4 := abs_add_le (x ^ 7 + x ^ 6 * y + x ^ 5 * y ^ 2 + x ^ 4 * y ^ 3) (x ^ 3 * y ^ 4)
    have t5 := abs_add_le (x ^ 7 + x ^ 6 * y + x ^ 5 * y ^ 2) (x ^ 4 * y ^ 3)
    have t6 := abs_add_le (x ^ 7 + x ^ 6 * y) (x ^ 5 * y ^ 2)
    have t7 := abs_add_le (x ^ 7) (x ^ 6 * y)
    linarith
  calc |x - y| * |x ^ 7 + x ^ 6 * y + x ^ 5 * y ^ 2 + x ^ 4 * y ^ 3 +
          x ^ 3 * y ^ 4 + x ^ 2 * y ^ 5 + x * y ^ 6 + y ^ 7|
      ≤ (4 * |a - b|) * 1024 := mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)
    _ = 4096 * |a - b| := by ring

lemma abs_inv_pow_seven_taylor_sub {a h₁ h₂ r : ℝ} (ha : 1 / 2 ≤ a) (hr : 0 ≤ r)
    (h1r : |h₁| ≤ r) (h2r : |h₂| ≤ r) (h1 : 1 / 2 ≤ a + h₁) (h2 : 1 / 2 ≤ a + h₂) :
    |(a⁻¹ ^ 7 - 7 * a⁻¹ ^ 8 * h₁ - (a + h₁)⁻¹ ^ 7) -
     (a⁻¹ ^ 7 - 7 * a⁻¹ ^ 8 * h₂ - (a + h₂)⁻¹ ^ 7)| ≤ 28672 * r * |h₁ - h₂| := by
  let g : ℝ → ℝ := fun h => a⁻¹ ^ 7 - 7 * a⁻¹ ^ 8 * h - (a + h)⁻¹ ^ 7
  let g' : ℝ → ℝ := fun h => 7 * ((a + h)⁻¹ ^ 8 - a⁻¹ ^ 8)
  set lo : ℝ := min h₁ h₂
  set hi : ℝ := max h₁ h₂
  have hmem1 : h₁ ∈ Set.Icc lo hi := ⟨min_le_left _ _, le_max_left _ _⟩
  have hmem2 : h₂ ∈ Set.Icc lo hi := ⟨min_le_right _ _, le_max_right _ _⟩
  have hderiv : ∀ h ∈ Set.Icc lo hi, HasDerivWithinAt g (g' h) (Set.Icc lo hi) h := by
    intro h hh
    have hge : 1 / 2 ≤ a + h := by
      have hlo : min h₁ h₂ ≤ h := hh.1
      rcases le_total h₁ h₂ with hle | hle
      · rw [min_eq_left hle] at hlo; linarith
      · rw [min_eq_right hle] at hlo; linarith
    have hne : a + h ≠ 0 := by linarith
    have hA : HasDerivAt (fun t : ℝ => a⁻¹ ^ 7 - 7 * a⁻¹ ^ 8 * t) (-(7 * a⁻¹ ^ 8)) h :=
      ((hasDerivAt_const h (a⁻¹ ^ 7)).fun_sub ((hasDerivAt_id h).const_mul (7 * a⁻¹ ^ 8))).congr_deriv (by ring)
    have hB1 : HasDerivAt (fun t : ℝ => a + t) 1 h :=
      ((hasDerivAt_const h a).fun_add (hasDerivAt_id h)).congr_deriv (by ring)
    have hBinv : HasDerivAt (fun t : ℝ => (a + t)⁻¹) (-((a + h) ^ 2)⁻¹ * 1) h :=
      (hasDerivAt_inv hne).comp h hB1
    have hB : HasDerivAt (fun t : ℝ => (a + t)⁻¹ ^ 7) (-(7 * (a + h)⁻¹ ^ 8)) h := by
      have hd := (hasDerivAt_pow 7 (a + h)⁻¹).comp h hBinv
      have hfn : ((fun u : ℝ => u ^ 7) ∘ fun t : ℝ => (a + t)⁻¹) = fun t : ℝ => (a + t)⁻¹ ^ 7 := rfl
      rw [hfn] at hd
      exact hd.congr_deriv (by simp only [inv_pow]; field_simp [hne]; ring)
    exact ((hA.fun_sub hB).congr_deriv (by dsimp [g']; ring)).hasDerivWithinAt
  have hbd : ∀ h ∈ Set.Icc lo hi, ‖g' h‖ ≤ 28672 * r := by
    intro h hh
    have hge : 1 / 2 ≤ a + h := by
      have hlo : min h₁ h₂ ≤ h := hh.1
      rcases le_total h₁ h₂ with hle | hle
      · rw [min_eq_left hle] at hlo; linarith
      · rw [min_eq_right hle] at hlo; linarith
    have habs : |h| ≤ r := by
      rw [abs_le]
      have h1a := abs_le.mp h1r
      have h2a := abs_le.mp h2r
      have hlo : -r ≤ lo := le_min h1a.1 h2a.1
      have hhi : hi ≤ r := max_le h1a.2 h2a.2
      exact ⟨le_trans hlo hh.1, le_trans hh.2 hhi⟩
    rw [Real.norm_eq_abs]
    dsimp [g']
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7)]
    have h8 := abs_inv_pow_eight_sub_le hge ha
    have hsub : |(a + h) - a| = |h| := by ring_nf
    rw [hsub] at h8
    nlinarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd (convex_Icc lo hi) hmem2 hmem1
  simpa [g, Real.norm_eq_abs] using hmvt

lemma abs_inv_pow_seven_taylor_zero {a h r : ℝ} (ha : 1 / 2 ≤ a) (hr : 0 ≤ r)
    (hhr : |h| ≤ r) (hah : 1 / 2 ≤ a + h) :
    |a⁻¹ ^ 7 - 7 * a⁻¹ ^ 8 * h - (a + h)⁻¹ ^ 7| ≤ 28672 * r * |h| := by
  have h0 := abs_inv_pow_seven_taylor_sub (h₁ := h) (h₂ := 0) ha hr hhr
    (by simpa using hr) hah (by simpa using ha)
  simpa using h0

/-! ### Fixed-point space and explicit contraction constants -/

abbrev Iic0 : Type := Set.Iic (0 : ℝ)
abbrev BC : Type := BoundedContinuousFunction Iic0 ℝ
abbrev State : Type := BC × BC × BC × ℝ

def lam₀ : ℝ := Real.sqrt (Real.sqrt 2 / κ)

lemma lam₀_pos : 0 < lam₀ := Real.sqrt_pos.mpr (div_pos (Real.sqrt_pos.mpr two_pos) κ_pos)

lemma lam₀_sq : lam₀ ^ 2 = Real.sqrt 2 / κ :=
  Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg 2) κ_pos.le)

def Λ : ℝ := max lam₀ 1

lemma one_le_Λ : 1 ≤ Λ := le_max_right _ _
lemma lam₀_le_Λ : lam₀ ≤ Λ := le_max_left _ _
lemma Λ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one one_le_Λ

def C_P0 : ℝ := 600 * Λ ^ 3
def M₀ : ℝ := 1 + 384 * C_P0 + 16 * Λ
def R₀ : ℝ := 48 * M₀ + 1
def L_P : ℝ := 7000 * Λ ^ 3
def L_f : ℝ := 28672 * R₀ + 512 * L_P + 5376 * C_P0 + 36 * Λ ^ 2
def L_lam : ℝ := (4096 / κ) * (64 * L_P + 1152 * L_f) / (2 * Real.sqrt ((128 * κ)⁻¹))

lemma C_P0_pos : 0 < C_P0 := by unfold C_P0; have := Λ_pos; positivity
lemma M₀_pos : 0 < M₀ := by unfold M₀; have := C_P0_pos; have := Λ_pos; positivity
lemma R₀_pos : 0 < R₀ := by unfold R₀; have := M₀_pos; positivity
lemma L_P_pos : 0 < L_P := by unfold L_P; have := Λ_pos; positivity
lemma L_f_pos : 0 < L_f := by
  unfold L_f; have := R₀_pos; have := L_P_pos; have := C_P0_pos; have := Λ_pos; positivity
lemma L_lam_pos : 0 < L_lam := by
  unfold L_lam; have := κ_pos; have := L_P_pos; have := L_f_pos; positivity

/-- Closed ball in `BC × BC × BC × ℝ` on which the Gauss–Seidel map contracts. -/
def BallSet (δ : ℝ) : Set State :=
  {x | ‖x.1‖ ≤ R₀ * δ ∧ ‖x.2.1‖ ≤ R₀ * δ ∧ ‖x.2.2.1‖ ≤ 2 ∧ |x.2.2.2 - lam₀| ≤ lam₀ / 2}

lemma isClosed_BallSet (δ : ℝ) : IsClosed (BallSet δ) := by
  have h1 : IsClosed {x : State | ‖x.1‖ ≤ R₀ * δ} :=
    isClosed_le (continuous_norm.comp continuous_fst) continuous_const
  have h2 : IsClosed {x : State | ‖x.2.1‖ ≤ R₀ * δ} :=
    isClosed_le (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
  have h3 : IsClosed {x : State | ‖x.2.2.1‖ ≤ 2} :=
    isClosed_le (continuous_norm.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      continuous_const
  have h4 : IsClosed {x : State | |x.2.2.2 - lam₀| ≤ lam₀ / 2} :=
    isClosed_le (continuous_abs.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
      continuous_const)) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

lemma center_mem_BallSet {δ : ℝ} (hδ : 0 ≤ δ) :
    ((0 : BC), (0 : BC), (0 : BC), lam₀) ∈ BallSet δ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mul_nonneg R₀_pos.le hδ]
  · simp [mul_nonneg R₀_pos.le hδ]
  · simp
  · simp; linarith [lam₀_pos]

/-- Extend a `BC` function on `(-∞, 0]` to `ℝ` via `min τ 0`. -/
def bcEval (f : BC) (τ : ℝ) : ℝ := f ⟨min τ 0, min_le_right τ 0⟩

lemma bcEval_eq (f : BC) {τ : ℝ} (hτ : τ ≤ 0) : bcEval f τ = f ⟨τ, hτ⟩ := by
  unfold bcEval; congr 1; ext; exact min_eq_left hτ

lemma continuous_bcEval (f : BC) : Continuous (bcEval f) :=
  f.continuous.comp (Continuous.subtype_mk (continuous_id.min continuous_const) fun _ =>
    Set.mem_Iic.mpr (min_le_right _ _))

lemma abs_bcEval_le (f : BC) (τ : ℝ) : |bcEval f τ| ≤ ‖f‖ :=
  f.norm_coe_le_norm ⟨min τ 0, min_le_right τ 0⟩

lemma abs_bcEval_sub_le (f g : BC) (τ : ℝ) : |bcEval f τ - bcEval g τ| ≤ dist f g := by
  simpa [bcEval, Real.dist_eq] using BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g)
    ⟨min τ 0, min_le_right τ 0⟩

/-- Smallness conditions on `δ > 0` sufficient for self-map and `1/2`-contraction on `BallSet δ`. -/
def SmallDelta (δ : ℝ) : Prop :=
  0 < δ ∧
  δ ≤ 1 ∧
  2 * Λ * δ ≤ 1 / 4 ∧
  R₀ * δ ≤ 1 / 4 ∧
  C_P0 * δ ≤ 1 / 2 ∧
  28672 * R₀ ^ 2 * δ ≤ 1 ∧
  (4096 / (κ * lam₀)) * (64 * C_P0 + 192 * R₀) * δ ≤ lam₀ / 2 ∧
  L_P * δ ≤ 1 / 2 ∧
  48 * L_f * δ ≤ 1 / 2 ∧
  L_lam * δ ≤ 1 / 2

lemma exists_smallDelta : ∃ δ : ℝ, SmallDelta δ := by
  set D : ℝ := max 1 (max (8 * Λ) (max (4 * R₀) (max (2 * C_P0)
    (max (28672 * R₀ ^ 2) (max ((8192 / (κ * lam₀ ^ 2)) * (64 * C_P0 + 192 * R₀))
      (max (2 * L_P) (max (96 * L_f) (2 * L_lam))))))))
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨D⁻¹, inv_pos.mpr hDpos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact inv_le_one_of_one_le₀ (le_max_left _ _)
  · have h : 8 * Λ ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
    rw [mul_inv_le_iff₀ hDpos]; linarith
  · have h : 4 * R₀ ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [mul_inv_le_iff₀ hDpos]; linarith
  · have h : 2 * C_P0 ≤ D := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    rw [mul_inv_le_iff₀ hDpos]; linarith
  · have h : 28672 * R₀ ^ 2 ≤ D := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
    rw [mul_inv_le_iff₀ hDpos]; linarith
  · have h : (8192 / (κ * lam₀ ^ 2)) * (64 * C_P0 + 192 * R₀) ≤ D := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
    rw [mul_inv_le_iff₀ hDpos]
    have hκ : 0 < κ := κ_pos
    have hlam : 0 < lam₀ := lam₀_pos
    have hmul : (4096 / (κ * lam₀)) * (64 * C_P0 + 192 * R₀) =
        ((8192 / (κ * lam₀ ^ 2)) * (64 * C_P0 + 192 * R₀)) * (lam₀ / 2) := by
      field_simp [hκ.ne', hlam.ne']; ring
    rw [hmul]
    have := mul_le_mul_of_nonneg_right h (half_pos hlam).le
    linarith
  · have h : 2 * L_P ≤ D := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))))
    rw [mul_inv_le_iff₀ hDpos]; linarith
  · have h : 96 * L_f ≤ D := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))))
    rw [mul_inv_le_iff₀ hDpos]; linarith
  · have h : 2 * L_lam ≤ D := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))))
    rw [mul_inv_le_iff₀ hDpos]; linarith

lemma SmallDelta.mono {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁) (hle : δ₁ ≤ δ₂) (h2 : SmallDelta δ₂) :
    SmallDelta δ₁ := by
  rcases h2 with ⟨_, h_1, h_2, h_3, h_4, h_5, h_6, h_7, h_8, h_9⟩
  refine ⟨h1, hle.trans h_1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [hle, h_2, Λ_pos]
  · nlinarith only [hle, h_3, R₀_pos]
  · nlinarith only [hle, h_4, C_P0_pos]
  · have hC : 0 ≤ 28672 * R₀ ^ 2 := by positivity
    nlinarith only [hle, h_5, hC]
  · have hC : 0 ≤ (4096 / (κ * lam₀)) * (64 * C_P0 + 192 * R₀) := by
      have := κ_pos; have := lam₀_pos; have := C_P0_pos; have := R₀_pos; positivity
    nlinarith only [hle, h_6, hC]
  · nlinarith only [hle, h_7, L_P_pos]
  · nlinarith only [hle, h_8, L_f_pos]
  · nlinarith only [hle, h_9, L_lam_pos]

lemma exists_smallDelta_vol : ∃ δ : ℝ, SmallDelta δ ∧ 20 * volS * Λ * δ ≤ 1 := by
  obtain ⟨δ₀, hδ₀⟩ := exists_smallDelta
  set δ : ℝ := min δ₀ (20 * volS * Λ)⁻¹
  have hpos : 0 < 20 * volS * Λ := by have := volS_pos; have := Λ_pos; positivity
  refine ⟨δ, SmallDelta.mono (lt_min hδ₀.1 (inv_pos.mpr hpos)) (min_le_left _ _) hδ₀, ?_⟩
  have hle : δ ≤ (20 * volS * Λ)⁻¹ := min_le_right _ _
  calc 20 * volS * Λ * δ ≤ 20 * volS * Λ * (20 * volS * Λ)⁻¹ := mul_le_mul_of_nonneg_left hle hpos.le
    _ = 1 := mul_inv_cancel₀ hpos.ne'

/-! ### Components of the Gauss–Seidel contraction map (parameterized by `α = r₀⁻¹ ∈ [0, 1]`) -/

def rRad (σ δ α lam τ : ℝ) : ℝ := 1 + σ * (α * δ * lam) * Real.exp τ

def ρFunc (p : BC) (τ : ℝ) : ℝ := ρ₀ τ + Real.exp τ * bcEval p τ

def ρ'Func (q : BC) (τ : ℝ) : ℝ := -u₁ τ + Real.exp τ * bcEval q τ

def Qintegrand (σ δ α : ℝ) (x : State) (s : ℝ) : ℝ :=
  rRad σ δ α x.2.2.2 s ^ 2 *
    (1 + (δ * x.2.2.2) ^ 2 * Real.exp s * bcEval x.2.2.1 s -
      δ * x.2.2.2 ^ 3 * Real.exp (3 * s) * ρFunc x.1 s ^ 6) *
    Real.exp s

def Bintegrand (σ δ α : ℝ) (x : State) (s : ℝ) : ℝ :=
  rRad σ δ α x.2.2.2 s ^ 2 *
    ((δ * x.2.2.2) ^ 2 * Real.exp s * bcEval x.2.2.1 s -
      δ * x.2.2.2 ^ 3 * Real.exp (3 * s) * ρFunc x.1 s ^ 6) *
    Real.exp s

def QFunc (σ δ α : ℝ) (x : State) (τ : ℝ) : ℝ :=
  (rRad σ δ α x.2.2.2 τ)⁻¹ ^ 2 * ∫ s in Set.Iic τ, Qintegrand σ δ α x s

def PFunc (σ δ α : ℝ) (x : State) (τ : ℝ) : ℝ :=
  Real.exp (-τ) * QFunc σ δ α x τ

def BFunc (σ δ α : ℝ) (x : State) (τ : ℝ) : ℝ :=
  -σ * (α * δ * x.2.2.2) * Real.exp τ - (2 / 3 : ℝ) * (α * δ * x.2.2.2) ^ 2 * Real.exp (2 * τ) +
    Real.exp (-τ) * ∫ s in Set.Iic τ, Bintegrand σ δ α x s

def fRHS (σ δ α : ℝ) (x : State) (τ : ℝ) : ℝ :=
  ((ρ₀ τ)⁻¹ ^ 7 - 7 * (ρ₀ τ)⁻¹ ^ 8 * (Real.exp τ * bcEval x.1 τ) -
    PFunc σ δ α x τ ^ 2 * (ρFunc x.1 τ)⁻¹ ^ 7) -
  (σ * (α * δ * x.2.2.2) * Real.exp τ / rRad σ δ α x.2.2.2 τ) * (ρFunc x.1 τ + 2 * ρ'Func x.2.1 τ) +
  (δ * x.2.2.2 * Real.exp τ) ^ 2 * ρFunc x.1 τ

lemma state_bounds {σ δ α : ℝ} (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) (hα : 0 ≤ α ∧ α ≤ 1)
    {x : State} (hx : x ∈ BallSet δ) :
    (lam₀ / 2 ≤ x.2.2.2 ∧ x.2.2.2 ≤ 2 * Λ) ∧
    (0 < δ * x.2.2.2 ∧ δ * x.2.2.2 ≤ 1 / 4) ∧
    (∀ τ ≤ 0, 3 / 4 ≤ rRad σ δ α x.2.2.2 τ ∧ rRad σ δ α x.2.2.2 τ ≤ 5 / 4) ∧
    (∀ τ ≤ 0, 1 / 2 ≤ ρFunc x.1 τ ∧ ρFunc x.1 τ ≤ 2) ∧
    (∀ τ ≤ 0, |ρFunc x.1 τ + 2 * ρ'Func x.2.1 τ| ≤ 3) := by
  have hσ_abs : |σ| = 1 := by
    have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    nlinarith [abs_nonneg σ]
  have hlam_lo : lam₀ / 2 ≤ x.2.2.2 := by linarith [(abs_le.mp hx.2.2.2).1]
  have hlam_hi : x.2.2.2 ≤ 2 * Λ := by linarith [(abs_le.mp hx.2.2.2).2, lam₀_le_Λ, Λ_pos]
  have hlam_pos : 0 < x.2.2.2 := lt_of_lt_of_le (half_pos lam₀_pos) hlam_lo
  have hε_pos : 0 < δ * x.2.2.2 := mul_pos hδ.1 hlam_pos
  have hε_le : δ * x.2.2.2 ≤ 1 / 4 := by
    calc δ * x.2.2.2 ≤ δ * (2 * Λ) := mul_le_mul_of_nonneg_left hlam_hi hδ.1.le
      _ = 2 * Λ * δ := by ring
      _ ≤ 1 / 4 := hδ.2.2.1
  refine ⟨⟨hlam_lo, hlam_hi⟩, ⟨hε_pos, hε_le⟩, ?_, ?_, ?_⟩
  · intro τ hτ
    have he : 0 < Real.exp τ ∧ Real.exp τ ≤ 1 := ⟨Real.exp_pos τ, Real.exp_le_one_iff.mpr hτ⟩
    have hprod : |σ * (α * δ * x.2.2.2) * Real.exp τ| ≤ 1 / 4 := by
      have hrew : σ * (α * δ * x.2.2.2) * Real.exp τ = σ * α * (δ * x.2.2.2) * Real.exp τ := by ring
      rw [hrew, abs_mul, abs_mul, abs_mul, hσ_abs, one_mul, abs_of_nonneg hα.1,
        abs_of_pos hε_pos, abs_of_pos he.1]
      have h1 : α * (δ * x.2.2.2) ≤ 1 / 4 := by nlinarith only [hα.1, hα.2, hε_pos, hε_le]
      nlinarith only [h1, hα.1, hε_pos, he.1, he.2]
    have hba := abs_le.mp hprod
    unfold rRad; constructor <;> linarith
  · intro τ hτ
    have hρ := ρ₀_mem_Ico hτ
    have he : 0 < Real.exp τ ∧ Real.exp τ ≤ 1 := ⟨Real.exp_pos τ, Real.exp_le_one_iff.mpr hτ⟩
    have hp : |Real.exp τ * bcEval x.1 τ| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos he.1]
      have h1 : |bcEval x.1 τ| ≤ R₀ * δ := (abs_bcEval_le x.1 τ).trans hx.1
      calc Real.exp τ * |bcEval x.1 τ| ≤ 1 * (R₀ * δ) :=
            mul_le_mul he.2 h1 (abs_nonneg _) zero_le_one
        _ ≤ 1 / 4 := by linarith [hδ.2.2.2.1]
    have hpa := abs_le.mp hp
    unfold ρFunc
    constructor <;> linarith [ρMin_gt, ρMax_lt]
  · intro τ hτ
    have hρ := ρ₀_mem_Ico hτ
    have he : 0 < Real.exp τ ∧ Real.exp τ ≤ 1 := ⟨Real.exp_pos τ, Real.exp_le_one_iff.mpr hτ⟩
    have hp : |Real.exp τ * bcEval x.1 τ| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos he.1]
      calc Real.exp τ * |bcEval x.1 τ| ≤ 1 * (R₀ * δ) :=
            mul_le_mul he.2 ((abs_bcEval_le x.1 τ).trans hx.1) (abs_nonneg _) zero_le_one
        _ ≤ 1 / 4 := by linarith [hδ.2.2.2.1]
    have hq : |Real.exp τ * bcEval x.2.1 τ| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos he.1]
      calc Real.exp τ * |bcEval x.2.1 τ| ≤ 1 * (R₀ * δ) :=
            mul_le_mul he.2 ((abs_bcEval_le x.2.1 τ).trans hx.2.1) (abs_nonneg _) zero_le_one
        _ ≤ 1 / 4 := by linarith [hδ.2.2.2.1]
    have hu1_pos := u₁_pos (lt_of_le_of_lt hτ τMax_pos)
    have hu1_le : u₁ τ ≤ 1 / 2 := by linarith [u₁_le_u₁_zero hτ, ρMin_lt_one]
    have hpa := abs_le.mp hp
    have hqa := abs_le.mp hq
    unfold ρFunc ρ'Func
    rw [abs_le]
    constructor <;> linarith [ρMin_gt, ρMax_lt]

lemma integrableOn_Q_and_B {σ δ α : ℝ} (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) (hα : 0 ≤ α ∧ α ≤ 1)
    {x : State} (hx : x ∈ BallSet δ) {τ : ℝ} (hτ : τ ≤ 0) :
    IntegrableOn (Qintegrand σ δ α x) (Set.Iic τ) volume ∧
    IntegrableOn (Bintegrand σ δ α x) (Set.Iic τ) volume ∧
    ContinuousOn (Qintegrand σ δ α x) (Set.Iic 0) ∧
    ContinuousOn (Bintegrand σ δ α x) (Set.Iic 0) := by
  have hsb := state_bounds hσ hδ hα hx
  have hcρ : ContinuousOn (ρFunc x.1) (Set.Iic 0) :=
    ContinuousOn.add (fun s hs => (continuousAt_ρ₀ (lt_of_le_of_lt hs τMax_pos)).continuousWithinAt)
      (Real.continuous_exp.mul (continuous_bcEval x.1)).continuousOn
  have hcr : Continuous (rRad σ δ α x.2.2.2) :=
    continuous_const.add (continuous_const.mul Real.continuous_exp)
  have hcB_core : ContinuousOn (fun s => (δ * x.2.2.2) ^ 2 * Real.exp s * bcEval x.2.2.1 s -
      δ * x.2.2.2 ^ 3 * Real.exp (3 * s) * ρFunc x.1 s ^ 6) (Set.Iic 0) :=
    ((continuous_const.mul Real.continuous_exp).mul (continuous_bcEval x.2.2.1)).continuousOn.sub
      (((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn).mul
        (hcρ.pow 6))
  have hcB : ContinuousOn (Bintegrand σ δ α x) (Set.Iic 0) :=
    ((hcr.pow 2).continuousOn.mul hcB_core).mul Real.continuous_exp.continuousOn
  have hcQ : ContinuousOn (Qintegrand σ δ α x) (Set.Iic 0) := by
    unfold Qintegrand
    have hc1 : ContinuousOn (fun s => 1 + (δ * x.2.2.2) ^ 2 * Real.exp s * bcEval x.2.2.1 s) (Set.Iic 0) :=
      (continuousOn_const (c := (1 : ℝ))).add
        ((continuous_const.mul Real.continuous_exp).mul (continuous_bcEval x.2.2.1)).continuousOn
    have hc2 : ContinuousOn (fun s => δ * x.2.2.2 ^ 3 * Real.exp (3 * s) * ρFunc x.1 s ^ 6) (Set.Iic 0) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.mul
        (hcρ.pow 6)
    exact ((hcr.pow 2).continuousOn.mul (hc1.sub hc2)).mul Real.continuous_exp.continuousOn
  set CB : ℝ := 2 * (2 * (δ * x.2.2.2) ^ 2 + 64 * δ * x.2.2.2 ^ 3)
  have hintB : IntegrableOn (Bintegrand σ δ α x) (Set.Iic τ) volume := by
    have hdom := ((integrableOn_and_integral_exp_mul_Iic two_pos τ).1).const_mul CB
    refine Integrable.mono' hdom
      ((hcB.mono (Set.Iic_subset_Iic.mpr hτ)).aestronglyMeasurable measurableSet_Iic) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    have hs0 : s ≤ 0 := le_trans hs hτ
    have hr := hsb.2.2.1 s hs0
    have hρ := hsb.2.2.2.1 s hs0
    have hw : |bcEval x.2.2.1 s| ≤ 2 := (abs_bcEval_le x.2.2.1 s).trans hx.2.2.1
    have hr2 : |rRad σ δ α x.2.2.2 s ^ 2| ≤ 2 := by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
    have hρ6 : |ρFunc x.1 s ^ 6| ≤ 64 := by
      rw [abs_of_nonneg (pow_nonneg (by linarith) 6)]
      calc ρFunc x.1 s ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by linarith) hρ.2 6
        _ = 64 := by norm_num
    have he3 : Real.exp (3 * s) ≤ Real.exp s :=
      Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp s * Real.exp s = Real.exp (2 * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hlam0 : 0 < x.2.2.2 := lt_of_lt_of_le (half_pos lam₀_pos) hsb.1.1
    have hcore : |(δ * x.2.2.2) ^ 2 * Real.exp s * bcEval x.2.2.1 s -
        δ * x.2.2.2 ^ 3 * Real.exp (3 * s) * ρFunc x.1 s ^ 6| ≤
        (2 * (δ * x.2.2.2) ^ 2 + 64 * δ * x.2.2.2 ^ 3) * Real.exp s := by
      have h1 : |(δ * x.2.2.2) ^ 2 * Real.exp s * bcEval x.2.2.1 s| ≤ 2 * (δ * x.2.2.2) ^ 2 * Real.exp s := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
        calc (δ * x.2.2.2) ^ 2 * Real.exp s * |bcEval x.2.2.1 s|
            ≤ (δ * x.2.2.2) ^ 2 * Real.exp s * 2 :=
              mul_le_mul_of_nonneg_left hw (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
          _ = 2 * (δ * x.2.2.2) ^ 2 * Real.exp s := by ring
      have h2 : |δ * x.2.2.2 ^ 3 * Real.exp (3 * s) * ρFunc x.1 s ^ 6| ≤ 64 * δ * x.2.2.2 ^ 3 * Real.exp s := by
        rw [abs_mul, abs_mul, abs_of_pos (mul_pos hδ.1 (pow_pos hlam0 3)), abs_of_pos (Real.exp_pos _)]
        have hpos : 0 ≤ δ * x.2.2.2 ^ 3 := (mul_pos hδ.1 (pow_pos hlam0 3)).le
        calc δ * x.2.2.2 ^ 3 * Real.exp (3 * s) * |ρFunc x.1 s ^ 6|
            ≤ δ * x.2.2.2 ^ 3 * Real.exp s * 64 := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left he3 hpos) hρ6 (abs_nonneg _)
                (mul_nonneg hpos (Real.exp_pos _).le)
          _ = 64 * δ * x.2.2.2 ^ 3 * Real.exp s := by ring
      have hsub := abs_sub ((δ * x.2.2.2) ^ 2 * Real.exp s * bcEval x.2.2.1 s)
        (δ * x.2.2.2 ^ 3 * Real.exp (3 * s) * ρFunc x.1 s ^ 6)
      linarith
    rw [Real.norm_eq_abs]
    unfold Bintegrand
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |rRad σ δ α x.2.2.2 s ^ 2| * |(δ * x.2.2.2) ^ 2 * Real.exp s * bcEval x.2.2.1 s -
            δ * x.2.2.2 ^ 3 * Real.exp (3 * s) * ρFunc x.1 s ^ 6| * Real.exp s
        ≤ 2 * ((2 * (δ * x.2.2.2) ^ 2 + 64 * δ * x.2.2.2 ^ 3) * Real.exp s) * Real.exp s := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul hr2 hcore (abs_nonneg _) zero_le_two) (Real.exp_pos _).le
      _ = CB * (Real.exp s * Real.exp s) := by dsimp [CB]; ring
      _ = CB * Real.exp (2 * s) := by rw [he2]
  have hintR : IntegrableOn (fun s => rRad σ δ α x.2.2.2 s ^ 2 * Real.exp s) (Set.Iic τ) volume := by
    have hdom := ((integrableOn_and_integral_exp_mul_Iic one_pos τ).1).const_mul 2
    refine Integrable.mono' hdom
      (((hcr.pow 2).mul Real.continuous_exp).continuousOn.aestronglyMeasurable measurableSet_Iic) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    have hr := hsb.2.2.1 s (le_trans hs hτ)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _), one_mul]
    have hr2 : rRad σ δ α x.2.2.2 s ^ 2 ≤ 2 := by nlinarith only [hr.1, hr.2]
    exact mul_le_mul_of_nonneg_right hr2 (Real.exp_pos _).le
  have hintQ : IntegrableOn (Qintegrand σ δ α x) (Set.Iic τ) volume := by
    have heq : Qintegrand σ δ α x = fun s => rRad σ δ α x.2.2.2 s ^ 2 * Real.exp s + Bintegrand σ δ α x s := by
      ext s; unfold Qintegrand Bintegrand; ring
    rw [heq]
    exact hintR.add hintB
  exact ⟨hintQ, hintB, hcQ, hcB⟩

lemma PFunc_eq_one_add {σ δ α : ℝ} (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) (hα : 0 ≤ α ∧ α ≤ 1)
    {x : State} (hx : x ∈ BallSet δ) {τ : ℝ} (hτ : τ ≤ 0) :
    PFunc σ δ α x τ = 1 + (rRad σ δ α x.2.2.2 τ)⁻¹ ^ 2 * BFunc σ δ α x τ := by
  have hint := integrableOn_Q_and_B hσ hδ hα hx hτ
  have hsb := state_bounds hσ hδ hα hx
  set ε : ℝ := δ * x.2.2.2
  set εr : ℝ := α * δ * x.2.2.2
  have hsplit : Qintegrand σ δ α x = fun s =>
      (Real.exp s + 2 * σ * εr * Real.exp (2 * s) + εr ^ 2 * Real.exp (3 * s)) + Bintegrand σ δ α x s := by
    ext s; unfold Qintegrand Bintegrand rRad
    have h2 : Real.exp s ^ 2 * Real.exp s = Real.exp (3 * s) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h1 : Real.exp s * Real.exp s = Real.exp (2 * s) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (1 + σ * εr * Real.exp s) ^ 2 *
            (1 + ε ^ 2 * Real.exp s * bcEval x.2.2.1 s -
              δ * x.2.2.2 ^ 3 * Real.exp (3 * s) * ρFunc x.1 s ^ 6) * Real.exp s
        = (1 + 2 * σ * εr * Real.exp s + σ ^ 2 * εr ^ 2 * Real.exp s ^ 2) * Real.exp s +
            Bintegrand σ δ α x s := by
            unfold Bintegrand rRad; dsimp [ε, εr]; ring
      _ = Real.exp s + 2 * σ * εr * (Real.exp s * Real.exp s) + εr ^ 2 * (Real.exp s ^ 2 * Real.exp s) +
            Bintegrand σ δ α x s := by rw [hσ]; ring
      _ = (Real.exp s + 2 * σ * εr * Real.exp (2 * s) + εr ^ 2 * Real.exp (3 * s)) +
            Bintegrand σ δ α x s := by
            rw [h1, h2]
  have hi1 := integrableOn_and_integral_exp_mul_Iic (α := 1) one_pos τ
  have hi2 := integrableOn_and_integral_exp_mul_Iic (α := 2) two_pos τ
  have hi3 := integrableOn_and_integral_exp_mul_Iic (α := 3) (by norm_num) τ
  have hint_poly : ∫ s in Set.Iic τ, (Real.exp s + 2 * σ * εr * Real.exp (2 * s) + εr ^ 2 * Real.exp (3 * s)) =
      Real.exp τ + σ * εr * Real.exp (2 * τ) + (1 / 3 : ℝ) * εr ^ 2 * Real.exp (3 * τ) := by
    have h1 : IntegrableOn (fun s => Real.exp s) (Set.Iic τ) volume := by simpa using hi1.1
    have h2 : IntegrableOn (fun s => 2 * σ * εr * Real.exp (2 * s)) (Set.Iic τ) volume := hi2.1.const_mul _
    have h12 : IntegrableOn (fun s => Real.exp s + 2 * σ * εr * Real.exp (2 * s)) (Set.Iic τ) volume := h1.add h2
    have h3 : IntegrableOn (fun s => εr ^ 2 * Real.exp (3 * s)) (Set.Iic τ) volume := hi3.1.const_mul _
    rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul]
    have he1 : ∫ s in Set.Iic τ, Real.exp s = Real.exp τ := by simpa using hi1.2
    rw [he1, hi2.2, hi3.2]
    ring
  have hint_Q : ∫ s in Set.Iic τ, Qintegrand σ δ α x s =
      (Real.exp τ + σ * εr * Real.exp (2 * τ) + (1 / 3 : ℝ) * εr ^ 2 * Real.exp (3 * τ)) +
        ∫ s in Set.Iic τ, Bintegrand σ δ α x s := by
    have h1 : IntegrableOn (fun s => Real.exp s) (Set.Iic τ) volume := by simpa using hi1.1
    have h2 : IntegrableOn (fun s => 2 * σ * εr * Real.exp (2 * s)) (Set.Iic τ) volume := hi2.1.const_mul _
    have h3 : IntegrableOn (fun s => εr ^ 2 * Real.exp (3 * s)) (Set.Iic τ) volume := hi3.1.const_mul _
    have h123 : IntegrableOn (fun s => Real.exp s + 2 * σ * εr * Real.exp (2 * s) + εr ^ 2 * Real.exp (3 * s))
        (Set.Iic τ) volume := (h1.add h2).add h3
    rw [hsplit]
    change ∫ s in Set.Iic τ, ((Real.exp s + 2 * σ * εr * Real.exp (2 * s) + εr ^ 2 * Real.exp (3 * s)) +
      Bintegrand σ δ α x s) = _
    rw [integral_add h123 hint.2.1, hint_poly]
  unfold PFunc QFunc BFunc
  rw [hint_Q]
  have hr_ne : rRad σ δ α x.2.2.2 τ ≠ 0 := by linarith [(hsb.2.2.1 τ hτ).1]
  have hexp0 : Real.exp (-τ) * Real.exp τ = 1 := by rw [← Real.exp_add]; simp
  have hexp1 : Real.exp (-τ) * Real.exp (2 * τ) = Real.exp τ := by rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-τ) * Real.exp (3 * τ) = Real.exp (2 * τ) := by rw [← Real.exp_add]; congr 1; ring
  have hr2 : rRad σ δ α x.2.2.2 τ ^ 2 = 1 + 2 * σ * εr * Real.exp τ + εr ^ 2 * Real.exp (2 * τ) := by
    unfold rRad
    have h2 : Real.exp τ ^ 2 = Real.exp (2 * τ) := by rw [sq, ← Real.exp_add]; congr 1; ring
    calc (1 + σ * εr * Real.exp τ) ^ 2 = 1 + 2 * σ * εr * Real.exp τ + σ ^ 2 * εr ^ 2 * Real.exp τ ^ 2 := by ring
      _ = 1 + 2 * σ * εr * Real.exp τ + εr ^ 2 * Real.exp (2 * τ) := by rw [hσ, h2]; ring
  have hrew : Real.exp (-τ) * ((Real.exp τ + σ * εr * Real.exp (2 * τ) +
        (1 / 3 : ℝ) * εr ^ 2 * Real.exp (3 * τ)) + ∫ s in Set.Iic τ, Bintegrand σ δ α x s) =
      rRad σ δ α x.2.2.2 τ ^ 2 + (-σ * εr * Real.exp τ - (2 / 3 : ℝ) * εr ^ 2 * Real.exp (2 * τ) +
        Real.exp (-τ) * ∫ s in Set.Iic τ, Bintegrand σ δ α x s) := by
    rw [hr2]
    calc Real.exp (-τ) * ((Real.exp τ + σ * εr * Real.exp (2 * τ) +
            (1 / 3 : ℝ) * εr ^ 2 * Real.exp (3 * τ)) + ∫ s in Set.Iic τ, Bintegrand σ δ α x s)
        = (Real.exp (-τ) * Real.exp τ) + σ * εr * (Real.exp (-τ) * Real.exp (2 * τ)) +
            (1 / 3 : ℝ) * εr ^ 2 * (Real.exp (-τ) * Real.exp (3 * τ)) +
            Real.exp (-τ) * ∫ s in Set.Iic τ, Bintegrand σ δ α x s := by ring
      _ = 1 + σ * εr * Real.exp τ + (1 / 3 : ℝ) * εr ^ 2 * Real.exp (2 * τ) +
            Real.exp (-τ) * ∫ s in Set.Iic τ, Bintegrand σ δ α x s := by rw [hexp0, hexp1, hexp2]
      _ = _ := by ring
  calc Real.exp (-τ) * ((rRad σ δ α x.2.2.2 τ)⁻¹ ^ 2 *
          ((Real.exp τ + σ * εr * Real.exp (2 * τ) + (1 / 3 : ℝ) * εr ^ 2 * Real.exp (3 * τ)) +
            ∫ s in Set.Iic τ, Bintegrand σ δ α x s))
      = (rRad σ δ α x.2.2.2 τ)⁻¹ ^ 2 * (Real.exp (-τ) * ((Real.exp τ + σ * εr * Real.exp (2 * τ) +
            (1 / 3 : ℝ) * εr ^ 2 * Real.exp (3 * τ)) + ∫ s in Set.Iic τ, Bintegrand σ δ α x s)) := by ring
    _ = (rRad σ δ α x.2.2.2 τ)⁻¹ ^ 2 * (rRad σ δ α x.2.2.2 τ ^ 2 +
          (-σ * εr * Real.exp τ - (2 / 3 : ℝ) * εr ^ 2 * Real.exp (2 * τ) +
            Real.exp (-τ) * ∫ s in Set.Iic τ, Bintegrand σ δ α x s)) := by rw [hrew]
    _ = 1 + (rRad σ δ α x.2.2.2 τ)⁻¹ ^ 2 * (-σ * εr * Real.exp τ - (2 / 3 : ℝ) * εr ^ 2 * Real.exp (2 * τ) +
          Real.exp (-τ) * ∫ s in Set.Iic τ, Bintegrand σ δ α x s) := by
          rw [mul_add]; congr 1; field_simp [hr_ne]

lemma abs_BFunc_and_PFunc_sub_one {σ δ α : ℝ} (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) (hα : 0 ≤ α ∧ α ≤ 1)
    {x : State} (hx : x ∈ BallSet δ) {τ : ℝ} (hτ : τ ≤ 0) :
    |BFunc σ δ α x τ| ≤ 300 * Λ ^ 3 * δ * Real.exp τ ∧
    |PFunc σ δ α x τ - 1| ≤ C_P0 * δ * Real.exp τ := by
  have hsb := state_bounds hσ hδ hα hx
  have hint := integrableOn_Q_and_B hσ hδ hα hx hτ
  have hσ_abs : |σ| = 1 := by
    have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    nlinarith [abs_nonneg σ]
  have hΛ1 : 1 ≤ Λ := one_le_Λ
  have hΛ_sq : Λ ≤ Λ ^ 2 := by nlinarith [hΛ1]
  have hΛ_cu : Λ ^ 2 ≤ Λ ^ 3 := by nlinarith [hΛ1]
  set ε : ℝ := δ * x.2.2.2
  set εr : ℝ := α * δ * x.2.2.2
  have hεr_nn : 0 ≤ εr := by
    have : εr = α * ε := by dsimp [εr, ε]; ring
    rw [this]; exact mul_nonneg hα.1 hsb.2.1.1.le
  have hεr_le_ε : εr ≤ ε := by
    have : εr = α * ε := by dsimp [εr, ε]; ring
    rw [this]; nlinarith only [hα.2, hsb.2.1.1]
  have hε_le_2Λδ : ε ≤ 2 * Λ * δ := by
    calc δ * x.2.2.2 ≤ δ * (2 * Λ) := mul_le_mul_of_nonneg_left hsb.1.2 hδ.1.le
      _ = 2 * Λ * δ := by ring
  have hterm1 : |-σ * εr * Real.exp τ| ≤ 2 * Λ * δ * Real.exp τ := by
    rw [abs_mul, abs_mul, abs_neg, hσ_abs, one_mul, abs_of_nonneg hεr_nn, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hεr_le_ε.trans hε_le_2Λδ) (Real.exp_pos _).le
  have hterm2 : |(2 / 3 : ℝ) * εr ^ 2 * Real.exp (2 * τ)| ≤ 2 * Λ * δ * Real.exp τ := by
    rw [abs_of_nonneg (by positivity)]
    have he2 : Real.exp (2 * τ) ≤ Real.exp τ := Real.exp_le_exp.mpr (by linarith)
    have hεr_le : εr ≤ 1 / 4 := hεr_le_ε.trans hsb.2.1.2
    have hε2 : εr ^ 2 ≤ εr := by nlinarith only [hεr_nn, hεr_le]
    have h1 : εr ^ 2 ≤ 2 * Λ * δ := hε2.trans (hεr_le_ε.trans hε_le_2Λδ)
    nlinarith only [h1, he2, Real.exp_pos τ, sq_nonneg εr, hεr_nn]
  have hBint : Real.exp (-τ) * |∫ s in Set.Iic τ, Bintegrand σ δ α x s| ≤
      (2 * Λ + 256 * Λ ^ 3) * δ * Real.exp τ := by
    have hmono : |∫ s in Set.Iic τ, Bintegrand σ δ α x s| ≤
        ∫ s in Set.Iic τ, (4 * ε ^ 2 * Real.exp (2 * s) + 1024 * Λ ^ 3 * δ * Real.exp (4 * s)) := by
      have hi2 := (integrableOn_and_integral_exp_mul_Iic (α := 2) two_pos τ).1.const_mul (4 * ε ^ 2)
      have hi4 := (integrableOn_and_integral_exp_mul_Iic (α := 4) (by norm_num) τ).1.const_mul (1024 * Λ ^ 3 * δ)
      calc |∫ s in Set.Iic τ, Bintegrand σ δ α x s|
          = ‖∫ s in Set.Iic τ, Bintegrand σ δ α x s‖ := rfl
        _ ≤ ∫ s in Set.Iic τ, ‖Bintegrand σ δ α x s‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Iic τ, (4 * ε ^ 2 * Real.exp (2 * s) + 1024 * Λ ^ 3 * δ * Real.exp (4 * s)) := by
            refine setIntegral_mono_on hint.2.1.norm (hi2.add hi4) measurableSet_Iic fun s hs => ?_
            have hs0 : s ≤ 0 := le_trans hs hτ
            have hr := hsb.2.2.1 s hs0
            have hρ := hsb.2.2.2.1 s hs0
            have hw : |bcEval x.2.2.1 s| ≤ 2 := (abs_bcEval_le x.2.2.1 s).trans hx.2.2.1
            have hr2 : rRad σ δ α x.2.2.2 s ^ 2 ≤ 2 := by nlinarith
            have hρ6 : ρFunc x.1 s ^ 6 ≤ 64 := by
              calc ρFunc x.1 s ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by linarith) hρ.2 6
                _ = 64 := by norm_num
            have hlam3 : x.2.2.2 ^ 3 ≤ 8 * Λ ^ 3 := by
              calc x.2.2.2 ^ 3 ≤ (2 * Λ) ^ 3 := pow_le_pow_left₀ (by linarith [hsb.1.1, lam₀_pos]) hsb.1.2 3
                _ = 8 * Λ ^ 3 := by ring
            have he2 : Real.exp s * Real.exp s = Real.exp (2 * s) := by rw [← Real.exp_add]; congr 1; ring
            have he4 : Real.exp (3 * s) * Real.exp s = Real.exp (4 * s) := by rw [← Real.exp_add]; congr 1; ring
            rw [Real.norm_eq_abs]; unfold Bintegrand
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
            have hsub := abs_sub (ε ^ 2 * Real.exp s * bcEval x.2.2.1 s)
              (δ * x.2.2.2 ^ 3 * Real.exp (3 * s) * ρFunc x.1 s ^ 6)
            have ha1 : |ε ^ 2 * Real.exp s * bcEval x.2.2.1 s| ≤ 2 * ε ^ 2 * Real.exp s := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
              calc ε ^ 2 * Real.exp s * |bcEval x.2.2.1 s|
                  ≤ ε ^ 2 * Real.exp s * 2 :=
                    mul_le_mul_of_nonneg_left hw (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
                _ = 2 * ε ^ 2 * Real.exp s := by ring
            have ha2 : |δ * x.2.2.2 ^ 3 * Real.exp (3 * s) * ρFunc x.1 s ^ 6| ≤
                512 * Λ ^ 3 * δ * Real.exp (3 * s) := by
              rw [abs_mul, abs_mul, abs_of_pos (mul_pos hδ.1 (pow_pos (by linarith [hsb.1.1, lam₀_pos]) 3)),
                abs_of_pos (Real.exp_pos _), abs_of_nonneg (pow_nonneg (by linarith) 6)]
              have h1 : δ * x.2.2.2 ^ 3 * ρFunc x.1 s ^ 6 ≤ 512 * Λ ^ 3 * δ := by
                have hA : δ * x.2.2.2 ^ 3 ≤ δ * (8 * Λ ^ 3) := mul_le_mul_of_nonneg_left hlam3 hδ.1.le
                have hδΛ : 0 ≤ δ * (8 * Λ ^ 3) := mul_nonneg hδ.1.le (mul_nonneg (by norm_num) (pow_nonneg Λ_pos.le 3))
                have hB : (δ * x.2.2.2 ^ 3) * ρFunc x.1 s ^ 6 ≤ (δ * (8 * Λ ^ 3)) * 64 :=
                  mul_le_mul hA hρ6 (pow_nonneg (by linarith) 6) hδΛ
                linarith
              calc δ * x.2.2.2 ^ 3 * Real.exp (3 * s) * ρFunc x.1 s ^ 6
                  = (δ * x.2.2.2 ^ 3 * ρFunc x.1 s ^ 6) * Real.exp (3 * s) := by ring
                _ ≤ (512 * Λ ^ 3 * δ) * Real.exp (3 * s) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            calc rRad σ δ α x.2.2.2 s ^ 2 * |ε ^ 2 * Real.exp s * bcEval x.2.2.1 s -
                    δ * x.2.2.2 ^ 3 * Real.exp (3 * s) * ρFunc x.1 s ^ 6| * Real.exp s
                ≤ 2 * (2 * ε ^ 2 * Real.exp s + 512 * Λ ^ 3 * δ * Real.exp (3 * s)) * Real.exp s := by
                  refine mul_le_mul_of_nonneg_right (mul_le_mul hr2 (by linarith) (abs_nonneg _) zero_le_two)
                    (Real.exp_pos _).le
              _ = 4 * ε ^ 2 * (Real.exp s * Real.exp s) + 1024 * Λ ^ 3 * δ * (Real.exp (3 * s) * Real.exp s) := by ring
              _ = 4 * ε ^ 2 * Real.exp (2 * s) + 1024 * Λ ^ 3 * δ * Real.exp (4 * s) := by rw [he2, he4]
    have hi2 := integrableOn_and_integral_exp_mul_Iic (α := 2) two_pos τ
    have hi4 := integrableOn_and_integral_exp_mul_Iic (α := 4) (by norm_num) τ
    rw [integral_add (hi2.1.const_mul _) (hi4.1.const_mul _), integral_const_mul, integral_const_mul,
      hi2.2, hi4.2] at hmono
    have he2 : Real.exp (-τ) * Real.exp (2 * τ) = Real.exp τ := by rw [← Real.exp_add]; congr 1; ring
    have he4 : Real.exp (-τ) * Real.exp (4 * τ) = Real.exp (3 * τ) := by rw [← Real.exp_add]; congr 1; ring
    have he3_le : Real.exp (3 * τ) ≤ Real.exp τ := Real.exp_le_exp.mpr (by linarith)
    have hε2 : ε ^ 2 ≤ Λ * δ := by
      have : ε ^ 2 ≤ (1 / 4) * (2 * Λ * δ) := by nlinarith [hsb.2.1.1, hsb.2.1.2, hε_le_2Λδ]
      linarith [hδ.1, Λ_pos]
    calc Real.exp (-τ) * |∫ s in Set.Iic τ, Bintegrand σ δ α x s|
        ≤ Real.exp (-τ) * (4 * ε ^ 2 * (Real.exp (2 * τ) / 2) + 1024 * Λ ^ 3 * δ * (Real.exp (4 * τ) / 4)) :=
          mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
      _ = 2 * ε ^ 2 * (Real.exp (-τ) * Real.exp (2 * τ)) + 256 * Λ ^ 3 * δ * (Real.exp (-τ) * Real.exp (4 * τ)) := by
          ring
      _ = 2 * ε ^ 2 * Real.exp τ + 256 * Λ ^ 3 * δ * Real.exp (3 * τ) := by rw [he2, he4]
      _ ≤ 2 * (Λ * δ) * Real.exp τ + 256 * Λ ^ 3 * δ * Real.exp τ := by
          refine add_le_add (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_left he3_le (by have := Λ_pos; have := hδ.1; positivity))
      _ = (2 * Λ + 256 * Λ ^ 3) * δ * Real.exp τ := by ring
  have hB : |BFunc σ δ α x τ| ≤ 300 * Λ ^ 3 * δ * Real.exp τ := by
    unfold BFunc
    have t1 := abs_add_le (-σ * εr * Real.exp τ - (2 / 3 : ℝ) * εr ^ 2 * Real.exp (2 * τ))
      (Real.exp (-τ) * ∫ s in Set.Iic τ, Bintegrand σ δ α x s)
    have t2 := abs_sub (-σ * εr * Real.exp τ) ((2 / 3 : ℝ) * εr ^ 2 * Real.exp (2 * τ))
    rw [abs_mul, abs_of_pos (Real.exp_pos (-τ))] at t1
    have hΛ_le : 6 * Λ + 256 * Λ ^ 3 ≤ 300 * Λ ^ 3 := by nlinarith [hΛ_sq, hΛ_cu, Λ_pos]
    calc |BFunc σ δ α x τ|
        = |-σ * εr * Real.exp τ - (2 / 3 : ℝ) * εr ^ 2 * Real.exp (2 * τ) +
            Real.exp (-τ) * ∫ s in Set.Iic τ, Bintegrand σ δ α x s| := rfl
      _ ≤ 2 * Λ * δ * Real.exp τ + 2 * Λ * δ * Real.exp τ + (2 * Λ + 256 * Λ ^ 3) * δ * Real.exp τ := by linarith
      _ = (6 * Λ + 256 * Λ ^ 3) * (δ * Real.exp τ) := by ring
      _ ≤ (300 * Λ ^ 3) * (δ * Real.exp τ) :=
          mul_le_mul_of_nonneg_right hΛ_le (mul_nonneg hδ.1.le (Real.exp_pos _).le)
      _ = 300 * Λ ^ 3 * δ * Real.exp τ := by ring
  refine ⟨hB, ?_⟩
  rw [PFunc_eq_one_add hσ hδ hα hx hτ, add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hr_inv : (rRad σ δ α x.2.2.2 τ)⁻¹ ^ 2 ≤ 2 := by
    have h1 : 3 / 4 ≤ rRad σ δ α x.2.2.2 τ := (hsb.2.2.1 τ hτ).1
    have h2 : (rRad σ δ α x.2.2.2 τ)⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ rRad σ δ α x.2.2.2 τ)]
  calc (rRad σ δ α x.2.2.2 τ)⁻¹ ^ 2 * |BFunc σ δ α x τ|
      ≤ 2 * (300 * Λ ^ 3 * δ * Real.exp τ) := mul_le_mul hr_inv hB (abs_nonneg _) zero_le_two
    _ = C_P0 * δ * Real.exp τ := by unfold C_P0; ring

lemma continuousOn_PFunc_and_fRHS {σ δ α : ℝ} (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) (hα : 0 ≤ α ∧ α ≤ 1)
    {x : State} (hx : x ∈ BallSet δ) :
    ContinuousOn (PFunc σ δ α x) (Set.Iic 0) ∧
    ContinuousOn (QFunc σ δ α x) (Set.Iic 0) ∧
    ContinuousOn (fRHS σ δ α x) (Set.Iic 0) := by
  have hsb := state_bounds hσ hδ hα hx
  have hint0 := integrableOn_Q_and_B hσ hδ hα hx le_rfl
  have hc_intQ : ContinuousOn (fun τ => ∫ s in Set.Iic τ, Qintegrand σ δ α x s) (Set.Iic 0) :=
    fun τ hτ => (hasDerivWithinAt_integral_Iic hint0.2.2.1 hint0.1 hτ).continuousWithinAt
  have hcr : Continuous (rRad σ δ α x.2.2.2) :=
    continuous_const.add (continuous_const.mul Real.continuous_exp)
  have hcQ : ContinuousOn (QFunc σ δ α x) (Set.Iic 0) :=
    ((ContinuousOn.inv₀ hcr.continuousOn fun τ hτ => by linarith [(hsb.2.2.1 τ hτ).1]).pow 2).mul hc_intQ
  have hcP : ContinuousOn (PFunc σ δ α x) (Set.Iic 0) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.mul hcQ
  have hcρ₀ : ContinuousOn ρ₀ (Set.Iic 0) :=
    fun τ hτ => (continuousAt_ρ₀ (lt_of_le_of_lt hτ τMax_pos)).continuousWithinAt
  have hcu₁ : ContinuousOn u₁ (Set.Iic 0) :=
    fun τ hτ => (hasDerivAt_u₁ (lt_of_le_of_lt hτ τMax_pos)).continuousAt.continuousWithinAt
  have hcρ : ContinuousOn (ρFunc x.1) (Set.Iic 0) :=
    hcρ₀.add (Real.continuous_exp.mul (continuous_bcEval x.1)).continuousOn
  have hcρ' : ContinuousOn (ρ'Func x.2.1) (Set.Iic 0) :=
    hcu₁.neg.add (Real.continuous_exp.mul (continuous_bcEval x.2.1)).continuousOn
  have hcf : ContinuousOn (fRHS σ δ α x) (Set.Iic 0) := by
    have h1 : ContinuousOn (fun τ => (ρ₀ τ)⁻¹ ^ 7 - 7 * (ρ₀ τ)⁻¹ ^ 8 * (Real.exp τ * bcEval x.1 τ) -
        PFunc σ δ α x τ ^ 2 * (ρFunc x.1 τ)⁻¹ ^ 7) (Set.Iic 0) := by
      have hiρ₀ : ContinuousOn (fun τ => (ρ₀ τ)⁻¹) (Set.Iic 0) :=
        ContinuousOn.inv₀ hcρ₀ fun τ hτ => by linarith [(ρ₀_mem_Ico hτ).1, ρMin_pos]
      have hiρ : ContinuousOn (fun τ => (ρFunc x.1 τ)⁻¹) (Set.Iic 0) :=
        ContinuousOn.inv₀ hcρ fun τ hτ => by linarith [(hsb.2.2.2.1 τ hτ).1]
      exact ((hiρ₀.pow 7).sub ((continuousOn_const.mul (hiρ₀.pow 8)).mul
        (Real.continuous_exp.mul (continuous_bcEval x.1)).continuousOn)).sub ((hcP.pow 2).mul (hiρ.pow 7))
    have h2 : ContinuousOn (fun τ => (σ * (α * δ * x.2.2.2) * Real.exp τ / rRad σ δ α x.2.2.2 τ) *
        (ρFunc x.1 τ + 2 * ρ'Func x.2.1 τ)) (Set.Iic 0) :=
      ((continuous_const.mul Real.continuous_exp).continuousOn.div hcr.continuousOn
        fun τ hτ => by linarith [(hsb.2.2.1 τ hτ).1]).mul (hcρ.add (continuousOn_const.mul hcρ'))
    have h3 : ContinuousOn (fun τ => (δ * x.2.2.2 * Real.exp τ) ^ 2 * ρFunc x.1 τ) (Set.Iic 0) :=
      ((continuous_const.mul Real.continuous_exp).pow 2).continuousOn.mul hcρ
    exact (h1.sub h2).add h3
  exact ⟨hcP, hcQ, hcf⟩

lemma abs_fRHS_le {σ δ α : ℝ} (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) (hα : 0 ≤ α ∧ α ≤ 1)
    {x : State} (hx : x ∈ BallSet δ) {τ : ℝ} (hτ : τ ≤ 0) :
    |fRHS σ δ α x τ| ≤ M₀ * δ * Real.exp τ := by
  have hsb := state_bounds hσ hδ hα hx
  have hP := (abs_BFunc_and_PFunc_sub_one hσ hδ hα hx hτ).2
  have hσ_abs : |σ| = 1 := by
    have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    nlinarith [abs_nonneg σ]
  have he : 0 < Real.exp τ ∧ Real.exp τ ≤ 1 := ⟨Real.exp_pos τ, Real.exp_le_one_iff.mpr hτ⟩
  have hρ₀_ge : 1 / 2 ≤ ρ₀ τ := by linarith [(ρ₀_mem_Ico hτ).1, ρMin_gt]
  have hρ_ge : 1 / 2 ≤ ρFunc x.1 τ := (hsb.2.2.2.1 τ hτ).1
  have hh_le : |Real.exp τ * bcEval x.1 τ| ≤ R₀ * δ * Real.exp τ := by
    rw [abs_mul, abs_of_pos he.1]
    have h1 : |bcEval x.1 τ| ≤ R₀ * δ := (abs_bcEval_le x.1 τ).trans hx.1
    nlinarith
  have hh_le_r : |Real.exp τ * bcEval x.1 τ| ≤ R₀ * δ := by
    calc |Real.exp τ * bcEval x.1 τ| ≤ R₀ * δ * Real.exp τ := hh_le
      _ ≤ R₀ * δ * 1 := mul_le_mul_of_nonneg_left he.2 (mul_nonneg R₀_pos.le hδ.1.le)
      _ = R₀ * δ := mul_one _
  have htay : |(ρ₀ τ)⁻¹ ^ 7 - 7 * (ρ₀ τ)⁻¹ ^ 8 * (Real.exp τ * bcEval x.1 τ) - (ρFunc x.1 τ)⁻¹ ^ 7| ≤
      1 * δ * Real.exp τ := by
    have h1 := abs_inv_pow_seven_taylor_zero hρ₀_ge (mul_nonneg R₀_pos.le hδ.1.le) hh_le_r hρ_ge
    calc |(ρ₀ τ)⁻¹ ^ 7 - 7 * (ρ₀ τ)⁻¹ ^ 8 * (Real.exp τ * bcEval x.1 τ) - (ρFunc x.1 τ)⁻¹ ^ 7|
        ≤ 28672 * (R₀ * δ) * |Real.exp τ * bcEval x.1 τ| := h1
      _ ≤ 28672 * (R₀ * δ) * (R₀ * δ * Real.exp τ) :=
          mul_le_mul_of_nonneg_left hh_le (by have := R₀_pos; have := hδ.1; positivity)
      _ = (28672 * R₀ ^ 2 * δ) * (δ * Real.exp τ) := by ring
      _ ≤ 1 * (δ * Real.exp τ) :=
          mul_le_mul_of_nonneg_right hδ.2.2.2.2.2.1 (by have := hδ.1; positivity)
      _ = 1 * δ * Real.exp τ := by ring
  have hPterm : |(1 - PFunc σ δ α x τ ^ 2) * (ρFunc x.1 τ)⁻¹ ^ 7| ≤ 384 * C_P0 * δ * Real.exp τ := by
    have hP1 : |PFunc σ δ α x τ - 1| ≤ 1 / 2 := by
      calc |PFunc σ δ α x τ - 1| ≤ C_P0 * δ * Real.exp τ := hP
        _ ≤ C_P0 * δ * 1 := mul_le_mul_of_nonneg_left he.2 (by have := C_P0_pos; have := hδ.1; positivity)
        _ ≤ 1 / 2 := by linarith [hδ.2.2.2.2.1]
    have hP_add : |1 + PFunc σ δ α x τ| ≤ 3 := by
      have ha := abs_le.mp hP1
      rw [abs_le]; constructor <;> linarith
    have h1P2 : |1 - PFunc σ δ α x τ ^ 2| ≤ 3 * C_P0 * δ * Real.exp τ := by
      have hfac : 1 - PFunc σ δ α x τ ^ 2 = -(PFunc σ δ α x τ - 1) * (1 + PFunc σ δ α x τ) := by ring
      rw [hfac, abs_mul, abs_neg]
      calc |PFunc σ δ α x τ - 1| * |1 + PFunc σ δ α x τ|
          ≤ (C_P0 * δ * Real.exp τ) * 3 := mul_le_mul hP hP_add (abs_nonneg _)
            (by have := C_P0_pos; have := hδ.1; positivity)
        _ = 3 * C_P0 * δ * Real.exp τ := by ring
    have hinv7 : |(ρFunc x.1 τ)⁻¹ ^ 7| ≤ 128 := by
      have hpos : 0 < ρFunc x.1 τ := by linarith
      rw [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hpos.le) 7)]
      have hinv : (ρFunc x.1 τ)⁻¹ ≤ 2 := (inv_le_comm₀ hpos two_pos).mpr (by linarith)
      calc (ρFunc x.1 τ)⁻¹ ^ 7 ≤ 2 ^ 7 := pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hinv 7
        _ = 128 := by norm_num
    rw [abs_mul]
    calc |1 - PFunc σ δ α x τ ^ 2| * |(ρFunc x.1 τ)⁻¹ ^ 7|
        ≤ (3 * C_P0 * δ * Real.exp τ) * 128 := mul_le_mul h1P2 hinv7 (abs_nonneg _)
          (by have := C_P0_pos; have := hδ.1; positivity)
      _ = 384 * C_P0 * δ * Real.exp τ := by ring
  have hT2 : |(σ * (α * δ * x.2.2.2) * Real.exp τ / rRad σ δ α x.2.2.2 τ) *
      (ρFunc x.1 τ + 2 * ρ'Func x.2.1 τ)| ≤ 12 * Λ * δ * Real.exp τ := by
    have hrew' : σ * (α * δ * x.2.2.2) * Real.exp τ = σ * α * (δ * x.2.2.2) * Real.exp τ := by ring
    rw [hrew', abs_mul, abs_div, abs_mul, abs_mul, abs_mul, hσ_abs, one_mul, abs_of_nonneg hα.1,
      abs_of_pos hsb.2.1.1, abs_of_pos he.1, abs_of_pos (by linarith [(hsb.2.2.1 τ hτ).1])]
    have hfrac : α * (δ * x.2.2.2) * Real.exp τ / rRad σ δ α x.2.2.2 τ ≤ 4 * Λ * δ * Real.exp τ := by
      have h1 : α * (δ * x.2.2.2) ≤ 2 * Λ * δ := by
        have h0 : δ * x.2.2.2 ≤ 2 * Λ * δ := by
          calc δ * x.2.2.2 ≤ δ * (2 * Λ) := mul_le_mul_of_nonneg_left hsb.1.2 hδ.1.le
            _ = 2 * Λ * δ := by ring
        nlinarith only [hα.1, hα.2, hsb.2.1.1, h0]
      rw [div_le_iff₀ (by linarith [(hsb.2.2.1 τ hτ).1])]
      have hr := (hsb.2.2.1 τ hτ).1
      have hΛδ : 0 ≤ Λ * δ := mul_nonneg Λ_pos.le hδ.1.le
      have hA : 2 * Λ * δ ≤ 4 * Λ * δ * rRad σ δ α x.2.2.2 τ := by nlinarith only [hr, hΛδ]
      calc α * (δ * x.2.2.2) * Real.exp τ ≤ (4 * Λ * δ * rRad σ δ α x.2.2.2 τ) * Real.exp τ :=
            mul_le_mul_of_nonneg_right (h1.trans hA) he.1.le
        _ = 4 * Λ * δ * Real.exp τ * rRad σ δ α x.2.2.2 τ := by ring
    calc (α * (δ * x.2.2.2) * Real.exp τ / rRad σ δ α x.2.2.2 τ) * |ρFunc x.1 τ + 2 * ρ'Func x.2.1 τ|
        ≤ (4 * Λ * δ * Real.exp τ) * 3 := mul_le_mul hfrac (hsb.2.2.2.2 τ hτ) (abs_nonneg _)
          (by have := Λ_pos; have := hδ.1; positivity)
      _ = 12 * Λ * δ * Real.exp τ := by ring
  have hT3 : |(δ * x.2.2.2 * Real.exp τ) ^ 2 * ρFunc x.1 τ| ≤ 4 * Λ * δ * Real.exp τ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (by linarith)]
    have h1 : δ * x.2.2.2 * Real.exp τ ≤ 2 * Λ * δ * Real.exp τ := by
      have : δ * x.2.2.2 ≤ 2 * Λ * δ := by
        calc δ * x.2.2.2 ≤ δ * (2 * Λ) := mul_le_mul_of_nonneg_left hsb.1.2 hδ.1.le
          _ = 2 * Λ * δ := by ring
      exact mul_le_mul_of_nonneg_right this he.1.le
    have h2 : δ * x.2.2.2 * Real.exp τ ≤ 1 / 4 := by nlinarith only [hsb.2.1.1, hsb.2.1.2, he.1, he.2]
    have h3 : (δ * x.2.2.2 * Real.exp τ) ^ 2 ≤ 2 * Λ * δ * Real.exp τ := by
      have hpos : 0 < δ * x.2.2.2 * Real.exp τ := mul_pos hsb.2.1.1 he.1
      nlinarith only [h1, h2, hpos]
    have hρ2 : ρFunc x.1 τ ≤ 2 := (hsb.2.2.2.1 τ hτ).2
    nlinarith only [h3, hρ2, hρ_ge, sq_nonneg (δ * x.2.2.2 * Real.exp τ)]
  have hrew : fRHS σ δ α x τ =
      ((ρ₀ τ)⁻¹ ^ 7 - 7 * (ρ₀ τ)⁻¹ ^ 8 * (Real.exp τ * bcEval x.1 τ) - (ρFunc x.1 τ)⁻¹ ^ 7) +
      (1 - PFunc σ δ α x τ ^ 2) * (ρFunc x.1 τ)⁻¹ ^ 7 -
      (σ * (α * δ * x.2.2.2) * Real.exp τ / rRad σ δ α x.2.2.2 τ) * (ρFunc x.1 τ + 2 * ρ'Func x.2.1 τ) +
      (δ * x.2.2.2 * Real.exp τ) ^ 2 * ρFunc x.1 τ := by
    unfold fRHS; ring
  rw [hrew]
  have t1 := abs_add_le (((ρ₀ τ)⁻¹ ^ 7 - 7 * (ρ₀ τ)⁻¹ ^ 8 * (Real.exp τ * bcEval x.1 τ) - (ρFunc x.1 τ)⁻¹ ^ 7) +
      (1 - PFunc σ δ α x τ ^ 2) * (ρFunc x.1 τ)⁻¹ ^ 7 -
      (σ * (α * δ * x.2.2.2) * Real.exp τ / rRad σ δ α x.2.2.2 τ) * (ρFunc x.1 τ + 2 * ρ'Func x.2.1 τ))
      ((δ * x.2.2.2 * Real.exp τ) ^ 2 * ρFunc x.1 τ)
  have t2 := abs_sub (((ρ₀ τ)⁻¹ ^ 7 - 7 * (ρ₀ τ)⁻¹ ^ 8 * (Real.exp τ * bcEval x.1 τ) - (ρFunc x.1 τ)⁻¹ ^ 7) +
      (1 - PFunc σ δ α x τ ^ 2) * (ρFunc x.1 τ)⁻¹ ^ 7)
      ((σ * (α * δ * x.2.2.2) * Real.exp τ / rRad σ δ α x.2.2.2 τ) * (ρFunc x.1 τ + 2 * ρ'Func x.2.1 τ))
  have t3 := abs_add_le ((ρ₀ τ)⁻¹ ^ 7 - 7 * (ρ₀ τ)⁻¹ ^ 8 * (Real.exp τ * bcEval x.1 τ) - (ρFunc x.1 τ)⁻¹ ^ 7)
      ((1 - PFunc σ δ α x τ ^ 2) * (ρFunc x.1 τ)⁻¹ ^ 7)
  unfold M₀; linarith

/-! ### Construction of the Gauss–Seidel map `TmapGS : BallSet δ → BallSet δ` -/

def pNewFn (σ δ α : ℝ) (x : State) (τ : ℝ) : ℝ := Real.exp (-τ) * greenOp (fRHS σ δ α x) τ
def qNewFn (σ δ α : ℝ) (x : State) (τ : ℝ) : ℝ := Real.exp (-τ) * greenOp' (fRHS σ δ α x) τ
def wNewFn (σ δ α : ℝ) (x : State) (τ : ℝ) : ℝ :=
  Real.exp (-τ) * ∫ s in Set.Iic τ, Real.exp (2 * s) * PFunc σ δ α x s
def lamNewVal (σ δ α : ℝ) (x : State) : ℝ :=
  Real.sqrt (PFunc σ δ α x 0 / (κ * (ρMin + pNewFn σ δ α x 0) ^ 6))

lemma pNew_qNew_wNew_bounds {σ δ α : ℝ} (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) (hα : 0 ≤ α ∧ α ≤ 1)
    {x : State} (hx : x ∈ BallSet δ) :
    (ContinuousOn (pNewFn σ δ α x) (Set.Iic 0) ∧ ∀ τ ≤ 0, |pNewFn σ δ α x τ| ≤ R₀ * δ) ∧
    (ContinuousOn (qNewFn σ δ α x) (Set.Iic 0) ∧ ∀ τ ≤ 0, |qNewFn σ δ α x τ| ≤ R₀ * δ) ∧
    (ContinuousOn (wNewFn σ δ α x) (Set.Iic 0) ∧ ∀ τ ≤ 0, |wNewFn σ δ α x τ| ≤ 2) ∧
    |lamNewVal σ δ α x - lam₀| ≤ lam₀ / 2 := by
  have hc := continuousOn_PFunc_and_fRHS hσ hδ hα hx
  have hMnn : 0 ≤ M₀ * δ := mul_nonneg M₀_pos.le hδ.1.le
  have hfg := continuousOn_greenOp hc.2.2 hMnn (fun s hs => abs_fRHS_le hσ hδ hα hx hs)
  have hcp : ContinuousOn (pNewFn σ δ α x) (Set.Iic 0) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.mul hfg.1
  have hcq : ContinuousOn (qNewFn σ δ α x) (Set.Iic 0) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.mul hfg.2
  have hbp : ∀ τ ≤ 0, |pNewFn σ δ α x τ| ≤ R₀ * δ := by
    intro τ hτ
    unfold pNewFn
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := abs_greenOp_le hc.2.2 hMnn (fun s hs => abs_fRHS_le hσ hδ hα hx hs) hτ
    have hexp : Real.exp (-τ) * Real.exp τ = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-τ) * |greenOp (fRHS σ δ α x) τ|
        ≤ Real.exp (-τ) * (3 * (M₀ * δ) * Real.exp τ) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 3 * M₀ * δ * (Real.exp (-τ) * Real.exp τ) := by ring
      _ = 3 * M₀ * δ := by rw [hexp, mul_one]
      _ ≤ R₀ * δ := by unfold R₀; nlinarith [M₀_pos, hδ.1]
  have hbq : ∀ τ ≤ 0, |qNewFn σ δ α x τ| ≤ R₀ * δ := by
    intro τ hτ
    unfold qNewFn
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := abs_greenOp'_le hc.2.2 hMnn (fun s hs => abs_fRHS_le hσ hδ hα hx hs) hτ
    have hexp : Real.exp (-τ) * Real.exp τ = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-τ) * |greenOp' (fRHS σ δ α x) τ|
        ≤ Real.exp (-τ) * (48 * (M₀ * δ) * Real.exp τ) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 48 * M₀ * δ * (Real.exp (-τ) * Real.exp τ) := by ring
      _ = 48 * M₀ * δ := by rw [hexp, mul_one]
      _ ≤ R₀ * δ := by unfold R₀; nlinarith [M₀_pos, hδ.1]
  have hP_bd : ∀ s ≤ 0, |PFunc σ δ α x s| ≤ 2 := fun s hs => by
    have h1 := (abs_BFunc_and_PFunc_sub_one hσ hδ hα hx hs).2
    have h2 : C_P0 * δ * Real.exp s ≤ 1 / 2 := by
      calc C_P0 * δ * Real.exp s ≤ C_P0 * δ * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hs) (by have := C_P0_pos; have := hδ.1; positivity)
        _ ≤ 1 / 2 := by linarith [hδ.2.2.2.2.1]
    have ha := abs_le.mp (h1.trans h2)
    rw [abs_le]; constructor <;> linarith
  have hint_w : IntegrableOn (fun s => Real.exp (2 * s) * PFunc σ δ α x s) (Set.Iic 0) volume := by
    have hdom := (integrableOn_and_integral_exp_mul_Iic two_pos 0).1.const_mul 2
    have hc_int : ContinuousOn (fun s => Real.exp (2 * s) * PFunc σ δ α x s) (Set.Iic 0) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hc.1
    refine Integrable.mono' hdom (hc_int.aestronglyMeasurable measurableSet_Iic) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have := hP_bd s hs
    nlinarith [Real.exp_pos (2 * s)]
  have hcw : ContinuousOn (wNewFn σ δ α x) (Set.Iic 0) := by
    have hc_int : ContinuousOn (fun s => Real.exp (2 * s) * PFunc σ δ α x s) (Set.Iic 0) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hc.1
    exact (Real.continuous_exp.comp continuous_neg).continuousOn.mul
      (fun τ hτ => (hasDerivWithinAt_integral_Iic hc_int hint_w hτ).continuousWithinAt)
  have hbw : ∀ τ ≤ 0, |wNewFn σ δ α x τ| ≤ 2 := by
    intro τ hτ
    unfold wNewFn
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hi2 := integrableOn_and_integral_exp_mul_Iic two_pos τ
    have hmono : |∫ s in Set.Iic τ, Real.exp (2 * s) * PFunc σ δ α x s| ≤
        ∫ s in Set.Iic τ, 2 * Real.exp (2 * s) := by
      calc |∫ s in Set.Iic τ, Real.exp (2 * s) * PFunc σ δ α x s|
          = ‖∫ s in Set.Iic τ, Real.exp (2 * s) * PFunc σ δ α x s‖ := rfl
        _ ≤ ∫ s in Set.Iic τ, ‖Real.exp (2 * s) * PFunc σ δ α x s‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Iic τ, 2 * Real.exp (2 * s) := by
            refine setIntegral_mono_on (hint_w.mono_set (Set.Iic_subset_Iic.mpr hτ)).norm
              (hi2.1.const_mul 2) measurableSet_Iic fun s hs => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have := hP_bd s (le_trans hs hτ)
            nlinarith [Real.exp_pos (2 * s)]
    rw [integral_const_mul, hi2.2] at hmono
    have hexp : Real.exp (-τ) * Real.exp (2 * τ) = Real.exp τ := by rw [← Real.exp_add]; congr 1; ring
    have he1 : Real.exp τ ≤ 1 := Real.exp_le_one_iff.mpr hτ
    calc Real.exp (-τ) * |∫ s in Set.Iic τ, Real.exp (2 * s) * PFunc σ δ α x s|
        ≤ Real.exp (-τ) * (2 * (Real.exp (2 * τ) / 2)) := mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
      _ = Real.exp (-τ) * Real.exp (2 * τ) := by ring
      _ = Real.exp τ := hexp
      _ ≤ 2 := by linarith
  have hblam : |lamNewVal σ δ α x - lam₀| ≤ lam₀ / 2 := by
    have hP0_sub : |PFunc σ δ α x 0 - 1| ≤ C_P0 * δ := by
      simpa using (abs_BFunc_and_PFunc_sub_one hσ hδ hα hx le_rfl).2
    have hP0_ge : 1 / 2 ≤ PFunc σ δ α x 0 := by linarith [(abs_le.mp (hP0_sub.trans hδ.2.2.2.2.1)).1]
    have hp0_le : |pNewFn σ δ α x 0| ≤ R₀ * δ := hbp 0 le_rfl
    have hp0_q : |pNewFn σ δ α x 0| ≤ 1 / 4 := hp0_le.trans hδ.2.2.2.1
    set ρp : ℝ := ρMin + pNewFn σ δ α x 0
    have hρp_ge : 1 / 2 ≤ ρp := by linarith [(abs_le.mp hp0_q).1, ρMin_gt]
    have hρp_le : ρp ≤ 2 := by linarith [(abs_le.mp hp0_q).2, ρMin_lt_one]
    have hρm_ge : 1 / 2 ≤ ρMin := by linarith [ρMin_gt]
    have hρm_le : ρMin ≤ 2 := by linarith [ρMin_lt_one]
    set a : ℝ := PFunc σ δ α x 0 / (κ * ρp ^ 6)
    have ha_nn : 0 ≤ a := by have := κ_pos; positivity
    have hlam_eq : lamNewVal σ δ α x = Real.sqrt a := rfl
    have hlam₀_eq : lam₀ ^ 2 = 1 / (κ * ρMin ^ 6) := by
      rw [lam₀_sq, ρMin_pow_six]
      have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp [κ_pos.ne', hsq]
    have hdiff_a : |a - lam₀ ^ 2| ≤ (4096 / κ) * (64 * C_P0 + 192 * R₀) * δ := by
      rw [hlam₀_eq]
      have hden_pos : 0 < κ * ρp ^ 6 * ρMin ^ 6 := by have := κ_pos; positivity
      have hrew : a - 1 / (κ * ρMin ^ 6) =
          (PFunc σ δ α x 0 * ρMin ^ 6 - ρp ^ 6) / (κ * ρp ^ 6 * ρMin ^ 6) := by
        dsimp [a]; field_simp [κ_pos.ne', (by linarith : ρp ≠ 0), ρMin_pos.ne']
      rw [hrew, abs_div, abs_of_pos hden_pos]
      have hnum : |PFunc σ δ α x 0 * ρMin ^ 6 - ρp ^ 6| ≤ (64 * C_P0 + 192 * R₀) * δ := by
        have hsplit : PFunc σ δ α x 0 * ρMin ^ 6 - ρp ^ 6 =
            (PFunc σ δ α x 0 - 1) * ρMin ^ 6 + (ρMin ^ 6 - ρp ^ 6) := by ring
        rw [hsplit]
        have h1 : |(PFunc σ δ α x 0 - 1) * ρMin ^ 6| ≤ 64 * C_P0 * δ := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg ρMin_pos.le 6)]
          have h6 : ρMin ^ 6 ≤ 64 := by
            calc ρMin ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ ρMin_pos.le hρm_le 6
              _ = 64 := by norm_num
          calc |PFunc σ δ α x 0 - 1| * ρMin ^ 6 ≤ (C_P0 * δ) * 64 :=
                mul_le_mul hP0_sub h6 (pow_nonneg ρMin_pos.le 6) (by have := C_P0_pos; have := hδ.1; positivity)
            _ = 64 * C_P0 * δ := by ring
        have h2 : |ρMin ^ 6 - ρp ^ 6| ≤ 192 * R₀ * δ := by
          have h6 := abs_pow_six_sub_le (a := ρMin) (b := ρp)
            (by rw [abs_of_pos ρMin_pos]; exact hρm_le)
            (by rw [abs_of_pos (by linarith)]; exact hρp_le)
          have hsub : |ρMin - ρp| = |pNewFn σ δ α x 0| := by
            dsimp [ρp]; rw [show ρMin - (ρMin + pNewFn σ δ α x 0) = -pNewFn σ δ α x 0 by ring, abs_neg]
          rw [hsub] at h6
          linarith [h6, hp0_le]
        have := abs_add_le ((PFunc σ δ α x 0 - 1) * ρMin ^ 6) (ρMin ^ 6 - ρp ^ 6)
        linarith
      have hden_ge : κ / 4096 ≤ κ * ρp ^ 6 * ρMin ^ 6 := by
        have h1 : (1 / 64 : ℝ) ≤ ρp ^ 6 := by
          calc (1 / 64 : ℝ) = (1 / 2) ^ 6 := by norm_num
            _ ≤ ρp ^ 6 := pow_le_pow_left₀ (by norm_num) hρp_ge 6
        have h2 : (1 / 64 : ℝ) ≤ ρMin ^ 6 := by
          calc (1 / 64 : ℝ) = (1 / 2) ^ 6 := by norm_num
            _ ≤ ρMin ^ 6 := pow_le_pow_left₀ (by norm_num) hρm_ge 6
        have h3 : (1 / 4096 : ℝ) ≤ ρp ^ 6 * ρMin ^ 6 := by nlinarith
        have := mul_le_mul_of_nonneg_left h3 κ_pos.le
        linarith
      rw [div_le_iff₀ hden_pos]
      have hnn : 0 ≤ (64 * C_P0 + 192 * R₀) * δ := by
        have := C_P0_pos; have := R₀_pos; have := hδ.1; positivity
      have hnn2 : 0 ≤ (4096 / κ) * (64 * C_P0 + 192 * R₀) * δ := by
        have h1 : 0 ≤ 4096 / κ := div_nonneg (by norm_num) κ_pos.le
        rw [mul_assoc]; exact mul_nonneg h1 hnn
      calc |PFunc σ δ α x 0 * ρMin ^ 6 - ρp ^ 6|
          ≤ (64 * C_P0 + 192 * R₀) * δ := hnum
        _ = ((4096 / κ) * (64 * C_P0 + 192 * R₀) * δ) * (κ / 4096) := by field_simp [κ_pos.ne']
        _ ≤ ((4096 / κ) * (64 * C_P0 + 192 * R₀) * δ) * (κ * ρp ^ 6 * ρMin ^ 6) :=
            mul_le_mul_of_nonneg_left hden_ge hnn2
    have hsq_diff : |Real.sqrt a - lam₀| * (Real.sqrt a + lam₀) = |a - lam₀ ^ 2| := by
      rw [← abs_of_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg a) lam₀_pos), ← abs_mul]
      congr 1
      have hsq := Real.sq_sqrt ha_nn
      nlinarith
    have hdiv : |Real.sqrt a - lam₀| ≤ |a - lam₀ ^ 2| / lam₀ := by
      rw [le_div_iff₀ lam₀_pos]
      calc |Real.sqrt a - lam₀| * lam₀ ≤ |Real.sqrt a - lam₀| * (Real.sqrt a + lam₀) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg a]) (abs_nonneg _)
        _ = |a - lam₀ ^ 2| := hsq_diff
    calc |lamNewVal σ δ α x - lam₀| ≤ |a - lam₀ ^ 2| / lam₀ := hdiv
      _ ≤ ((4096 / κ) * (64 * C_P0 + 192 * R₀) * δ) / lam₀ := div_le_div_of_nonneg_right hdiff_a lam₀_pos.le
      _ = (4096 / (κ * lam₀)) * (64 * C_P0 + 192 * R₀) * δ := by ring
      _ ≤ lam₀ / 2 := hδ.2.2.2.2.2.2.1
  exact ⟨⟨hcp, hbp⟩, ⟨hcq, hbq⟩, ⟨hcw, hbw⟩, hblam⟩

def TmapGS (σ δ α : ℝ) (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) (hα : 0 ≤ α ∧ α ≤ 1) (x : BallSet δ) : BallSet δ :=
  have hb := pNew_qNew_wNew_bounds hσ hδ hα x.2
  let pBC : BC := BoundedContinuousFunction.mkOfBound
    ⟨(Set.Iic (0 : ℝ)).restrict (pNewFn σ δ α x.1), hb.1.1.restrict⟩
    (2 * (R₀ * δ)) fun t₁ t₂ => by
      change |pNewFn σ δ α x.1 t₁.1 - pNewFn σ δ α x.1 t₂.1| ≤ 2 * (R₀ * δ)
      have h1 := hb.1.2 t₁.1 t₁.2
      have h2 := hb.1.2 t₂.1 t₂.2
      linarith [abs_sub (pNewFn σ δ α x.1 t₁.1) (pNewFn σ δ α x.1 t₂.1)]
  let qBC : BC := BoundedContinuousFunction.mkOfBound
    ⟨(Set.Iic (0 : ℝ)).restrict (qNewFn σ δ α x.1), hb.2.1.1.restrict⟩
    (2 * (R₀ * δ)) fun t₁ t₂ => by
      change |qNewFn σ δ α x.1 t₁.1 - qNewFn σ δ α x.1 t₂.1| ≤ 2 * (R₀ * δ)
      have h1 := hb.2.1.2 t₁.1 t₁.2
      have h2 := hb.2.1.2 t₂.1 t₂.2
      linarith [abs_sub (qNewFn σ δ α x.1 t₁.1) (qNewFn σ δ α x.1 t₂.1)]
  let wBC : BC := BoundedContinuousFunction.mkOfBound
    ⟨(Set.Iic (0 : ℝ)).restrict (wNewFn σ δ α x.1), hb.2.2.1.1.restrict⟩
    4 fun t₁ t₂ => by
      change |wNewFn σ δ α x.1 t₁.1 - wNewFn σ δ α x.1 t₂.1| ≤ 4
      have h1 := hb.2.2.1.2 t₁.1 t₁.2
      have h2 := hb.2.2.1.2 t₂.1 t₂.2
      linarith [abs_sub (wNewFn σ δ α x.1 t₁.1) (wNewFn σ δ α x.1 t₂.1)]
  ⟨(pBC, qBC, wBC, lamNewVal σ δ α x.1), by
    refine ⟨?_, ?_, ?_, hb.2.2.2⟩
    · exact (BoundedContinuousFunction.norm_le (mul_nonneg R₀_pos.le hδ.1.le)).mpr fun t => hb.1.2 t.1 t.2
    · exact (BoundedContinuousFunction.norm_le (mul_nonneg R₀_pos.le hδ.1.le)).mpr fun t => hb.2.1.2 t.1 t.2
    · exact (BoundedContinuousFunction.norm_le zero_le_two).mpr fun t => hb.2.2.1.2 t.1 t.2⟩

/-! ### Lipschitz estimates for `PFunc`, `wNewFn`, `fRHS`, `pNewFn`, `qNewFn`, `lamNewVal` -/

lemma abs_PFunc_sub_le {σ δ α : ℝ} (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) (hα : 0 ≤ α ∧ α ≤ 1)
    {x₁ x₂ : State} (hx₁ : x₁ ∈ BallSet δ) (hx₂ : x₂ ∈ BallSet δ) {τ : ℝ} (hτ : τ ≤ 0) :
    |PFunc σ δ α x₁ τ - PFunc σ δ α x₂ τ| ≤ L_P * δ * Real.exp τ * dist x₁ x₂ := by
  set d : ℝ := dist x₁ x₂
  have hd_nn : 0 ≤ d := dist_nonneg
  have hdp : ∀ s, |bcEval x₁.1 s - bcEval x₂.1 s| ≤ d := fun s =>
    (abs_bcEval_sub_le x₁.1 x₂.1 s).trans (le_max_left _ _)
  have hdw : ∀ s, |bcEval x₁.2.2.1 s - bcEval x₂.2.2.1 s| ≤ d := fun s =>
    (abs_bcEval_sub_le x₁.2.2.1 x₂.2.2.1 s).trans
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hdlam : |x₁.2.2.2 - x₂.2.2.2| ≤ d := by
    have : dist x₁.2.2.2 x₂.2.2.2 ≤ d :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    simpa [Real.dist_eq] using this
  have hsb₁ := state_bounds hσ hδ hα hx₁
  have hsb₂ := state_bounds hσ hδ hα hx₂
  have hB₁ := (abs_BFunc_and_PFunc_sub_one hσ hδ hα hx₁ hτ).1
  have hint₁ := integrableOn_Q_and_B hσ hδ hα hx₁ hτ
  have hint₂ := integrableOn_Q_and_B hσ hδ hα hx₂ hτ
  have hσ_abs : |σ| = 1 := by
    have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    nlinarith [abs_nonneg σ]
  have hΛ1 : 1 ≤ Λ := one_le_Λ
  have hΛ_sq : Λ ≤ Λ ^ 2 := by nlinarith
  have hΛ_cu : Λ ^ 2 ≤ Λ ^ 3 := by nlinarith
  have hr_sub : ∀ s ≤ 0, |rRad σ δ α x₁.2.2.2 s - rRad σ δ α x₂.2.2.2 s| ≤ δ * Real.exp s * d := by
    intro s _
    unfold rRad
    have heq : (1 + σ * (α * δ * x₁.2.2.2) * Real.exp s) - (1 + σ * (α * δ * x₂.2.2.2) * Real.exp s) =
        σ * α * δ * Real.exp s * (x₁.2.2.2 - x₂.2.2.2) := by ring
    rw [heq, abs_mul, abs_mul, abs_mul, abs_mul, hσ_abs, one_mul, abs_of_nonneg hα.1,
      abs_of_pos hδ.1, abs_of_pos (Real.exp_pos _)]
    have h1 : α * δ * Real.exp s * |x₁.2.2.2 - x₂.2.2.2| ≤ 1 * δ * Real.exp s * d := by
      have hαδ : α * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hα.2 hδ.1.le
      have h2 := mul_le_mul_of_nonneg_right hαδ (Real.exp_pos s).le
      exact mul_le_mul h2 hdlam (abs_nonneg _) (mul_nonneg (mul_nonneg zero_le_one hδ.1.le) (Real.exp_pos s).le)
    linarith
  have hr2_sub : ∀ s ≤ 0, |rRad σ δ α x₁.2.2.2 s ^ 2 - rRad σ δ α x₂.2.2.2 s ^ 2| ≤ 3 * δ * Real.exp s * d := by
    intro s hs
    have hfac : rRad σ δ α x₁.2.2.2 s ^ 2 - rRad σ δ α x₂.2.2.2 s ^ 2 =
        (rRad σ δ α x₁.2.2.2 s + rRad σ δ α x₂.2.2.2 s) * (rRad σ δ α x₁.2.2.2 s - rRad σ δ α x₂.2.2.2 s) := by ring
    rw [hfac, abs_mul]
    have hsum : |rRad σ δ α x₁.2.2.2 s + rRad σ δ α x₂.2.2.2 s| ≤ 3 := by
      have h1 := hsb₁.2.2.1 s hs; have h2 := hsb₂.2.2.1 s hs
      rw [abs_of_pos (by linarith)]; linarith
    calc |rRad σ δ α x₁.2.2.2 s + rRad σ δ α x₂.2.2.2 s| * |rRad σ δ α x₁.2.2.2 s - rRad σ δ α x₂.2.2.2 s|
        ≤ 3 * (δ * Real.exp s * d) := mul_le_mul hsum (hr_sub s hs) (abs_nonneg _) (by norm_num)
      _ = 3 * δ * Real.exp s * d := by ring
  have hinv_sub : |(rRad σ δ α x₁.2.2.2 τ)⁻¹ ^ 2 - (rRad σ δ α x₂.2.2.2 τ)⁻¹ ^ 2| ≤ 12 * δ * Real.exp τ * d := by
    have hr1 := hsb₁.2.2.1 τ hτ; have hr2 := hsb₂.2.2.1 τ hτ
    have hpos : 0 < rRad σ δ α x₁.2.2.2 τ ^ 2 * rRad σ δ α x₂.2.2.2 τ ^ 2 :=
      mul_pos (sq_pos_of_pos (by linarith [hr1.1])) (sq_pos_of_pos (by linarith [hr2.1]))
    have heq : (rRad σ δ α x₁.2.2.2 τ)⁻¹ ^ 2 - (rRad σ δ α x₂.2.2.2 τ)⁻¹ ^ 2 =
        (rRad σ δ α x₂.2.2.2 τ ^ 2 - rRad σ δ α x₁.2.2.2 τ ^ 2) /
          (rRad σ δ α x₁.2.2.2 τ ^ 2 * rRad σ δ α x₂.2.2.2 τ ^ 2) := by
      field_simp [(by linarith [hr1.1] : rRad σ δ α x₁.2.2.2 τ ≠ 0), (by linarith [hr2.1] : rRad σ δ α x₂.2.2.2 τ ≠ 0)]
    rw [heq, abs_div, abs_sub_comm, abs_of_pos hpos, div_le_iff₀ hpos]
    have h1s : 1 / 2 ≤ rRad σ δ α x₁.2.2.2 τ ^ 2 := by nlinarith only [hr1.1]
    have h2s : 1 / 2 ≤ rRad σ δ α x₂.2.2.2 τ ^ 2 := by nlinarith only [hr2.1]
    have hden : 1 / 4 ≤ rRad σ δ α x₁.2.2.2 τ ^ 2 * rRad σ δ α x₂.2.2.2 τ ^ 2 := by nlinarith only [h1s, h2s]
    have h2 := hr2_sub τ hτ
    have hnn : 0 ≤ δ * Real.exp τ * d := mul_nonneg (mul_nonneg hδ.1.le (Real.exp_pos _).le) hd_nn
    calc |rRad σ δ α x₁.2.2.2 τ ^ 2 - rRad σ δ α x₂.2.2.2 τ ^ 2|
        ≤ 3 * δ * Real.exp τ * d := h2
      _ = (12 * δ * Real.exp τ * d) * (1 / 4) := by ring
      _ ≤ (12 * δ * Real.exp τ * d) * (rRad σ δ α x₁.2.2.2 τ ^ 2 * rRad σ δ α x₂.2.2.2 τ ^ 2) :=
          mul_le_mul_of_nonneg_left hden (by linarith)
  -- Bound |BFunc x₁ τ - BFunc x₂ τ|
  have hBint_sub : Real.exp (-τ) * |∫ s in Set.Iic τ, (Bintegrand σ δ α x₁ s - Bintegrand σ δ α x₂ s)| ≤
      (24 * Λ ^ 2 + 1536 * Λ ^ 3) * δ * Real.exp τ * d := by
    have hi2 := integrableOn_and_integral_exp_mul_Iic (α := 2) two_pos τ
    have hi4 := integrableOn_and_integral_exp_mul_Iic (α := 4) (by norm_num) τ
    have hmono : |∫ s in Set.Iic τ, (Bintegrand σ δ α x₁ s - Bintegrand σ δ α x₂ s)| ≤
        ∫ s in Set.Iic τ, (48 * Λ ^ 2 * δ * d * Real.exp (2 * s) + 6144 * Λ ^ 3 * δ * d * Real.exp (4 * s)) := by
      calc |∫ s in Set.Iic τ, (Bintegrand σ δ α x₁ s - Bintegrand σ δ α x₂ s)|
          = ‖∫ s in Set.Iic τ, (Bintegrand σ δ α x₁ s - Bintegrand σ δ α x₂ s)‖ := rfl
        _ ≤ ∫ s in Set.Iic τ, ‖Bintegrand σ δ α x₁ s - Bintegrand σ δ α x₂ s‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Iic τ, (48 * Λ ^ 2 * δ * d * Real.exp (2 * s) + 6144 * Λ ^ 3 * δ * d * Real.exp (4 * s)) := by
            refine setIntegral_mono_on (hint₁.2.1.sub hint₂.2.1).norm
              ((hi2.1.const_mul _).add (hi4.1.const_mul _)) measurableSet_Iic fun s hs => ?_
            have hs0 : s ≤ 0 := le_trans hs hτ
            have he1 : Real.exp s ≤ 1 := Real.exp_le_one_iff.mpr hs0
            have hr1 := hsb₁.2.2.1 s hs0; have hr2 := hsb₂.2.2.1 s hs0
            have hρ1 := hsb₁.2.2.2.1 s hs0; have hρ2 := hsb₂.2.2.2.1 s hs0
            have hr2_1 : rRad σ δ α x₁.2.2.2 s ^ 2 ≤ 2 := by nlinarith only [hr1.1, hr1.2]
            have hr2_2 : rRad σ δ α x₂.2.2.2 s ^ 2 ≤ 2 := by nlinarith only [hr2.1, hr2.2]
            have hr2_d : |rRad σ δ α x₁.2.2.2 s ^ 2 - rRad σ δ α x₂.2.2.2 s ^ 2| ≤ 3 * d := by
              calc |rRad σ δ α x₁.2.2.2 s ^ 2 - rRad σ δ α x₂.2.2.2 s ^ 2|
                  ≤ 3 * δ * Real.exp s * d := hr2_sub s hs0
                _ ≤ 3 * 1 * 1 * d := by
                    have h1 : δ * Real.exp s ≤ 1 := by
                      calc δ * Real.exp s ≤ 1 * 1 := mul_le_mul hδ.2.1 he1 (Real.exp_pos _).le zero_le_one
                        _ = 1 := one_mul 1
                    nlinarith only [h1, hd_nn]
                _ = 3 * d := by ring
            have hlam1_pos : 0 < x₁.2.2.2 := lt_of_lt_of_le (half_pos lam₀_pos) hsb₁.1.1
            have hlam2_pos : 0 < x₂.2.2.2 := lt_of_lt_of_le (half_pos lam₀_pos) hsb₂.1.1
            have hlam1_sq : x₁.2.2.2 ^ 2 ≤ 4 * Λ ^ 2 := by nlinarith only [hlam1_pos, hsb₁.1.2]
            have hlam2_sq : x₂.2.2.2 ^ 2 ≤ 4 * Λ ^ 2 := by nlinarith only [hlam2_pos, hsb₂.1.2]
            have hlam_sq_d : |x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2| ≤ 4 * Λ * d := by
              rw [show x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2 = (x₁.2.2.2 + x₂.2.2.2) * (x₁.2.2.2 - x₂.2.2.2) by ring,
                abs_mul, abs_of_pos (by linarith)]
              exact mul_le_mul (by linarith [hsb₁.1.2, hsb₂.1.2]) hdlam (abs_nonneg _) (by positivity)
            have hlam1_cu : x₁.2.2.2 ^ 3 ≤ 8 * Λ ^ 3 := by
              calc x₁.2.2.2 ^ 3 ≤ (2 * Λ) ^ 3 := pow_le_pow_left₀ hlam1_pos.le hsb₁.1.2 3
                _ = 8 * Λ ^ 3 := by ring
            have hlam2_cu : x₂.2.2.2 ^ 3 ≤ 8 * Λ ^ 3 := by
              calc x₂.2.2.2 ^ 3 ≤ (2 * Λ) ^ 3 := pow_le_pow_left₀ hlam2_pos.le hsb₂.1.2 3
                _ = 8 * Λ ^ 3 := by ring
            have hlam_cu_d : |x₁.2.2.2 ^ 3 - x₂.2.2.2 ^ 3| ≤ 12 * Λ ^ 2 * d := by
              rw [show x₁.2.2.2 ^ 3 - x₂.2.2.2 ^ 3 =
                (x₁.2.2.2 - x₂.2.2.2) * (x₁.2.2.2 ^ 2 + x₁.2.2.2 * x₂.2.2.2 + x₂.2.2.2 ^ 2) by ring,
                abs_mul, abs_of_pos (a := x₁.2.2.2 ^ 2 + x₁.2.2.2 * x₂.2.2.2 + x₂.2.2.2 ^ 2) (by positivity)]
              have hq : x₁.2.2.2 ^ 2 + x₁.2.2.2 * x₂.2.2.2 + x₂.2.2.2 ^ 2 ≤ 12 * Λ ^ 2 := by
                nlinarith only [hlam1_pos, hlam2_pos, hsb₁.1.2, hsb₂.1.2]
              calc |x₁.2.2.2 - x₂.2.2.2| * (x₁.2.2.2 ^ 2 + x₁.2.2.2 * x₂.2.2.2 + x₂.2.2.2 ^ 2)
                  ≤ d * (12 * Λ ^ 2) := mul_le_mul hdlam hq (by positivity) hd_nn
                _ = 12 * Λ ^ 2 * d := by ring
            have hw1 : |bcEval x₁.2.2.1 s| ≤ 2 := (abs_bcEval_le x₁.2.2.1 s).trans hx₁.2.2.1
            have hρ1_6 : ρFunc x₁.1 s ^ 6 ≤ 64 := by
              calc ρFunc x₁.1 s ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by linarith) hρ1.2 6
                _ = 64 := by norm_num
            have hρ6_d : |ρFunc x₁.1 s ^ 6 - ρFunc x₂.1 s ^ 6| ≤ 192 * d := by
              have h6 := abs_pow_six_sub_le (a := ρFunc x₁.1 s) (b := ρFunc x₂.1 s)
                (by rw [abs_of_pos (by linarith)]; exact hρ1.2)
                (by rw [abs_of_pos (by linarith)]; exact hρ2.2)
              have hρd : |ρFunc x₁.1 s - ρFunc x₂.1 s| ≤ d := by
                unfold ρFunc
                rw [show ρ₀ s + Real.exp s * bcEval x₁.1 s - (ρ₀ s + Real.exp s * bcEval x₂.1 s) =
                  Real.exp s * (bcEval x₁.1 s - bcEval x₂.1 s) by ring, abs_mul, abs_of_pos (Real.exp_pos _)]
                calc Real.exp s * |bcEval x₁.1 s - bcEval x₂.1 s| ≤ 1 * d :=
                      mul_le_mul he1 (hdp s) (abs_nonneg _) zero_le_one
                  _ = d := one_mul d
              linarith
            -- Bound the two parts of Bintegrand x₁ - Bintegrand x₂
            have hpartA : |rRad σ δ α x₁.2.2.2 s ^ 2 * x₁.2.2.2 ^ 2 * bcEval x₁.2.2.1 s -
                rRad σ δ α x₂.2.2.2 s ^ 2 * x₂.2.2.2 ^ 2 * bcEval x₂.2.2.1 s| ≤ 48 * Λ ^ 2 * d := by
              set r1 := rRad σ δ α x₁.2.2.2 s ^ 2
              set r2 := rRad σ δ α x₂.2.2.2 s ^ 2
              have hsp : r1 * x₁.2.2.2 ^ 2 * bcEval x₁.2.2.1 s - r2 * x₂.2.2.2 ^ 2 * bcEval x₂.2.2.1 s =
                  (r1 - r2) * (x₁.2.2.2 ^ 2 * bcEval x₁.2.2.1 s) +
                  r2 * (x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2) * bcEval x₁.2.2.1 s +
                  r2 * x₂.2.2.2 ^ 2 * (bcEval x₁.2.2.1 s - bcEval x₂.2.2.1 s) := by ring
              rw [hsp]
              have ha1 : |(r1 - r2) * (x₁.2.2.2 ^ 2 * bcEval x₁.2.2.1 s)| ≤ 24 * Λ ^ 2 * d := by
                rw [abs_mul, abs_mul, abs_of_nonneg (a := x₁.2.2.2 ^ 2) (sq_nonneg _)]
                have hinner : x₁.2.2.2 ^ 2 * |bcEval x₁.2.2.1 s| ≤ 8 * Λ ^ 2 := by
                  calc x₁.2.2.2 ^ 2 * |bcEval x₁.2.2.1 s| ≤ (4 * Λ ^ 2) * 2 :=
                        mul_le_mul hlam1_sq hw1 (abs_nonneg _) (by positivity)
                    _ = 8 * Λ ^ 2 := by ring
                calc |r1 - r2| * (x₁.2.2.2 ^ 2 * |bcEval x₁.2.2.1 s|) ≤ (3 * d) * (8 * Λ ^ 2) :=
                      mul_le_mul hr2_d hinner (by positivity) (by positivity)
                  _ = 24 * Λ ^ 2 * d := by ring
              have ha2 : |r2 * (x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2) * bcEval x₁.2.2.1 s| ≤ 16 * Λ ^ 2 * d := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
                have h1 : r2 * |x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2| ≤ 2 * (4 * Λ * d) :=
                  mul_le_mul hr2_2 hlam_sq_d (abs_nonneg _) zero_le_two
                have h2 : r2 * |x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2| * |bcEval x₁.2.2.1 s| ≤ (8 * Λ * d) * 2 :=
                  mul_le_mul (by linarith) hw1 (abs_nonneg _) (by have := Λ_pos; positivity)
                have h3 : 16 * Λ * d ≤ 16 * Λ ^ 2 * d := by nlinarith only [hΛ_sq, hd_nn]
                linarith
              have ha3 : |r2 * x₂.2.2.2 ^ 2 * (bcEval x₁.2.2.1 s - bcEval x₂.2.2.1 s)| ≤ 8 * Λ ^ 2 * d := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
                have h1 : r2 * x₂.2.2.2 ^ 2 ≤ 8 * Λ ^ 2 := by
                  calc r2 * x₂.2.2.2 ^ 2 ≤ 2 * (4 * Λ ^ 2) :=
                        mul_le_mul hr2_2 hlam2_sq (sq_nonneg _) zero_le_two
                    _ = 8 * Λ ^ 2 := by ring
                exact mul_le_mul h1 (hdw s) (abs_nonneg _) (by positivity)
              have t1 := abs_add_le ((r1 - r2) * (x₁.2.2.2 ^ 2 * bcEval x₁.2.2.1 s) +
                r2 * (x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2) * bcEval x₁.2.2.1 s)
                (r2 * x₂.2.2.2 ^ 2 * (bcEval x₁.2.2.1 s - bcEval x₂.2.2.1 s))
              have t2 := abs_add_le ((r1 - r2) * (x₁.2.2.2 ^ 2 * bcEval x₁.2.2.1 s))
                (r2 * (x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2) * bcEval x₁.2.2.1 s)
              linarith
            have hpartB : |rRad σ δ α x₁.2.2.2 s ^ 2 * x₁.2.2.2 ^ 3 * ρFunc x₁.1 s ^ 6 -
                rRad σ δ α x₂.2.2.2 s ^ 2 * x₂.2.2.2 ^ 3 * ρFunc x₂.1 s ^ 6| ≤ 6144 * Λ ^ 3 * d := by
              set r1 := rRad σ δ α x₁.2.2.2 s ^ 2
              set r2 := rRad σ δ α x₂.2.2.2 s ^ 2
              have hsp : r1 * x₁.2.2.2 ^ 3 * ρFunc x₁.1 s ^ 6 - r2 * x₂.2.2.2 ^ 3 * ρFunc x₂.1 s ^ 6 =
                  (r1 - r2) * (x₁.2.2.2 ^ 3 * ρFunc x₁.1 s ^ 6) +
                  r2 * (x₁.2.2.2 ^ 3 - x₂.2.2.2 ^ 3) * ρFunc x₁.1 s ^ 6 +
                  r2 * x₂.2.2.2 ^ 3 * (ρFunc x₁.1 s ^ 6 - ρFunc x₂.1 s ^ 6) := by ring
              rw [hsp]
              have hb1 : |(r1 - r2) * (x₁.2.2.2 ^ 3 * ρFunc x₁.1 s ^ 6)| ≤ 1536 * Λ ^ 3 * d := by
                rw [abs_mul, abs_mul, abs_of_pos (a := x₁.2.2.2 ^ 3) (pow_pos hlam1_pos 3),
                  abs_of_nonneg (a := ρFunc x₁.1 s ^ 6) (pow_nonneg (by linarith) 6)]
                have hinner : x₁.2.2.2 ^ 3 * ρFunc x₁.1 s ^ 6 ≤ 512 * Λ ^ 3 := by
                  calc x₁.2.2.2 ^ 3 * ρFunc x₁.1 s ^ 6 ≤ (8 * Λ ^ 3) * 64 :=
                        mul_le_mul hlam1_cu hρ1_6 (pow_nonneg (by linarith) 6) (by have := Λ_pos; positivity)
                    _ = 512 * Λ ^ 3 := by ring
                calc |r1 - r2| * (x₁.2.2.2 ^ 3 * ρFunc x₁.1 s ^ 6) ≤ (3 * d) * (512 * Λ ^ 3) :=
                      mul_le_mul hr2_d hinner (by positivity) (by positivity)
                  _ = 1536 * Λ ^ 3 * d := by ring
              have hb2 : |r2 * (x₁.2.2.2 ^ 3 - x₂.2.2.2 ^ 3) * ρFunc x₁.1 s ^ 6| ≤ 1536 * Λ ^ 3 * d := by
                rw [abs_mul, abs_mul, abs_of_nonneg (a := r2) (sq_nonneg _),
                  abs_of_nonneg (a := ρFunc x₁.1 s ^ 6) (pow_nonneg (by linarith) 6)]
                have h1 : r2 * |x₁.2.2.2 ^ 3 - x₂.2.2.2 ^ 3| ≤ 24 * Λ ^ 2 * d := by
                  have := mul_le_mul hr2_2 hlam_cu_d (abs_nonneg _) zero_le_two; linarith
                have h2 : r2 * |x₁.2.2.2 ^ 3 - x₂.2.2.2 ^ 3| * ρFunc x₁.1 s ^ 6 ≤ (24 * Λ ^ 2 * d) * 64 :=
                  mul_le_mul h1 hρ1_6 (pow_nonneg (by linarith) 6) (by positivity)
                have h3 : 1536 * Λ ^ 2 * d ≤ 1536 * Λ ^ 3 * d := by nlinarith only [hΛ_cu, hd_nn]
                linarith
              have hb3 : |r2 * x₂.2.2.2 ^ 3 * (ρFunc x₁.1 s ^ 6 - ρFunc x₂.1 s ^ 6)| ≤ 3072 * Λ ^ 3 * d := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (pow_pos hlam2_pos 3)]
                have h1 : r2 * x₂.2.2.2 ^ 3 ≤ 16 * Λ ^ 3 := by
                  calc r2 * x₂.2.2.2 ^ 3 ≤ 2 * (8 * Λ ^ 3) :=
                        mul_le_mul hr2_2 hlam2_cu (pow_nonneg hlam2_pos.le 3) zero_le_two
                    _ = 16 * Λ ^ 3 := by ring
                calc r2 * x₂.2.2.2 ^ 3 * |ρFunc x₁.1 s ^ 6 - ρFunc x₂.1 s ^ 6|
                    ≤ (16 * Λ ^ 3) * (192 * d) := mul_le_mul h1 hρ6_d (abs_nonneg _) (by have := Λ_pos; positivity)
                  _ = 3072 * Λ ^ 3 * d := by ring
              have t1 := abs_add_le ((r1 - r2) * (x₁.2.2.2 ^ 3 * ρFunc x₁.1 s ^ 6) +
                r2 * (x₁.2.2.2 ^ 3 - x₂.2.2.2 ^ 3) * ρFunc x₁.1 s ^ 6)
                (r2 * x₂.2.2.2 ^ 3 * (ρFunc x₁.1 s ^ 6 - ρFunc x₂.1 s ^ 6))
              have t2 := abs_add_le ((r1 - r2) * (x₁.2.2.2 ^ 3 * ρFunc x₁.1 s ^ 6))
                (r2 * (x₁.2.2.2 ^ 3 - x₂.2.2.2 ^ 3) * ρFunc x₁.1 s ^ 6)
              linarith
            have he2 : Real.exp s * Real.exp s = Real.exp (2 * s) := by rw [← Real.exp_add]; congr 1; ring
            have he4 : Real.exp (3 * s) * Real.exp s = Real.exp (4 * s) := by rw [← Real.exp_add]; congr 1; ring
            have hrew : Bintegrand σ δ α x₁ s - Bintegrand σ δ α x₂ s =
                δ ^ 2 * Real.exp (2 * s) * (rRad σ δ α x₁.2.2.2 s ^ 2 * x₁.2.2.2 ^ 2 * bcEval x₁.2.2.1 s -
                  rRad σ δ α x₂.2.2.2 s ^ 2 * x₂.2.2.2 ^ 2 * bcEval x₂.2.2.1 s) -
                δ * Real.exp (4 * s) * (rRad σ δ α x₁.2.2.2 s ^ 2 * x₁.2.2.2 ^ 3 * ρFunc x₁.1 s ^ 6 -
                  rRad σ δ α x₂.2.2.2 s ^ 2 * x₂.2.2.2 ^ 3 * ρFunc x₂.1 s ^ 6) := by
              unfold Bintegrand
              calc _ = δ ^ 2 * (Real.exp s * Real.exp s) * (rRad σ δ α x₁.2.2.2 s ^ 2 * x₁.2.2.2 ^ 2 * bcEval x₁.2.2.1 s -
                        rRad σ δ α x₂.2.2.2 s ^ 2 * x₂.2.2.2 ^ 2 * bcEval x₂.2.2.1 s) -
                      δ * (Real.exp (3 * s) * Real.exp s) * (rRad σ δ α x₁.2.2.2 s ^ 2 * x₁.2.2.2 ^ 3 * ρFunc x₁.1 s ^ 6 -
                        rRad σ δ α x₂.2.2.2 s ^ 2 * x₂.2.2.2 ^ 3 * ρFunc x₂.1 s ^ 6) := by ring
                _ = _ := by rw [he2, he4]
            rw [Real.norm_eq_abs, hrew]
            have htri := abs_sub (δ ^ 2 * Real.exp (2 * s) * (rRad σ δ α x₁.2.2.2 s ^ 2 * x₁.2.2.2 ^ 2 * bcEval x₁.2.2.1 s -
                rRad σ δ α x₂.2.2.2 s ^ 2 * x₂.2.2.2 ^ 2 * bcEval x₂.2.2.1 s))
              (δ * Real.exp (4 * s) * (rRad σ δ α x₁.2.2.2 s ^ 2 * x₁.2.2.2 ^ 3 * ρFunc x₁.1 s ^ 6 -
                rRad σ δ α x₂.2.2.2 s ^ 2 * x₂.2.2.2 ^ 3 * ρFunc x₂.1 s ^ 6))
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg δ), abs_of_pos (Real.exp_pos _),
              abs_mul, abs_mul, abs_of_pos hδ.1, abs_of_pos (Real.exp_pos _)] at htri
            have hδ2 : δ ^ 2 ≤ δ := by nlinarith only [hδ.1, hδ.2.1]
            have ha : δ ^ 2 * Real.exp (2 * s) * |rRad σ δ α x₁.2.2.2 s ^ 2 * x₁.2.2.2 ^ 2 * bcEval x₁.2.2.1 s -
                rRad σ δ α x₂.2.2.2 s ^ 2 * x₂.2.2.2 ^ 2 * bcEval x₂.2.2.1 s| ≤
                48 * Λ ^ 2 * δ * d * Real.exp (2 * s) := by
              calc _ ≤ (δ * Real.exp (2 * s)) * (48 * Λ ^ 2 * d) :=
                    mul_le_mul (mul_le_mul_of_nonneg_right hδ2 (Real.exp_pos _).le) hpartA
                      (abs_nonneg _) (mul_nonneg hδ.1.le (Real.exp_pos _).le)
                _ = 48 * Λ ^ 2 * δ * d * Real.exp (2 * s) := by ring
            have hb : δ * Real.exp (4 * s) * |rRad σ δ α x₁.2.2.2 s ^ 2 * x₁.2.2.2 ^ 3 * ρFunc x₁.1 s ^ 6 -
                rRad σ δ α x₂.2.2.2 s ^ 2 * x₂.2.2.2 ^ 3 * ρFunc x₂.1 s ^ 6| ≤
                6144 * Λ ^ 3 * δ * d * Real.exp (4 * s) := by
              calc _ ≤ (δ * Real.exp (4 * s)) * (6144 * Λ ^ 3 * d) :=
                    mul_le_mul_of_nonneg_left hpartB (mul_nonneg hδ.1.le (Real.exp_pos _).le)
                _ = 6144 * Λ ^ 3 * δ * d * Real.exp (4 * s) := by ring
            linarith
    rw [integral_add (hi2.1.const_mul _) (hi4.1.const_mul _), integral_const_mul, integral_const_mul,
      hi2.2, hi4.2] at hmono
    have he2 : Real.exp (-τ) * Real.exp (2 * τ) = Real.exp τ := by rw [← Real.exp_add]; congr 1; ring
    have he4 : Real.exp (-τ) * Real.exp (4 * τ) = Real.exp (3 * τ) := by rw [← Real.exp_add]; congr 1; ring
    have he3_le : Real.exp (3 * τ) ≤ Real.exp τ := Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-τ) * |∫ s in Set.Iic τ, (Bintegrand σ δ α x₁ s - Bintegrand σ δ α x₂ s)|
        ≤ Real.exp (-τ) * (48 * Λ ^ 2 * δ * d * (Real.exp (2 * τ) / 2) +
            6144 * Λ ^ 3 * δ * d * (Real.exp (4 * τ) / 4)) :=
          mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
      _ = 24 * Λ ^ 2 * δ * d * (Real.exp (-τ) * Real.exp (2 * τ)) +
          1536 * Λ ^ 3 * δ * d * (Real.exp (-τ) * Real.exp (4 * τ)) := by ring
      _ = 24 * Λ ^ 2 * δ * d * Real.exp τ + 1536 * Λ ^ 3 * δ * d * Real.exp (3 * τ) := by rw [he2, he4]
      _ ≤ 24 * Λ ^ 2 * δ * d * Real.exp τ + 1536 * Λ ^ 3 * δ * d * Real.exp τ := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left he3_le (by have := Λ_pos; have := hδ.1; positivity))
      _ = (24 * Λ ^ 2 + 1536 * Λ ^ 3) * δ * Real.exp τ * d := by ring
  have hB_sub : |BFunc σ δ α x₁ τ - BFunc σ δ α x₂ τ| ≤ 1600 * Λ ^ 3 * δ * Real.exp τ * d := by
    have hsub_int : (∫ s in Set.Iic τ, Bintegrand σ δ α x₁ s) - (∫ s in Set.Iic τ, Bintegrand σ δ α x₂ s) =
        ∫ s in Set.Iic τ, (Bintegrand σ δ α x₁ s - Bintegrand σ δ α x₂ s) := (integral_sub hint₁.2.1 hint₂.2.1).symm
    have hrew : BFunc σ δ α x₁ τ - BFunc σ δ α x₂ τ =
        (-σ * α * δ * Real.exp τ * (x₁.2.2.2 - x₂.2.2.2) -
          (2 / 3 : ℝ) * α ^ 2 * δ ^ 2 * Real.exp (2 * τ) * (x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2)) +
        Real.exp (-τ) * ∫ s in Set.Iic τ, (Bintegrand σ δ α x₁ s - Bintegrand σ δ α x₂ s) := by
      unfold BFunc
      rw [← hsub_int]; ring
    rw [hrew]
    have h1 : |-σ * α * δ * Real.exp τ * (x₁.2.2.2 - x₂.2.2.2)| ≤ 1 * δ * Real.exp τ * d := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, hσ_abs, one_mul, abs_of_nonneg hα.1,
        abs_of_pos hδ.1, abs_of_pos (Real.exp_pos _)]
      have hαδ : α * δ * Real.exp τ ≤ 1 * δ * Real.exp τ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα.2 hδ.1.le) (Real.exp_pos _).le
      exact mul_le_mul hαδ hdlam (abs_nonneg _) (by have := hδ.1; positivity)
    have h2 : |(2 / 3 : ℝ) * α ^ 2 * δ ^ 2 * Real.exp (2 * τ) * (x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2)| ≤
        4 * Λ * δ * Real.exp τ * d := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hlam_sq_d : |x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2| ≤ 4 * Λ * d := by
        rw [show x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2 = (x₁.2.2.2 + x₂.2.2.2) * (x₁.2.2.2 - x₂.2.2.2) by ring,
          abs_mul, abs_of_pos (by linarith [hsb₁.1.1, hsb₂.1.1, lam₀_pos])]
        exact mul_le_mul (by linarith [hsb₁.1.2, hsb₂.1.2]) hdlam (abs_nonneg _) (by positivity)
      have hα2 : α ^ 2 ≤ 1 := by nlinarith only [hα.1, hα.2]
      have hδ2 : δ ^ 2 ≤ δ := by nlinarith only [hδ.1, hδ.2.1]
      have he2 : Real.exp (2 * τ) ≤ Real.exp τ := Real.exp_le_exp.mpr (by linarith)
      have hpre : (2 / 3 : ℝ) * α ^ 2 * δ ^ 2 * Real.exp (2 * τ) ≤ δ * Real.exp τ := by
        have h1' : α ^ 2 * δ ^ 2 ≤ δ := by
          calc α ^ 2 * δ ^ 2 ≤ 1 * δ := mul_le_mul hα2 hδ2 (sq_nonneg _) zero_le_one
            _ = δ := one_mul δ
        have h2' := mul_le_mul h1' he2 (Real.exp_pos _).le hδ.1.le
        have h3' : 0 ≤ δ * Real.exp τ := mul_nonneg hδ.1.le (Real.exp_pos _).le
        nlinarith only [h2', h3']
      calc (2 / 3 : ℝ) * α ^ 2 * δ ^ 2 * Real.exp (2 * τ) * |x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2|
          ≤ (δ * Real.exp τ) * (4 * Λ * d) := mul_le_mul hpre hlam_sq_d (abs_nonneg _) (by have := hδ.1; positivity)
        _ = 4 * Λ * δ * Real.exp τ * d := by ring
    have t1 := abs_add_le (-σ * α * δ * Real.exp τ * (x₁.2.2.2 - x₂.2.2.2) -
        (2 / 3 : ℝ) * α ^ 2 * δ ^ 2 * Real.exp (2 * τ) * (x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2))
      (Real.exp (-τ) * ∫ s in Set.Iic τ, (Bintegrand σ δ α x₁ s - Bintegrand σ δ α x₂ s))
    have t2 := abs_sub (-σ * α * δ * Real.exp τ * (x₁.2.2.2 - x₂.2.2.2))
      ((2 / 3 : ℝ) * α ^ 2 * δ ^ 2 * Real.exp (2 * τ) * (x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2))
    rw [abs_mul, abs_of_pos (Real.exp_pos (-τ))] at t1
    have hcoeff : 1 + 4 * Λ + (24 * Λ ^ 2 + 1536 * Λ ^ 3) ≤ 1600 * Λ ^ 3 := by nlinarith only [hΛ1, hΛ_sq, hΛ_cu]
    calc |(-σ * α * δ * Real.exp τ * (x₁.2.2.2 - x₂.2.2.2) -
            (2 / 3 : ℝ) * α ^ 2 * δ ^ 2 * Real.exp (2 * τ) * (x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2)) +
          Real.exp (-τ) * ∫ s in Set.Iic τ, (Bintegrand σ δ α x₁ s - Bintegrand σ δ α x₂ s)|
        ≤ (1 + 4 * Λ + (24 * Λ ^ 2 + 1536 * Λ ^ 3)) * (δ * Real.exp τ * d) := by linarith
      _ ≤ (1600 * Λ ^ 3) * (δ * Real.exp τ * d) :=
          mul_le_mul_of_nonneg_right hcoeff (by have := hδ.1; positivity)
      _ = 1600 * Λ ^ 3 * δ * Real.exp τ * d := by ring
  -- Combine into |PFunc x₁ τ - PFunc x₂ τ|
  rw [PFunc_eq_one_add hσ hδ hα hx₁ hτ, PFunc_eq_one_add hσ hδ hα hx₂ hτ]
  have hrew : (1 + (rRad σ δ α x₁.2.2.2 τ)⁻¹ ^ 2 * BFunc σ δ α x₁ τ) -
      (1 + (rRad σ δ α x₂.2.2.2 τ)⁻¹ ^ 2 * BFunc σ δ α x₂ τ) =
      ((rRad σ δ α x₁.2.2.2 τ)⁻¹ ^ 2 - (rRad σ δ α x₂.2.2.2 τ)⁻¹ ^ 2) * BFunc σ δ α x₁ τ +
      (rRad σ δ α x₂.2.2.2 τ)⁻¹ ^ 2 * (BFunc σ δ α x₁ τ - BFunc σ δ α x₂ τ) := by ring
  rw [hrew]
  have hr2_inv : (rRad σ δ α x₂.2.2.2 τ)⁻¹ ^ 2 ≤ 2 := by
    have h1 := (hsb₂.2.2.1 τ hτ).1
    have h2 : (rRad σ δ α x₂.2.2.2 τ)⁻¹ ≤ 4 / 3 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    have hnn := inv_nonneg.mpr (by linarith : 0 ≤ rRad σ δ α x₂.2.2.2 τ)
    nlinarith only [h2, hnn]
  have hB1_le : |BFunc σ δ α x₁ τ| ≤ 300 * Λ ^ 3 := by
    have he1 : Real.exp τ ≤ 1 := Real.exp_le_one_iff.mpr hτ
    have h1 : δ * Real.exp τ ≤ 1 := by
      calc δ * Real.exp τ ≤ 1 * 1 := mul_le_mul hδ.2.1 he1 (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    calc |BFunc σ δ α x₁ τ| ≤ 300 * Λ ^ 3 * (δ * Real.exp τ) := by linarith [hB₁]
      _ ≤ 300 * Λ ^ 3 * 1 := mul_le_mul_of_nonneg_left h1 (by have := Λ_pos; positivity)
      _ = 300 * Λ ^ 3 := mul_one _
  have htermA : |((rRad σ δ α x₁.2.2.2 τ)⁻¹ ^ 2 - (rRad σ δ α x₂.2.2.2 τ)⁻¹ ^ 2) * BFunc σ δ α x₁ τ| ≤
      3600 * Λ ^ 3 * δ * Real.exp τ * d := by
    rw [abs_mul]
    calc _ ≤ (12 * δ * Real.exp τ * d) * (300 * Λ ^ 3) :=
          mul_le_mul hinv_sub hB1_le (abs_nonneg _) (by have := hδ.1; positivity)
      _ = 3600 * Λ ^ 3 * δ * Real.exp τ * d := by ring
  have htermB : |(rRad σ δ α x₂.2.2.2 τ)⁻¹ ^ 2 * (BFunc σ δ α x₁ τ - BFunc σ δ α x₂ τ)| ≤
      3200 * Λ ^ 3 * δ * Real.exp τ * d := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc _ ≤ 2 * (1600 * Λ ^ 3 * δ * Real.exp τ * d) := mul_le_mul hr2_inv hB_sub (abs_nonneg _) zero_le_two
      _ = 3200 * Λ ^ 3 * δ * Real.exp τ * d := by ring
  have htri := abs_add_le (((rRad σ δ α x₁.2.2.2 τ)⁻¹ ^ 2 - (rRad σ δ α x₂.2.2.2 τ)⁻¹ ^ 2) * BFunc σ δ α x₁ τ)
    ((rRad σ δ α x₂.2.2.2 τ)⁻¹ ^ 2 * (BFunc σ δ α x₁ τ - BFunc σ δ α x₂ τ))
  unfold L_P
  have hpos : 0 ≤ Λ ^ 3 * δ * Real.exp τ * d := by have := Λ_pos; have := hδ.1; positivity
  linarith

lemma abs_fRHS_sub_le {σ δ α : ℝ} (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) (hα : 0 ≤ α ∧ α ≤ 1)
    {x₁ x₂ : State} (hx₁ : x₁ ∈ BallSet δ) (hx₂ : x₂ ∈ BallSet δ) {τ : ℝ} (hτ : τ ≤ 0) :
    |fRHS σ δ α x₁ τ - fRHS σ δ α x₂ τ| ≤ L_f * δ * Real.exp τ * dist x₁ x₂ := by
  set d : ℝ := dist x₁ x₂
  have hd_nn : 0 ≤ d := dist_nonneg
  have hdp : |bcEval x₁.1 τ - bcEval x₂.1 τ| ≤ d :=
    (abs_bcEval_sub_le x₁.1 x₂.1 τ).trans (le_max_left _ _)
  have hdq : |bcEval x₁.2.1 τ - bcEval x₂.2.1 τ| ≤ d :=
    (abs_bcEval_sub_le x₁.2.1 x₂.2.1 τ).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  have hdlam : |x₁.2.2.2 - x₂.2.2.2| ≤ d := by
    have : dist x₁.2.2.2 x₂.2.2.2 ≤ d :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    simpa [Real.dist_eq] using this
  have hsb₁ := state_bounds hσ hδ hα hx₁
  have hsb₂ := state_bounds hσ hδ hα hx₂
  have hP₁ := (abs_BFunc_and_PFunc_sub_one hσ hδ hα hx₁ hτ).2
  have hP₂ := (abs_BFunc_and_PFunc_sub_one hσ hδ hα hx₂ hτ).2
  have hPsub := abs_PFunc_sub_le hσ hδ hα hx₁ hx₂ hτ
  have hσ_abs : |σ| = 1 := by
    have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    nlinarith [abs_nonneg σ]
  have he : 0 < Real.exp τ ∧ Real.exp τ ≤ 1 := ⟨Real.exp_pos τ, Real.exp_le_one_iff.mpr hτ⟩
  have hρ₀_ge : 1 / 2 ≤ ρ₀ τ := by linarith [(ρ₀_mem_Ico hτ).1, ρMin_gt]
  -- 1. Taylor term difference
  have h1 : |((ρ₀ τ)⁻¹ ^ 7 - 7 * (ρ₀ τ)⁻¹ ^ 8 * (Real.exp τ * bcEval x₁.1 τ) - (ρFunc x₁.1 τ)⁻¹ ^ 7) -
      ((ρ₀ τ)⁻¹ ^ 7 - 7 * (ρ₀ τ)⁻¹ ^ 8 * (Real.exp τ * bcEval x₂.1 τ) - (ρFunc x₂.1 τ)⁻¹ ^ 7)| ≤
      28672 * R₀ * δ * Real.exp τ * d := by
    have hh1 : |Real.exp τ * bcEval x₁.1 τ| ≤ R₀ * δ := by
      rw [abs_mul, abs_of_pos he.1]
      calc Real.exp τ * |bcEval x₁.1 τ| ≤ 1 * (R₀ * δ) :=
            mul_le_mul he.2 ((abs_bcEval_le x₁.1 τ).trans hx₁.1) (abs_nonneg _) zero_le_one
        _ = R₀ * δ := one_mul _
    have hh2 : |Real.exp τ * bcEval x₂.1 τ| ≤ R₀ * δ := by
      rw [abs_mul, abs_of_pos he.1]
      calc Real.exp τ * |bcEval x₂.1 τ| ≤ 1 * (R₀ * δ) :=
            mul_le_mul he.2 ((abs_bcEval_le x₂.1 τ).trans hx₂.1) (abs_nonneg _) zero_le_one
        _ = R₀ * δ := one_mul _
    have htay := abs_inv_pow_seven_taylor_sub hρ₀_ge (mul_nonneg R₀_pos.le hδ.1.le)
      hh1 hh2 (hsb₁.2.2.2.1 τ hτ).1 (hsb₂.2.2.2.1 τ hτ).1
    have hdiff : |Real.exp τ * bcEval x₁.1 τ - Real.exp τ * bcEval x₂.1 τ| ≤ Real.exp τ * d := by
      rw [← mul_sub, abs_mul, abs_of_pos he.1]
      exact mul_le_mul_of_nonneg_left hdp he.1.le
    calc _ ≤ 28672 * (R₀ * δ) * |Real.exp τ * bcEval x₁.1 τ - Real.exp τ * bcEval x₂.1 τ| := htay
      _ ≤ 28672 * (R₀ * δ) * (Real.exp τ * d) :=
          mul_le_mul_of_nonneg_left hdiff (by have := R₀_pos; have := hδ.1; positivity)
      _ = 28672 * R₀ * δ * Real.exp τ * d := by ring
  -- 2. (1 - P^2) ρ^{-7} difference
  have h2 : |(1 - PFunc σ δ α x₁ τ ^ 2) * (ρFunc x₁.1 τ)⁻¹ ^ 7 -
      (1 - PFunc σ δ α x₂ τ ^ 2) * (ρFunc x₂.1 τ)⁻¹ ^ 7| ≤
      (512 * L_P + 5376 * C_P0) * δ * Real.exp τ * d := by
    have hsp : (1 - PFunc σ δ α x₁ τ ^ 2) * (ρFunc x₁.1 τ)⁻¹ ^ 7 -
        (1 - PFunc σ δ α x₂ τ ^ 2) * (ρFunc x₂.1 τ)⁻¹ ^ 7 =
        (PFunc σ δ α x₂ τ ^ 2 - PFunc σ δ α x₁ τ ^ 2) * (ρFunc x₁.1 τ)⁻¹ ^ 7 +
        (1 - PFunc σ δ α x₂ τ ^ 2) * ((ρFunc x₁.1 τ)⁻¹ ^ 7 - (ρFunc x₂.1 τ)⁻¹ ^ 7) := by ring
    rw [hsp]
    have hP1_le : |PFunc σ δ α x₁ τ| ≤ 2 := by
      have h' : |PFunc σ δ α x₁ τ - 1| ≤ 1 / 2 := by
        calc |PFunc σ δ α x₁ τ - 1| ≤ C_P0 * δ * Real.exp τ := hP₁
          _ ≤ C_P0 * δ * 1 := mul_le_mul_of_nonneg_left he.2 (by have := C_P0_pos; have := hδ.1; positivity)
          _ ≤ 1 / 2 := by linarith [hδ.2.2.2.2.1]
      have ha := abs_le.mp h'; rw [abs_le]; constructor <;> linarith
    have hP2_le : |PFunc σ δ α x₂ τ| ≤ 2 := by
      have h' : |PFunc σ δ α x₂ τ - 1| ≤ 1 / 2 := by
        calc |PFunc σ δ α x₂ τ - 1| ≤ C_P0 * δ * Real.exp τ := hP₂
          _ ≤ C_P0 * δ * 1 := mul_le_mul_of_nonneg_left he.2 (by have := C_P0_pos; have := hδ.1; positivity)
          _ ≤ 1 / 2 := by linarith [hδ.2.2.2.2.1]
      have ha := abs_le.mp h'; rw [abs_le]; constructor <;> linarith
    have hinv7 : |(ρFunc x₁.1 τ)⁻¹ ^ 7| ≤ 128 := by
      have hpos : 0 < ρFunc x₁.1 τ := by linarith [(hsb₁.2.2.2.1 τ hτ).1]
      rw [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hpos.le) 7)]
      have hinv : (ρFunc x₁.1 τ)⁻¹ ≤ 2 := (inv_le_comm₀ hpos two_pos).mpr (by linarith [(hsb₁.2.2.2.1 τ hτ).1])
      calc (ρFunc x₁.1 τ)⁻¹ ^ 7 ≤ 2 ^ 7 := pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hinv 7
        _ = 128 := by norm_num
    have h2a : |(PFunc σ δ α x₂ τ ^ 2 - PFunc σ δ α x₁ τ ^ 2) * (ρFunc x₁.1 τ)⁻¹ ^ 7| ≤
        512 * L_P * δ * Real.exp τ * d := by
      have hsq : |PFunc σ δ α x₂ τ ^ 2 - PFunc σ δ α x₁ τ ^ 2| ≤ 4 * L_P * δ * Real.exp τ * d := by
        rw [show PFunc σ δ α x₂ τ ^ 2 - PFunc σ δ α x₁ τ ^ 2 =
          (PFunc σ δ α x₂ τ + PFunc σ δ α x₁ τ) * (PFunc σ δ α x₂ τ - PFunc σ δ α x₁ τ) by ring, abs_mul, abs_sub_comm]
        have hsum : |PFunc σ δ α x₂ τ + PFunc σ δ α x₁ τ| ≤ 4 := by
          linarith [abs_add_le (PFunc σ δ α x₂ τ) (PFunc σ δ α x₁ τ)]
        calc |PFunc σ δ α x₂ τ + PFunc σ δ α x₁ τ| * |PFunc σ δ α x₁ τ - PFunc σ δ α x₂ τ|
            ≤ 4 * (L_P * δ * Real.exp τ * d) := mul_le_mul hsum hPsub (abs_nonneg _) (by norm_num)
          _ = 4 * L_P * δ * Real.exp τ * d := by ring
      rw [abs_mul]
      calc _ ≤ (4 * L_P * δ * Real.exp τ * d) * 128 :=
            mul_le_mul hsq hinv7 (abs_nonneg _) (by have := L_P_pos; have := hδ.1; positivity)
        _ = 512 * L_P * δ * Real.exp τ * d := by ring
    have h2b : |(1 - PFunc σ δ α x₂ τ ^ 2) * ((ρFunc x₁.1 τ)⁻¹ ^ 7 - (ρFunc x₂.1 τ)⁻¹ ^ 7)| ≤
        5376 * C_P0 * δ * Real.exp τ * d := by
      have h1P : |1 - PFunc σ δ α x₂ τ ^ 2| ≤ 3 * C_P0 * δ * Real.exp τ := by
        rw [show 1 - PFunc σ δ α x₂ τ ^ 2 = -(PFunc σ δ α x₂ τ - 1) * (1 + PFunc σ δ α x₂ τ) by ring, abs_mul, abs_neg]
        have hsum : |1 + PFunc σ δ α x₂ τ| ≤ 3 := by linarith [abs_add_le (1 : ℝ) (PFunc σ δ α x₂ τ), abs_one (α := ℝ)]
        calc _ ≤ (C_P0 * δ * Real.exp τ) * 3 := mul_le_mul hP₂ hsum (abs_nonneg _)
              (by have := C_P0_pos; have := hδ.1; positivity)
          _ = 3 * C_P0 * δ * Real.exp τ := by ring
      have hρ7 : |(ρFunc x₁.1 τ)⁻¹ ^ 7 - (ρFunc x₂.1 τ)⁻¹ ^ 7| ≤ 1792 * d := by
        have h' := abs_inv_pow_seven_sub_le (hsb₁.2.2.2.1 τ hτ).1 (hsb₂.2.2.2.1 τ hτ).1
        have hρd : |ρFunc x₁.1 τ - ρFunc x₂.1 τ| ≤ d := by
          unfold ρFunc
          rw [show ρ₀ τ + Real.exp τ * bcEval x₁.1 τ - (ρ₀ τ + Real.exp τ * bcEval x₂.1 τ) =
            Real.exp τ * (bcEval x₁.1 τ - bcEval x₂.1 τ) by ring, abs_mul, abs_of_pos he.1]
          calc Real.exp τ * |bcEval x₁.1 τ - bcEval x₂.1 τ| ≤ 1 * d :=
                mul_le_mul he.2 hdp (abs_nonneg _) zero_le_one
            _ = d := one_mul d
        linarith
      rw [abs_mul]
      calc _ ≤ (3 * C_P0 * δ * Real.exp τ) * (1792 * d) :=
            mul_le_mul h1P hρ7 (abs_nonneg _) (by have := C_P0_pos; have := hδ.1; positivity)
        _ = 5376 * C_P0 * δ * Real.exp τ * d := by ring
    have htri := abs_add_le ((PFunc σ δ α x₂ τ ^ 2 - PFunc σ δ α x₁ τ ^ 2) * (ρFunc x₁.1 τ)⁻¹ ^ 7)
      ((1 - PFunc σ δ α x₂ τ ^ 2) * ((ρFunc x₁.1 τ)⁻¹ ^ 7 - (ρFunc x₂.1 τ)⁻¹ ^ 7))
    linarith
  -- 3. T₂ difference
  have h3 : |(σ * (α * δ * x₁.2.2.2) * Real.exp τ / rRad σ δ α x₁.2.2.2 τ) * (ρFunc x₁.1 τ + 2 * ρ'Func x₁.2.1 τ) -
      (σ * (α * δ * x₂.2.2.2) * Real.exp τ / rRad σ δ α x₂.2.2.2 τ) * (ρFunc x₂.1 τ + 2 * ρ'Func x₂.2.1 τ)| ≤
      24 * Λ * δ * Real.exp τ * d := by
    set φ1 := σ * (α * δ * x₁.2.2.2) * Real.exp τ / rRad σ δ α x₁.2.2.2 τ
    set φ2 := σ * (α * δ * x₂.2.2.2) * Real.exp τ / rRad σ δ α x₂.2.2.2 τ
    set ψ1 := ρFunc x₁.1 τ + 2 * ρ'Func x₁.2.1 τ
    set ψ2 := ρFunc x₂.1 τ + 2 * ρ'Func x₂.2.1 τ
    have hsp : φ1 * ψ1 - φ2 * ψ2 = (φ1 - φ2) * ψ1 + φ2 * (ψ1 - ψ2) := by ring
    rw [hsp]
    have hφ_sub : |φ1 - φ2| ≤ 4 * δ * Real.exp τ * d := by
      have hr1 := (hsb₁.2.2.1 τ hτ).1; have hr2 := (hsb₂.2.2.1 τ hτ).1
      have hpos : 0 < rRad σ δ α x₁.2.2.2 τ * rRad σ δ α x₂.2.2.2 τ :=
        mul_pos (by linarith) (by linarith)
      have heq : φ1 - φ2 = (σ * α * δ * Real.exp τ * (x₁.2.2.2 - x₂.2.2.2)) /
          (rRad σ δ α x₁.2.2.2 τ * rRad σ δ α x₂.2.2.2 τ) := by
        dsimp [φ1, φ2]
        have hr1ne : rRad σ δ α x₁.2.2.2 τ ≠ 0 := by linarith
        have hr2ne : rRad σ δ α x₂.2.2.2 τ ≠ 0 := by linarith
        field_simp [hr1ne, hr2ne]
        unfold rRad; ring
      rw [heq, abs_div, abs_of_pos hpos, abs_mul, abs_mul, abs_mul, abs_mul, hσ_abs, one_mul,
        abs_of_nonneg hα.1, abs_of_pos hδ.1, abs_of_pos he.1, div_le_iff₀ hpos]
      have hden : 1 / 4 ≤ rRad σ δ α x₁.2.2.2 τ * rRad σ δ α x₂.2.2.2 τ := by nlinarith only [hr1, hr2]
      have hnn : 0 ≤ δ * Real.exp τ := mul_nonneg hδ.1.le he.1.le
      have hαδ : α * δ * Real.exp τ ≤ δ * Real.exp τ := by
        calc α * δ * Real.exp τ ≤ 1 * δ * Real.exp τ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα.2 hδ.1.le) he.1.le
          _ = δ * Real.exp τ := by ring
      calc α * δ * Real.exp τ * |x₁.2.2.2 - x₂.2.2.2|
          ≤ δ * Real.exp τ * d := mul_le_mul hαδ hdlam (abs_nonneg _) hnn
        _ = (4 * δ * Real.exp τ * d) * (1 / 4) := by ring
        _ ≤ (4 * δ * Real.exp τ * d) * (rRad σ δ α x₁.2.2.2 τ * rRad σ δ α x₂.2.2.2 τ) :=
            mul_le_mul_of_nonneg_left hden (by nlinarith only [hnn, hd_nn])
    have hφ2 : |φ2| ≤ 4 * Λ * δ * Real.exp τ := by
      dsimp [φ2]
      have hrew' : σ * (α * δ * x₂.2.2.2) * Real.exp τ = σ * α * (δ * x₂.2.2.2) * Real.exp τ := by ring
      rw [hrew', abs_div, abs_mul, abs_mul, abs_mul, hσ_abs, one_mul, abs_of_nonneg hα.1,
        abs_of_pos hsb₂.2.1.1, abs_of_pos he.1,
        abs_of_pos (by linarith [(hsb₂.2.2.1 τ hτ).1]), div_le_iff₀ (by linarith [(hsb₂.2.2.1 τ hτ).1])]
      have h1 : α * (δ * x₂.2.2.2) ≤ 2 * Λ * δ := by
        have h0 : δ * x₂.2.2.2 ≤ 2 * Λ * δ := by
          calc δ * x₂.2.2.2 ≤ δ * (2 * Λ) := mul_le_mul_of_nonneg_left hsb₂.1.2 hδ.1.le
            _ = 2 * Λ * δ := by ring
        nlinarith only [hα.1, hα.2, hsb₂.2.1.1, h0]
      have hr2 := (hsb₂.2.2.1 τ hτ).1
      have hΛδ : 0 ≤ Λ * δ := mul_nonneg Λ_pos.le hδ.1.le
      have hA : 2 * Λ * δ ≤ 4 * Λ * δ * rRad σ δ α x₂.2.2.2 τ := by nlinarith only [hr2, hΛδ]
      calc α * (δ * x₂.2.2.2) * Real.exp τ ≤ (4 * Λ * δ * rRad σ δ α x₂.2.2.2 τ) * Real.exp τ :=
            mul_le_mul_of_nonneg_right (h1.trans hA) he.1.le
        _ = 4 * Λ * δ * Real.exp τ * rRad σ δ α x₂.2.2.2 τ := by ring
    have hψ_sub : |ψ1 - ψ2| ≤ 3 * d := by
      have heq : ψ1 - ψ2 = Real.exp τ * ((bcEval x₁.1 τ - bcEval x₂.1 τ) +
          2 * (bcEval x₁.2.1 τ - bcEval x₂.2.1 τ)) := by
        dsimp [ψ1, ψ2]; unfold ρFunc ρ'Func; ring
      rw [heq, abs_mul, abs_of_pos he.1]
      have hinner : |(bcEval x₁.1 τ - bcEval x₂.1 τ) + 2 * (bcEval x₁.2.1 τ - bcEval x₂.2.1 τ)| ≤ 3 * d := by
        have t1 := abs_add_le (bcEval x₁.1 τ - bcEval x₂.1 τ) (2 * (bcEval x₁.2.1 τ - bcEval x₂.2.1 τ))
        have t2 : |2 * (bcEval x₁.2.1 τ - bcEval x₂.2.1 τ)| = 2 * |bcEval x₁.2.1 τ - bcEval x₂.2.1 τ| := by
          rw [abs_mul, abs_of_pos two_pos]
        linarith
      calc Real.exp τ * _ ≤ 1 * (3 * d) := mul_le_mul he.2 hinner (abs_nonneg _) zero_le_one
        _ = 3 * d := one_mul _
    have ha : |(φ1 - φ2) * ψ1| ≤ 12 * Λ * δ * Real.exp τ * d := by
      rw [abs_mul]
      have h1 : |φ1 - φ2| * |ψ1| ≤ (4 * δ * Real.exp τ * d) * 3 :=
        mul_le_mul hφ_sub (hsb₁.2.2.2.2 τ hτ) (abs_nonneg _) (by have := hδ.1; positivity)
      have hΛ1 := one_le_Λ
      have hnn : 0 ≤ δ * Real.exp τ * d := mul_nonneg (mul_nonneg hδ.1.le he.1.le) hd_nn
      nlinarith only [h1, hΛ1, hnn]
    have hb : |φ2 * (ψ1 - ψ2)| ≤ 12 * Λ * δ * Real.exp τ * d := by
      rw [abs_mul]
      calc |φ2| * |ψ1 - ψ2| ≤ (4 * Λ * δ * Real.exp τ) * (3 * d) :=
            mul_le_mul hφ2 hψ_sub (abs_nonneg _) (by have := Λ_pos; have := hδ.1; positivity)
        _ = 12 * Λ * δ * Real.exp τ * d := by ring
    linarith [abs_add_le ((φ1 - φ2) * ψ1) (φ2 * (ψ1 - ψ2))]
  -- 4. T₃ difference
  have h4 : |(δ * x₁.2.2.2 * Real.exp τ) ^ 2 * ρFunc x₁.1 τ -
      (δ * x₂.2.2.2 * Real.exp τ) ^ 2 * ρFunc x₂.1 τ| ≤ 12 * Λ ^ 2 * δ * Real.exp τ * d := by
    have hsp : (δ * x₁.2.2.2 * Real.exp τ) ^ 2 * ρFunc x₁.1 τ -
        (δ * x₂.2.2.2 * Real.exp τ) ^ 2 * ρFunc x₂.1 τ =
        δ ^ 2 * Real.exp (2 * τ) * (x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2) * ρFunc x₁.1 τ +
        (δ * x₂.2.2.2 * Real.exp τ) ^ 2 * (ρFunc x₁.1 τ - ρFunc x₂.1 τ) := by
      have he2 : Real.exp τ ^ 2 = Real.exp (2 * τ) := by rw [sq, ← Real.exp_add]; congr 1; ring
      calc _ = δ ^ 2 * Real.exp τ ^ 2 * (x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2) * ρFunc x₁.1 τ +
            (δ * x₂.2.2.2 * Real.exp τ) ^ 2 * (ρFunc x₁.1 τ - ρFunc x₂.1 τ) := by ring
        _ = _ := by rw [he2]
    rw [hsp]
    have hδ2 : δ ^ 2 ≤ δ := by nlinarith only [hδ.1, hδ.2.1]
    have he2 : Real.exp (2 * τ) ≤ Real.exp τ := Real.exp_le_exp.mpr (by linarith)
    have hΛ_sq : Λ ≤ Λ ^ 2 := by nlinarith only [one_le_Λ]
    have ha : |δ ^ 2 * Real.exp (2 * τ) * (x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2) * ρFunc x₁.1 τ| ≤
        8 * Λ ^ 2 * δ * Real.exp τ * d := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (a := δ ^ 2) (sq_nonneg δ),
        abs_of_pos (a := Real.exp (2 * τ)) (Real.exp_pos _),
        abs_of_pos (a := ρFunc x₁.1 τ) (by linarith [(hsb₁.2.2.2.1 τ hτ).1])]
      have hlam_sq : |x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2| ≤ 4 * Λ * d := by
        rw [show x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2 = (x₁.2.2.2 + x₂.2.2.2) * (x₁.2.2.2 - x₂.2.2.2) by ring,
          abs_mul, abs_of_pos (a := x₁.2.2.2 + x₂.2.2.2) (by linarith [hsb₁.1.1, hsb₂.1.1, lam₀_pos])]
        exact mul_le_mul (by linarith [hsb₁.1.2, hsb₂.1.2]) hdlam (abs_nonneg _)
          (by linarith [hsb₁.1.1, hsb₂.1.1, lam₀_pos, Λ_pos])
      have hpre : δ ^ 2 * Real.exp (2 * τ) ≤ δ * Real.exp τ :=
        mul_le_mul hδ2 he2 (Real.exp_pos _).le hδ.1.le
      have hA : δ ^ 2 * Real.exp (2 * τ) * |x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2| ≤ 4 * Λ * δ * Real.exp τ * d := by
        calc _ ≤ (δ * Real.exp τ) * (4 * Λ * d) := mul_le_mul hpre hlam_sq (abs_nonneg _) (by have := hδ.1; positivity)
          _ = 4 * Λ * δ * Real.exp τ * d := by ring
      have hB := mul_le_mul hA (hsb₁.2.2.2.1 τ hτ).2 (by linarith [(hsb₁.2.2.2.1 τ hτ).1])
        (by have := Λ_pos; have := hδ.1; positivity)
      have hnn : 0 ≤ δ * Real.exp τ * d := mul_nonneg (mul_nonneg hδ.1.le he.1.le) hd_nn
      nlinarith only [hB, hΛ_sq, hnn]
    have hb : |(δ * x₂.2.2.2 * Real.exp τ) ^ 2 * (ρFunc x₁.1 τ - ρFunc x₂.1 τ)| ≤
        4 * Λ ^ 2 * δ * Real.exp τ * d := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hρd : |ρFunc x₁.1 τ - ρFunc x₂.1 τ| ≤ d := by
        unfold ρFunc
        rw [show ρ₀ τ + Real.exp τ * bcEval x₁.1 τ - (ρ₀ τ + Real.exp τ * bcEval x₂.1 τ) =
          Real.exp τ * (bcEval x₁.1 τ - bcEval x₂.1 τ) by ring, abs_mul, abs_of_pos he.1]
        calc Real.exp τ * |bcEval x₁.1 τ - bcEval x₂.1 τ| ≤ 1 * d :=
              mul_le_mul he.2 hdp (abs_nonneg _) zero_le_one
          _ = d := one_mul d
      have hpre : (δ * x₂.2.2.2 * Real.exp τ) ^ 2 ≤ 4 * Λ ^ 2 * δ * Real.exp τ := by
        have h1 : x₂.2.2.2 ^ 2 ≤ 4 * Λ ^ 2 := by nlinarith only [hsb₂.1.1, hsb₂.1.2, lam₀_pos]
        have h2 : Real.exp τ ^ 2 ≤ Real.exp τ := by nlinarith only [he.1, he.2]
        have h3 : δ ^ 2 * Real.exp τ ^ 2 ≤ δ * Real.exp τ :=
          mul_le_mul hδ2 h2 (sq_nonneg _) hδ.1.le
        calc (δ * x₂.2.2.2 * Real.exp τ) ^ 2 = x₂.2.2.2 ^ 2 * (δ ^ 2 * Real.exp τ ^ 2) := by ring
          _ ≤ (4 * Λ ^ 2) * (δ * Real.exp τ) := mul_le_mul h1 h3 (by positivity) (by positivity)
          _ = 4 * Λ ^ 2 * δ * Real.exp τ := by ring
      calc _ ≤ (4 * Λ ^ 2 * δ * Real.exp τ) * d :=
            mul_le_mul hpre hρd (abs_nonneg _) (by have := Λ_pos; have := hδ.1; positivity)
        _ = 4 * Λ ^ 2 * δ * Real.exp τ * d := by ring
    linarith [abs_add_le (δ ^ 2 * Real.exp (2 * τ) * (x₁.2.2.2 ^ 2 - x₂.2.2.2 ^ 2) * ρFunc x₁.1 τ)
      ((δ * x₂.2.2.2 * Real.exp τ) ^ 2 * (ρFunc x₁.1 τ - ρFunc x₂.1 τ))]
  -- Combine all 4 pieces
  have hrew : fRHS σ δ α x₁ τ - fRHS σ δ α x₂ τ =
      (((ρ₀ τ)⁻¹ ^ 7 - 7 * (ρ₀ τ)⁻¹ ^ 8 * (Real.exp τ * bcEval x₁.1 τ) - (ρFunc x₁.1 τ)⁻¹ ^ 7) -
        ((ρ₀ τ)⁻¹ ^ 7 - 7 * (ρ₀ τ)⁻¹ ^ 8 * (Real.exp τ * bcEval x₂.1 τ) - (ρFunc x₂.1 τ)⁻¹ ^ 7)) +
      ((1 - PFunc σ δ α x₁ τ ^ 2) * (ρFunc x₁.1 τ)⁻¹ ^ 7 -
        (1 - PFunc σ δ α x₂ τ ^ 2) * (ρFunc x₂.1 τ)⁻¹ ^ 7) -
      ((σ * (α * δ * x₁.2.2.2) * Real.exp τ / rRad σ δ α x₁.2.2.2 τ) * (ρFunc x₁.1 τ + 2 * ρ'Func x₁.2.1 τ) -
        (σ * (α * δ * x₂.2.2.2) * Real.exp τ / rRad σ δ α x₂.2.2.2 τ) * (ρFunc x₂.1 τ + 2 * ρ'Func x₂.2.1 τ)) +
      ((δ * x₁.2.2.2 * Real.exp τ) ^ 2 * ρFunc x₁.1 τ -
        (δ * x₂.2.2.2 * Real.exp τ) ^ 2 * ρFunc x₂.1 τ) := by
    unfold fRHS; ring
  rw [hrew]
  have hΛ_sq : Λ ≤ Λ ^ 2 := by nlinarith only [one_le_Λ]
  have t1 := abs_add_le
    ((((ρ₀ τ)⁻¹ ^ 7 - 7 * (ρ₀ τ)⁻¹ ^ 8 * (Real.exp τ * bcEval x₁.1 τ) - (ρFunc x₁.1 τ)⁻¹ ^ 7) -
        ((ρ₀ τ)⁻¹ ^ 7 - 7 * (ρ₀ τ)⁻¹ ^ 8 * (Real.exp τ * bcEval x₂.1 τ) - (ρFunc x₂.1 τ)⁻¹ ^ 7)) +
      ((1 - PFunc σ δ α x₁ τ ^ 2) * (ρFunc x₁.1 τ)⁻¹ ^ 7 -
        (1 - PFunc σ δ α x₂ τ ^ 2) * (ρFunc x₂.1 τ)⁻¹ ^ 7) -
      ((σ * (α * δ * x₁.2.2.2) * Real.exp τ / rRad σ δ α x₁.2.2.2 τ) * (ρFunc x₁.1 τ + 2 * ρ'Func x₁.2.1 τ) -
        (σ * (α * δ * x₂.2.2.2) * Real.exp τ / rRad σ δ α x₂.2.2.2 τ) * (ρFunc x₂.1 τ + 2 * ρ'Func x₂.2.1 τ)))
    ((δ * x₁.2.2.2 * Real.exp τ) ^ 2 * ρFunc x₁.1 τ -
      (δ * x₂.2.2.2 * Real.exp τ) ^ 2 * ρFunc x₂.1 τ)
  have t2 := abs_sub
    ((((ρ₀ τ)⁻¹ ^ 7 - 7 * (ρ₀ τ)⁻¹ ^ 8 * (Real.exp τ * bcEval x₁.1 τ) - (ρFunc x₁.1 τ)⁻¹ ^ 7) -
        ((ρ₀ τ)⁻¹ ^ 7 - 7 * (ρ₀ τ)⁻¹ ^ 8 * (Real.exp τ * bcEval x₂.1 τ) - (ρFunc x₂.1 τ)⁻¹ ^ 7)) +
      ((1 - PFunc σ δ α x₁ τ ^ 2) * (ρFunc x₁.1 τ)⁻¹ ^ 7 -
        (1 - PFunc σ δ α x₂ τ ^ 2) * (ρFunc x₂.1 τ)⁻¹ ^ 7))
    ((σ * (α * δ * x₁.2.2.2) * Real.exp τ / rRad σ δ α x₁.2.2.2 τ) * (ρFunc x₁.1 τ + 2 * ρ'Func x₁.2.1 τ) -
      (σ * (α * δ * x₂.2.2.2) * Real.exp τ / rRad σ δ α x₂.2.2.2 τ) * (ρFunc x₂.1 τ + 2 * ρ'Func x₂.2.1 τ))
  have t3 := abs_add_le
    (((ρ₀ τ)⁻¹ ^ 7 - 7 * (ρ₀ τ)⁻¹ ^ 8 * (Real.exp τ * bcEval x₁.1 τ) - (ρFunc x₁.1 τ)⁻¹ ^ 7) -
      ((ρ₀ τ)⁻¹ ^ 7 - 7 * (ρ₀ τ)⁻¹ ^ 8 * (Real.exp τ * bcEval x₂.1 τ) - (ρFunc x₂.1 τ)⁻¹ ^ 7))
    ((1 - PFunc σ δ α x₁ τ ^ 2) * (ρFunc x₁.1 τ)⁻¹ ^ 7 -
      (1 - PFunc σ δ α x₂ τ ^ 2) * (ρFunc x₂.1 τ)⁻¹ ^ 7)
  have h24 : 24 * Λ * δ * Real.exp τ * d ≤ 24 * Λ ^ 2 * δ * Real.exp τ * d := by
    have hnn : 0 ≤ δ * Real.exp τ * d := by have := hδ.1; positivity
    nlinarith only [hΛ_sq, hnn]
  unfold L_f
  linarith

lemma abs_lamNew_sub_le {P1 P2 p1 p2 : ℝ}
    (hP1 : 1 / 2 ≤ P1 ∧ P1 ≤ 2) (hP2 : 1 / 2 ≤ P2 ∧ P2 ≤ 2)
    (hp1 : |p1| ≤ 1 / 4) (hp2 : |p2| ≤ 1 / 4) :
    |Real.sqrt (P1 / (κ * (ρMin + p1) ^ 6)) - Real.sqrt (P2 / (κ * (ρMin + p2) ^ 6))| ≤
    (4096 / κ) * (64 * |P1 - P2| + 384 * |p1 - p2|) / (2 * Real.sqrt ((128 * κ)⁻¹)) := by
  set ρ1 := ρMin + p1
  set ρ2 := ρMin + p2
  have hρ1_lo : 1 / 2 ≤ ρ1 := by linarith [(abs_le.mp hp1).1, ρMin_gt]
  have hρ1_hi : ρ1 ≤ 2 := by linarith [(abs_le.mp hp1).2, ρMin_lt_one]
  have hρ2_lo : 1 / 2 ≤ ρ2 := by linarith [(abs_le.mp hp2).1, ρMin_gt]
  have hρ2_hi : ρ2 ≤ 2 := by linarith [(abs_le.mp hp2).2, ρMin_lt_one]
  set a1 : ℝ := P1 / (κ * ρ1 ^ 6)
  set a2 : ℝ := P2 / (κ * ρ2 ^ 6)
  have ha1_ge : (128 * κ)⁻¹ ≤ a1 := by
    have hρ1_6 : ρ1 ^ 6 ≤ 64 := by
      calc ρ1 ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by linarith) hρ1_hi 6
        _ = 64 := by norm_num
    have hden : κ * ρ1 ^ 6 ≤ 64 * κ := by nlinarith only [hρ1_6, κ_pos]
    have hpos : 0 < κ * ρ1 ^ 6 := by have := κ_pos; positivity
    rw [inv_eq_one_div, div_le_div_iff₀ (by have := κ_pos; positivity) hpos]
    nlinarith only [hden, hP1.1, κ_pos]
  have ha2_ge : (128 * κ)⁻¹ ≤ a2 := by
    have hρ2_6 : ρ2 ^ 6 ≤ 64 := by
      calc ρ2 ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by linarith) hρ2_hi 6
        _ = 64 := by norm_num
    have hden : κ * ρ2 ^ 6 ≤ 64 * κ := by nlinarith only [hρ2_6, κ_pos]
    have hpos : 0 < κ * ρ2 ^ 6 := by have := κ_pos; positivity
    rw [inv_eq_one_div, div_le_div_iff₀ (by have := κ_pos; positivity) hpos]
    nlinarith only [hden, hP2.1, κ_pos]
  have ha_sub : |a1 - a2| ≤ (4096 / κ) * (64 * |P1 - P2| + 384 * |p1 - p2|) := by
    have hden_pos : 0 < κ * ρ1 ^ 6 * ρ2 ^ 6 := by have := κ_pos; positivity
    have hrew : a1 - a2 = (P1 * ρ2 ^ 6 - P2 * ρ1 ^ 6) / (κ * ρ1 ^ 6 * ρ2 ^ 6) := by
      dsimp [a1, a2]; field_simp [κ_pos.ne', (by linarith : ρ1 ≠ 0), (by linarith : ρ2 ≠ 0)]
    rw [hrew, abs_div, abs_of_pos hden_pos]
    have hnum : |P1 * ρ2 ^ 6 - P2 * ρ1 ^ 6| ≤ 64 * |P1 - P2| + 384 * |p1 - p2| := by
      have hsp : P1 * ρ2 ^ 6 - P2 * ρ1 ^ 6 = (P1 - P2) * ρ2 ^ 6 + P2 * (ρ2 ^ 6 - ρ1 ^ 6) := by ring
      rw [hsp]
      have h1 : |(P1 - P2) * ρ2 ^ 6| ≤ 64 * |P1 - P2| := by
        rw [abs_mul, abs_of_nonneg (a := ρ2 ^ 6) (pow_nonneg (by linarith) 6)]
        have h6 : ρ2 ^ 6 ≤ 64 := by
          calc ρ2 ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by linarith) hρ2_hi 6
            _ = 64 := by norm_num
        calc |P1 - P2| * ρ2 ^ 6 ≤ |P1 - P2| * 64 := mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
          _ = 64 * |P1 - P2| := by ring
      have h2 : |P2 * (ρ2 ^ 6 - ρ1 ^ 6)| ≤ 384 * |p1 - p2| := by
        rw [abs_mul, abs_of_pos (a := P2) (by linarith)]
        have h6 := abs_pow_six_sub_le (a := ρ2) (b := ρ1)
          (by rw [abs_of_pos (by linarith)]; exact hρ2_hi)
          (by rw [abs_of_pos (by linarith)]; exact hρ1_hi)
        have hsub : |ρ2 - ρ1| = |p1 - p2| := by
          dsimp [ρ1, ρ2]; rw [show (ρMin + p2) - (ρMin + p1) = -(p1 - p2) by ring, abs_neg]
        rw [hsub] at h6
        have hnn : 0 ≤ |ρ2 ^ 6 - ρ1 ^ 6| := abs_nonneg _
        nlinarith only [hP2.1, hP2.2, h6, hnn]
      linarith [abs_add_le ((P1 - P2) * ρ2 ^ 6) (P2 * (ρ2 ^ 6 - ρ1 ^ 6))]
    have hden_ge : κ / 4096 ≤ κ * ρ1 ^ 6 * ρ2 ^ 6 := by
      have h1 : (1 / 64 : ℝ) ≤ ρ1 ^ 6 := by
        calc (1 / 64 : ℝ) = (1 / 2) ^ 6 := by norm_num
          _ ≤ ρ1 ^ 6 := pow_le_pow_left₀ (by norm_num) hρ1_lo 6
      have h2 : (1 / 64 : ℝ) ≤ ρ2 ^ 6 := by
        calc (1 / 64 : ℝ) = (1 / 2) ^ 6 := by norm_num
          _ ≤ ρ2 ^ 6 := pow_le_pow_left₀ (by norm_num) hρ2_lo 6
      have h3 : (1 / 4096 : ℝ) ≤ ρ1 ^ 6 * ρ2 ^ 6 := by nlinarith only [h1, h2]
      have := mul_le_mul_of_nonneg_left h3 κ_pos.le
      linarith
    rw [div_le_iff₀ hden_pos]
    have hnn : 0 ≤ 64 * |P1 - P2| + 384 * |p1 - p2| := by positivity
    have hnn2 : 0 ≤ (4096 / κ) * (64 * |P1 - P2| + 384 * |p1 - p2|) :=
      mul_nonneg (div_nonneg (by norm_num) κ_pos.le) hnn
    calc |P1 * ρ2 ^ 6 - P2 * ρ1 ^ 6| ≤ 64 * |P1 - P2| + 384 * |p1 - p2| := hnum
      _ = ((4096 / κ) * (64 * |P1 - P2| + 384 * |p1 - p2|)) * (κ / 4096) := by field_simp [κ_pos.ne']
      _ ≤ ((4096 / κ) * (64 * |P1 - P2| + 384 * |p1 - p2|)) * (κ * ρ1 ^ 6 * ρ2 ^ 6) :=
          mul_le_mul_of_nonneg_left hden_ge hnn2
  have hsqrt_pos : 0 < 2 * Real.sqrt ((128 * κ)⁻¹) := by have := κ_pos; positivity
  have hsum_ge : 2 * Real.sqrt ((128 * κ)⁻¹) ≤ Real.sqrt a1 + Real.sqrt a2 := by
    have h1 := Real.sqrt_le_sqrt ha1_ge
    have h2 := Real.sqrt_le_sqrt ha2_ge
    linarith
  have hsq_eq : |Real.sqrt a1 - Real.sqrt a2| * (Real.sqrt a1 + Real.sqrt a2) = |a1 - a2| := by
    rw [← abs_of_pos (lt_of_lt_of_le hsqrt_pos hsum_ge), ← abs_mul]
    congr 1
    have h1 := Real.sq_sqrt (le_trans (by have := κ_pos; positivity) ha1_ge)
    have h2 := Real.sq_sqrt (le_trans (by have := κ_pos; positivity) ha2_ge)
    nlinarith only [h1, h2]
  rw [le_div_iff₀ hsqrt_pos]
  calc |Real.sqrt a1 - Real.sqrt a2| * (2 * Real.sqrt ((128 * κ)⁻¹))
      ≤ |Real.sqrt a1 - Real.sqrt a2| * (Real.sqrt a1 + Real.sqrt a2) :=
        mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
    _ = |a1 - a2| := hsq_eq
    _ ≤ (4096 / κ) * (64 * |P1 - P2| + 384 * |p1 - p2|) := ha_sub

lemma contractingWith_TmapGS {σ δ α : ℝ} (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) (hα : 0 ≤ α ∧ α ≤ 1) :
    ContractingWith (1 / 2 : NNReal) (TmapGS σ δ α hσ hδ hα) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_⟩
  set d : ℝ := dist x₁ x₂
  have hd_eq : dist x₁.1 x₂.1 = d := rfl
  have hd_nn : 0 ≤ d := dist_nonneg
  have hc₁ := continuousOn_PFunc_and_fRHS hσ hδ hα x₁.2
  have hc₂ := continuousOn_PFunc_and_fRHS hσ hδ hα x₂.2
  have hMnn : 0 ≤ M₀ * δ := mul_nonneg M₀_pos.le hδ.1.le
  have hLnn : 0 ≤ L_f * δ * d := by have := L_f_pos; have := hδ.1; positivity
  -- Coordinate 1: p_new
  have hp_pt : ∀ τ ≤ 0, |pNewFn σ δ α x₁.1 τ - pNewFn σ δ α x₂.1 τ| ≤ 3 * L_f * δ * d := by
    intro τ hτ
    unfold pNewFn
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsub := (greenOp_sub hc₁.2.2 hc₂.2.2 hMnn hMnn
      (fun s hs => abs_fRHS_le hσ hδ hα x₁.2 hs) (fun s hs => abs_fRHS_le hσ hδ hα x₂.2 hs) hτ).1
    rw [← hsub]
    have hbd := abs_greenOp_le (hc₁.2.2.sub hc₂.2.2) hLnn
      (fun s hs => by simpa [hd_eq, mul_assoc, mul_left_comm, mul_comm] using abs_fRHS_sub_le hσ hδ hα x₁.2 x₂.2 hs) hτ
    have hexp : Real.exp (-τ) * Real.exp τ = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-τ) * |greenOp (fun s => fRHS σ δ α x₁.1 s - fRHS σ δ α x₂.1 s) τ|
        ≤ Real.exp (-τ) * (3 * (L_f * δ * d) * Real.exp τ) := mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
      _ = 3 * L_f * δ * d * (Real.exp (-τ) * Real.exp τ) := by ring
      _ = 3 * L_f * δ * d := by rw [hexp, mul_one]
  -- Coordinate 2: q_new
  have hq_pt : ∀ τ ≤ 0, |qNewFn σ δ α x₁.1 τ - qNewFn σ δ α x₂.1 τ| ≤ 48 * L_f * δ * d := by
    intro τ hτ
    unfold qNewFn
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsub := (greenOp_sub hc₁.2.2 hc₂.2.2 hMnn hMnn
      (fun s hs => abs_fRHS_le hσ hδ hα x₁.2 hs) (fun s hs => abs_fRHS_le hσ hδ hα x₂.2 hs) hτ).2
    rw [← hsub]
    have hbd := abs_greenOp'_le (hc₁.2.2.sub hc₂.2.2) hLnn
      (fun s hs => by simpa [hd_eq, mul_assoc, mul_left_comm, mul_comm] using abs_fRHS_sub_le hσ hδ hα x₁.2 x₂.2 hs) hτ
    have hexp : Real.exp (-τ) * Real.exp τ = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-τ) * |greenOp' (fun s => fRHS σ δ α x₁.1 s - fRHS σ δ α x₂.1 s) τ|
        ≤ Real.exp (-τ) * (48 * (L_f * δ * d) * Real.exp τ) := mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
      _ = 48 * L_f * δ * d * (Real.exp (-τ) * Real.exp τ) := by ring
      _ = 48 * L_f * δ * d := by rw [hexp, mul_one]
  -- Coordinate 3: w_new
  have hw_pt : ∀ τ ≤ 0, |wNewFn σ δ α x₁.1 τ - wNewFn σ δ α x₂.1 τ| ≤ L_P * δ * d := by
    intro τ hτ
    unfold wNewFn
    have hP_bd : ∀ y ∈ BallSet δ, IntegrableOn (fun s => Real.exp (2 * s) * PFunc σ δ α y s) (Set.Iic τ) volume := by
      intro y hy
      have hcy := (continuousOn_PFunc_and_fRHS hσ hδ hα hy).1
      have hdom := (integrableOn_and_integral_exp_mul_Iic two_pos τ).1.const_mul 2
      refine Integrable.mono' hdom
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcy).mono
          (Set.Iic_subset_Iic.mpr hτ) |>.aestronglyMeasurable measurableSet_Iic) ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
      have hs0 := le_trans hs hτ
      have h1 := (abs_BFunc_and_PFunc_sub_one hσ hδ hα hy hs0).2
      have h2 : C_P0 * δ * Real.exp s ≤ 1 / 2 := by
        calc C_P0 * δ * Real.exp s ≤ C_P0 * δ * 1 :=
              mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hs0) (by have := C_P0_pos; have := hδ.1; positivity)
          _ ≤ 1 / 2 := by linarith [hδ.2.2.2.2.1]
      have hP2 : |PFunc σ δ α y s| ≤ 2 := by
        have ha := abs_le.mp (h1.trans h2); rw [abs_le]; constructor <;> linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      nlinarith [Real.exp_pos (2 * s)]
    rw [← mul_sub, ← integral_sub (hP_bd x₁.1 x₁.2) (hP_bd x₂.1 x₂.2), abs_mul, abs_of_pos (Real.exp_pos _)]
    have hi3 := integrableOn_and_integral_exp_mul_Iic (α := 3) (by norm_num) τ
    have hmono : |∫ s in Set.Iic τ, (Real.exp (2 * s) * PFunc σ δ α x₁.1 s - Real.exp (2 * s) * PFunc σ δ α x₂.1 s)| ≤
        ∫ s in Set.Iic τ, L_P * δ * d * Real.exp (3 * s) := by
      calc _ = ‖∫ s in Set.Iic τ, (Real.exp (2 * s) * PFunc σ δ α x₁.1 s - Real.exp (2 * s) * PFunc σ δ α x₂.1 s)‖ := rfl
        _ ≤ ∫ s in Set.Iic τ, ‖Real.exp (2 * s) * PFunc σ δ α x₁.1 s - Real.exp (2 * s) * PFunc σ δ α x₂.1 s‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Iic τ, L_P * δ * d * Real.exp (3 * s) := by
            refine setIntegral_mono_on ((hP_bd x₁.1 x₁.2).sub (hP_bd x₂.1 x₂.2)).norm
              (hi3.1.const_mul _) measurableSet_Iic fun s hs => ?_
            rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hPs := abs_PFunc_sub_le hσ hδ hα x₁.2 x₂.2 (le_trans hs hτ)
            have he3 : Real.exp (2 * s) * Real.exp s = Real.exp (3 * s) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.exp (2 * s) * |PFunc σ δ α x₁.1 s - PFunc σ δ α x₂.1 s|
                ≤ Real.exp (2 * s) * (L_P * δ * Real.exp s * d) :=
                  mul_le_mul_of_nonneg_left hPs (Real.exp_pos _).le
              _ = L_P * δ * d * (Real.exp (2 * s) * Real.exp s) := by ring
              _ = L_P * δ * d * Real.exp (3 * s) := by rw [he3]
    rw [integral_const_mul, hi3.2] at hmono
    have he2 : Real.exp (-τ) * Real.exp (3 * τ) = Real.exp (2 * τ) := by rw [← Real.exp_add]; congr 1; ring
    have he2_le : Real.exp (2 * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc Real.exp (-τ) * _ ≤ Real.exp (-τ) * (L_P * δ * d * (Real.exp (3 * τ) / 3)) :=
          mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
      _ = (L_P * δ * d) * (Real.exp (2 * τ) / 3) := by
          calc _ = (L_P * δ * d) * ((Real.exp (-τ) * Real.exp (3 * τ)) / 3) := by ring
            _ = _ := by rw [he2]
      _ ≤ (L_P * δ * d) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by have := L_P_pos; have := hδ.1; positivity)
      _ = L_P * δ * d := mul_one _
  -- Coordinate 4: lam_new (Gauss–Seidel!)
  have hlam_pt : |lamNewVal σ δ α x₁.1 - lamNewVal σ δ α x₂.1| ≤ L_lam * δ * d := by
    have hb₁ := pNew_qNew_wNew_bounds hσ hδ hα x₁.2
    have hb₂ := pNew_qNew_wNew_bounds hσ hδ hα x₂.2
    have hP1_sub : |PFunc σ δ α x₁.1 0 - 1| ≤ 1 / 2 := by
      have := (abs_BFunc_and_PFunc_sub_one hσ hδ hα x₁.2 le_rfl).2
      simpa using this.trans (by simpa using hδ.2.2.2.2.1)
    have hP2_sub : |PFunc σ δ α x₂.1 0 - 1| ≤ 1 / 2 := by
      have := (abs_BFunc_and_PFunc_sub_one hσ hδ hα x₂.2 le_rfl).2
      simpa using this.trans (by simpa using hδ.2.2.2.2.1)
    have hP1_bd : 1 / 2 ≤ PFunc σ δ α x₁.1 0 ∧ PFunc σ δ α x₁.1 0 ≤ 2 :=
      ⟨by linarith [(abs_le.mp hP1_sub).1], by linarith [(abs_le.mp hP1_sub).2]⟩
    have hP2_bd : 1 / 2 ≤ PFunc σ δ α x₂.1 0 ∧ PFunc σ δ α x₂.1 0 ≤ 2 :=
      ⟨by linarith [(abs_le.mp hP2_sub).1], by linarith [(abs_le.mp hP2_sub).2]⟩
    have hp1_q : |pNewFn σ δ α x₁.1 0| ≤ 1 / 4 := (hb₁.1.2 0 le_rfl).trans hδ.2.2.2.1
    have hp2_q : |pNewFn σ δ α x₂.1 0| ≤ 1 / 4 := (hb₂.1.2 0 le_rfl).trans hδ.2.2.2.1
    have hmain := abs_lamNew_sub_le hP1_bd hP2_bd hp1_q hp2_q
    have hP0 : |PFunc σ δ α x₁.1 0 - PFunc σ δ α x₂.1 0| ≤ L_P * δ * d := by
      simpa [hd_eq] using abs_PFunc_sub_le hσ hδ hα x₁.2 x₂.2 le_rfl
    have hp0 := hp_pt 0 le_rfl
    unfold lamNewVal L_lam
    have hpos : 0 ≤ (4096 / κ) / (2 * Real.sqrt ((128 * κ)⁻¹)) := by have := κ_pos; positivity
    have hsum : 64 * |PFunc σ δ α x₁.1 0 - PFunc σ δ α x₂.1 0| +
        384 * |pNewFn σ δ α x₁.1 0 - pNewFn σ δ α x₂.1 0| ≤ (64 * L_P + 1152 * L_f) * δ * d := by
      linarith
    calc |Real.sqrt (PFunc σ δ α x₁.1 0 / (κ * (ρMin + pNewFn σ δ α x₁.1 0) ^ 6)) -
            Real.sqrt (PFunc σ δ α x₂.1 0 / (κ * (ρMin + pNewFn σ δ α x₂.1 0) ^ 6))|
        ≤ (4096 / κ) * (64 * |PFunc σ δ α x₁.1 0 - PFunc σ δ α x₂.1 0| +
            384 * |pNewFn σ δ α x₁.1 0 - pNewFn σ δ α x₂.1 0|) / (2 * Real.sqrt ((128 * κ)⁻¹)) := hmain
      _ = ((4096 / κ) / (2 * Real.sqrt ((128 * κ)⁻¹))) *
            (64 * |PFunc σ δ α x₁.1 0 - PFunc σ δ α x₂.1 0| +
              384 * |pNewFn σ δ α x₁.1 0 - pNewFn σ δ α x₂.1 0|) := by ring
      _ ≤ ((4096 / κ) / (2 * Real.sqrt ((128 * κ)⁻¹))) * ((64 * L_P + 1152 * L_f) * δ * d) :=
          mul_le_mul_of_nonneg_left hsum hpos
      _ = (4096 / κ) * (64 * L_P + 1152 * L_f) / (2 * Real.sqrt ((128 * κ)⁻¹)) * δ * d := by ring
  -- Assemble max distance on State
  rw [Subtype.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
  have h12 : ((1 / 2 : NNReal) : ℝ) * d = (1 / 2 : ℝ) * d := by norm_num
  rw [h12]
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  · refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun t => ?_
    change |pNewFn σ δ α x₁.1 t.1 - pNewFn σ δ α x₂.1 t.1| ≤ (1 / 2 : ℝ) * d
    have hL : 3 * L_f * δ ≤ 1 / 2 := by linarith [hδ.2.2.2.2.2.2.2.2.1, L_f_pos, hδ.1]
    exact (hp_pt t.1 t.2).trans (mul_le_mul_of_nonneg_right hL hd_nn)
  · refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun t => ?_
    change |qNewFn σ δ α x₁.1 t.1 - qNewFn σ δ α x₂.1 t.1| ≤ (1 / 2 : ℝ) * d
    exact (hq_pt t.1 t.2).trans (mul_le_mul_of_nonneg_right hδ.2.2.2.2.2.2.2.2.1 hd_nn)
  · refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun t => ?_
    change |wNewFn σ δ α x₁.1 t.1 - wNewFn σ δ α x₂.1 t.1| ≤ (1 / 2 : ℝ) * d
    exact (hw_pt t.1 t.2).trans (mul_le_mul_of_nonneg_right hδ.2.2.2.2.2.2.2.1 hd_nn)
  · change |lamNewVal σ δ α x₁.1 - lamNewVal σ δ α x₂.1| ≤ (1 / 2 : ℝ) * d
    exact hlam_pt.trans (mul_le_mul_of_nonneg_right hδ.2.2.2.2.2.2.2.2.2 hd_nn)

/-! ### Continuous dependence of the fixed point on `α ∈ [0, 1]` -/

lemma abs_PFunc_sub_α_le {σ δ α₁ α₂ : ℝ} (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ)
    (hα₁ : 0 ≤ α₁ ∧ α₁ ≤ 1) (hα₂ : 0 ≤ α₂ ∧ α₂ ≤ 1)
    {x : State} (hx : x ∈ BallSet δ) {τ : ℝ} (hτ : τ ≤ 0) :
    |PFunc σ δ α₁ x τ - PFunc σ δ α₂ x τ| ≤ 5000 * Λ ^ 3 * Real.exp τ * |α₁ - α₂| := by
  set dα : ℝ := |α₁ - α₂|
  have hd_nn : 0 ≤ dα := abs_nonneg _
  have hsb₁ := state_bounds hσ hδ hα₁ hx
  have hsb₂ := state_bounds hσ hδ hα₂ hx
  have hB₁ := (abs_BFunc_and_PFunc_sub_one hσ hδ hα₁ hx hτ).1
  have hint₁ := integrableOn_Q_and_B hσ hδ hα₁ hx hτ
  have hint₂ := integrableOn_Q_and_B hσ hδ hα₂ hx hτ
  have hσ_abs : |σ| = 1 := by
    have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    nlinarith [abs_nonneg σ]
  have hΛ1 : 1 ≤ Λ := one_le_Λ
  have hΛ_cu : 1 ≤ Λ ^ 3 := by
    calc (1 : ℝ) = 1 ^ 3 := by norm_num
      _ ≤ Λ ^ 3 := pow_le_pow_left₀ zero_le_one hΛ1 3
  set ε : ℝ := δ * x.2.2.2
  have hr_sub : ∀ s ≤ 0, |rRad σ δ α₁ x.2.2.2 s - rRad σ δ α₂ x.2.2.2 s| ≤ Real.exp s * dα := by
    intro s _
    unfold rRad
    have heq : (1 + σ * (α₁ * δ * x.2.2.2) * Real.exp s) - (1 + σ * (α₂ * δ * x.2.2.2) * Real.exp s) =
        σ * (δ * x.2.2.2) * Real.exp s * (α₁ - α₂) := by ring
    rw [heq, abs_mul, abs_mul, abs_mul, hσ_abs, one_mul, abs_of_pos hsb₁.2.1.1, abs_of_pos (Real.exp_pos _)]
    have h1 : δ * x.2.2.2 ≤ 1 := by linarith [hsb₁.2.1.2]
    calc δ * x.2.2.2 * Real.exp s * dα ≤ 1 * Real.exp s * dα :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hd_nn
      _ = Real.exp s * dα := by ring
  have hr2_sub : ∀ s ≤ 0, |rRad σ δ α₁ x.2.2.2 s ^ 2 - rRad σ δ α₂ x.2.2.2 s ^ 2| ≤ 3 * Real.exp s * dα := by
    intro s hs
    have hfac : rRad σ δ α₁ x.2.2.2 s ^ 2 - rRad σ δ α₂ x.2.2.2 s ^ 2 =
        (rRad σ δ α₁ x.2.2.2 s + rRad σ δ α₂ x.2.2.2 s) * (rRad σ δ α₁ x.2.2.2 s - rRad σ δ α₂ x.2.2.2 s) := by ring
    rw [hfac, abs_mul]
    have hsum : |rRad σ δ α₁ x.2.2.2 s + rRad σ δ α₂ x.2.2.2 s| ≤ 3 := by
      have h1 := hsb₁.2.2.1 s hs; have h2 := hsb₂.2.2.1 s hs
      rw [abs_of_pos (by linarith)]; linarith
    calc |rRad σ δ α₁ x.2.2.2 s + rRad σ δ α₂ x.2.2.2 s| * |rRad σ δ α₁ x.2.2.2 s - rRad σ δ α₂ x.2.2.2 s|
        ≤ 3 * (Real.exp s * dα) := mul_le_mul hsum (hr_sub s hs) (abs_nonneg _) (by norm_num)
      _ = 3 * Real.exp s * dα := by ring
  have hinv_sub : |(rRad σ δ α₁ x.2.2.2 τ)⁻¹ ^ 2 - (rRad σ δ α₂ x.2.2.2 τ)⁻¹ ^ 2| ≤ 12 * Real.exp τ * dα := by
    have hr1 := hsb₁.2.2.1 τ hτ; have hr2 := hsb₂.2.2.1 τ hτ
    have hpos : 0 < rRad σ δ α₁ x.2.2.2 τ ^ 2 * rRad σ δ α₂ x.2.2.2 τ ^ 2 :=
      mul_pos (sq_pos_of_pos (by linarith [hr1.1])) (sq_pos_of_pos (by linarith [hr2.1]))
    have heq : (rRad σ δ α₁ x.2.2.2 τ)⁻¹ ^ 2 - (rRad σ δ α₂ x.2.2.2 τ)⁻¹ ^ 2 =
        (rRad σ δ α₂ x.2.2.2 τ ^ 2 - rRad σ δ α₁ x.2.2.2 τ ^ 2) /
          (rRad σ δ α₁ x.2.2.2 τ ^ 2 * rRad σ δ α₂ x.2.2.2 τ ^ 2) := by
      field_simp [(by linarith [hr1.1] : rRad σ δ α₁ x.2.2.2 τ ≠ 0), (by linarith [hr2.1] : rRad σ δ α₂ x.2.2.2 τ ≠ 0)]
    rw [heq, abs_div, abs_sub_comm, abs_of_pos hpos, div_le_iff₀ hpos]
    have h1s : 1 / 2 ≤ rRad σ δ α₁ x.2.2.2 τ ^ 2 := by nlinarith only [hr1.1]
    have h2s : 1 / 2 ≤ rRad σ δ α₂ x.2.2.2 τ ^ 2 := by nlinarith only [hr2.1]
    have hden : 1 / 4 ≤ rRad σ δ α₁ x.2.2.2 τ ^ 2 * rRad σ δ α₂ x.2.2.2 τ ^ 2 := by nlinarith only [h1s, h2s]
    have h2 := hr2_sub τ hτ
    have hnn : 0 ≤ Real.exp τ * dα := mul_nonneg (Real.exp_pos _).le hd_nn
    calc |rRad σ δ α₁ x.2.2.2 τ ^ 2 - rRad σ δ α₂ x.2.2.2 τ ^ 2|
        ≤ 3 * Real.exp τ * dα := h2
      _ = (12 * Real.exp τ * dα) * (1 / 4) := by ring
      _ ≤ (12 * Real.exp τ * dα) * (rRad σ δ α₁ x.2.2.2 τ ^ 2 * rRad σ δ α₂ x.2.2.2 τ ^ 2) :=
          mul_le_mul_of_nonneg_left hden (by linarith)
  have hBint_sub : Real.exp (-τ) * |∫ s in Set.Iic τ, (Bintegrand σ δ α₁ x s - Bintegrand σ δ α₂ x s)| ≤
      600 * Λ ^ 3 * Real.exp τ * dα := by
    have hi3 := integrableOn_and_integral_exp_mul_Iic (α := 3) (by norm_num) τ
    have hmono : |∫ s in Set.Iic τ, (Bintegrand σ δ α₁ x s - Bintegrand σ δ α₂ x s)| ≤
        ∫ s in Set.Iic τ, 1800 * Λ ^ 3 * dα * Real.exp (3 * s) := by
      calc |∫ s in Set.Iic τ, (Bintegrand σ δ α₁ x s - Bintegrand σ δ α₂ x s)|
          = ‖∫ s in Set.Iic τ, (Bintegrand σ δ α₁ x s - Bintegrand σ δ α₂ x s)‖ := rfl
        _ ≤ ∫ s in Set.Iic τ, ‖Bintegrand σ δ α₁ x s - Bintegrand σ δ α₂ x s‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Iic τ, 1800 * Λ ^ 3 * dα * Real.exp (3 * s) := by
            refine setIntegral_mono_on (hint₁.2.1.sub hint₂.2.1).norm
              (hi3.1.const_mul _) measurableSet_Iic fun s hs => ?_
            have hs0 : s ≤ 0 := le_trans hs hτ
            have hρ := hsb₁.2.2.2.1 s hs0
            have hw : |bcEval x.2.2.1 s| ≤ 2 := (abs_bcEval_le x.2.2.1 s).trans hx.2.2.1
            have hρ6 : ρFunc x.1 s ^ 6 ≤ 64 := by
              calc ρFunc x.1 s ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by linarith) hρ.2 6
                _ = 64 := by norm_num
            have hlam0 : 0 < x.2.2.2 := lt_of_lt_of_le (half_pos lam₀_pos) hsb₁.1.1
            have hlam3 : x.2.2.2 ^ 3 ≤ 8 * Λ ^ 3 := by
              calc x.2.2.2 ^ 3 ≤ (2 * Λ) ^ 3 := pow_le_pow_left₀ hlam0.le hsb₁.1.2 3
                _ = 8 * Λ ^ 3 := by ring
            have he3 : Real.exp (3 * s) ≤ Real.exp s := Real.exp_le_exp.mpr (by linarith)
            have hcore : |ε ^ 2 * Real.exp s * bcEval x.2.2.1 s -
                δ * x.2.2.2 ^ 3 * Real.exp (3 * s) * ρFunc x.1 s ^ 6| ≤ 600 * Λ ^ 3 * Real.exp s := by
              have ha1 : |ε ^ 2 * Real.exp s * bcEval x.2.2.1 s| ≤ 1 * Real.exp s := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
                have hε2 : ε ^ 2 ≤ 1 / 16 := by nlinarith only [hsb₁.2.1.1, hsb₁.2.1.2]
                calc ε ^ 2 * Real.exp s * |bcEval x.2.2.1 s| ≤ (1 / 16) * Real.exp s * 2 :=
                      mul_le_mul (mul_le_mul_of_nonneg_right hε2 (Real.exp_pos _).le) hw (abs_nonneg _)
                        (by positivity)
                  _ ≤ 1 * Real.exp s := by linarith [Real.exp_pos s]
              have ha2 : |δ * x.2.2.2 ^ 3 * Real.exp (3 * s) * ρFunc x.1 s ^ 6| ≤ 512 * Λ ^ 3 * Real.exp s := by
                rw [abs_mul, abs_mul, abs_of_pos (mul_pos hδ.1 (pow_pos hlam0 3)),
                  abs_of_pos (Real.exp_pos _), abs_of_nonneg (pow_nonneg (by linarith) 6)]
                have h1 : δ * x.2.2.2 ^ 3 ≤ 8 * Λ ^ 3 := by
                  calc δ * x.2.2.2 ^ 3 ≤ 1 * (8 * Λ ^ 3) :=
                        mul_le_mul hδ.2.1 hlam3 (pow_nonneg hlam0.le 3) zero_le_one
                    _ = 8 * Λ ^ 3 := one_mul _
                have h2 : δ * x.2.2.2 ^ 3 * Real.exp (3 * s) ≤ 8 * Λ ^ 3 * Real.exp s :=
                  mul_le_mul h1 he3 (Real.exp_pos _).le (by have := Λ_pos; positivity)
                calc δ * x.2.2.2 ^ 3 * Real.exp (3 * s) * ρFunc x.1 s ^ 6
                    ≤ (8 * Λ ^ 3 * Real.exp s) * 64 :=
                      mul_le_mul h2 hρ6 (pow_nonneg (by linarith) 6) (by have := Λ_pos; positivity)
                  _ = 512 * Λ ^ 3 * Real.exp s := by ring
              have hsub := abs_sub (ε ^ 2 * Real.exp s * bcEval x.2.2.1 s)
                (δ * x.2.2.2 ^ 3 * Real.exp (3 * s) * ρFunc x.1 s ^ 6)
              nlinarith only [hsub, ha1, ha2, hΛ_cu, Real.exp_pos s]
            have hrew : Bintegrand σ δ α₁ x s - Bintegrand σ δ α₂ x s =
                (rRad σ δ α₁ x.2.2.2 s ^ 2 - rRad σ δ α₂ x.2.2.2 s ^ 2) *
                  (ε ^ 2 * Real.exp s * bcEval x.2.2.1 s -
                    δ * x.2.2.2 ^ 3 * Real.exp (3 * s) * ρFunc x.1 s ^ 6) * Real.exp s := by
              unfold Bintegrand; dsimp [ε]; ring
            have hexp3 : Real.exp s * Real.exp s * Real.exp s = Real.exp (3 * s) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            rw [Real.norm_eq_abs, hrew, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
            calc |rRad σ δ α₁ x.2.2.2 s ^ 2 - rRad σ δ α₂ x.2.2.2 s ^ 2| *
                    |ε ^ 2 * Real.exp s * bcEval x.2.2.1 s -
                      δ * x.2.2.2 ^ 3 * Real.exp (3 * s) * ρFunc x.1 s ^ 6| * Real.exp s
                ≤ (3 * Real.exp s * dα) * (600 * Λ ^ 3 * Real.exp s) * Real.exp s :=
                  mul_le_mul_of_nonneg_right (mul_le_mul (hr2_sub s hs0) hcore (abs_nonneg _)
                    (by positivity)) (Real.exp_pos _).le
              _ = 1800 * Λ ^ 3 * dα * (Real.exp s * Real.exp s * Real.exp s) := by ring
              _ = 1800 * Λ ^ 3 * dα * Real.exp (3 * s) := by rw [hexp3]
    rw [integral_const_mul, hi3.2] at hmono
    have he2 : Real.exp (-τ) * Real.exp (3 * τ) = Real.exp (2 * τ) := by rw [← Real.exp_add]; congr 1; ring
    have he2_le : Real.exp (2 * τ) ≤ Real.exp τ := Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-τ) * |∫ s in Set.Iic τ, (Bintegrand σ δ α₁ x s - Bintegrand σ δ α₂ x s)|
        ≤ Real.exp (-τ) * (1800 * Λ ^ 3 * dα * (Real.exp (3 * τ) / 3)) :=
          mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
      _ = 600 * Λ ^ 3 * dα * (Real.exp (-τ) * Real.exp (3 * τ)) := by ring
      _ = 600 * Λ ^ 3 * dα * Real.exp (2 * τ) := by rw [he2]
      _ ≤ 600 * Λ ^ 3 * dα * Real.exp τ :=
          mul_le_mul_of_nonneg_left he2_le (by have := Λ_pos; positivity)
      _ = 600 * Λ ^ 3 * Real.exp τ * dα := by ring
  have hB_sub : |BFunc σ δ α₁ x τ - BFunc σ δ α₂ x τ| ≤ 602 * Λ ^ 3 * Real.exp τ * dα := by
    have hsub_int : (∫ s in Set.Iic τ, Bintegrand σ δ α₁ x s) - (∫ s in Set.Iic τ, Bintegrand σ δ α₂ x s) =
        ∫ s in Set.Iic τ, (Bintegrand σ δ α₁ x s - Bintegrand σ δ α₂ x s) := (integral_sub hint₁.2.1 hint₂.2.1).symm
    have hrew : BFunc σ δ α₁ x τ - BFunc σ δ α₂ x τ =
        (-σ * ε * Real.exp τ * (α₁ - α₂) - (2 / 3 : ℝ) * ε ^ 2 * Real.exp (2 * τ) * (α₁ ^ 2 - α₂ ^ 2)) +
        Real.exp (-τ) * ∫ s in Set.Iic τ, (Bintegrand σ δ α₁ x s - Bintegrand σ δ α₂ x s) := by
      unfold BFunc; dsimp [ε]; rw [← hsub_int]; ring
    rw [hrew]
    have h1 : |-σ * ε * Real.exp τ * (α₁ - α₂)| ≤ 1 * Real.exp τ * dα := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, hσ_abs, one_mul, abs_of_pos hsb₁.2.1.1, abs_of_pos (Real.exp_pos _)]
      have hε1 : ε ≤ 1 := by linarith [hsb₁.2.1.2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε1 (Real.exp_pos _).le) hd_nn
    have h2 : |(2 / 3 : ℝ) * ε ^ 2 * Real.exp (2 * τ) * (α₁ ^ 2 - α₂ ^ 2)| ≤ 1 * Real.exp τ * dα := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hα_sq : |α₁ ^ 2 - α₂ ^ 2| ≤ 2 * dα := by
        rw [show α₁ ^ 2 - α₂ ^ 2 = (α₁ + α₂) * (α₁ - α₂) by ring, abs_mul,
          abs_of_nonneg (by linarith [hα₁.1, hα₂.1])]
        exact mul_le_mul_of_nonneg_right (by linarith [hα₁.2, hα₂.2]) hd_nn
      have hε2 : ε ^ 2 ≤ 1 / 16 := by nlinarith only [hsb₁.2.1.1, hsb₁.2.1.2]
      have he2 : Real.exp (2 * τ) ≤ Real.exp τ := Real.exp_le_exp.mpr (by linarith)
      have hpre : (2 / 3 : ℝ) * ε ^ 2 * Real.exp (2 * τ) ≤ (1 / 2 : ℝ) * Real.exp τ := by
        have h' : ε ^ 2 * Real.exp (2 * τ) ≤ (1 / 16) * Real.exp τ :=
          mul_le_mul hε2 he2 (Real.exp_pos _).le (by norm_num)
        nlinarith only [h', Real.exp_pos τ]
      calc (2 / 3 : ℝ) * ε ^ 2 * Real.exp (2 * τ) * |α₁ ^ 2 - α₂ ^ 2|
          ≤ ((1 / 2 : ℝ) * Real.exp τ) * (2 * dα) := mul_le_mul hpre hα_sq (abs_nonneg _) (by positivity)
        _ = 1 * Real.exp τ * dα := by ring
    have t1 := abs_add_le (-σ * ε * Real.exp τ * (α₁ - α₂) -
        (2 / 3 : ℝ) * ε ^ 2 * Real.exp (2 * τ) * (α₁ ^ 2 - α₂ ^ 2))
      (Real.exp (-τ) * ∫ s in Set.Iic τ, (Bintegrand σ δ α₁ x s - Bintegrand σ δ α₂ x s))
    have t2 := abs_sub (-σ * ε * Real.exp τ * (α₁ - α₂))
      ((2 / 3 : ℝ) * ε ^ 2 * Real.exp (2 * τ) * (α₁ ^ 2 - α₂ ^ 2))
    rw [abs_mul, abs_of_pos (Real.exp_pos (-τ))] at t1
    have hnn : 0 ≤ Real.exp τ * dα := mul_nonneg (Real.exp_pos _).le hd_nn
    nlinarith only [t1, t2, h1, h2, hBint_sub, hΛ_cu, hnn]
  rw [PFunc_eq_one_add hσ hδ hα₁ hx hτ, PFunc_eq_one_add hσ hδ hα₂ hx hτ]
  have hrew : (1 + (rRad σ δ α₁ x.2.2.2 τ)⁻¹ ^ 2 * BFunc σ δ α₁ x τ) -
      (1 + (rRad σ δ α₂ x.2.2.2 τ)⁻¹ ^ 2 * BFunc σ δ α₂ x τ) =
      ((rRad σ δ α₁ x.2.2.2 τ)⁻¹ ^ 2 - (rRad σ δ α₂ x.2.2.2 τ)⁻¹ ^ 2) * BFunc σ δ α₁ x τ +
      (rRad σ δ α₂ x.2.2.2 τ)⁻¹ ^ 2 * (BFunc σ δ α₁ x τ - BFunc σ δ α₂ x τ) := by ring
  rw [hrew]
  have hr2_inv : (rRad σ δ α₂ x.2.2.2 τ)⁻¹ ^ 2 ≤ 2 := by
    have h1 := (hsb₂.2.2.1 τ hτ).1
    have h2 : (rRad σ δ α₂ x.2.2.2 τ)⁻¹ ≤ 4 / 3 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    have hnn := inv_nonneg.mpr (by linarith : 0 ≤ rRad σ δ α₂ x.2.2.2 τ)
    nlinarith only [h2, hnn]
  have hB1_le : |BFunc σ δ α₁ x τ| ≤ 300 * Λ ^ 3 := by
    have he1 : Real.exp τ ≤ 1 := Real.exp_le_one_iff.mpr hτ
    have h1 : δ * Real.exp τ ≤ 1 := by
      calc δ * Real.exp τ ≤ 1 * 1 := mul_le_mul hδ.2.1 he1 (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    calc |BFunc σ δ α₁ x τ| ≤ 300 * Λ ^ 3 * (δ * Real.exp τ) := by linarith [hB₁]
      _ ≤ 300 * Λ ^ 3 * 1 := mul_le_mul_of_nonneg_left h1 (by have := Λ_pos; positivity)
      _ = 300 * Λ ^ 3 := mul_one _
  have htermA : |((rRad σ δ α₁ x.2.2.2 τ)⁻¹ ^ 2 - (rRad σ δ α₂ x.2.2.2 τ)⁻¹ ^ 2) * BFunc σ δ α₁ x τ| ≤
      3600 * Λ ^ 3 * Real.exp τ * dα := by
    rw [abs_mul]
    calc _ ≤ (12 * Real.exp τ * dα) * (300 * Λ ^ 3) :=
          mul_le_mul hinv_sub hB1_le (abs_nonneg _) (by positivity)
      _ = 3600 * Λ ^ 3 * Real.exp τ * dα := by ring
  have htermB : |(rRad σ δ α₂ x.2.2.2 τ)⁻¹ ^ 2 * (BFunc σ δ α₁ x τ - BFunc σ δ α₂ x τ)| ≤
      1204 * Λ ^ 3 * Real.exp τ * dα := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc _ ≤ 2 * (602 * Λ ^ 3 * Real.exp τ * dα) := mul_le_mul hr2_inv hB_sub (abs_nonneg _) zero_le_two
      _ = 1204 * Λ ^ 3 * Real.exp τ * dα := by ring
  have htri := abs_add_le (((rRad σ δ α₁ x.2.2.2 τ)⁻¹ ^ 2 - (rRad σ δ α₂ x.2.2.2 τ)⁻¹ ^ 2) * BFunc σ δ α₁ x τ)
    ((rRad σ δ α₂ x.2.2.2 τ)⁻¹ ^ 2 * (BFunc σ δ α₁ x τ - BFunc σ δ α₂ x τ))
  have hpos : 0 ≤ Λ ^ 3 * Real.exp τ * dα := by have := Λ_pos; positivity
  linarith

lemma abs_fRHS_sub_α_le {σ δ α₁ α₂ : ℝ} (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ)
    (hα₁ : 0 ≤ α₁ ∧ α₁ ≤ 1) (hα₂ : 0 ≤ α₂ ∧ α₂ ≤ 1)
    {x : State} (hx : x ∈ BallSet δ) {τ : ℝ} (hτ : τ ≤ 0) :
    |fRHS σ δ α₁ x τ - fRHS σ δ α₂ x τ| ≤ 3000000 * Λ ^ 3 * Real.exp τ * |α₁ - α₂| := by
  set dα : ℝ := |α₁ - α₂|
  have hd_nn : 0 ≤ dα := abs_nonneg _
  have hsb₁ := state_bounds hσ hδ hα₁ hx
  have hsb₂ := state_bounds hσ hδ hα₂ hx
  have hP₁ := (abs_BFunc_and_PFunc_sub_one hσ hδ hα₁ hx hτ).2
  have hP₂ := (abs_BFunc_and_PFunc_sub_one hσ hδ hα₂ hx hτ).2
  have hPsub := abs_PFunc_sub_α_le hσ hδ hα₁ hα₂ hx hτ
  have hσ_abs : |σ| = 1 := by
    have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    nlinarith [abs_nonneg σ]
  have he : 0 < Real.exp τ ∧ Real.exp τ ≤ 1 := ⟨Real.exp_pos τ, Real.exp_le_one_iff.mpr hτ⟩
  have hΛ_cu : 1 ≤ Λ ^ 3 := by
    calc (1 : ℝ) = 1 ^ 3 := by norm_num
      _ ≤ Λ ^ 3 := pow_le_pow_left₀ zero_le_one one_le_Λ 3
  have hrew : fRHS σ δ α₁ x τ - fRHS σ δ α₂ x τ =
      (PFunc σ δ α₂ x τ ^ 2 - PFunc σ δ α₁ x τ ^ 2) * (ρFunc x.1 τ)⁻¹ ^ 7 -
      ((σ * (α₁ * δ * x.2.2.2) * Real.exp τ / rRad σ δ α₁ x.2.2.2 τ -
        σ * (α₂ * δ * x.2.2.2) * Real.exp τ / rRad σ δ α₂ x.2.2.2 τ) *
        (ρFunc x.1 τ + 2 * ρ'Func x.2.1 τ)) := by
    unfold fRHS; ring
  rw [hrew]
  have hP1_le : |PFunc σ δ α₁ x τ| ≤ 2 := by
    have h' : |PFunc σ δ α₁ x τ - 1| ≤ 1 / 2 := by
      calc |PFunc σ δ α₁ x τ - 1| ≤ C_P0 * δ * Real.exp τ := hP₁
        _ ≤ C_P0 * δ * 1 := mul_le_mul_of_nonneg_left he.2 (by have := C_P0_pos; have := hδ.1; positivity)
        _ ≤ 1 / 2 := by linarith [hδ.2.2.2.2.1]
    have ha := abs_le.mp h'; rw [abs_le]; constructor <;> linarith
  have hP2_le : |PFunc σ δ α₂ x τ| ≤ 2 := by
    have h' : |PFunc σ δ α₂ x τ - 1| ≤ 1 / 2 := by
      calc |PFunc σ δ α₂ x τ - 1| ≤ C_P0 * δ * Real.exp τ := hP₂
        _ ≤ C_P0 * δ * 1 := mul_le_mul_of_nonneg_left he.2 (by have := C_P0_pos; have := hδ.1; positivity)
        _ ≤ 1 / 2 := by linarith [hδ.2.2.2.2.1]
    have ha := abs_le.mp h'; rw [abs_le]; constructor <;> linarith
  have hinv7 : |(ρFunc x.1 τ)⁻¹ ^ 7| ≤ 128 := by
    have hpos : 0 < ρFunc x.1 τ := by linarith [(hsb₁.2.2.2.1 τ hτ).1]
    rw [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hpos.le) 7)]
    have hinv : (ρFunc x.1 τ)⁻¹ ≤ 2 := (inv_le_comm₀ hpos two_pos).mpr (by linarith [(hsb₁.2.2.2.1 τ hτ).1])
    calc (ρFunc x.1 τ)⁻¹ ^ 7 ≤ 2 ^ 7 := pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hinv 7
      _ = 128 := by norm_num
  have hA : |(PFunc σ δ α₂ x τ ^ 2 - PFunc σ δ α₁ x τ ^ 2) * (ρFunc x.1 τ)⁻¹ ^ 7| ≤
      2560000 * Λ ^ 3 * Real.exp τ * dα := by
    have hsq : |PFunc σ δ α₂ x τ ^ 2 - PFunc σ δ α₁ x τ ^ 2| ≤ 20000 * Λ ^ 3 * Real.exp τ * dα := by
      rw [show PFunc σ δ α₂ x τ ^ 2 - PFunc σ δ α₁ x τ ^ 2 =
        (PFunc σ δ α₂ x τ + PFunc σ δ α₁ x τ) * (PFunc σ δ α₂ x τ - PFunc σ δ α₁ x τ) by ring, abs_mul, abs_sub_comm]
      have hsum : |PFunc σ δ α₂ x τ + PFunc σ δ α₁ x τ| ≤ 4 := by
        linarith [abs_add_le (PFunc σ δ α₂ x τ) (PFunc σ δ α₁ x τ)]
      calc _ ≤ 4 * (5000 * Λ ^ 3 * Real.exp τ * dα) := mul_le_mul hsum hPsub (abs_nonneg _) (by norm_num)
        _ = 20000 * Λ ^ 3 * Real.exp τ * dα := by ring
    rw [abs_mul]
    calc _ ≤ (20000 * Λ ^ 3 * Real.exp τ * dα) * 128 :=
          mul_le_mul hsq hinv7 (abs_nonneg _) (by have := Λ_pos; positivity)
      _ = 2560000 * Λ ^ 3 * Real.exp τ * dα := by ring
  have hB : |(σ * (α₁ * δ * x.2.2.2) * Real.exp τ / rRad σ δ α₁ x.2.2.2 τ -
      σ * (α₂ * δ * x.2.2.2) * Real.exp τ / rRad σ δ α₂ x.2.2.2 τ) *
      (ρFunc x.1 τ + 2 * ρ'Func x.2.1 τ)| ≤ 3 * Real.exp τ * dα := by
    have hr1 := (hsb₁.2.2.1 τ hτ).1; have hr2 := (hsb₂.2.2.1 τ hτ).1
    have hpos : 0 < rRad σ δ α₁ x.2.2.2 τ * rRad σ δ α₂ x.2.2.2 τ := mul_pos (by linarith) (by linarith)
    have hsub_eq : σ * (α₁ * δ * x.2.2.2) * Real.exp τ / rRad σ δ α₁ x.2.2.2 τ -
        σ * (α₂ * δ * x.2.2.2) * Real.exp τ / rRad σ δ α₂ x.2.2.2 τ =
        (σ * (δ * x.2.2.2) * Real.exp τ * (α₁ - α₂)) /
          (rRad σ δ α₁ x.2.2.2 τ * rRad σ δ α₂ x.2.2.2 τ) := by
      have hr1ne : rRad σ δ α₁ x.2.2.2 τ ≠ 0 := by linarith
      have hr2ne : rRad σ δ α₂ x.2.2.2 τ ≠ 0 := by linarith
      field_simp [hr1ne, hr2ne]
      unfold rRad; ring
    have hφ : |σ * (α₁ * δ * x.2.2.2) * Real.exp τ / rRad σ δ α₁ x.2.2.2 τ -
        σ * (α₂ * δ * x.2.2.2) * Real.exp τ / rRad σ δ α₂ x.2.2.2 τ| ≤ Real.exp τ * dα := by
      rw [hsub_eq, abs_div, abs_of_pos hpos, abs_mul, abs_mul, abs_mul, hσ_abs, one_mul,
        abs_of_pos hsb₁.2.1.1, abs_of_pos he.1, div_le_iff₀ hpos]
      have hden : 1 / 4 ≤ rRad σ δ α₁ x.2.2.2 τ * rRad σ δ α₂ x.2.2.2 τ := by nlinarith only [hr1, hr2]
      have hnn : 0 ≤ Real.exp τ * dα := mul_nonneg he.1.le hd_nn
      calc δ * x.2.2.2 * Real.exp τ * dα ≤ (1 / 4) * (Real.exp τ * dα) := by
            have := mul_le_mul_of_nonneg_right hsb₁.2.1.2 hnn; linarith
        _ ≤ (Real.exp τ * dα) * (rRad σ δ α₁ x.2.2.2 τ * rRad σ δ α₂ x.2.2.2 τ) := by
            have := mul_le_mul_of_nonneg_left hden hnn; linarith
    rw [abs_mul]
    calc _ ≤ (Real.exp τ * dα) * 3 := mul_le_mul hφ (hsb₁.2.2.2.2 τ hτ) (abs_nonneg _) (by positivity)
      _ = 3 * Real.exp τ * dα := by ring
  have htri := abs_sub ((PFunc σ δ α₂ x τ ^ 2 - PFunc σ δ α₁ x τ ^ 2) * (ρFunc x.1 τ)⁻¹ ^ 7)
    ((σ * (α₁ * δ * x.2.2.2) * Real.exp τ / rRad σ δ α₁ x.2.2.2 τ -
      σ * (α₂ * δ * x.2.2.2) * Real.exp τ / rRad σ δ α₂ x.2.2.2 τ) *
      (ρFunc x.1 τ + 2 * ρ'Func x.2.1 τ))
  have hnn : 0 ≤ Real.exp τ * dα := mul_nonneg he.1.le hd_nn
  nlinarith only [htri, hA, hB, hΛ_cu, hnn]

lemma exists_lip_TmapGS_α {σ δ : ℝ} (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁ ∧ α₁ ≤ 1) (hα₂ : 0 ≤ α₂ ∧ α₂ ≤ 1) (x : BallSet δ),
      dist (TmapGS σ δ α₁ hσ hδ hα₁ x) (TmapGS σ δ α₂ hσ hδ hα₂ x) ≤ C * |α₁ - α₂| := by
  set C_fα : ℝ := 3000000 * Λ ^ 3
  set C_Pα : ℝ := 5000 * Λ ^ 3
  set C_lamα : ℝ := (4096 / κ) * (64 * C_Pα + 1152 * C_fα) / (2 * Real.sqrt ((128 * κ)⁻¹))
  set C : ℝ := max (48 * C_fα) (max C_Pα C_lamα)
  have hCf_nn : 0 ≤ C_fα := by have := Λ_pos; positivity
  have hCP_nn : 0 ≤ C_Pα := by have := Λ_pos; positivity
  have hClam_nn : 0 ≤ C_lamα := by have := κ_pos; positivity
  have hC_nn : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C, hC_nn, fun {α₁ α₂} hα₁ hα₂ x => ?_⟩
  set dα : ℝ := |α₁ - α₂|
  have hd_nn : 0 ≤ dα := abs_nonneg _
  have hc₁ := continuousOn_PFunc_and_fRHS hσ hδ hα₁ x.2
  have hc₂ := continuousOn_PFunc_and_fRHS hσ hδ hα₂ x.2
  have hMnn : 0 ≤ M₀ * δ := mul_nonneg M₀_pos.le hδ.1.le
  have hp_pt : ∀ τ ≤ 0, |pNewFn σ δ α₁ x.1 τ - pNewFn σ δ α₂ x.1 τ| ≤ 3 * C_fα * dα := by
    intro τ hτ
    unfold pNewFn
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsub := (greenOp_sub hc₁.2.2 hc₂.2.2 hMnn hMnn
      (fun s hs => abs_fRHS_le hσ hδ hα₁ x.2 hs) (fun s hs => abs_fRHS_le hσ hδ hα₂ x.2 hs) hτ).1
    rw [← hsub]
    have hbd := abs_greenOp_le (hc₁.2.2.sub hc₂.2.2) (mul_nonneg hCf_nn hd_nn)
      (fun s hs => by
        simpa [C_fα, dα, mul_assoc, mul_left_comm, mul_comm] using abs_fRHS_sub_α_le hσ hδ hα₁ hα₂ x.2 hs) hτ
    have hexp : Real.exp (-τ) * Real.exp τ = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-τ) * |greenOp (fun s => fRHS σ δ α₁ x.1 s - fRHS σ δ α₂ x.1 s) τ|
        ≤ Real.exp (-τ) * (3 * (C_fα * dα) * Real.exp τ) := mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
      _ = 3 * C_fα * dα * (Real.exp (-τ) * Real.exp τ) := by ring
      _ = 3 * C_fα * dα := by rw [hexp, mul_one]
  have hq_pt : ∀ τ ≤ 0, |qNewFn σ δ α₁ x.1 τ - qNewFn σ δ α₂ x.1 τ| ≤ 48 * C_fα * dα := by
    intro τ hτ
    unfold qNewFn
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsub := (greenOp_sub hc₁.2.2 hc₂.2.2 hMnn hMnn
      (fun s hs => abs_fRHS_le hσ hδ hα₁ x.2 hs) (fun s hs => abs_fRHS_le hσ hδ hα₂ x.2 hs) hτ).2
    rw [← hsub]
    have hbd := abs_greenOp'_le (hc₁.2.2.sub hc₂.2.2) (mul_nonneg hCf_nn hd_nn)
      (fun s hs => by
        simpa [C_fα, dα, mul_assoc, mul_left_comm, mul_comm] using abs_fRHS_sub_α_le hσ hδ hα₁ hα₂ x.2 hs) hτ
    have hexp : Real.exp (-τ) * Real.exp τ = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-τ) * |greenOp' (fun s => fRHS σ δ α₁ x.1 s - fRHS σ δ α₂ x.1 s) τ|
        ≤ Real.exp (-τ) * (48 * (C_fα * dα) * Real.exp τ) := mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
      _ = 48 * C_fα * dα * (Real.exp (-τ) * Real.exp τ) := by ring
      _ = 48 * C_fα * dα := by rw [hexp, mul_one]
  have hw_pt : ∀ τ ≤ 0, |wNewFn σ δ α₁ x.1 τ - wNewFn σ δ α₂ x.1 τ| ≤ C_Pα * dα := by
    intro τ hτ
    unfold wNewFn
    have hP_int : ∀ {α : ℝ} (hα : 0 ≤ α ∧ α ≤ 1),
        IntegrableOn (fun s => Real.exp (2 * s) * PFunc σ δ α x.1 s) (Set.Iic τ) volume := by
      intro α hα
      have hcy := (continuousOn_PFunc_and_fRHS hσ hδ hα x.2).1
      have hdom := (integrableOn_and_integral_exp_mul_Iic two_pos τ).1.const_mul 2
      refine Integrable.mono' hdom
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcy).mono
          (Set.Iic_subset_Iic.mpr hτ) |>.aestronglyMeasurable measurableSet_Iic) ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
      have hs0 := le_trans hs hτ
      have h1 := (abs_BFunc_and_PFunc_sub_one hσ hδ hα x.2 hs0).2
      have h2 : C_P0 * δ * Real.exp s ≤ 1 / 2 := by
        calc C_P0 * δ * Real.exp s ≤ C_P0 * δ * 1 :=
              mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hs0) (by have := C_P0_pos; have := hδ.1; positivity)
          _ ≤ 1 / 2 := by linarith [hδ.2.2.2.2.1]
      have hP2 : |PFunc σ δ α x.1 s| ≤ 2 := by
        have ha := abs_le.mp (h1.trans h2); rw [abs_le]; constructor <;> linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      nlinarith [Real.exp_pos (2 * s)]
    rw [← mul_sub, ← integral_sub (hP_int hα₁) (hP_int hα₂), abs_mul, abs_of_pos (Real.exp_pos _)]
    have hi3 := integrableOn_and_integral_exp_mul_Iic (α := 3) (by norm_num) τ
    have hmono : |∫ s in Set.Iic τ, (Real.exp (2 * s) * PFunc σ δ α₁ x.1 s - Real.exp (2 * s) * PFunc σ δ α₂ x.1 s)| ≤
        ∫ s in Set.Iic τ, C_Pα * dα * Real.exp (3 * s) := by
      calc _ = ‖∫ s in Set.Iic τ, (Real.exp (2 * s) * PFunc σ δ α₁ x.1 s - Real.exp (2 * s) * PFunc σ δ α₂ x.1 s)‖ := rfl
        _ ≤ ∫ s in Set.Iic τ, ‖Real.exp (2 * s) * PFunc σ δ α₁ x.1 s - Real.exp (2 * s) * PFunc σ δ α₂ x.1 s‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Iic τ, C_Pα * dα * Real.exp (3 * s) := by
            refine setIntegral_mono_on ((hP_int hα₁).sub (hP_int hα₂)).norm
              (hi3.1.const_mul _) measurableSet_Iic fun s hs => ?_
            rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hPs := abs_PFunc_sub_α_le hσ hδ hα₁ hα₂ x.2 (le_trans hs hτ)
            have he3 : Real.exp (2 * s) * Real.exp s = Real.exp (3 * s) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.exp (2 * s) * |PFunc σ δ α₁ x.1 s - PFunc σ δ α₂ x.1 s|
                ≤ Real.exp (2 * s) * (C_Pα * Real.exp s * dα) :=
                  mul_le_mul_of_nonneg_left hPs (Real.exp_pos _).le
              _ = C_Pα * dα * (Real.exp (2 * s) * Real.exp s) := by ring
              _ = C_Pα * dα * Real.exp (3 * s) := by rw [he3]
    rw [integral_const_mul, hi3.2] at hmono
    have he2 : Real.exp (-τ) * Real.exp (3 * τ) = Real.exp (2 * τ) := by rw [← Real.exp_add]; congr 1; ring
    have he2_le : Real.exp (2 * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc Real.exp (-τ) * _ ≤ Real.exp (-τ) * (C_Pα * dα * (Real.exp (3 * τ) / 3)) :=
          mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
      _ = (C_Pα * dα) * (Real.exp (2 * τ) / 3) := by
          calc _ = (C_Pα * dα) * ((Real.exp (-τ) * Real.exp (3 * τ)) / 3) := by ring
            _ = _ := by rw [he2]
      _ ≤ (C_Pα * dα) * 1 := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCP_nn hd_nn)
      _ = C_Pα * dα := mul_one _
  have hlam_pt : |lamNewVal σ δ α₁ x.1 - lamNewVal σ δ α₂ x.1| ≤ C_lamα * dα := by
    have hb₁ := pNew_qNew_wNew_bounds hσ hδ hα₁ x.2
    have hb₂ := pNew_qNew_wNew_bounds hσ hδ hα₂ x.2
    have hP1_sub : |PFunc σ δ α₁ x.1 0 - 1| ≤ 1 / 2 := by
      have := (abs_BFunc_and_PFunc_sub_one hσ hδ hα₁ x.2 le_rfl).2
      simpa using this.trans (by simpa using hδ.2.2.2.2.1)
    have hP2_sub : |PFunc σ δ α₂ x.1 0 - 1| ≤ 1 / 2 := by
      have := (abs_BFunc_and_PFunc_sub_one hσ hδ hα₂ x.2 le_rfl).2
      simpa using this.trans (by simpa using hδ.2.2.2.2.1)
    have hP1_bd : 1 / 2 ≤ PFunc σ δ α₁ x.1 0 ∧ PFunc σ δ α₁ x.1 0 ≤ 2 :=
      ⟨by linarith [(abs_le.mp hP1_sub).1], by linarith [(abs_le.mp hP1_sub).2]⟩
    have hP2_bd : 1 / 2 ≤ PFunc σ δ α₂ x.1 0 ∧ PFunc σ δ α₂ x.1 0 ≤ 2 :=
      ⟨by linarith [(abs_le.mp hP2_sub).1], by linarith [(abs_le.mp hP2_sub).2]⟩
    have hp1_q : |pNewFn σ δ α₁ x.1 0| ≤ 1 / 4 := (hb₁.1.2 0 le_rfl).trans hδ.2.2.2.1
    have hp2_q : |pNewFn σ δ α₂ x.1 0| ≤ 1 / 4 := (hb₂.1.2 0 le_rfl).trans hδ.2.2.2.1
    have hmain := abs_lamNew_sub_le hP1_bd hP2_bd hp1_q hp2_q
    have hP0 : |PFunc σ δ α₁ x.1 0 - PFunc σ δ α₂ x.1 0| ≤ C_Pα * dα := by
      simpa [C_Pα, dα] using abs_PFunc_sub_α_le hσ hδ hα₁ hα₂ x.2 le_rfl
    have hp0 := hp_pt 0 le_rfl
    unfold lamNewVal
    have hpos : 0 ≤ (4096 / κ) / (2 * Real.sqrt ((128 * κ)⁻¹)) := by have := κ_pos; positivity
    have hsum : 64 * |PFunc σ δ α₁ x.1 0 - PFunc σ δ α₂ x.1 0| +
        384 * |pNewFn σ δ α₁ x.1 0 - pNewFn σ δ α₂ x.1 0| ≤ (64 * C_Pα + 1152 * C_fα) * dα := by
      linarith
    calc |Real.sqrt (PFunc σ δ α₁ x.1 0 / (κ * (ρMin + pNewFn σ δ α₁ x.1 0) ^ 6)) -
            Real.sqrt (PFunc σ δ α₂ x.1 0 / (κ * (ρMin + pNewFn σ δ α₂ x.1 0) ^ 6))|
        ≤ (4096 / κ) * (64 * |PFunc σ δ α₁ x.1 0 - PFunc σ δ α₂ x.1 0| +
            384 * |pNewFn σ δ α₁ x.1 0 - pNewFn σ δ α₂ x.1 0|) / (2 * Real.sqrt ((128 * κ)⁻¹)) := hmain
      _ = ((4096 / κ) / (2 * Real.sqrt ((128 * κ)⁻¹))) *
            (64 * |PFunc σ δ α₁ x.1 0 - PFunc σ δ α₂ x.1 0| +
              384 * |pNewFn σ δ α₁ x.1 0 - pNewFn σ δ α₂ x.1 0|) := by ring
      _ ≤ ((4096 / κ) / (2 * Real.sqrt ((128 * κ)⁻¹))) * ((64 * C_Pα + 1152 * C_fα) * dα) :=
          mul_le_mul_of_nonneg_left hsum hpos
      _ = C_lamα * dα := by dsimp [C_lamα]; ring
  rw [Subtype.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  · refine (BoundedContinuousFunction.dist_le (mul_nonneg hC_nn hd_nn)).mpr fun t => ?_
    change |pNewFn σ δ α₁ x.1 t.1 - pNewFn σ δ α₂ x.1 t.1| ≤ C * dα
    have hL : 3 * C_fα ≤ C := le_trans (by linarith) (le_max_left _ _)
    exact (hp_pt t.1 t.2).trans (mul_le_mul_of_nonneg_right hL hd_nn)
  · refine (BoundedContinuousFunction.dist_le (mul_nonneg hC_nn hd_nn)).mpr fun t => ?_
    change |qNewFn σ δ α₁ x.1 t.1 - qNewFn σ δ α₂ x.1 t.1| ≤ C * dα
    exact (hq_pt t.1 t.2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd_nn)
  · refine (BoundedContinuousFunction.dist_le (mul_nonneg hC_nn hd_nn)).mpr fun t => ?_
    change |wNewFn σ δ α₁ x.1 t.1 - wNewFn σ δ α₂ x.1 t.1| ≤ C * dα
    exact (hw_pt t.1 t.2).trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hd_nn)
  · change |lamNewVal σ δ α₁ x.1 - lamNewVal σ δ α₂ x.1| ≤ C * dα
    exact hlam_pt.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hd_nn)

def fixPt (σ δ α : ℝ) (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) (hα : 0 ≤ α ∧ α ≤ 1) : BallSet δ :=
  haveI : CompleteSpace (BallSet δ) := (isClosed_BallSet δ).completeSpace_coe
  ((contractingWith_TmapGS hσ hδ hα).exists_fixedPoint
    ⟨((0 : BC), (0 : BC), (0 : BC), lam₀), center_mem_BallSet hδ.1.le⟩ (edist_ne_top _ _)).choose

lemma fixPt_eq (σ δ α : ℝ) (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) (hα : 0 ≤ α ∧ α ≤ 1) :
    TmapGS σ δ α hσ hδ hα (fixPt σ δ α hσ hδ hα) = fixPt σ δ α hσ hδ hα := by
  haveI : CompleteSpace (BallSet δ) := (isClosed_BallSet δ).completeSpace_coe
  exact (((contractingWith_TmapGS hσ hδ hα).exists_fixedPoint
    ⟨((0 : BC), (0 : BC), (0 : BC), lam₀), center_mem_BallSet hδ.1.le⟩ (edist_ne_top _ _)).choose_spec).1

lemma dist_fixPt_le {σ δ α₁ α₂ : ℝ} (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ)
    (hα₁ : 0 ≤ α₁ ∧ α₁ ≤ 1) (hα₂ : 0 ≤ α₂ ∧ α₂ ≤ 1) :
    dist (fixPt σ δ α₁ hσ hδ hα₁) (fixPt σ δ α₂ hσ hδ hα₂) ≤
    2 * dist (TmapGS σ δ α₁ hσ hδ hα₁ (fixPt σ δ α₂ hσ hδ hα₂))
      (TmapGS σ δ α₂ hσ hδ hα₂ (fixPt σ δ α₂ hσ hδ hα₂)) := by
  set x₁ := fixPt σ δ α₁ hσ hδ hα₁
  set x₂ := fixPt σ δ α₂ hσ hδ hα₂
  have h1 : dist x₁ x₂ = dist (TmapGS σ δ α₁ hσ hδ hα₁ x₁) (TmapGS σ δ α₂ hσ hδ hα₂ x₂) := by
    rw [fixPt_eq σ δ α₁ hσ hδ hα₁, fixPt_eq σ δ α₂ hσ hδ hα₂]
  have htri := dist_triangle (TmapGS σ δ α₁ hσ hδ hα₁ x₁) (TmapGS σ δ α₁ hσ hδ hα₁ x₂)
    (TmapGS σ δ α₂ hσ hδ hα₂ x₂)
  have hcon : dist (TmapGS σ δ α₁ hσ hδ hα₁ x₁) (TmapGS σ δ α₁ hσ hδ hα₁ x₂) ≤ (1 / 2 : ℝ) * dist x₁ x₂ := by
    simpa using (contractingWith_TmapGS hσ hδ hα₁).2.dist_le_mul x₁ x₂
  linarith

def fixLam (σ δ : ℝ) (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) (α : ℝ) : ℝ :=
  if h : 0 ≤ α ∧ α ≤ 1 then (fixPt σ δ α hσ hδ h).1.2.2.2 else 0

lemma continuousOn_fixLam {σ δ : ℝ} (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) :
    ContinuousOn (fixLam σ δ hσ hδ) (Set.Icc 0 1) := by
  obtain ⟨C, hCnn, hC⟩ := exists_lip_TmapGS_α hσ hδ
  rw [Metric.continuousOn_iff]
  intro α hα ε hε
  refine ⟨ε / (2 * C + 1), div_pos hε (by linarith), fun β hβ hdist => ?_⟩
  have hα' : 0 ≤ α ∧ α ≤ 1 := hα
  have hβ' : 0 ≤ β ∧ β ≤ 1 := hβ
  rw [Real.dist_eq] at hdist ⊢
  simp only [fixLam, dif_pos hα', dif_pos hβ']
  have h1 : |(fixPt σ δ β hσ hδ hβ').1.2.2.2 - (fixPt σ δ α hσ hδ hα').1.2.2.2| ≤
      dist (fixPt σ δ β hσ hδ hβ') (fixPt σ δ α hσ hδ hα') := by
    rw [Subtype.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h2 := dist_fixPt_le hσ hδ hβ' hα'
  have h3 := hC hβ' hα' (fixPt σ δ α hσ hδ hα')
  have h4 : 2 * C * |β - α| ≤ (2 * C + 1) * |β - α| := by nlinarith [abs_nonneg (β - α)]
  have h5 : (2 * C + 1) * |β - α| < (2 * C + 1) * (ε / (2 * C + 1)) :=
    mul_lt_mul_of_pos_left hdist (by linarith)
  rw [mul_div_cancel₀ ε (by linarith)] at h5
  linarith

/-- Bundled fixed-point solution on branch `σ ∈ {-1, +1}` for small `δ > 0` and `α = r₀⁻¹ ∈ [0, 1]`. -/
structure BranchSol (σ δ α : ℝ) where
  lam : ℝ
  hlam_pos : 0 < lam
  hε_lt : δ * lam ≤ 1 / 4
  p : ℝ → ℝ
  q : ℝ → ℝ
  w : ℝ → ℝ
  P : ℝ → ℝ
  Q : ℝ → ℝ
  hp_cont : ContinuousOn p (Set.Iic 0)
  hq_cont : ContinuousOn q (Set.Iic 0)
  hw_cont : ContinuousOn w (Set.Iic 0)
  hP_cont : ContinuousOn P (Set.Iic 0)
  hQ_cont : ContinuousOn Q (Set.Iic 0)
  hp_bd : ∀ τ ≤ 0, |p τ| ≤ R₀ * δ
  hq_bd : ∀ τ ≤ 0, |q τ| ≤ R₀ * δ
  hw_bd : ∀ τ ≤ 0, |w τ| ≤ 2
  hP_bd : ∀ τ ≤ 0, 1 / 2 ≤ P τ ∧ P τ ≤ 2
  hρ_bd : ∀ τ ≤ 0, 1 / 2 ≤ ρ₀ τ + Real.exp τ * p τ ∧ ρ₀ τ + Real.exp τ * p τ ≤ 2
  hQ_eq : ∀ τ ≤ 0, Q τ = Real.exp τ * P τ
  hQ_deriv : ∀ τ ≤ 0,
    HasDerivWithinAt (fun t => rRad σ δ α lam t ^ 2 * Q t)
      (rRad σ δ α lam τ ^ 2 * (1 + (δ * lam) ^ 2 * Real.exp τ * w τ -
        δ * lam ^ 3 * Real.exp (3 * τ) * (ρ₀ τ + Real.exp τ * p τ) ^ 6) * Real.exp τ)
      (Set.Iic 0) τ
  hw_deriv : ∀ τ ≤ 0,
    HasDerivWithinAt (fun t => Real.exp t * w t) (Real.exp τ * Q τ) (Set.Iic 0) τ
  hρ_deriv : ∀ τ ≤ 0,
    HasDerivWithinAt (fun t => ρ₀ t + Real.exp t * p t) (-u₁ τ + Real.exp τ * q τ) (Set.Iic 0) τ
  hρ'_deriv : ∀ τ ≤ 0,
    HasDerivWithinAt (fun t => -u₁ t + Real.exp t * q t)
      ((ρ₀ τ + Real.exp τ * p τ) / 4 - P τ ^ 2 * (ρ₀ τ + Real.exp τ * p τ)⁻¹ ^ 7 -
        (σ * (α * δ * lam) * Real.exp τ / rRad σ δ α lam τ) *
          ((ρ₀ τ + Real.exp τ * p τ) + 2 * (-u₁ τ + Real.exp τ * q τ)) +
        (δ * lam * Real.exp τ) ^ 2 * (ρ₀ τ + Real.exp τ * p τ))
      (Set.Iic 0) τ
  hρ_robin : (-u₁ 0 + q 0) + (ρ₀ 0 + p 0) / 2 = 0
  hP_bc : P 0 = κ * lam ^ 2 * (ρ₀ 0 + p 0) ^ 6

def mkBranchSol {σ δ α : ℝ} (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) (hα : 0 ≤ α ∧ α ≤ 1) :
    BranchSol σ δ α :=
  let x : BallSet δ := fixPt σ δ α hσ hδ hα
  have hfix : TmapGS σ δ α hσ hδ hα x = x := fixPt_eq σ δ α hσ hδ hα
  have hsb := state_bounds hσ hδ hα x.2
  have hc := continuousOn_PFunc_and_fRHS hσ hδ hα x.2
  have hint0 := integrableOn_Q_and_B hσ hδ hα x.2 le_rfl
  have hMnn : 0 ≤ M₀ * δ := mul_nonneg M₀_pos.le hδ.1.le
  have hp_fix : ∀ τ ≤ 0, bcEval x.1.1 τ = pNewFn σ δ α x.1 τ := fun τ hτ => by
    have h1 : (TmapGS σ δ α hσ hδ hα x).1.1 ⟨τ, hτ⟩ = x.1.1 ⟨τ, hτ⟩ := by rw [hfix]
    rw [bcEval_eq x.1.1 hτ, ← h1]; rfl
  have hq_fix : ∀ τ ≤ 0, bcEval x.1.2.1 τ = qNewFn σ δ α x.1 τ := fun τ hτ => by
    have h1 : (TmapGS σ δ α hσ hδ hα x).1.2.1 ⟨τ, hτ⟩ = x.1.2.1 ⟨τ, hτ⟩ := by rw [hfix]
    rw [bcEval_eq x.1.2.1 hτ, ← h1]; rfl
  have hw_fix : ∀ τ ≤ 0, bcEval x.1.2.2.1 τ = wNewFn σ δ α x.1 τ := fun τ hτ => by
    have h1 : (TmapGS σ δ α hσ hδ hα x).1.2.2.1 ⟨τ, hτ⟩ = x.1.2.2.1 ⟨τ, hτ⟩ := by rw [hfix]
    rw [bcEval_eq x.1.2.2.1 hτ, ← h1]; rfl
  have hlam_fix : x.1.2.2.2 = lamNewVal σ δ α x.1 := by
    have h1 : (TmapGS σ δ α hσ hδ hα x).1.2.2.2 = x.1.2.2.2 := by rw [hfix]
    exact h1.symm
  have hh_eq : Set.EqOn (fun t => Real.exp t * bcEval x.1.1 t) (greenOp (fRHS σ δ α x.1)) (Set.Iic 0) := by
    intro t ht
    dsimp only
    rw [hp_fix t ht]; unfold pNewFn
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hh'_eq : Set.EqOn (fun t => Real.exp t * bcEval x.1.2.1 t) (greenOp' (fRHS σ δ α x.1)) (Set.Iic 0) := by
    intro t ht
    dsimp only
    rw [hq_fix t ht]; unfold qNewFn
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hr2Q_eq : Set.EqOn (fun t => rRad σ δ α x.1.2.2.2 t ^ 2 * QFunc σ δ α x.1 t)
      (fun t => ∫ s in Set.Iic t, Qintegrand σ δ α x.1 s) (Set.Iic 0) := by
    intro t ht
    unfold QFunc
    have hrne : rRad σ δ α x.1.2.2.2 t ≠ 0 := by linarith [(hsb.2.2.1 t ht).1]
    field_simp [hrne]
  have hP_bd : ∀ τ ≤ 0, 1 / 2 ≤ PFunc σ δ α x.1 τ ∧ PFunc σ δ α x.1 τ ≤ 2 := by
    intro τ hτ
    have h1 := (abs_BFunc_and_PFunc_sub_one hσ hδ hα x.2 hτ).2
    have h2 : C_P0 * δ * Real.exp τ ≤ 1 / 2 := by
      calc C_P0 * δ * Real.exp τ ≤ C_P0 * δ * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hτ) (by have := C_P0_pos; have := hδ.1; positivity)
        _ ≤ 1 / 2 := by linarith [hδ.2.2.2.2.1]
    have ha := abs_le.mp (h1.trans h2)
    constructor <;> linarith
  have hw_eq_int : Set.EqOn (fun t => Real.exp t * bcEval x.1.2.2.1 t)
      (fun t => ∫ s in Set.Iic t, Real.exp (2 * s) * PFunc σ δ α x.1 s) (Set.Iic 0) := by
    intro t ht
    dsimp only
    rw [hw_fix t ht]; unfold wNewFn
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hint_w : IntegrableOn (fun s => Real.exp (2 * s) * PFunc σ δ α x.1 s) (Set.Iic 0) volume := by
    have hdom := (integrableOn_and_integral_exp_mul_Iic two_pos 0).1.const_mul 2
    have hc_int : ContinuousOn (fun s => Real.exp (2 * s) * PFunc σ δ α x.1 s) (Set.Iic 0) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hc.1
    refine Integrable.mono' hdom (hc_int.aestronglyMeasurable measurableSet_Iic) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    have hPs := hP_bd s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (by linarith)]
    nlinarith [Real.exp_pos (2 * s)]
  {
    lam := x.1.2.2.2
    hlam_pos := lt_of_lt_of_le (half_pos lam₀_pos) hsb.1.1
    hε_lt := hsb.2.1.2
    p := bcEval x.1.1
    q := bcEval x.1.2.1
    w := bcEval x.1.2.2.1
    P := PFunc σ δ α x.1
    Q := QFunc σ δ α x.1
    hp_cont := (continuous_bcEval x.1.1).continuousOn
    hq_cont := (continuous_bcEval x.1.2.1).continuousOn
    hw_cont := (continuous_bcEval x.1.2.2.1).continuousOn
    hP_cont := hc.1
    hQ_cont := hc.2.1
    hp_bd := fun τ _ => (abs_bcEval_le x.1.1 τ).trans x.2.1
    hq_bd := fun τ _ => (abs_bcEval_le x.1.2.1 τ).trans x.2.2.1
    hw_bd := fun τ _ => (abs_bcEval_le x.1.2.2.1 τ).trans x.2.2.2.1
    hP_bd := hP_bd
    hρ_bd := fun τ hτ => hsb.2.2.2.1 τ hτ
    hQ_eq := fun τ _ => by
      unfold PFunc
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    hQ_deriv := fun τ hτ => by
      have hd := hasDerivWithinAt_integral_Iic hint0.2.2.1 hint0.1 hτ
      exact hd.congr hr2Q_eq (hr2Q_eq hτ)
    hw_deriv := fun τ hτ => by
      have hc_int : ContinuousOn (fun s => Real.exp (2 * s) * PFunc σ δ α x.1 s) (Set.Iic 0) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hc.1
      have hd := hasDerivWithinAt_integral_Iic hc_int hint_w hτ
      have hval : Real.exp (2 * τ) * PFunc σ δ α x.1 τ = Real.exp τ * QFunc σ δ α x.1 τ := by
        unfold PFunc
        have he : Real.exp (2 * τ) * Real.exp (-τ) = Real.exp τ := by rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (2 * τ) * (Real.exp (-τ) * QFunc σ δ α x.1 τ)
            = (Real.exp (2 * τ) * Real.exp (-τ)) * QFunc σ δ α x.1 τ := by ring
          _ = Real.exp τ * QFunc σ δ α x.1 τ := by rw [he]
      rw [hval] at hd
      exact hd.congr hw_eq_int (hw_eq_int hτ)
    hρ_deriv := fun τ hτ => by
      have hd1 := (hasDerivAt_ρ₀ (lt_of_le_of_lt hτ τMax_pos)).hasDerivWithinAt (s := Set.Iic 0)
      have hd2 := (hasDerivWithinAt_greenOp hc.2.2 hMnn (fun s hs => abs_fRHS_le hσ hδ hα x.2 hs) hτ).1
      rw [← hh'_eq hτ] at hd2
      exact hd1.fun_add (hd2.congr hh_eq (hh_eq hτ))
    hρ'_deriv := fun τ hτ => by
      have hd1 := ((hasDerivAt_u₁ (lt_of_le_of_lt hτ τMax_pos)).neg).hasDerivWithinAt (s := Set.Iic 0)
      have hd2 := (hasDerivWithinAt_greenOp hc.2.2 hMnn (fun s hs => abs_fRHS_le hσ hδ hα x.2 hs) hτ).2
      rw [← hh_eq hτ] at hd2
      have hsum := hd1.fun_add (hd2.congr hh'_eq (hh'_eq hτ))
      have hfn : (fun t => (-u₁) t + Real.exp t * bcEval x.1.2.1 t) =
          fun t => -u₁ t + Real.exp t * bcEval x.1.2.1 t := rfl
      rw [hfn] at hsum
      refine hsum.congr_deriv ?_
      unfold u₁' Fpot' q₀ fRHS ρFunc ρ'Func
      simp only [div_eq_mul_inv, inv_pow]
      ring
    hρ_robin := by
      have hG := greenOp_robin_zero (fRHS σ δ α x.1)
      have h0p : bcEval x.1.1 0 = greenOp (fRHS σ δ α x.1) 0 := by
        simpa using hh_eq (Set.mem_Iic.mpr le_rfl)
      have h0q : bcEval x.1.2.1 0 = greenOp' (fRHS σ δ α x.1) 0 := by
        simpa using hh'_eq (Set.mem_Iic.mpr le_rfl)
      rw [h0p, h0q, ρ₀_zero, u₁_zero]
      linarith
    hP_bc := by
      have hρp_pos : 0 < ρMin + pNewFn σ δ α x.1 0 := by
        have hp0 := (hp_fix 0 le_rfl).symm
        have hbd := (hsb.2.2.2.1 0 le_rfl).1
        unfold ρFunc at hbd
        rw [ρ₀_zero, Real.exp_zero, one_mul, ← hp0] at hbd
        linarith
      have hP0_pos : 0 < PFunc σ δ α x.1 0 := by linarith [(hP_bd 0 le_rfl).1]
      have hsq : x.1.2.2.2 ^ 2 = PFunc σ δ α x.1 0 / (κ * (ρMin + pNewFn σ δ α x.1 0) ^ 6) := by
        rw [hlam_fix]; unfold lamNewVal
        exact Real.sq_sqrt (div_nonneg hP0_pos.le (by have := κ_pos; positivity))
      have hp0_eq : pNewFn σ δ α x.1 0 = bcEval x.1.1 0 := (hp_fix 0 le_rfl).symm
      rw [hp0_eq, ← ρ₀_zero] at hsq
      have hden_ne : κ * (ρ₀ 0 + bcEval x.1.1 0) ^ 6 ≠ 0 := by
        rw [ρ₀_zero, ← hp0_eq]
        exact mul_ne_zero κ_pos.ne' (pow_ne_zero 6 hρp_pos.ne')
      rw [eq_div_iff hden_ne] at hsq
      linarith [show x.1.2.2.2 ^ 2 * (κ * (ρ₀ 0 + bcEval x.1.1 0) ^ 6) =
        κ * x.1.2.2.2 ^ 2 * (ρ₀ 0 + bcEval x.1.1 0) ^ 6 by ring]
  }

/-! ## Section 4: Radial weak solution on the 3D spherical shell `shell R₁ R₂` -/

lemma abs_eq_one_of_sq_eq_one {σ : ℝ} (hσ : σ ^ 2 = 1) : |σ| = 1 := by
  have h : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
  nlinarith [abs_nonneg σ]

/-- Auxiliary: if `f` is continuous on `[a, b]` with `r₀ ∈ (a, b)`, `HasDerivAt f (f' r) r` for
`r ∈ (a, r₀) ∪ (r₀, b)`, and `|f' r| ≤ M * |r - r₀|`, then `HasDerivAt f 0 r₀`. -/
lemma hasDerivAt_zero_of_deriv_bound {a b r₀ M : ℝ} (ha : a < r₀) (hb : r₀ < b) (hM : 0 ≤ M)
    {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ r, (a < r ∧ r < r₀) ∨ (r₀ < r ∧ r < b) → HasDerivAt f (f' r) r)
    (hbd : ∀ r, (a < r ∧ r < r₀) ∨ (r₀ < r ∧ r < b) → |f' r| ≤ M * |r - r₀|) :
    HasDerivAt f 0 r₀ := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := min (min (r₀ - a) (b - r₀)) (ε / (M + 1))
  have hη : 0 < η := lt_min (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)) (div_pos hε (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨η, hη, fun r hr hne => ?_⟩
  rw [Real.dist_eq] at hr ⊢
  rw [sub_zero, slope_def_field]
  have h1a : η ≤ r₀ - a := le_trans (min_le_left _ _) (min_le_left _ _)
  have h1b : η ≤ b - r₀ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hηε : η ≤ ε / (M + 1) := min_le_right _ _
  have hr_abs : |r - r₀| < η := hr
  have har : a < r := by linarith [(abs_lt.mp hr_abs).1]
  have hrb : r < b := by linarith [(abs_lt.mp hr_abs).2]
  have hslope_le : |(f r - f r₀) / (r - r₀)| ≤ M * |r - r₀| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (hcont.mono fun t ht => ⟨le_trans har.le ht.1, le_trans ht.2 hb.le⟩)
        (fun t ht => hderiv t (Or.inl ⟨lt_trans har ht.1, ht.2⟩))
      have hrew : (f r - f r₀) / (r - r₀) = (f r₀ - f r) / (r₀ - r) := by
        have hne' : r - r₀ ≠ 0 := sub_ne_zero.mpr hne
        have hne'' : r₀ - r ≠ 0 := by linarith
        field_simp [hne', hne'']; ring
      rw [hrew, ← hξeq]
      have h1 := hbd ξ (Or.inl ⟨lt_trans har hξ.1, hξ.2⟩)
      have h2 : |ξ - r₀| ≤ |r - r₀| := by
        rw [abs_of_neg (sub_neg.mpr hξ.2), abs_of_neg (sub_neg.mpr hlt)]; linarith [hξ.1]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hM)
    · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f f' hgt
        (hcont.mono fun t ht => ⟨le_trans ha.le ht.1, le_trans ht.2 hrb.le⟩)
        (fun t ht => hderiv t (Or.inr ⟨ht.1, lt_trans ht.2 hrb⟩))
      rw [← hξeq]
      have h1 := hbd ξ (Or.inr ⟨hξ.1, lt_trans hξ.2 hrb⟩)
      have h2 : |ξ - r₀| ≤ |r - r₀| := by
        rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos (sub_pos.mpr hgt)]; linarith [hξ.2]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hM)
  have hlt1 : M * |r - r₀| < (M + 1) * η := by
    have h1 : M * |r - r₀| ≤ M * η := mul_le_mul_of_nonneg_left hr_abs.le hM
    nlinarith [hη]
  have hle2 : (M + 1) * η ≤ ε := by
    calc (M + 1) * η ≤ (M + 1) * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hηε (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  linarith

/-- Chain rule for `f ‖x‖` in `Space 3` using `hasFDerivAt_norm_sq`. -/
lemma hasFDerivAt_radial {f : ℝ → ℝ} {f' : ℝ} {x : Space 3} (hx : 0 < ‖x‖)
    (hf : HasDerivAt f f' ‖x‖) :
    HasFDerivAt (fun y : Space 3 => f ‖y‖)
      (∑ j : Fin 3, (f' * (x j / ‖x‖)) • EuclideanSpace.proj (𝕜 := ℝ) j) x := by
  have hsq := hasFDerivAt_norm_sq x
  have hsqrt := Real.hasDerivAt_sqrt (sq_pos_of_pos hx).ne'
  have hnorm_fd : HasFDerivAt (fun y : Space 3 => ‖y‖)
      ((1 / (2 * ‖x‖)) • (∑ j : Fin 3, (2 * x j) • EuclideanSpace.proj (𝕜 := ℝ) j)) x := by
    have hcomp := hsqrt.comp_hasFDerivAt x hsq
    have hfn : (Real.sqrt ∘ fun y : Space 3 => ‖y‖ ^ 2) = fun y : Space 3 => ‖y‖ := by
      ext y; exact Real.sqrt_sq (norm_nonneg y)
    rw [hfn, Real.sqrt_sq (norm_nonneg x)] at hcomp
    exact hcomp
  have hcomp := hf.comp_hasFDerivAt x hnorm_fd
  have hfn : (f ∘ fun y : Space 3 => ‖y‖) = fun y : Space 3 => f ‖y‖ := rfl
  rw [hfn] at hcomp
  have hlin : f' • ((1 / (2 * ‖x‖)) • ∑ j : Fin 3, (2 * x j) • EuclideanSpace.proj (𝕜 := ℝ) j) =
      ∑ j : Fin 3, (f' * (x j / ‖x‖)) • EuclideanSpace.proj (𝕜 := ℝ) j := by
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    field_simp [hx.ne']
  rw [hlin] at hcomp
  exact hcomp

/-! ### Parametric branch radial functions for `σ ∈ {-1, +1}` and cusp radius `r₀ = α⁻¹ ≥ 1` -/

section BranchRadial
variable {σ δ α : ℝ} (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) (hα : 0 < α ∧ α ≤ 1) (sol : BranchSol σ δ α)

def bEps : ℝ := δ * sol.lam
def bA : ℝ := sol.lam / δ
def bTau (r : ℝ) : ℝ := Real.log (σ * (r - α⁻¹) / bEps sol)
def bRho (τ : ℝ) : ℝ := ρ₀ τ + Real.exp τ * sol.p τ
def bRho' (τ : ℝ) : ℝ := -u₁ τ + Real.exp τ * sol.q τ

def bY (r : ℝ) : ℝ := bA sol * Real.exp (bTau sol r) * bRho sol (bTau sol r) ^ 2
def bU (r : ℝ) : ℝ := Real.sqrt (bA sol) * Real.exp (bTau sol r / 2) * bRho sol (bTau sol r)
def bU' (r : ℝ) : ℝ :=
  σ * (Real.sqrt (bA sol) / bEps sol) * Real.exp (-bTau sol r / 2) *
    (bRho sol (bTau sol r) / 2 + bRho' sol (bTau sol r))
def bW (r : ℝ) : ℝ := bY sol r ^ 2
def bW' (r : ℝ) : ℝ :=
  4 * σ * (bA sol ^ 2 / bEps sol) * Real.exp (bTau sol r) *
    bRho sol (bTau sol r) ^ 3 * (bRho sol (bTau sol r) / 2 + bRho' sol (bTau sol r))
def bV (r : ℝ) : ℝ :=
  δ⁻¹ ^ 4 * (1 + bEps sol ^ 2 * Real.exp (bTau sol r) * sol.w (bTau sol r))
def bV' (r : ℝ) : ℝ :=
  σ * δ⁻¹ ^ 4 * bEps sol * sol.Q (bTau sol r)

lemma bEps_pos (hδ : SmallDelta δ) : 0 < bEps sol := mul_pos hδ.1 sol.hlam_pos
lemma bA_pos (hδ : SmallDelta δ) : 0 < bA sol := div_pos sol.hlam_pos hδ.1

lemma bTau_nonpos (hδ : SmallDelta δ) {r : ℝ} (h1 : 0 < σ * (r - α⁻¹)) (h2 : σ * (r - α⁻¹) ≤ bEps sol) :
    bTau sol r ≤ 0 := by
  unfold bTau
  exact Real.log_nonpos (div_pos h1 (bEps_pos sol hδ)).le ((div_le_one (bEps_pos sol hδ)).mpr h2)

lemma bTau_neg (hδ : SmallDelta δ) {r : ℝ} (h1 : 0 < σ * (r - α⁻¹)) (h2 : σ * (r - α⁻¹) < bEps sol) :
    bTau sol r < 0 := by
  unfold bTau
  exact Real.log_neg (div_pos h1 (bEps_pos sol hδ)) ((div_lt_one (bEps_pos sol hδ)).mpr h2)

lemma exp_bTau (hδ : SmallDelta δ) {r : ℝ} (h1 : 0 < σ * (r - α⁻¹)) :
    Real.exp (bTau sol r) = σ * (r - α⁻¹) / bEps sol :=
  Real.exp_log (div_pos h1 (bEps_pos sol hδ))

lemma rRad_bTau (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) (hα : 0 < α ∧ α ≤ 1)
    {r : ℝ} (h1 : 0 < σ * (r - α⁻¹)) :
    α⁻¹ * rRad σ δ α sol.lam (bTau sol r) = r := by
  unfold rRad
  have hε : bEps sol ≠ 0 := (bEps_pos sol hδ).ne'
  have hαne : α ≠ 0 := hα.1.ne'
  rw [show α * δ * sol.lam = α * bEps sol by unfold bEps; ring, exp_bTau sol hδ h1]
  calc α⁻¹ * (1 + σ * (α * bEps sol) * (σ * (r - α⁻¹) / bEps sol))
      = α⁻¹ + (α⁻¹ * α) * σ ^ 2 * (bEps sol / bEps sol) * (r - α⁻¹) := by ring
    _ = α⁻¹ + 1 * 1 * 1 * (r - α⁻¹) := by rw [inv_mul_cancel₀ hαne, hσ, div_self hε]
    _ = r := by ring

lemma hasDerivAt_bTau (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) {r : ℝ} (h1 : 0 < σ * (r - α⁻¹)) :
    HasDerivAt (bTau sol) ((r - α⁻¹)⁻¹) r := by
  have hpos : 0 < σ * (r - α⁻¹) / bEps sol := div_pos h1 (bEps_pos sol hδ)
  have hlin : HasDerivAt (fun s => σ * (s - α⁻¹) / bEps sol) (σ / bEps sol) r := by
    have h0 : HasDerivAt (fun s : ℝ => s - α⁻¹) 1 r := by simpa using (hasDerivAt_id r).sub_const α⁻¹
    exact ((h0.const_mul σ).div_const (bEps sol)).congr_deriv (by ring)
  have hlog := hlin.log hpos.ne'
  have hσne : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  have hεne : bEps sol ≠ 0 := (bEps_pos sol hδ).ne'
  have hrne : r - α⁻¹ ≠ 0 := by intro h; rw [h, mul_zero] at h1; exact lt_irrefl 0 h1
  exact hlog.congr_deriv (by field_simp [hσne, hεne, hrne])

lemma bU_sq_eq_bY (hδ : SmallDelta δ) {r : ℝ} :
    bU sol r ^ 2 = bY sol r := by
  unfold bU bY
  have hA := (bA_pos sol hδ).le
  have hexp : Real.exp (bTau sol r / 2) ^ 2 = Real.exp (bTau sol r) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc (Real.sqrt (bA sol) * Real.exp (bTau sol r / 2) * bRho sol (bTau sol r)) ^ 2
      = Real.sqrt (bA sol) ^ 2 * Real.exp (bTau sol r / 2) ^ 2 * bRho sol (bTau sol r) ^ 2 := by ring
    _ = bA sol * Real.exp (bTau sol r) * bRho sol (bTau sol r) ^ 2 := by rw [Real.sq_sqrt hA, hexp]

lemma bW'_eq_four_bU_cubed_bU' (hδ : SmallDelta δ) {r : ℝ} :
    bW' sol r = 4 * bU sol r ^ 3 * bU' sol r := by
  unfold bW' bU bU'
  have hA := (bA_pos sol hδ).le
  have hsq : Real.sqrt (bA sol) ^ 4 = bA sol ^ 2 := by
    calc Real.sqrt (bA sol) ^ 4 = (Real.sqrt (bA sol) ^ 2) ^ 2 := by ring
      _ = bA sol ^ 2 := by rw [Real.sq_sqrt hA]
  have hexp : Real.exp (bTau sol r / 2) ^ 3 * Real.exp (-bTau sol r / 2) = Real.exp (bTau sol r) := by
    rw [pow_three, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc 4 * σ * (bA sol ^ 2 / bEps sol) * Real.exp (bTau sol r) *
          bRho sol (bTau sol r) ^ 3 * (bRho sol (bTau sol r) / 2 + bRho' sol (bTau sol r))
      = 4 * σ * (Real.sqrt (bA sol) ^ 4 / bEps sol) *
          (Real.exp (bTau sol r / 2) ^ 3 * Real.exp (-bTau sol r / 2)) *
          bRho sol (bTau sol r) ^ 3 * (bRho sol (bTau sol r) / 2 + bRho' sol (bTau sol r)) := by
          rw [hsq, hexp]
    _ = 4 * (Real.sqrt (bA sol) * Real.exp (bTau sol r / 2) * bRho sol (bTau sol r)) ^ 3 *
          (σ * (Real.sqrt (bA sol) / bEps sol) * Real.exp (-bTau sol r / 2) *
            (bRho sol (bTau sol r) / 2 + bRho' sol (bTau sol r))) := by ring

lemma hasDerivAt_bU (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) {r : ℝ}
    (h1 : 0 < σ * (r - α⁻¹)) (h2 : σ * (r - α⁻¹) < bEps sol) :
    HasDerivAt (bU sol) (bU' sol r) r := by
  have hτ_neg := bTau_neg sol hδ h1 h2
  have hτ_d := hasDerivAt_bTau sol hσ hδ h1
  have hρ_d : HasDerivAt (bRho sol) (bRho' sol (bTau sol r)) (bTau sol r) :=
    (sol.hρ_deriv (bTau sol r) hτ_neg.le).hasDerivAt (Iic_mem_nhds hτ_neg)
  have hexp_d : HasDerivAt (fun t => Real.exp (t / 2)) (Real.exp (bTau sol r / 2) * (1 / 2)) (bTau sol r) := by
    simpa using ((hasDerivAt_id (bTau sol r)).div_const 2).exp
  have hprod : HasDerivAt (fun t => Real.sqrt (bA sol) * Real.exp (t / 2) * bRho sol t)
      (Real.sqrt (bA sol) * (Real.exp (bTau sol r / 2) * (1 / 2)) * bRho sol (bTau sol r) +
        Real.sqrt (bA sol) * Real.exp (bTau sol r / 2) * bRho' sol (bTau sol r)) (bTau sol r) :=
    (hexp_d.const_mul (Real.sqrt (bA sol))).fun_mul hρ_d
  have hcomp := hprod.comp r hτ_d
  have hfn : ((fun t => Real.sqrt (bA sol) * Real.exp (t / 2) * bRho sol t) ∘ bTau sol) = bU sol := rfl
  rw [hfn] at hcomp
  refine hcomp.congr_deriv ?_
  have hexp_id : Real.exp (bTau sol r / 2) * (r - α⁻¹)⁻¹ =
      σ / bEps sol * Real.exp (-bTau sol r / 2) := by
    have he := exp_bTau sol hδ h1
    have hsq : Real.exp (bTau sol r / 2) ^ 2 = σ * (r - α⁻¹) / bEps sol := by
      rw [sq, ← Real.exp_add, show bTau sol r / 2 + bTau sol r / 2 = bTau sol r by ring, he]
    have hinv : Real.exp (-bTau sol r / 2) = (Real.exp (bTau sol r / 2))⁻¹ := by
      rw [show -bTau sol r / 2 = -(bTau sol r / 2) by ring, Real.exp_neg]
    rw [hinv]
    have hne1 : Real.exp (bTau sol r / 2) ≠ 0 := (Real.exp_pos _).ne'
    have hne2 : r - α⁻¹ ≠ 0 := by intro h; rw [h, mul_zero] at h1; exact lt_irrefl 0 h1
    have hne3 : bEps sol ≠ 0 := (bEps_pos sol hδ).ne'
    field_simp [hne1, hne2, hne3]
    calc Real.exp (bTau sol r / 2) ^ 2 * bEps sol = (σ * (r - α⁻¹) / bEps sol) * bEps sol := by rw [hsq]
      _ = (r - 1 / α) * σ := by rw [div_mul_cancel₀ _ hne3, one_div]; ring
  unfold bU'
  calc (Real.sqrt (bA sol) * (Real.exp (bTau sol r / 2) * (1 / 2)) * bRho sol (bTau sol r) +
          Real.sqrt (bA sol) * Real.exp (bTau sol r / 2) * bRho' sol (bTau sol r)) * (r - α⁻¹)⁻¹
      = Real.sqrt (bA sol) * (Real.exp (bTau sol r / 2) * (r - α⁻¹)⁻¹) *
          (bRho sol (bTau sol r) / 2 + bRho' sol (bTau sol r)) := by ring
    _ = Real.sqrt (bA sol) * (σ / bEps sol * Real.exp (-bTau sol r / 2)) *
          (bRho sol (bTau sol r) / 2 + bRho' sol (bTau sol r)) := by rw [hexp_id]
    _ = σ * (Real.sqrt (bA sol) / bEps sol) * Real.exp (-bTau sol r / 2) *
          (bRho sol (bTau sol r) / 2 + bRho' sol (bTau sol r)) := by ring

lemma hasDerivWithinAt_bW (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) {r : ℝ}
    (h1 : 0 < σ * (r - α⁻¹)) (h2 : σ * (r - α⁻¹) ≤ bEps sol)
    {S : Set ℝ} (hS : ∀ s ∈ S, 0 < σ * (s - α⁻¹) ∧ σ * (s - α⁻¹) ≤ bEps sol) :
    HasDerivWithinAt (bW sol) (bW' sol r) S r := by
  have hτ_le := bTau_nonpos sol hδ h1 h2
  have hτ_d := (hasDerivAt_bTau sol hσ hδ h1).hasDerivWithinAt (s := S)
  have hρ_d : HasDerivWithinAt (bRho sol) (bRho' sol (bTau sol r)) (Set.Iic 0) (bTau sol r) :=
    sol.hρ_deriv (bTau sol r) hτ_le
  have hexp_d : HasDerivWithinAt (fun t => Real.exp (2 * t)) (Real.exp (2 * bTau sol r) * 2) (Set.Iic 0) (bTau sol r) := by
    have hd : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (Real.exp (2 * bTau sol r) * 2) (bTau sol r) := by
      simpa using ((hasDerivAt_id (bTau sol r)).const_mul 2).exp
    exact hd.hasDerivWithinAt
  have hW_τ : HasDerivWithinAt (fun t => bA sol ^ 2 * Real.exp (2 * t) * bRho sol t ^ 4)
      (bA sol ^ 2 * (Real.exp (2 * bTau sol r) * 2) * bRho sol (bTau sol r) ^ 4 +
        bA sol ^ 2 * Real.exp (2 * bTau sol r) * (4 * bRho sol (bTau sol r) ^ 3 * bRho' sol (bTau sol r)))
      (Set.Iic 0) (bTau sol r) := by
    have h4 : HasDerivWithinAt (fun t => bRho sol t ^ 4)
        (4 * bRho sol (bTau sol r) ^ 3 * bRho' sol (bTau sol r)) (Set.Iic 0) (bTau sol r) := by
      have hd := ((hasDerivAt_pow 4 (bRho sol (bTau sol r))).hasDerivWithinAt (s := Set.univ)).comp
        (bTau sol r) hρ_d (Set.mapsTo_univ _ _)
      have hfn : ((fun u : ℝ => u ^ 4) ∘ bRho sol) = fun t => bRho sol t ^ 4 := rfl
      rw [hfn] at hd
      exact hd.congr_deriv (by push_cast; ring)
    exact (hexp_d.const_mul (bA sol ^ 2)).fun_mul h4
  have hmaps : Set.MapsTo (bTau sol) S (Set.Iic 0) :=
    fun s hs => bTau_nonpos sol hδ (hS s hs).1 (hS s hs).2
  have hcomp := hW_τ.comp r hτ_d hmaps
  have hfn : ((fun t => bA sol ^ 2 * Real.exp (2 * t) * bRho sol t ^ 4) ∘ bTau sol) = bW sol := by
    ext s; simp only [Function.comp_apply]; unfold bW bY
    have he2 : Real.exp (bTau sol s) ^ 2 = Real.exp (2 * bTau sol s) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc bA sol ^ 2 * Real.exp (2 * bTau sol s) * bRho sol (bTau sol s) ^ 4
        = bA sol ^ 2 * Real.exp (bTau sol s) ^ 2 * bRho sol (bTau sol s) ^ 4 := by rw [he2]
      _ = (bA sol * Real.exp (bTau sol s) * bRho sol (bTau sol s) ^ 2) ^ 2 := by ring
  rw [hfn] at hcomp
  refine hcomp.congr_deriv ?_
  have he_eq : Real.exp (2 * bTau sol r) * (r - α⁻¹)⁻¹ = σ / bEps sol * Real.exp (bTau sol r) := by
    have he := exp_bTau sol hδ h1
    have h2e : Real.exp (2 * bTau sol r) = Real.exp (bTau sol r) * Real.exp (bTau sol r) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrne : r - α⁻¹ ≠ 0 := by intro h; rw [h, mul_zero] at h1; exact lt_irrefl 0 h1
    have hεne : bEps sol ≠ 0 := (bEps_pos sol hδ).ne'
    rw [h2e]
    calc Real.exp (bTau sol r) * Real.exp (bTau sol r) * (r - α⁻¹)⁻¹
        = (σ * (r - α⁻¹) / bEps sol) * Real.exp (bTau sol r) * (r - α⁻¹)⁻¹ := by rw [he]
      _ = σ / bEps sol * Real.exp (bTau sol r) := by field_simp [hrne, hεne]
  unfold bW'
  calc (bA sol ^ 2 * (Real.exp (2 * bTau sol r) * 2) * bRho sol (bTau sol r) ^ 4 +
          bA sol ^ 2 * Real.exp (2 * bTau sol r) * (4 * bRho sol (bTau sol r) ^ 3 * bRho' sol (bTau sol r))) *
          (r - α⁻¹)⁻¹
      = 4 * bA sol ^ 2 * (Real.exp (2 * bTau sol r) * (r - α⁻¹)⁻¹) * bRho sol (bTau sol r) ^ 3 *
          (bRho sol (bTau sol r) / 2 + bRho' sol (bTau sol r)) := by ring
    _ = 4 * bA sol ^ 2 * (σ / bEps sol * Real.exp (bTau sol r)) * bRho sol (bTau sol r) ^ 3 *
          (bRho sol (bTau sol r) / 2 + bRho' sol (bTau sol r)) := by rw [he_eq]
    _ = 4 * σ * (bA sol ^ 2 / bEps sol) * Real.exp (bTau sol r) * bRho sol (bTau sol r) ^ 3 *
          (bRho sol (bTau sol r) / 2 + bRho' sol (bTau sol r)) := by ring

lemma hasDerivWithinAt_bV (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) {r : ℝ}
    (h1 : 0 < σ * (r - α⁻¹)) (h2 : σ * (r - α⁻¹) ≤ bEps sol)
    {S : Set ℝ} (hS : ∀ s ∈ S, 0 < σ * (s - α⁻¹) ∧ σ * (s - α⁻¹) ≤ bEps sol) :
    HasDerivWithinAt (bV sol) (bV' sol r) S r := by
  have hτ_le := bTau_nonpos sol hδ h1 h2
  have hτ_d := (hasDerivAt_bTau sol hσ hδ h1).hasDerivWithinAt (s := S)
  have hw_d := sol.hw_deriv (bTau sol r) hτ_le
  have hV_τ : HasDerivWithinAt (fun t => δ⁻¹ ^ 4 * (1 + bEps sol ^ 2 * (Real.exp t * sol.w t)))
      (δ⁻¹ ^ 4 * (bEps sol ^ 2 * (Real.exp (bTau sol r) * sol.Q (bTau sol r)))) (Set.Iic 0) (bTau sol r) := by
    have h1' := ((hasDerivWithinAt_const (bTau sol r) (Set.Iic 0) (1 : ℝ)).fun_add
      (hw_d.const_mul (bEps sol ^ 2))).const_mul (δ⁻¹ ^ 4)
    exact h1'.congr_deriv (by ring)
  have hmaps : Set.MapsTo (bTau sol) S (Set.Iic 0) :=
    fun s hs => bTau_nonpos sol hδ (hS s hs).1 (hS s hs).2
  have hcomp := hV_τ.comp r hτ_d hmaps
  have hfn : ((fun t => δ⁻¹ ^ 4 * (1 + bEps sol ^ 2 * (Real.exp t * sol.w t))) ∘ bTau sol) = bV sol := by
    ext s; simp only [Function.comp_apply]; unfold bV; ring
  rw [hfn] at hcomp
  refine hcomp.congr_deriv ?_
  have he := exp_bTau sol hδ h1
  have hrne : r - α⁻¹ ≠ 0 := by intro h; rw [h, mul_zero] at h1; exact lt_irrefl 0 h1
  have hεne : bEps sol ≠ 0 := (bEps_pos sol hδ).ne'
  unfold bV'
  rw [he]
  field_simp [hrne, hεne]

lemma hasDerivAt_r2_bV' (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) (hα : 0 < α ∧ α ≤ 1) {r : ℝ}
    (h1 : 0 < σ * (r - α⁻¹)) (h2 : σ * (r - α⁻¹) < bEps sol) :
    HasDerivAt (fun s => s ^ 2 * bV' sol s) (r ^ 2 * (bV sol r - bY sol r ^ 3)) r := by
  have hτ_neg := bTau_neg sol hδ h1 h2
  have hτ_d := hasDerivAt_bTau sol hσ hδ h1
  have hQ_d0 : HasDerivAt (fun t => rRad σ δ α sol.lam t ^ 2 * sol.Q t)
      (rRad σ δ α sol.lam (bTau sol r) ^ 2 * (1 + (δ * sol.lam) ^ 2 * Real.exp (bTau sol r) * sol.w (bTau sol r) -
        δ * sol.lam ^ 3 * Real.exp (3 * bTau sol r) * bRho sol (bTau sol r) ^ 6) * Real.exp (bTau sol r))
      (bTau sol r) :=
    (sol.hQ_deriv (bTau sol r) hτ_neg.le).hasDerivAt (Iic_mem_nhds hτ_neg)
  have hQ_d : HasDerivAt (fun t => (α⁻¹ * rRad σ δ α sol.lam t) ^ 2 * sol.Q t)
      ((α⁻¹ * rRad σ δ α sol.lam (bTau sol r)) ^ 2 *
        (1 + (δ * sol.lam) ^ 2 * Real.exp (bTau sol r) * sol.w (bTau sol r) -
          δ * sol.lam ^ 3 * Real.exp (3 * bTau sol r) * bRho sol (bTau sol r) ^ 6) * Real.exp (bTau sol r))
      (bTau sol r) := by
    have hmul := hQ_d0.const_mul (α⁻¹ ^ 2)
    have hfn : (fun t => α⁻¹ ^ 2 * (rRad σ δ α sol.lam t ^ 2 * sol.Q t)) =
        fun t => (α⁻¹ * rRad σ δ α sol.lam t) ^ 2 * sol.Q t := by ext t; ring
    rw [hfn] at hmul
    exact hmul.congr_deriv (by ring)
  have hcomp := (hQ_d.const_mul (σ * δ⁻¹ ^ 4 * bEps sol)).comp r hτ_d
  have hev : ((fun t => σ * δ⁻¹ ^ 4 * bEps sol * ((α⁻¹ * rRad σ δ α sol.lam t) ^ 2 * sol.Q t)) ∘ bTau sol) =ᶠ[𝓝 r]
      fun s => s ^ 2 * bV' sol s := by
    have hopen : IsOpen {s : ℝ | 0 < σ * (s - α⁻¹)} :=
      isOpen_lt continuous_const (continuous_const.mul (continuous_id.sub continuous_const))
    filter_upwards [hopen.mem_nhds h1] with s hs
    simp only [Function.comp_apply, rRad_bTau sol hσ hδ hα hs]
    unfold bV'; ring
  refine (hcomp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [rRad_bTau sol hσ hδ hα h1]
  have he := exp_bTau sol hδ h1
  have h3e : Real.exp (3 * bTau sol r) = Real.exp (bTau sol r) ^ 3 := by
    rw [pow_three, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hδne : δ ≠ 0 := hδ.1.ne'
  have hεne : bEps sol ≠ 0 := (bEps_pos sol hδ).ne'
  have hrne : r - α⁻¹ ≠ 0 := by intro h; rw [h, mul_zero] at h1; exact lt_irrefl 0 h1
  have hpref : σ * δ⁻¹ ^ 4 * bEps sol * (Real.exp (bTau sol r) * (r - α⁻¹)⁻¹) = δ⁻¹ ^ 4 := by
    rw [he]
    calc σ * δ⁻¹ ^ 4 * bEps sol * (σ * (r - α⁻¹) / bEps sol * (r - α⁻¹)⁻¹)
        = σ ^ 2 * δ⁻¹ ^ 4 * (bEps sol / bEps sol) * ((r - α⁻¹) * (r - α⁻¹)⁻¹) := by ring
      _ = 1 * δ⁻¹ ^ 4 * 1 * 1 := by rw [hσ, div_self hεne, mul_inv_cancel₀ hrne]
      _ = δ⁻¹ ^ 4 := by ring
  unfold bV bY bA bEps at *
  rw [h3e]
  calc σ * δ⁻¹ ^ 4 * (δ * sol.lam) *
          (r ^ 2 * (1 + (δ * sol.lam) ^ 2 * Real.exp (bTau sol r) * sol.w (bTau sol r) -
            δ * sol.lam ^ 3 * Real.exp (bTau sol r) ^ 3 * bRho sol (bTau sol r) ^ 6) * Real.exp (bTau sol r)) *
          (r - α⁻¹)⁻¹
      = r ^ 2 * (σ * δ⁻¹ ^ 4 * (δ * sol.lam) * (Real.exp (bTau sol r) * (r - α⁻¹)⁻¹)) *
          (1 + (δ * sol.lam) ^ 2 * Real.exp (bTau sol r) * sol.w (bTau sol r) -
            δ * sol.lam ^ 3 * Real.exp (bTau sol r) ^ 3 * bRho sol (bTau sol r) ^ 6) := by ring
    _ = r ^ 2 * δ⁻¹ ^ 4 *
          (1 + (δ * sol.lam) ^ 2 * Real.exp (bTau sol r) * sol.w (bTau sol r) -
            δ * sol.lam ^ 3 * Real.exp (bTau sol r) ^ 3 * bRho sol (bTau sol r) ^ 6) := by rw [hpref]
    _ = r ^ 2 * (δ⁻¹ ^ 4 * (1 + (δ * sol.lam) ^ 2 * Real.exp (bTau sol r) * sol.w (bTau sol r)) -
          (sol.lam / δ * Real.exp (bTau sol r) * bRho sol (bTau sol r) ^ 2) ^ 3) := by
          field_simp [hδne]

lemma hasDerivAt_r2_bU7_bU' (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) (hα : 0 < α ∧ α ≤ 1) {r : ℝ}
    (h1 : 0 < σ * (r - α⁻¹)) (h2 : σ * (r - α⁻¹) < bEps sol) :
    HasDerivAt (fun s => s ^ 2 * (bU sol s ^ 7 * bU' sol s))
      (r ^ 2 * (7 * bU sol r ^ 6 * bU' sol r ^ 2 + bU sol r ^ 8 - bV' sol r ^ 2)) r := by
  have hτ_neg := bTau_neg sol hδ h1 h2
  have hτ_d := hasDerivAt_bTau sol hσ hδ h1
  have hU_d := hasDerivAt_bU sol hσ hδ h1 h2
  set τ : ℝ := bTau sol r
  have hρ_d : HasDerivAt (bRho sol) (bRho' sol τ) τ :=
    (sol.hρ_deriv τ hτ_neg.le).hasDerivAt (Iic_mem_nhds hτ_neg)
  set ρ'' : ℝ :=
    bRho sol τ / 4 - sol.P τ ^ 2 * (bRho sol τ)⁻¹ ^ 7 -
      (σ * (α * δ * sol.lam) * Real.exp τ / rRad σ δ α sol.lam τ) * (bRho sol τ + 2 * bRho' sol τ) +
      (δ * sol.lam * Real.exp τ) ^ 2 * bRho sol τ
  have hρ'_d : HasDerivAt (bRho' sol) ρ'' τ :=
    (sol.hρ'_deriv τ hτ_neg.le).hasDerivAt (Iic_mem_nhds hτ_neg)
  have hexp_d : HasDerivAt (fun t => Real.exp (-t / 2)) (Real.exp (-τ / 2) * (-1 / 2)) τ := by
    have h0 : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2) τ := by
      simpa using ((hasDerivAt_id τ).neg).div_const 2
    exact h0.exp
  have hcomb_d : HasDerivAt (fun t => bRho sol t / 2 + bRho' sol t) (bRho' sol τ / 2 + ρ'') τ :=
    (hρ_d.div_const 2).fun_add hρ'_d
  have hU'_τ : HasDerivAt (fun t => σ * (Real.sqrt (bA sol) / bEps sol) * Real.exp (-t / 2) *
      (bRho sol t / 2 + bRho' sol t))
      (σ * (Real.sqrt (bA sol) / bEps sol) * Real.exp (-τ / 2) * (ρ'' - bRho sol τ / 4)) τ := by
    have hm := (hexp_d.const_mul (σ * (Real.sqrt (bA sol) / bEps sol))).fun_mul hcomb_d
    exact hm.congr_deriv (by ring)
  have hU'_d_raw := hU'_τ.comp r hτ_d
  have hfn : ((fun t => σ * (Real.sqrt (bA sol) / bEps sol) * Real.exp (-t / 2) *
      (bRho sol t / 2 + bRho' sol t)) ∘ bTau sol) = bU' sol := rfl
  rw [hfn] at hU'_d_raw
  set U'' : ℝ :=
    σ * (Real.sqrt (bA sol) / bEps sol) * Real.exp (-τ / 2) * (ρ'' - bRho sol τ / 4) * (r - α⁻¹)⁻¹
  have hU'_d : HasDerivAt (bU' sol) U'' r := hU'_d_raw
  have hr2_d : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have hU7_d : HasDerivAt (fun s => bU sol s ^ 7) (7 * bU sol r ^ 6 * bU' sol r) r := by
    have hd := (hasDerivAt_pow 7 (bU sol r)).comp r hU_d
    have hfn7 : ((fun u : ℝ => u ^ 7) ∘ bU sol) = fun s => bU sol s ^ 7 := rfl
    rw [hfn7] at hd
    exact hd.congr_deriv (by push_cast; ring)
  have hprod := hr2_d.fun_mul (hU7_d.fun_mul hU'_d)
  refine hprod.congr_deriv ?_
  have hrpos : 0 < r := by
    have hε4 : bEps sol ≤ 1 / 4 := sol.hε_lt
    have hαinv : 1 ≤ α⁻¹ := one_le_inv₀ hα.1 |>.mpr hα.2
    have hσ_abs : |σ| = 1 := abs_eq_one_of_sq_eq_one hσ
    have habs : |r - α⁻¹| ≤ 1 / 4 := by
      have : |σ * (r - α⁻¹)| = |r - α⁻¹| := by rw [abs_mul, hσ_abs, one_mul]
      rw [← this, abs_of_pos h1]; linarith
    linarith [(abs_le.mp habs).1]
  have hrne : r ≠ 0 := hrpos.ne'
  -- Key ODE identity: bU r ^ 7 * (U'' + (2 / r) * bU' r) = bU r ^ 8 - bV' r ^ 2
  have hode : bU sol r ^ 7 * (U'' + 2 * bU' sol r / r) = bU sol r ^ 8 - bV' sol r ^ 2 := by
    have he := exp_bTau sol hδ h1
    have hr_rad : α⁻¹ * rRad σ δ α sol.lam τ = r := rRad_bTau sol hσ hδ hα h1
    have hρ_pos : 0 < bRho sol τ := by unfold bRho; linarith [(sol.hρ_bd τ hτ_neg.le).1]
    have hεne : bEps sol ≠ 0 := (bEps_pos sol hδ).ne'
    have hδne : δ ≠ 0 := hδ.1.ne'
    have hr1ne : r - α⁻¹ ≠ 0 := by intro h; rw [h, mul_zero] at h1; exact lt_irrefl 0 h1
    have hτ_inv : (r - α⁻¹)⁻¹ = σ / (bEps sol * Real.exp τ) := by
      rw [he]
      have hσne : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
      field_simp [hεne, hr1ne, hσne]
    have hcurv : σ * (α * δ * sol.lam) * Real.exp τ / rRad σ δ α sol.lam τ =
        σ * bEps sol * Real.exp τ / r := by
      have hαne : α ≠ 0 := hα.1.ne'
      have hrne' : rRad σ δ α sol.lam τ ≠ 0 := by
        intro h; rw [h, mul_zero] at hr_rad; exact hrne hr_rad.symm
      rw [← hr_rad, div_eq_div_iff hrne' (mul_ne_zero (inv_ne_zero hαne) hrne')]
      unfold bEps
      calc σ * (α * δ * sol.lam) * Real.exp τ * (α⁻¹ * rRad σ δ α sol.lam τ)
          = (α * α⁻¹) * (σ * (δ * sol.lam) * Real.exp τ * rRad σ δ α sol.lam τ) := by ring
        _ = σ * (δ * sol.lam) * Real.exp τ * rRad σ δ α sol.lam τ := by rw [mul_inv_cancel₀ hαne, one_mul]
    have hU''_simp : U'' + 2 * bU' sol r / r =
        (Real.sqrt (bA sol) / bEps sol ^ 2) * (Real.exp (-τ / 2) * (Real.exp τ)⁻¹) *
          (-(sol.P τ ^ 2 * (bRho sol τ)⁻¹ ^ 7) + (bEps sol * Real.exp τ) ^ 2 * bRho sol τ) := by
      have hτeq : bTau sol r = τ := rfl
      have hene : Real.exp τ ≠ 0 := (Real.exp_pos _).ne'
      have hσ2 : σ * σ = 1 := by rw [← sq]; exact hσ
      have h1' : U'' = (Real.sqrt (bA sol) / bEps sol ^ 2) * (Real.exp (-τ / 2) * (Real.exp τ)⁻¹) *
          (-(sol.P τ ^ 2 * (bRho sol τ)⁻¹ ^ 7) -
            (σ * bEps sol * Real.exp τ / r) * (bRho sol τ + 2 * bRho' sol τ) +
            (bEps sol * Real.exp τ) ^ 2 * bRho sol τ) := by
        dsimp only [U'', ρ'']
        rw [hcurv, hτ_inv]
        have hεeq : δ * sol.lam = bEps sol := rfl
        rw [hεeq]
        calc σ * (Real.sqrt (bA sol) / bEps sol) * Real.exp (-τ / 2) *
                (bRho sol τ / 4 - sol.P τ ^ 2 * (bRho sol τ)⁻¹ ^ 7 -
                  σ * bEps sol * Real.exp τ / r * (bRho sol τ + 2 * bRho' sol τ) +
                  (bEps sol * Real.exp τ) ^ 2 * bRho sol τ - bRho sol τ / 4) *
                (σ / (bEps sol * Real.exp τ))
            = (σ * σ) * (Real.sqrt (bA sol) / bEps sol ^ 2) * (Real.exp (-τ / 2) * (Real.exp τ)⁻¹) *
                (-(sol.P τ ^ 2 * (bRho sol τ)⁻¹ ^ 7) -
                  σ * bEps sol * Real.exp τ / r * (bRho sol τ + 2 * bRho' sol τ) +
                  (bEps sol * Real.exp τ) ^ 2 * bRho sol τ) := by
                rw [div_eq_mul_inv (a := σ), mul_inv]; ring
          _ = _ := by rw [hσ2, one_mul]
      have h2' : 2 * bU' sol r / r =
          (Real.sqrt (bA sol) / bEps sol ^ 2) * (Real.exp (-τ / 2) * (Real.exp τ)⁻¹) *
            ((σ * bEps sol * Real.exp τ / r) * (bRho sol τ + 2 * bRho' sol τ)) := by
        unfold bU'; rw [hτeq]
        calc 2 * (σ * (Real.sqrt (bA sol) / bEps sol) * Real.exp (-τ / 2) *
                (bRho sol τ / 2 + bRho' sol τ)) / r
            = (Real.sqrt (bA sol) / bEps sol) * Real.exp (-τ / 2) *
                (σ / r * (bRho sol τ + 2 * bRho' sol τ)) := by ring
          _ = (Real.sqrt (bA sol) / bEps sol) * (bEps sol / bEps sol) *
                (Real.exp (-τ / 2) * ((Real.exp τ)⁻¹ * Real.exp τ)) *
                (σ / r * (bRho sol τ + 2 * bRho' sol τ)) := by
                rw [div_self hεne, inv_mul_cancel₀ hene, mul_one, mul_one]
          _ = (Real.sqrt (bA sol) / bEps sol ^ 2) * (Real.exp (-τ / 2) * (Real.exp τ)⁻¹) *
                ((σ * bEps sol * Real.exp τ / r) * (bRho sol τ + 2 * bRho' sol τ)) := by ring
      rw [h1', h2']; ring
    rw [hU''_simp]
    unfold bU bV'
    have hτeq : bTau sol r = τ := rfl
    rw [hτeq, sol.hQ_eq τ hτ_neg.le]
    have hAsq : Real.sqrt (bA sol) ^ 7 * Real.sqrt (bA sol) = bA sol ^ 4 := by
      calc Real.sqrt (bA sol) ^ 7 * Real.sqrt (bA sol) = (Real.sqrt (bA sol) ^ 2) ^ 4 := by ring
        _ = bA sol ^ 4 := by rw [Real.sq_sqrt (bA_pos sol hδ).le]
    have hAsq8 : Real.sqrt (bA sol) ^ 8 = bA sol ^ 4 := by
      calc Real.sqrt (bA sol) ^ 8 = (Real.sqrt (bA sol) ^ 2) ^ 4 := by ring
        _ = bA sol ^ 4 := by rw [Real.sq_sqrt (bA_pos sol hδ).le]
    have hexp1 : Real.exp (τ / 2) ^ 7 * (Real.exp (-τ / 2) * (Real.exp τ)⁻¹) = Real.exp τ ^ 2 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have hexp8 : Real.exp (τ / 2) ^ 8 = Real.exp τ ^ 4 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hρ7 : bRho sol τ ^ 7 * (bRho sol τ)⁻¹ ^ 7 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hρ_pos.ne', one_pow]
    have hA4 : bA sol ^ 4 / bEps sol ^ 2 = (δ⁻¹ ^ 4 * bEps sol) ^ 2 := by
      unfold bA bEps; field_simp [hδne]
    calc (Real.sqrt (bA sol) * Real.exp (τ / 2) * bRho sol τ) ^ 7 *
            (Real.sqrt (bA sol) / bEps sol ^ 2 * (Real.exp (-τ / 2) * (Real.exp τ)⁻¹) *
              (-(sol.P τ ^ 2 * (bRho sol τ)⁻¹ ^ 7) + (bEps sol * Real.exp τ) ^ 2 * bRho sol τ))
        = (Real.sqrt (bA sol) ^ 7 * Real.sqrt (bA sol)) / bEps sol ^ 2 *
            (Real.exp (τ / 2) ^ 7 * (Real.exp (-τ / 2) * (Real.exp τ)⁻¹)) *
            (-(sol.P τ ^ 2 * (bRho sol τ ^ 7 * (bRho sol τ)⁻¹ ^ 7)) +
              bEps sol ^ 2 * Real.exp τ ^ 2 * bRho sol τ ^ 8) := by ring
      _ = bA sol ^ 4 / bEps sol ^ 2 * Real.exp τ ^ 2 *
            (-sol.P τ ^ 2 + bEps sol ^ 2 * Real.exp τ ^ 2 * bRho sol τ ^ 8) := by
          rw [hAsq, hexp1, hρ7, mul_one]
      _ = bA sol ^ 4 * Real.exp τ ^ 4 * bRho sol τ ^ 8 -
            (bA sol ^ 4 / bEps sol ^ 2) * Real.exp τ ^ 2 * sol.P τ ^ 2 := by
          field_simp [hεne]; ring
      _ = (Real.sqrt (bA sol) * Real.exp (τ / 2) * bRho sol τ) ^ 8 -
            (σ * δ⁻¹ ^ 4 * bEps sol * (Real.exp τ * sol.P τ)) ^ 2 := by
          rw [hA4]
          calc bA sol ^ 4 * Real.exp τ ^ 4 * bRho sol τ ^ 8 -
                  (δ⁻¹ ^ 4 * bEps sol) ^ 2 * Real.exp τ ^ 2 * sol.P τ ^ 2
              = Real.sqrt (bA sol) ^ 8 * Real.exp (τ / 2) ^ 8 * bRho sol τ ^ 8 -
                  σ ^ 2 * (δ⁻¹ ^ 4 * bEps sol) ^ 2 * Real.exp τ ^ 2 * sol.P τ ^ 2 := by
                rw [hAsq8, hexp8, hσ, one_mul]
            _ = _ := by ring
  calc 2 * r * (bU sol r ^ 7 * bU' sol r) +
          r ^ 2 * (7 * bU sol r ^ 6 * bU' sol r * bU' sol r + bU sol r ^ 7 * U'')
      = r ^ 2 * (7 * bU sol r ^ 6 * bU' sol r ^ 2 + bU sol r ^ 7 * (U'' + 2 * bU' sol r / r)) := by
        field_simp [hrne]; ring
    _ = r ^ 2 * (7 * bU sol r ^ 6 * bU' sol r ^ 2 + (bU sol r ^ 8 - bV' sol r ^ 2)) := by rw [hode]
    _ = r ^ 2 * (7 * bU sol r ^ 6 * bU' sol r ^ 2 + bU sol r ^ 8 - bV' sol r ^ 2) := by ring

lemma bEndpoint_values (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) :
    bW' sol (α⁻¹ + σ * bEps sol) = 0 ∧
    bU' sol (α⁻¹ + σ * bEps sol) = 0 ∧
    σ * bV' sol (α⁻¹ + σ * bEps sol) = κ * bY sol (α⁻¹ + σ * bEps sol) ^ 3 := by
  have hτ0 : bTau sol (α⁻¹ + σ * bEps sol) = 0 := by
    unfold bTau
    have h1 : σ * (α⁻¹ + σ * bEps sol - α⁻¹) = bEps sol := by
      calc σ * (α⁻¹ + σ * bEps sol - α⁻¹) = σ ^ 2 * bEps sol := by ring
        _ = bEps sol := by rw [hσ, one_mul]
    rw [h1, div_self (bEps_pos sol hδ).ne', Real.log_one]
  have hrob : bRho sol 0 / 2 + bRho' sol 0 = 0 := by
    unfold bRho bRho'
    rw [Real.exp_zero, one_mul, one_mul]
    linarith [sol.hρ_robin]
  refine ⟨?_, ?_, ?_⟩
  · unfold bW'; rw [hτ0, hrob, mul_zero]
  · unfold bU'; rw [hτ0, hrob, mul_zero]
  · unfold bV' bY bRho
    rw [hτ0, sol.hQ_eq 0 le_rfl, Real.exp_zero, one_mul, one_mul, mul_one, sol.hP_bc]
    unfold bA bEps
    have hδne : δ ≠ 0 := hδ.1.ne'
    calc σ * (σ * δ⁻¹ ^ 4 * (δ * sol.lam) * (κ * sol.lam ^ 2 * (ρ₀ 0 + sol.p 0) ^ 6))
        = σ ^ 2 * (δ⁻¹ ^ 4 * δ) * κ * sol.lam ^ 3 * (ρ₀ 0 + sol.p 0) ^ 6 := by ring
      _ = κ * (sol.lam / δ * (ρ₀ 0 + sol.p 0) ^ 2) ^ 3 := by
          rw [hσ, one_mul]; field_simp [hδne]

lemma bDecay_bounds (hσ : σ ^ 2 = 1) (hδ : SmallDelta δ) {r : ℝ}
    (h1 : 0 < σ * (r - α⁻¹)) (h2 : σ * (r - α⁻¹) ≤ bEps sol) :
    |bW sol r| ≤ (16 * bA sol ^ 2 / bEps sol ^ 2) * (r - α⁻¹) ^ 2 ∧
    |bW' sol r| ≤ (96 * bA sol ^ 2 / bEps sol ^ 2) * |r - α⁻¹| ∧
    |bV sol r - δ⁻¹ ^ 4| ≤ (2 * δ⁻¹ ^ 4 * bEps sol) * |r - α⁻¹| ∧
    |bV' sol r| ≤ (2 * δ⁻¹ ^ 4) * |r - α⁻¹| ∧
    |bU sol r| ≤ 2 * Real.sqrt (bA sol / bEps sol) * Real.sqrt |r - α⁻¹| ∧
    (1 / 2) * Real.sqrt (bA sol / bEps sol) * Real.sqrt |r - α⁻¹| ≤ bU sol r ∧
    0 < bU sol r ∧ 0 < bV sol r := by
  have hτ_le := bTau_nonpos sol hδ h1 h2
  have hσ_abs : |σ| = 1 := abs_eq_one_of_sq_eq_one hσ
  have habs_r : σ * (r - α⁻¹) = |r - α⁻¹| := by
    rw [← abs_of_pos h1, abs_mul, hσ_abs, one_mul]
  have he : Real.exp (bTau sol r) = |r - α⁻¹| / bEps sol := by
    rw [exp_bTau sol hδ h1, habs_r]
  have hρ : 1 / 2 ≤ bRho sol (bTau sol r) ∧ bRho sol (bTau sol r) ≤ 2 := sol.hρ_bd (bTau sol r) hτ_le
  have hP := sol.hP_bd (bTau sol r) hτ_le
  have hw := sol.hw_bd (bTau sol r) hτ_le
  have hεpos := bEps_pos sol hδ
  have hApos := bA_pos sol hδ
  have hρ'_abs : |bRho' sol (bTau sol r)| ≤ 1 := by
    unfold bRho'
    have hu1_pos := u₁_pos (lt_of_le_of_lt hτ_le τMax_pos)
    have hu1_le : u₁ (bTau sol r) ≤ 1 / 2 := by linarith [u₁_le_u₁_zero hτ_le, ρMin_lt_one]
    have hq : |Real.exp (bTau sol r) * sol.q (bTau sol r)| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (bTau sol r) * |sol.q (bTau sol r)| ≤ 1 * (R₀ * δ) :=
            mul_le_mul (Real.exp_le_one_iff.mpr hτ_le) (sol.hq_bd _ hτ_le) (abs_nonneg _) zero_le_one
        _ ≤ 1 / 4 := by linarith [hδ.2.2.2.1]
    have := abs_add_le (-u₁ (bTau sol r)) (Real.exp (bTau sol r) * sol.q (bTau sol r))
    rw [abs_neg, abs_of_pos hu1_pos] at this
    linarith
  have hcomb : |bRho sol (bTau sol r) / 2 + bRho' sol (bTau sol r)| ≤ 3 := by
    have t1 := abs_add_le (bRho sol (bTau sol r) / 2) (bRho' sol (bTau sol r))
    rw [abs_of_pos (a := bRho sol (bTau sol r) / 2) (by linarith [hρ.1])] at t1
    linarith [hρ.2]
  have hW_bd : |bW sol r| ≤ (16 * bA sol ^ 2 / bEps sol ^ 2) * (r - α⁻¹) ^ 2 := by
    unfold bW bY
    rw [abs_of_nonneg (sq_nonneg _), he]
    have hρ4 : bRho sol (bTau sol r) ^ 4 ≤ 16 := by
      calc bRho sol (bTau sol r) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by linarith [hρ.1]) hρ.2 4
        _ = 16 := by norm_num
    have hsq : |r - α⁻¹| ^ 2 = (r - α⁻¹) ^ 2 := sq_abs _
    calc (bA sol * (|r - α⁻¹| / bEps sol) * bRho sol (bTau sol r) ^ 2) ^ 2
        = bA sol ^ 2 / bEps sol ^ 2 * (r - α⁻¹) ^ 2 * bRho sol (bTau sol r) ^ 4 := by rw [← hsq]; ring
      _ ≤ bA sol ^ 2 / bEps sol ^ 2 * (r - α⁻¹) ^ 2 * 16 :=
          mul_le_mul_of_nonneg_left hρ4 (by positivity)
      _ = (16 * bA sol ^ 2 / bEps sol ^ 2) * (r - α⁻¹) ^ 2 := by ring
  have hW'_bd : |bW' sol r| ≤ (96 * bA sol ^ 2 / bEps sol ^ 2) * |r - α⁻¹| := by
    unfold bW'
    rw [he, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      hσ_abs, mul_one, abs_of_pos (div_pos (sq_pos_of_pos hApos) hεpos),
      abs_of_nonneg (div_nonneg (abs_nonneg _) hεpos.le),
      abs_of_pos (a := bRho sol (bTau sol r) ^ 3) (pow_pos (by linarith [hρ.1]) 3)]
    have hρ3 : bRho sol (bTau sol r) ^ 3 ≤ 8 := by
      calc bRho sol (bTau sol r) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by linarith [hρ.1]) hρ.2 3
        _ = 8 := by norm_num
    have hinner : bRho sol (bTau sol r) ^ 3 * |bRho sol (bTau sol r) / 2 + bRho' sol (bTau sol r)| ≤ 24 := by
      calc _ ≤ 8 * 3 := mul_le_mul hρ3 hcomb (abs_nonneg _) (by norm_num)
        _ = 24 := by norm_num
    calc 4 * (bA sol ^ 2 / bEps sol) * (|r - α⁻¹| / bEps sol) * bRho sol (bTau sol r) ^ 3 *
            |bRho sol (bTau sol r) / 2 + bRho' sol (bTau sol r)|
        = (4 * bA sol ^ 2 / bEps sol ^ 2 * |r - α⁻¹|) *
            (bRho sol (bTau sol r) ^ 3 * |bRho sol (bTau sol r) / 2 + bRho' sol (bTau sol r)|) := by ring
      _ ≤ (4 * bA sol ^ 2 / bEps sol ^ 2 * |r - α⁻¹|) * 24 := mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (96 * bA sol ^ 2 / bEps sol ^ 2) * |r - α⁻¹| := by ring
  have hV_bd : |bV sol r - δ⁻¹ ^ 4| ≤ (2 * δ⁻¹ ^ 4 * bEps sol) * |r - α⁻¹| := by
    unfold bV
    have hrew : δ⁻¹ ^ 4 * (1 + bEps sol ^ 2 * Real.exp (bTau sol r) * sol.w (bTau sol r)) - δ⁻¹ ^ 4 =
        δ⁻¹ ^ 4 * bEps sol * |r - α⁻¹| * sol.w (bTau sol r) := by
      rw [he]; field_simp [hεpos.ne']; ring
    rw [hrew, abs_mul, abs_of_nonneg (by have := hδ.1; positivity)]
    calc δ⁻¹ ^ 4 * bEps sol * |r - α⁻¹| * |sol.w (bTau sol r)|
        ≤ (δ⁻¹ ^ 4 * bEps sol * |r - α⁻¹|) * 2 := mul_le_mul_of_nonneg_left hw (by have := hδ.1; positivity)
      _ = (2 * δ⁻¹ ^ 4 * bEps sol) * |r - α⁻¹| := by ring
  have hV'_bd : |bV' sol r| ≤ (2 * δ⁻¹ ^ 4) * |r - α⁻¹| := by
    unfold bV'
    rw [sol.hQ_eq _ hτ_le, he]
    have hrew : σ * δ⁻¹ ^ 4 * bEps sol * (|r - α⁻¹| / bEps sol * sol.P (bTau sol r)) =
        σ * δ⁻¹ ^ 4 * |r - α⁻¹| * sol.P (bTau sol r) := by
      field_simp [hεpos.ne']
    rw [hrew, abs_mul, abs_mul, abs_mul, hσ_abs, one_mul,
      abs_of_pos (a := δ⁻¹ ^ 4) (pow_pos (inv_pos.mpr hδ.1) 4),
      abs_abs, abs_of_pos (a := sol.P (bTau sol r)) (by linarith [hP.1])]
    calc δ⁻¹ ^ 4 * |r - α⁻¹| * sol.P (bTau sol r) ≤ δ⁻¹ ^ 4 * |r - α⁻¹| * 2 :=
          mul_le_mul_of_nonneg_left hP.2 (by have := hδ.1; positivity)
      _ = (2 * δ⁻¹ ^ 4) * |r - α⁻¹| := by ring
  have hU_eq : bU sol r = Real.sqrt (bA sol / bEps sol) * Real.sqrt |r - α⁻¹| * bRho sol (bTau sol r) := by
    unfold bU
    have hehalf : Real.exp (bTau sol r / 2) = Real.sqrt (|r - α⁻¹| / bEps sol) := by
      rw [← he]
      symm
      refine (Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hehalf, Real.sqrt_div (abs_nonneg _), Real.sqrt_div hApos.le]
    ring
  have hU_pos : 0 < bU sol r := by
    rw [hU_eq]
    have hrabs_pos : 0 < |r - α⁻¹| := by rw [← habs_r]; exact h1
    have hρpos : 0 < bRho sol (bTau sol r) := by linarith [hρ.1]
    positivity
  have hU_hi : |bU sol r| ≤ 2 * Real.sqrt (bA sol / bEps sol) * Real.sqrt |r - α⁻¹| := by
    rw [abs_of_pos hU_pos, hU_eq]
    calc Real.sqrt (bA sol / bEps sol) * Real.sqrt |r - α⁻¹| * bRho sol (bTau sol r)
        ≤ Real.sqrt (bA sol / bEps sol) * Real.sqrt |r - α⁻¹| * 2 :=
          mul_le_mul_of_nonneg_left hρ.2 (by positivity)
      _ = 2 * Real.sqrt (bA sol / bEps sol) * Real.sqrt |r - α⁻¹| := by ring
  have hU_lo : (1 / 2) * Real.sqrt (bA sol / bEps sol) * Real.sqrt |r - α⁻¹| ≤ bU sol r := by
    rw [hU_eq]
    calc (1 / 2) * Real.sqrt (bA sol / bEps sol) * Real.sqrt |r - α⁻¹|
        = Real.sqrt (bA sol / bEps sol) * Real.sqrt |r - α⁻¹| * (1 / 2) := by ring
      _ ≤ Real.sqrt (bA sol / bEps sol) * Real.sqrt |r - α⁻¹| * bRho sol (bTau sol r) :=
          mul_le_mul_of_nonneg_left hρ.1 (by positivity)
  have hV_pos : 0 < bV sol r := by
    unfold bV
    have hε4 : bEps sol ≤ 1 / 4 := sol.hε_lt
    have he1 : Real.exp (bTau sol r) ≤ 1 := Real.exp_le_one_iff.mpr hτ_le
    have hterm : |bEps sol ^ 2 * Real.exp (bTau sol r) * sol.w (bTau sol r)| ≤ 1 / 8 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
      have h1' : bEps sol ^ 2 ≤ 1 / 16 := by nlinarith only [hεpos, hε4]
      have h2' : bEps sol ^ 2 * Real.exp (bTau sol r) ≤ 1 / 16 := by
        calc _ ≤ (1 / 16) * 1 := mul_le_mul h1' he1 (Real.exp_pos _).le (by norm_num)
          _ = 1 / 16 := mul_one _
      calc bEps sol ^ 2 * Real.exp (bTau sol r) * |sol.w (bTau sol r)|
          ≤ (1 / 16) * 2 := mul_le_mul h2' hw (abs_nonneg _) (by norm_num)
        _ = 1 / 8 := by norm_num
    have hgt : 0 < 1 + bEps sol ^ 2 * Real.exp (bTau sol r) * sol.w (bTau sol r) := by
      linarith [(abs_le.mp hterm).1]
    exact mul_pos (pow_pos (inv_pos.mpr hδ.1) 4) hgt
  exact ⟨hW_bd, hW'_bd, hV_bd, hV'_bd, hU_hi, hU_lo, hU_pos, hV_pos⟩

end BranchRadial

/-! ## Section 5: Gluing the two branches into the unit-volume counterexample and proving `OMA.disproof` -/

lemma exists_unit_vol_alpha :
    ∃ (δ α : ℝ) (hδ : SmallDelta δ) (hα : 0 < α ∧ α ≤ 1),
      volS / 3 * ((α⁻¹ + bEps (mkBranchSol (by norm_num : (1 : ℝ) ^ 2 = 1) hδ ⟨hα.1.le, hα.2⟩)) ^ 3 -
        (α⁻¹ - bEps (mkBranchSol (by norm_num : (-1 : ℝ) ^ 2 = 1) hδ ⟨hα.1.le, hα.2⟩)) ^ 3) = 1 := by
  obtain ⟨δ, hδ, hδ_vol⟩ := exists_smallDelta_vol
  have hσP : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hσM : (-1 : ℝ) ^ 2 = 1 := by norm_num
  set α_min : ℝ := Real.sqrt (volS * δ * lam₀ / 6)
  have hα_min_pos : 0 < α_min := by have := volS_pos; have := hδ.1; have := lam₀_pos; positivity
  have hα_min_lt : α_min < 1 := by
    have hle : volS * δ * lam₀ / 6 < 1 := by
      have h1 : volS * δ * lam₀ ≤ volS * δ * Λ :=
        mul_le_mul_of_nonneg_left lam₀_le_Λ (mul_nonneg volS_pos.le hδ.1.le)
      linarith [hδ_vol]
    calc α_min = Real.sqrt (volS * δ * lam₀ / 6) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (by have := volS_pos; have := hδ.1; have := lam₀_pos; positivity) hle
      _ = 1 := Real.sqrt_one
  let lamP : ℝ → ℝ := fixLam 1 δ hσP hδ
  let lamM : ℝ → ℝ := fixLam (-1) δ hσM hδ
  let Vfun : ℝ → ℝ := fun α => volS / 3 * ((α⁻¹ + δ * lamP α) ^ 3 - (α⁻¹ - δ * lamM α) ^ 3)
  have hsub01 : Set.Icc α_min 1 ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_left hα_min_pos.le
  have hVfun_cont : ContinuousOn Vfun (Set.Icc α_min 1) := by
    have hinv : ContinuousOn (fun α : ℝ => α⁻¹) (Set.Icc α_min 1) :=
      ContinuousOn.inv₀ continuousOn_id fun α hα => (lt_of_lt_of_le hα_min_pos hα.1).ne'
    have hcP : ContinuousOn lamP (Set.Icc α_min 1) := (continuousOn_fixLam hσP hδ).mono hsub01
    have hcM : ContinuousOn lamM (Set.Icc α_min 1) := (continuousOn_fixLam hσM hδ).mono hsub01
    exact continuousOn_const.mul (((hinv.add (continuousOn_const.mul hcP)).pow 3).sub
      ((hinv.sub (continuousOn_const.mul hcM)).pow 3))
  have hV_1 : Vfun 1 ≤ 1 := by
    have h101 : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := ⟨zero_le_one, le_rfl⟩
    have hsbP := state_bounds hσP hδ h101 (fixPt 1 δ 1 hσP hδ h101).2
    have hsbM := state_bounds hσM hδ h101 (fixPt (-1) δ 1 hσM hδ h101).2
    have hlamP_eq : lamP 1 = (fixPt 1 δ 1 hσP hδ h101).1.2.2.2 := by simp [lamP, fixLam, h101]
    have hlamM_eq : lamM 1 = (fixPt (-1) δ 1 hσM hδ h101).1.2.2.2 := by simp [lamM, fixLam, h101]
    set a2 : ℝ := 1 + δ * lamP 1
    set a1 : ℝ := 1 - δ * lamM 1
    have ha2_lo : 1 ≤ a2 := by dsimp [a2]; rw [hlamP_eq]; linarith [hsbP.2.1.1]
    have ha2_hi : a2 ≤ 5 / 4 := by dsimp [a2]; rw [hlamP_eq]; linarith [hsbP.2.1.2]
    have ha1_lo : 3 / 4 ≤ a1 := by dsimp [a1]; rw [hlamM_eq]; linarith [hsbM.2.1.2]
    have ha1_hi : a1 ≤ 1 := by dsimp [a1]; rw [hlamM_eq]; linarith [hsbM.2.1.1]
    have hdiff : a2 - a1 ≤ 4 * Λ * δ := by
      dsimp [a2, a1]; rw [hlamP_eq, hlamM_eq]
      have h1 := mul_le_mul_of_nonneg_left hsbP.1.2 hδ.1.le
      have h2 := mul_le_mul_of_nonneg_left hsbM.1.2 hδ.1.le
      linarith
    have hquad : a2 ^ 2 + a1 * a2 + a1 ^ 2 ≤ 5 := by nlinarith only [ha1_lo, ha1_hi, ha2_lo, ha2_hi]
    have hcu : a2 ^ 3 - a1 ^ 3 ≤ 20 * Λ * δ := by
      rw [show a2 ^ 3 - a1 ^ 3 = (a2 - a1) * (a2 ^ 2 + a1 * a2 + a1 ^ 2) by ring]
      have h1 : 0 ≤ a2 - a1 := by linarith
      have h2 : 0 ≤ a2 ^ 2 + a1 * a2 + a1 ^ 2 := by nlinarith only [ha1_lo, ha2_lo]
      calc (a2 - a1) * (a2 ^ 2 + a1 * a2 + a1 ^ 2) ≤ (4 * Λ * δ) * 5 :=
            mul_le_mul hdiff hquad h2 (by have := Λ_pos; have := hδ.1; positivity)
        _ = 20 * Λ * δ := by ring
    dsimp [Vfun]
    rw [inv_one]
    change volS / 3 * (a2 ^ 3 - a1 ^ 3) ≤ 1
    have h3 := mul_le_mul_of_nonneg_left hcu (div_nonneg volS_pos.le (by norm_num : (0 : ℝ) ≤ 3))
    linarith [hδ_vol]
  have hV_min : 1 ≤ Vfun α_min := by
    have hm01 : 0 ≤ α_min ∧ α_min ≤ 1 := ⟨hα_min_pos.le, hα_min_lt.le⟩
    have hsbP := state_bounds hσP hδ hm01 (fixPt 1 δ α_min hσP hδ hm01).2
    have hsbM := state_bounds hσM hδ hm01 (fixPt (-1) δ α_min hσM hδ hm01).2
    have hlamP_eq : lamP α_min = (fixPt 1 δ α_min hσP hδ hm01).1.2.2.2 := by simp [lamP, fixLam, hm01]
    have hlamM_eq : lamM α_min = (fixPt (-1) δ α_min hσM hδ hm01).1.2.2.2 := by simp [lamM, fixLam, hm01]
    set a2 : ℝ := α_min⁻¹ + δ * lamP α_min
    set a1 : ℝ := α_min⁻¹ - δ * lamM α_min
    have hαinv : 1 ≤ α_min⁻¹ := (one_le_inv₀ hα_min_pos).mpr hα_min_lt.le
    have ha2_ge : α_min⁻¹ ≤ a2 := by dsimp [a2]; rw [hlamP_eq]; linarith [hsbP.2.1.1]
    have ha1_pos : 0 < a1 := by dsimp [a1]; rw [hlamM_eq]; linarith [hsbM.2.1.2]
    have hdiff : δ * lam₀ ≤ a2 - a1 := by
      dsimp [a2, a1]; rw [hlamP_eq, hlamM_eq]
      have h1 := mul_le_mul_of_nonneg_left hsbP.1.1 hδ.1.le
      have h2 := mul_le_mul_of_nonneg_left hsbM.1.1 hδ.1.le
      linarith
    have hquad : α_min⁻¹ ^ 2 ≤ a2 ^ 2 + a1 * a2 + a1 ^ 2 := by
      have h1 : α_min⁻¹ ^ 2 ≤ a2 ^ 2 := by nlinarith only [hαinv, ha2_ge]
      nlinarith only [h1, ha1_pos, ha2_ge, hαinv]
    have hcu : δ * lam₀ * α_min⁻¹ ^ 2 ≤ a2 ^ 3 - a1 ^ 3 := by
      rw [show a2 ^ 3 - a1 ^ 3 = (a2 - a1) * (a2 ^ 2 + a1 * a2 + a1 ^ 2) by ring]
      exact mul_le_mul hdiff hquad (sq_nonneg _) (by linarith [mul_pos hδ.1 lam₀_pos])
    have hsq : α_min ^ 2 = volS * δ * lam₀ / 6 :=
      Real.sq_sqrt (by have := volS_pos; have := hδ.1; have := lam₀_pos; positivity)
    have hval : volS / 3 * (δ * lam₀ * α_min⁻¹ ^ 2) = 2 := by
      have hne : volS * δ * lam₀ ≠ 0 := (mul_pos (mul_pos volS_pos hδ.1) lam₀_pos).ne'
      rw [inv_pow, hsq, inv_div]
      calc volS / 3 * (δ * lam₀ * (6 / (volS * δ * lam₀)))
          = 2 * ((volS * δ * lam₀) / (volS * δ * lam₀)) := by ring
        _ = 2 := by rw [div_self hne, mul_one]
    dsimp [Vfun]
    change 1 ≤ volS / 3 * (a2 ^ 3 - a1 ^ 3)
    have h3 := mul_le_mul_of_nonneg_left hcu (div_nonneg volS_pos.le (by norm_num : (0 : ℝ) ≤ 3))
    linarith
  obtain ⟨α, hα_mem, hV_eq⟩ := intermediate_value_Icc' hα_min_lt.le hVfun_cont ⟨hV_1, hV_min⟩
  have hα : 0 < α ∧ α ≤ 1 := ⟨lt_of_lt_of_le hα_min_pos hα_mem.1, hα_mem.2⟩
  refine ⟨δ, α, hδ, hα, ?_⟩
  have hα0 : 0 ≤ α ∧ α ≤ 1 := ⟨hα.1.le, hα.2⟩
  have hrew : volS / 3 * ((α⁻¹ + bEps (mkBranchSol hσP hδ hα0)) ^ 3 -
      (α⁻¹ - bEps (mkBranchSol hσM hδ hα0)) ^ 3) = Vfun α := by
    dsimp only [Vfun, lamP, lamM, fixLam, bEps]
    rw [dif_pos hα0, dif_pos hα0]; rfl
  rw [hrew, hV_eq]

section GluedShell
variable {δ α : ℝ} (hδ : SmallDelta δ) (hα : 0 < α ∧ α ≤ 1)
  (solP : BranchSol 1 δ α) (solM : BranchSol (-1) δ α)

def gR₁ : ℝ := α⁻¹ - bEps solM
def gR₂ : ℝ := α⁻¹ + bEps solP
def gY (r : ℝ) : ℝ := if α⁻¹ < r then bY solP r else if r < α⁻¹ then bY solM r else 0
def gU (r : ℝ) : ℝ := if α⁻¹ < r then bU solP r else if r < α⁻¹ then bU solM r else 0
def gU' (r : ℝ) : ℝ := if α⁻¹ < r then bU' solP r else if r < α⁻¹ then bU' solM r else 0
def gW (r : ℝ) : ℝ := if α⁻¹ < r then bW solP r else if r < α⁻¹ then bW solM r else 0
def gW' (r : ℝ) : ℝ := if α⁻¹ < r then bW' solP r else if r < α⁻¹ then bW' solM r else 0
def gV (r : ℝ) : ℝ := if α⁻¹ < r then bV solP r else if r < α⁻¹ then bV solM r else δ⁻¹ ^ 4
def gV' (r : ℝ) : ℝ := if α⁻¹ < r then bV' solP r else if r < α⁻¹ then bV' solM r else 0

lemma gMemP {r : ℝ} (h1 : α⁻¹ < r) (h2 : r ≤ gR₂ solP) :
    0 < (1 : ℝ) * (r - α⁻¹) ∧ (1 : ℝ) * (r - α⁻¹) ≤ bEps solP := by
  unfold gR₂ at h2; exact ⟨by linarith, by linarith⟩

lemma gMemM {r : ℝ} (h1 : gR₁ solM ≤ r) (h2 : r < α⁻¹) :
    0 < (-1 : ℝ) * (r - α⁻¹) ∧ (-1 : ℝ) * (r - α⁻¹) ≤ bEps solM := by
  unfold gR₁ at h1; exact ⟨by linarith, by linarith⟩

include hδ hα

lemma gR_bounds :
    0 < gR₁ solM ∧ gR₁ solM < α⁻¹ ∧ α⁻¹ < gR₂ solP ∧ gR₁ solM < gR₂ solP := by
  have hr₀ : 1 ≤ α⁻¹ := (one_le_inv₀ hα.1).mpr hα.2
  have hεP : 0 < bEps solP := bEps_pos solP hδ
  have hεM : 0 < bEps solM := bEps_pos solM hδ
  have hεM_le : bEps solM ≤ 1 / 4 := solM.hε_lt
  unfold gR₁ gR₂
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma gW_cont_and_deriv :
    ContinuousOn (gW solP solM) (Set.Icc (gR₁ solM) (gR₂ solP)) ∧
    ContinuousOn (gW' solP solM) (Set.Icc (gR₁ solM) (gR₂ solP)) ∧
    ∀ r ∈ Set.Icc (gR₁ solM) (gR₂ solP),
      HasDerivWithinAt (gW solP solM) (gW' solP solM r) (Set.Icc (gR₁ solM) (gR₂ solP)) r := by
  have hσP : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hσM : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hR := gR_bounds hδ hα solP solM
  set R₁ := gR₁ solM
  set R₂ := gR₂ solP
  set εP := bEps solP
  set εM := bEps solM
  have hεP_pos : 0 < εP := bEps_pos solP hδ
  have hεM_pos : 0 < εM := bEps_pos solM hδ
  have hW_cont : ContinuousOn (gW solP solM) (Set.Icc R₁ R₂) := by
    intro r hr
    rcases lt_trichotomy r α⁻¹ with hlt | rfl | hgt
    · have hev : gW solP solM =ᶠ[𝓝[Set.Icc R₁ R₂] r] bW solM := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)] with s hs
        have hs' : s < α⁻¹ := hs; simp [gW, not_lt.mpr hs'.le, hs']
      have hc : ContinuousWithinAt (bW solM) (Set.Icc R₁ R₂) r := by
        have hm := gMemM solM hr.1 hlt
        have hd := hasDerivWithinAt_bW solM hσM hδ hm.1 hm.2
          (S := Set.Ico R₁ α⁻¹) (fun s hs => gMemM solM hs.1 hs.2)
        have hsub : 𝓝[Set.Icc R₁ R₂] r ≤ 𝓝[Set.Ico R₁ α⁻¹] r := by
          rw [nhdsWithin_le_iff]
          exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt))) fun s ⟨hs1, hs2⟩ => ⟨hs1.1, hs2⟩
        exact hd.continuousWithinAt.mono_left hsub
      exact hc.congr_of_eventuallyEq hev (by simp [gW, not_lt.mpr hlt.le, hlt])
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      set C : ℝ := max (16 * bA solP ^ 2 / εP ^ 2) (16 * bA solM ^ 2 / εM ^ 2) + 1
      have hCpos : 0 < C := by positivity
      refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hCpos), fun s hs hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hW1 : gW solP solM α⁻¹ = 0 := by simp [gW]
      rw [hW1, sub_zero]
      rcases lt_trichotomy s α⁻¹ with hlt | rfl | hgt
      · have hm := gMemM solM hs.1 hlt
        have hb := (bDecay_bounds solM hσM hδ hm.1 hm.2).1
        have hle : 16 * bA solM ^ 2 / εM ^ 2 ≤ C := by dsimp [C]; linarith [le_max_right (16 * bA solP ^ 2 / εP ^ 2) (16 * bA solM ^ 2 / εM ^ 2)]
        have hsq : (s - α⁻¹) ^ 2 ≤ |s - α⁻¹| := by
          rw [← sq_abs]; nlinarith [abs_nonneg (s - α⁻¹), min_le_left (1 : ℝ) (ε / C)]
        rw [show gW solP solM s = bW solM s by simp [gW, not_lt.mpr hlt.le, hlt]]
        have hlt2 : |s - α⁻¹| < ε / C := lt_of_lt_of_le hdist (min_le_right _ _)
        calc |bW solM s| ≤ (16 * bA solM ^ 2 / εM ^ 2) * (s - α⁻¹) ^ 2 := hb
          _ ≤ C * |s - α⁻¹| := mul_le_mul hle hsq (sq_nonneg _) hCpos.le
          _ < C * (ε / C) := mul_lt_mul_of_pos_left hlt2 hCpos
          _ = ε := mul_div_cancel₀ ε hCpos.ne'
      · simpa [gW] using hε
      · have hm := gMemP solP hgt hs.2
        have hb := (bDecay_bounds solP hσP hδ hm.1 hm.2).1
        have hle : 16 * bA solP ^ 2 / εP ^ 2 ≤ C := by dsimp [C]; linarith [le_max_left (16 * bA solP ^ 2 / εP ^ 2) (16 * bA solM ^ 2 / εM ^ 2)]
        have hsq : (s - α⁻¹) ^ 2 ≤ |s - α⁻¹| := by
          rw [← sq_abs]; nlinarith [abs_nonneg (s - α⁻¹), min_le_left (1 : ℝ) (ε / C)]
        rw [show gW solP solM s = bW solP s by simp [gW, hgt]]
        have hlt2 : |s - α⁻¹| < ε / C := lt_of_lt_of_le hdist (min_le_right _ _)
        calc |bW solP s| ≤ (16 * bA solP ^ 2 / εP ^ 2) * (s - α⁻¹) ^ 2 := hb
          _ ≤ C * |s - α⁻¹| := mul_le_mul hle hsq (sq_nonneg _) hCpos.le
          _ < C * (ε / C) := mul_lt_mul_of_pos_left hlt2 hCpos
          _ = ε := mul_div_cancel₀ ε hCpos.ne'
    · have hev : gW solP solM =ᶠ[𝓝[Set.Icc R₁ R₂] r] bW solP := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)] with s hs
        have hs' : α⁻¹ < s := hs; simp [gW, hs']
      have hc : ContinuousWithinAt (bW solP) (Set.Icc R₁ R₂) r := by
        have hm := gMemP solP hgt hr.2
        have hd := hasDerivWithinAt_bW solP hσP hδ hm.1 hm.2
          (S := Set.Ioc α⁻¹ R₂) (fun s hs => gMemP solP hs.1 hs.2)
        have hsub : 𝓝[Set.Icc R₁ R₂] r ≤ 𝓝[Set.Ioc α⁻¹ R₂] r := by
          rw [nhdsWithin_le_iff]
          exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt))) fun s ⟨hs1, hs2⟩ => ⟨hs2, hs1.2⟩
        exact hd.continuousWithinAt.mono_left hsub
      exact hc.congr_of_eventuallyEq hev (by simp [gW, hgt])
  have hW'_cont : ContinuousOn (gW' solP solM) (Set.Icc R₁ R₂) := by
    have hc_bW'_P : ContinuousOn (bW' solP) (Set.Ioc α⁻¹ R₂) := by
      unfold bW' bRho bRho'
      have hτc : ContinuousOn (bTau solP) (Set.Ioc α⁻¹ R₂) := fun r hr =>
        (hasDerivAt_bTau solP hσP hδ (gMemP solP hr.1 hr.2).1).continuousAt.continuousWithinAt
      have hmaps : Set.MapsTo (bTau solP) (Set.Ioc α⁻¹ R₂) (Set.Iic 0) :=
        fun r hr => bTau_nonpos solP hδ (gMemP solP hr.1 hr.2).1 (gMemP solP hr.1 hr.2).2
      have hcρ₀ : ContinuousOn (fun r => ρ₀ (bTau solP r)) (Set.Ioc α⁻¹ R₂) :=
        ContinuousOn.comp (g := ρ₀) (fun t ht => (continuousAt_ρ₀ (lt_of_le_of_lt ht τMax_pos)).continuousWithinAt) hτc hmaps
      have hcu₁ : ContinuousOn (fun r => u₁ (bTau solP r)) (Set.Ioc α⁻¹ R₂) :=
        ContinuousOn.comp (g := u₁) (fun t ht => (hasDerivAt_u₁ (lt_of_le_of_lt ht τMax_pos)).continuousAt.continuousWithinAt) hτc hmaps
      have hcexp : ContinuousOn (fun r => Real.exp (bTau solP r)) (Set.Ioc α⁻¹ R₂) :=
        Real.continuous_exp.comp_continuousOn hτc
      have hcp : ContinuousOn (fun r => solP.p (bTau solP r)) (Set.Ioc α⁻¹ R₂) := solP.hp_cont.comp hτc hmaps
      have hcq : ContinuousOn (fun r => solP.q (bTau solP r)) (Set.Ioc α⁻¹ R₂) := solP.hq_cont.comp hτc hmaps
      have hcρ : ContinuousOn (fun r => ρ₀ (bTau solP r) + Real.exp (bTau solP r) * solP.p (bTau solP r)) (Set.Ioc α⁻¹ R₂) :=
        hcρ₀.add (hcexp.mul hcp)
      have hcρ' : ContinuousOn (fun r => -u₁ (bTau solP r) + Real.exp (bTau solP r) * solP.q (bTau solP r)) (Set.Ioc α⁻¹ R₂) :=
        hcu₁.neg.add (hcexp.mul hcq)
      exact ((continuousOn_const.mul hcexp).mul (hcρ.pow 3)).mul ((hcρ.div_const 2).add hcρ')
    have hc_bW'_M : ContinuousOn (bW' solM) (Set.Ico R₁ α⁻¹) := by
      unfold bW' bRho bRho'
      have hτc : ContinuousOn (bTau solM) (Set.Ico R₁ α⁻¹) := fun r hr =>
        (hasDerivAt_bTau solM hσM hδ (gMemM solM hr.1 hr.2).1).continuousAt.continuousWithinAt
      have hmaps : Set.MapsTo (bTau solM) (Set.Ico R₁ α⁻¹) (Set.Iic 0) :=
        fun r hr => bTau_nonpos solM hδ (gMemM solM hr.1 hr.2).1 (gMemM solM hr.1 hr.2).2
      have hcρ₀ : ContinuousOn (fun r => ρ₀ (bTau solM r)) (Set.Ico R₁ α⁻¹) :=
        ContinuousOn.comp (g := ρ₀) (fun t ht => (continuousAt_ρ₀ (lt_of_le_of_lt ht τMax_pos)).continuousWithinAt) hτc hmaps
      have hcu₁ : ContinuousOn (fun r => u₁ (bTau solM r)) (Set.Ico R₁ α⁻¹) :=
        ContinuousOn.comp (g := u₁) (fun t ht => (hasDerivAt_u₁ (lt_of_le_of_lt ht τMax_pos)).continuousAt.continuousWithinAt) hτc hmaps
      have hcexp : ContinuousOn (fun r => Real.exp (bTau solM r)) (Set.Ico R₁ α⁻¹) :=
        Real.continuous_exp.comp_continuousOn hτc
      have hcp : ContinuousOn (fun r => solM.p (bTau solM r)) (Set.Ico R₁ α⁻¹) := solM.hp_cont.comp hτc hmaps
      have hcq : ContinuousOn (fun r => solM.q (bTau solM r)) (Set.Ico R₁ α⁻¹) := solM.hq_cont.comp hτc hmaps
      have hcρ : ContinuousOn (fun r => ρ₀ (bTau solM r) + Real.exp (bTau solM r) * solM.p (bTau solM r)) (Set.Ico R₁ α⁻¹) :=
        hcρ₀.add (hcexp.mul hcp)
      have hcρ' : ContinuousOn (fun r => -u₁ (bTau solM r) + Real.exp (bTau solM r) * solM.q (bTau solM r)) (Set.Ico R₁ α⁻¹) :=
        hcu₁.neg.add (hcexp.mul hcq)
      exact ((continuousOn_const.mul hcexp).mul (hcρ.pow 3)).mul ((hcρ.div_const 2).add hcρ')
    intro r hr
    rcases lt_trichotomy r α⁻¹ with hlt | rfl | hgt
    · have hev : gW' solP solM =ᶠ[𝓝[Set.Icc R₁ R₂] r] bW' solM := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)] with s hs
        have hs' : s < α⁻¹ := hs; simp [gW', not_lt.mpr hs'.le, hs']
      have hsub : 𝓝[Set.Icc R₁ R₂] r ≤ 𝓝[Set.Ico R₁ α⁻¹] r := by
        rw [nhdsWithin_le_iff]
        exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt))) fun s ⟨hs1, hs2⟩ => ⟨hs1.1, hs2⟩
      have hc : ContinuousWithinAt (bW' solM) (Set.Icc R₁ R₂) r := (hc_bW'_M r ⟨hr.1, hlt⟩).mono_left hsub
      exact hc.congr_of_eventuallyEq hev (by simp [gW', not_lt.mpr hlt.le, hlt])
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      set C : ℝ := max (96 * bA solP ^ 2 / εP ^ 2) (96 * bA solM ^ 2 / εM ^ 2) + 1
      have hCpos : 0 < C := by positivity
      refine ⟨ε / C, div_pos hε hCpos, fun s hs hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have h1' : gW' solP solM α⁻¹ = 0 := by simp [gW']
      rw [h1', sub_zero]
      rcases lt_trichotomy s α⁻¹ with hlt | rfl | hgt
      · have hm := gMemM solM hs.1 hlt
        have hb := (bDecay_bounds solM hσM hδ hm.1 hm.2).2.1
        have hle : 96 * bA solM ^ 2 / εM ^ 2 ≤ C := by dsimp [C]; linarith [le_max_right (96 * bA solP ^ 2 / εP ^ 2) (96 * bA solM ^ 2 / εM ^ 2)]
        rw [show gW' solP solM s = bW' solM s by simp [gW', not_lt.mpr hlt.le, hlt]]
        calc |bW' solM s| ≤ (96 * bA solM ^ 2 / εM ^ 2) * |s - α⁻¹| := hb
          _ ≤ C * |s - α⁻¹| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
          _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hCpos
          _ = ε := mul_div_cancel₀ ε hCpos.ne'
      · simpa [gW'] using hε
      · have hm := gMemP solP hgt hs.2
        have hb := (bDecay_bounds solP hσP hδ hm.1 hm.2).2.1
        have hle : 96 * bA solP ^ 2 / εP ^ 2 ≤ C := by dsimp [C]; linarith [le_max_left (96 * bA solP ^ 2 / εP ^ 2) (96 * bA solM ^ 2 / εM ^ 2)]
        rw [show gW' solP solM s = bW' solP s by simp [gW', hgt]]
        calc |bW' solP s| ≤ (96 * bA solP ^ 2 / εP ^ 2) * |s - α⁻¹| := hb
          _ ≤ C * |s - α⁻¹| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
          _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hCpos
          _ = ε := mul_div_cancel₀ ε hCpos.ne'
    · have hev : gW' solP solM =ᶠ[𝓝[Set.Icc R₁ R₂] r] bW' solP := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)] with s hs
        have hs' : α⁻¹ < s := hs; simp [gW', hs']
      have hsub : 𝓝[Set.Icc R₁ R₂] r ≤ 𝓝[Set.Ioc α⁻¹ R₂] r := by
        rw [nhdsWithin_le_iff]
        exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt))) fun s ⟨hs1, hs2⟩ => ⟨hs2, hs1.2⟩
      have hc : ContinuousWithinAt (bW' solP) (Set.Icc R₁ R₂) r := (hc_bW'_P r ⟨hgt, hr.2⟩).mono_left hsub
      exact hc.congr_of_eventuallyEq hev (by simp [gW', hgt])
  have hW_deriv : ∀ r ∈ Set.Icc R₁ R₂, HasDerivWithinAt (gW solP solM) (gW' solP solM r) (Set.Icc R₁ R₂) r := by
    intro r hr
    rcases lt_trichotomy r α⁻¹ with hlt | rfl | hgt
    · have hev : gW solP solM =ᶠ[𝓝[Set.Icc R₁ R₂] r] bW solM := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)] with s hs
        have hs' : s < α⁻¹ := hs; simp [gW, not_lt.mpr hs'.le, hs']
      have hm := gMemM solM hr.1 hlt
      have hd := hasDerivWithinAt_bW solM hσM hδ hm.1 hm.2
        (S := Set.Ico R₁ α⁻¹) (fun s hs => gMemM solM hs.1 hs.2)
      have hsub : 𝓝[Set.Icc R₁ R₂] r ≤ 𝓝[Set.Ico R₁ α⁻¹] r := by
        rw [nhdsWithin_le_iff]
        exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt))) fun s ⟨hs1, hs2⟩ => ⟨hs1.1, hs2⟩
      have hd2 : HasDerivWithinAt (bW solM) (bW' solM r) (Set.Icc R₁ R₂) r :=
        hd.mono_of_mem_nhdsWithin (by rw [← nhdsWithin_le_iff]; exact hsub)
      rw [show gW' solP solM r = bW' solM r by simp [gW', not_lt.mpr hlt.le, hlt]]
      exact hd2.congr_of_eventuallyEq hev (by simp [gW, not_lt.mpr hlt.le, hlt])
    · rw [show gW' solP solM α⁻¹ = 0 by simp [gW']]
      set M : ℝ := max (96 * bA solP ^ 2 / εP ^ 2) (96 * bA solM ^ 2 / εM ^ 2)
      have h1_d : HasDerivAt (gW solP solM) 0 α⁻¹ :=
        hasDerivAt_zero_of_deriv_bound (f' := gW' solP solM) (M := M) hR.2.1 hR.2.2.1 (by positivity)
        hW_cont (fun s hs => by
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hm := gMemM solM h1.le h2
            have hd := hasDerivWithinAt_bW solM hσM hδ hm.1 hm.2
              (S := Set.Ioo R₁ α⁻¹) (fun t ht => gMemM solM ht.1.le ht.2)
            have hev : gW solP solM =ᶠ[𝓝 s] bW solM := by
              filter_upwards [Ioo_mem_nhds h1 h2] with t ht; simp [gW, not_lt.mpr ht.2.le, ht.2]
            rw [show gW' solP solM s = bW' solM s by simp [gW', not_lt.mpr h2.le, h2]]
            exact (hd.hasDerivAt (Ioo_mem_nhds h1 h2)).congr_of_eventuallyEq hev
          · have hm := gMemP solP h1 h2.le
            have hd := hasDerivWithinAt_bW solP hσP hδ hm.1 hm.2
              (S := Set.Ioo α⁻¹ R₂) (fun t ht => gMemP solP ht.1 ht.2.le)
            have hev : gW solP solM =ᶠ[𝓝 s] bW solP := by
              filter_upwards [Ioo_mem_nhds h1 h2] with t ht; simp [gW, ht.1]
            rw [show gW' solP solM s = bW' solP s by simp [gW', h1]]
            exact (hd.hasDerivAt (Ioo_mem_nhds h1 h2)).congr_of_eventuallyEq hev)
        (fun s hs => by
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [show gW' solP solM s = bW' solM s by simp [gW', not_lt.mpr h2.le, h2]]
            have hm := gMemM solM h1.le h2
            exact (bDecay_bounds solM hσM hδ hm.1 hm.2).2.1.trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
          · rw [show gW' solP solM s = bW' solP s by simp [gW', h1]]
            have hm := gMemP solP h1 h2.le
            exact (bDecay_bounds solP hσP hδ hm.1 hm.2).2.1.trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
      exact h1_d.hasDerivWithinAt
    · have hev : gW solP solM =ᶠ[𝓝[Set.Icc R₁ R₂] r] bW solP := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)] with s hs
        have hs' : α⁻¹ < s := hs; simp [gW, hs']
      have hm := gMemP solP hgt hr.2
      have hd := hasDerivWithinAt_bW solP hσP hδ hm.1 hm.2
        (S := Set.Ioc α⁻¹ R₂) (fun s hs => gMemP solP hs.1 hs.2)
      have hsub : 𝓝[Set.Icc R₁ R₂] r ≤ 𝓝[Set.Ioc α⁻¹ R₂] r := by
        rw [nhdsWithin_le_iff]
        exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt))) fun s ⟨hs1, hs2⟩ => ⟨hs2, hs1.2⟩
      have hd2 : HasDerivWithinAt (bW solP) (bW' solP r) (Set.Icc R₁ R₂) r :=
        hd.mono_of_mem_nhdsWithin (by rw [← nhdsWithin_le_iff]; exact hsub)
      rw [show gW' solP solM r = bW' solP r by simp [gW', hgt]]
      exact hd2.congr_of_eventuallyEq hev (by simp [gW, hgt])
  exact ⟨hW_cont, hW'_cont, hW_deriv⟩

lemma gV_cont_and_deriv :
    ContinuousOn (gV solP solM) (Set.Icc (gR₁ solM) (gR₂ solP)) ∧
    ContinuousOn (gV' solP solM) (Set.Icc (gR₁ solM) (gR₂ solP)) ∧
    ∀ r ∈ Set.Icc (gR₁ solM) (gR₂ solP),
      HasDerivWithinAt (gV solP solM) (gV' solP solM r) (Set.Icc (gR₁ solM) (gR₂ solP)) r := by
  have hσP : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hσM : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hR := gR_bounds hδ hα solP solM
  set R₁ := gR₁ solM
  set R₂ := gR₂ solP
  set εP := bEps solP
  set εM := bEps solM
  have hV_cont : ContinuousOn (gV solP solM) (Set.Icc R₁ R₂) := by
    intro r hr
    rcases lt_trichotomy r α⁻¹ with hlt | rfl | hgt
    · have hev : gV solP solM =ᶠ[𝓝[Set.Icc R₁ R₂] r] bV solM := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)] with s hs
        have hs' : s < α⁻¹ := hs; simp [gV, not_lt.mpr hs'.le, hs']
      have hc : ContinuousWithinAt (bV solM) (Set.Icc R₁ R₂) r := by
        have hm := gMemM solM hr.1 hlt
        have hd := hasDerivWithinAt_bV solM hσM hδ hm.1 hm.2
          (S := Set.Ico R₁ α⁻¹) (fun s hs => gMemM solM hs.1 hs.2)
        have hsub : 𝓝[Set.Icc R₁ R₂] r ≤ 𝓝[Set.Ico R₁ α⁻¹] r := by
          rw [nhdsWithin_le_iff]
          exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt))) fun s ⟨hs1, hs2⟩ => ⟨hs1.1, hs2⟩
        exact hd.continuousWithinAt.mono_left hsub
      exact hc.congr_of_eventuallyEq hev (by simp [gV, not_lt.mpr hlt.le, hlt])
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      set C : ℝ := max (2 * δ⁻¹ ^ 4 * εP) (2 * δ⁻¹ ^ 4 * εM) + 1
      have hCpos : 0 < C := by have := hδ.1; have := bEps_pos solP hδ; positivity
      refine ⟨ε / C, div_pos hε hCpos, fun s hs hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have h1' : gV solP solM α⁻¹ = δ⁻¹ ^ 4 := by simp [gV]
      rw [h1']
      rcases lt_trichotomy s α⁻¹ with hlt | rfl | hgt
      · have hm := gMemM solM hs.1 hlt
        have hb := (bDecay_bounds solM hσM hδ hm.1 hm.2).2.2.1
        have hle : 2 * δ⁻¹ ^ 4 * εM ≤ C := by dsimp [C]; linarith [le_max_right (2 * δ⁻¹ ^ 4 * εP) (2 * δ⁻¹ ^ 4 * εM)]
        rw [show gV solP solM s = bV solM s by simp [gV, not_lt.mpr hlt.le, hlt]]
        calc |bV solM s - δ⁻¹ ^ 4| ≤ (2 * δ⁻¹ ^ 4 * εM) * |s - α⁻¹| := hb
          _ ≤ C * |s - α⁻¹| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
          _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hCpos
          _ = ε := mul_div_cancel₀ ε hCpos.ne'
      · simpa [gV] using hε
      · have hm := gMemP solP hgt hs.2
        have hb := (bDecay_bounds solP hσP hδ hm.1 hm.2).2.2.1
        have hle : 2 * δ⁻¹ ^ 4 * εP ≤ C := by dsimp [C]; linarith [le_max_left (2 * δ⁻¹ ^ 4 * εP) (2 * δ⁻¹ ^ 4 * εM)]
        rw [show gV solP solM s = bV solP s by simp [gV, hgt]]
        calc |bV solP s - δ⁻¹ ^ 4| ≤ (2 * δ⁻¹ ^ 4 * εP) * |s - α⁻¹| := hb
          _ ≤ C * |s - α⁻¹| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
          _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hCpos
          _ = ε := mul_div_cancel₀ ε hCpos.ne'
    · have hev : gV solP solM =ᶠ[𝓝[Set.Icc R₁ R₂] r] bV solP := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)] with s hs
        have hs' : α⁻¹ < s := hs; simp [gV, hs']
      have hc : ContinuousWithinAt (bV solP) (Set.Icc R₁ R₂) r := by
        have hm := gMemP solP hgt hr.2
        have hd := hasDerivWithinAt_bV solP hσP hδ hm.1 hm.2
          (S := Set.Ioc α⁻¹ R₂) (fun s hs => gMemP solP hs.1 hs.2)
        have hsub : 𝓝[Set.Icc R₁ R₂] r ≤ 𝓝[Set.Ioc α⁻¹ R₂] r := by
          rw [nhdsWithin_le_iff]
          exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt))) fun s ⟨hs1, hs2⟩ => ⟨hs2, hs1.2⟩
        exact hd.continuousWithinAt.mono_left hsub
      exact hc.congr_of_eventuallyEq hev (by simp [gV, hgt])
  have hV'_cont : ContinuousOn (gV' solP solM) (Set.Icc R₁ R₂) := by
    have hc_bV'_P : ContinuousOn (bV' solP) (Set.Ioc α⁻¹ R₂) := by
      unfold bV'
      exact continuousOn_const.mul (solP.hQ_cont.comp
        (fun r hr => (hasDerivAt_bTau solP hσP hδ (gMemP solP hr.1 hr.2).1).continuousAt.continuousWithinAt)
        fun r hr => bTau_nonpos solP hδ (gMemP solP hr.1 hr.2).1 (gMemP solP hr.1 hr.2).2)
    have hc_bV'_M : ContinuousOn (bV' solM) (Set.Ico R₁ α⁻¹) := by
      unfold bV'
      exact continuousOn_const.mul (solM.hQ_cont.comp
        (fun r hr => (hasDerivAt_bTau solM hσM hδ (gMemM solM hr.1 hr.2).1).continuousAt.continuousWithinAt)
        fun r hr => bTau_nonpos solM hδ (gMemM solM hr.1 hr.2).1 (gMemM solM hr.1 hr.2).2)
    intro r hr
    rcases lt_trichotomy r α⁻¹ with hlt | rfl | hgt
    · have hev : gV' solP solM =ᶠ[𝓝[Set.Icc R₁ R₂] r] bV' solM := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)] with s hs
        have hs' : s < α⁻¹ := hs; simp [gV', not_lt.mpr hs'.le, hs']
      have hsub : 𝓝[Set.Icc R₁ R₂] r ≤ 𝓝[Set.Ico R₁ α⁻¹] r := by
        rw [nhdsWithin_le_iff]
        exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt))) fun s ⟨hs1, hs2⟩ => ⟨hs1.1, hs2⟩
      have hc : ContinuousWithinAt (bV' solM) (Set.Icc R₁ R₂) r := (hc_bV'_M r ⟨hr.1, hlt⟩).mono_left hsub
      exact hc.congr_of_eventuallyEq hev (by simp [gV', not_lt.mpr hlt.le, hlt])
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      set C : ℝ := 2 * δ⁻¹ ^ 4 + 1
      have hCpos : 0 < C := by have := hδ.1; positivity
      refine ⟨ε / C, div_pos hε hCpos, fun s hs hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have h1' : gV' solP solM α⁻¹ = 0 := by simp [gV']
      rw [h1', sub_zero]
      rcases lt_trichotomy s α⁻¹ with hlt | rfl | hgt
      · have hm := gMemM solM hs.1 hlt
        have hb := (bDecay_bounds solM hσM hδ hm.1 hm.2).2.2.2.1
        rw [show gV' solP solM s = bV' solM s by simp [gV', not_lt.mpr hlt.le, hlt]]
        calc |bV' solM s| ≤ (2 * δ⁻¹ ^ 4) * |s - α⁻¹| := hb
          _ ≤ C * |s - α⁻¹| := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (abs_nonneg _)
          _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hCpos
          _ = ε := mul_div_cancel₀ ε hCpos.ne'
      · simpa [gV'] using hε
      · have hm := gMemP solP hgt hs.2
        have hb := (bDecay_bounds solP hσP hδ hm.1 hm.2).2.2.2.1
        rw [show gV' solP solM s = bV' solP s by simp [gV', hgt]]
        calc |bV' solP s| ≤ (2 * δ⁻¹ ^ 4) * |s - α⁻¹| := hb
          _ ≤ C * |s - α⁻¹| := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (abs_nonneg _)
          _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hCpos
          _ = ε := mul_div_cancel₀ ε hCpos.ne'
    · have hev : gV' solP solM =ᶠ[𝓝[Set.Icc R₁ R₂] r] bV' solP := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)] with s hs
        have hs' : α⁻¹ < s := hs; simp [gV', hs']
      have hsub : 𝓝[Set.Icc R₁ R₂] r ≤ 𝓝[Set.Ioc α⁻¹ R₂] r := by
        rw [nhdsWithin_le_iff]
        exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt))) fun s ⟨hs1, hs2⟩ => ⟨hs2, hs1.2⟩
      have hc : ContinuousWithinAt (bV' solP) (Set.Icc R₁ R₂) r := (hc_bV'_P r ⟨hgt, hr.2⟩).mono_left hsub
      exact hc.congr_of_eventuallyEq hev (by simp [gV', hgt])
  have hV_deriv : ∀ r ∈ Set.Icc R₁ R₂, HasDerivWithinAt (gV solP solM) (gV' solP solM r) (Set.Icc R₁ R₂) r := by
    intro r hr
    rcases lt_trichotomy r α⁻¹ with hlt | rfl | hgt
    · have hev : gV solP solM =ᶠ[𝓝[Set.Icc R₁ R₂] r] bV solM := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)] with s hs
        have hs' : s < α⁻¹ := hs; simp [gV, not_lt.mpr hs'.le, hs']
      have hm := gMemM solM hr.1 hlt
      have hd := hasDerivWithinAt_bV solM hσM hδ hm.1 hm.2
        (S := Set.Ico R₁ α⁻¹) (fun s hs => gMemM solM hs.1 hs.2)
      have hsub : 𝓝[Set.Icc R₁ R₂] r ≤ 𝓝[Set.Ico R₁ α⁻¹] r := by
        rw [nhdsWithin_le_iff]
        exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt))) fun s ⟨hs1, hs2⟩ => ⟨hs1.1, hs2⟩
      have hd2 : HasDerivWithinAt (bV solM) (bV' solM r) (Set.Icc R₁ R₂) r :=
        hd.mono_of_mem_nhdsWithin (by rw [← nhdsWithin_le_iff]; exact hsub)
      rw [show gV' solP solM r = bV' solM r by simp [gV', not_lt.mpr hlt.le, hlt]]
      exact hd2.congr_of_eventuallyEq hev (by simp [gV, not_lt.mpr hlt.le, hlt])
    · rw [show gV' solP solM α⁻¹ = 0 by simp [gV']]
      have h1_d : HasDerivAt (gV solP solM) 0 α⁻¹ :=
        hasDerivAt_zero_of_deriv_bound (f' := gV' solP solM) (M := 2 * δ⁻¹ ^ 4)
        hR.2.1 hR.2.2.1 (by have := hδ.1; positivity)
        hV_cont (fun s hs => by
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hm := gMemM solM h1.le h2
            have hd := hasDerivWithinAt_bV solM hσM hδ hm.1 hm.2
              (S := Set.Ioo R₁ α⁻¹) (fun t ht => gMemM solM ht.1.le ht.2)
            have hev : gV solP solM =ᶠ[𝓝 s] bV solM := by
              filter_upwards [Ioo_mem_nhds h1 h2] with t ht; simp [gV, not_lt.mpr ht.2.le, ht.2]
            rw [show gV' solP solM s = bV' solM s by simp [gV', not_lt.mpr h2.le, h2]]
            exact (hd.hasDerivAt (Ioo_mem_nhds h1 h2)).congr_of_eventuallyEq hev
          · have hm := gMemP solP h1 h2.le
            have hd := hasDerivWithinAt_bV solP hσP hδ hm.1 hm.2
              (S := Set.Ioo α⁻¹ R₂) (fun t ht => gMemP solP ht.1 ht.2.le)
            have hev : gV solP solM =ᶠ[𝓝 s] bV solP := by
              filter_upwards [Ioo_mem_nhds h1 h2] with t ht; simp [gV, ht.1]
            rw [show gV' solP solM s = bV' solP s by simp [gV', h1]]
            exact (hd.hasDerivAt (Ioo_mem_nhds h1 h2)).congr_of_eventuallyEq hev)
        (fun s hs => by
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [show gV' solP solM s = bV' solM s by simp [gV', not_lt.mpr h2.le, h2]]
            have hm := gMemM solM h1.le h2
            exact (bDecay_bounds solM hσM hδ hm.1 hm.2).2.2.2.1
          · rw [show gV' solP solM s = bV' solP s by simp [gV', h1]]
            have hm := gMemP solP h1 h2.le
            exact (bDecay_bounds solP hσP hδ hm.1 hm.2).2.2.2.1)
      exact h1_d.hasDerivWithinAt
    · have hev : gV solP solM =ᶠ[𝓝[Set.Icc R₁ R₂] r] bV solP := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)] with s hs
        have hs' : α⁻¹ < s := hs; simp [gV, hs']
      have hm := gMemP solP hgt hr.2
      have hd := hasDerivWithinAt_bV solP hσP hδ hm.1 hm.2
        (S := Set.Ioc α⁻¹ R₂) (fun s hs => gMemP solP hs.1 hs.2)
      have hsub : 𝓝[Set.Icc R₁ R₂] r ≤ 𝓝[Set.Ioc α⁻¹ R₂] r := by
        rw [nhdsWithin_le_iff]
        exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt))) fun s ⟨hs1, hs2⟩ => ⟨hs2, hs1.2⟩
      have hd2 : HasDerivWithinAt (bV solP) (bV' solP r) (Set.Icc R₁ R₂) r :=
        hd.mono_of_mem_nhdsWithin (by rw [← nhdsWithin_le_iff]; exact hsub)
      rw [show gV' solP solM r = bV' solP r by simp [gV', hgt]]
      exact hd2.congr_of_eventuallyEq hev (by simp [gV, hgt])
  exact ⟨hV_cont, hV'_cont, hV_deriv⟩

lemma gAlg_identities :
    (∀ r ∈ Set.Icc (gR₁ solM) (gR₂ solP), 0 ≤ gY solP solM r) ∧
    (∀ r ∈ Set.Icc (gR₁ solM) (gR₂ solP), 0 ≤ gU solP solM r) ∧
    (∀ r ∈ Set.Icc (gR₁ solM) (gR₂ solP), gU solP solM r ^ 2 = gY solP solM r) ∧
    (∀ r ∈ Set.Icc (gR₁ solM) (gR₂ solP), gW solP solM r = gU solP solM r ^ 4) ∧
    (∀ r ∈ Set.Icc (gR₁ solM) (gR₂ solP), gW' solP solM r = 4 * gU solP solM r ^ 3 * gU' solP solM r) ∧
    ContinuousOn (gU solP solM) (Set.Icc (gR₁ solM) (gR₂ solP)) := by
  have hσP : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hσM : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hW_cont := (gW_cont_and_deriv hδ hα solP solM).1
  have hY_nn : ∀ r ∈ Set.Icc (gR₁ solM) (gR₂ solP), 0 ≤ gY solP solM r := by
    intro r _; unfold gY
    split_ifs with h1 h2
    · unfold bY; have := bA_pos solP hδ; positivity
    · unfold bY; have := bA_pos solM hδ; positivity
    · exact le_rfl
  have hU_nn : ∀ r ∈ Set.Icc (gR₁ solM) (gR₂ solP), 0 ≤ gU solP solM r := by
    intro r hr; unfold gU
    split_ifs with h1 h2
    · have hm := gMemP solP h1 hr.2; exact (bDecay_bounds solP hσP hδ hm.1 hm.2).2.2.2.2.2.2.1.le
    · have hm := gMemM solM hr.1 h2; exact (bDecay_bounds solM hσM hδ hm.1 hm.2).2.2.2.2.2.2.1.le
    · exact le_rfl
  have hU_sq : ∀ r ∈ Set.Icc (gR₁ solM) (gR₂ solP), gU solP solM r ^ 2 = gY solP solM r := by
    intro r _; unfold gU gY
    split_ifs with h1 h2
    · exact bU_sq_eq_bY solP hδ
    · exact bU_sq_eq_bY solM hδ
    · simp
  have hW_eq_U4 : ∀ r ∈ Set.Icc (gR₁ solM) (gR₂ solP), gW solP solM r = gU solP solM r ^ 4 := by
    intro r hr
    have h1 : gW solP solM r = gY solP solM r ^ 2 := by
      unfold gW gY; split_ifs <;> simp [bW]
    rw [h1, ← hU_sq r hr]; ring
  have hW'_eq : ∀ r ∈ Set.Icc (gR₁ solM) (gR₂ solP), gW' solP solM r = 4 * gU solP solM r ^ 3 * gU' solP solM r := by
    intro r _; unfold gW' gU gU'
    split_ifs with h1 h2
    · exact bW'_eq_four_bU_cubed_bU' solP hδ
    · exact bW'_eq_four_bU_cubed_bU' solM hδ
    · simp
  have hU_eq_sqrt : ∀ r ∈ Set.Icc (gR₁ solM) (gR₂ solP), gU solP solM r = Real.sqrt (Real.sqrt (gW solP solM r)) := by
    intro r hr
    rw [hW_eq_U4 r hr, show gU solP solM r ^ 4 = (gU solP solM r ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (hU_nn r hr)]
  have hU_cont : ContinuousOn (gU solP solM) (Set.Icc (gR₁ solM) (gR₂ solP)) :=
    (Real.continuous_sqrt.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn hW_cont)).congr hU_eq_sqrt
  exact ⟨hY_nn, hU_nn, hU_sq, hW_eq_U4, hW'_eq, hU_cont⟩

lemma gWeak_u (φ : Space 3 → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) :
    let Ω := shell (gR₁ solM) (gR₂ solP)
    let u : Space 3 → ℝ := fun x => gU solP solM ‖x‖
    let du : Space 3 → Fin 3 → ℝ := fun x i => gU' solP solM ‖x‖ * (x i / ‖x‖)
    let dv : Space 3 → Fin 3 → ℝ := fun x i => gV' solP solM ‖x‖ * (x i / ‖x‖)
    ∫ x in Ω, ((∑ i : Fin 3, ((u x) ^ ((6 : ℝ) + 1) * du x i * pderiv i φ x +
        ((6 : ℝ) + 1) * (u x) ^ (6 : ℝ) * (du x i) ^ 2 * φ x)) + (u x) ^ ((6 : ℝ) + 2) * φ x) =
      ∫ x in Ω, (∑ i : Fin 3, (dv x i) ^ 2) * φ x := by
  intro Ω u du dv
  have hσP : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hσM : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hR := gR_bounds hδ hα solP solM
  have hWc := gW_cont_and_deriv hδ hα solP solM
  have hVc := gV_cont_and_deriv hδ hα solP solM
  have halg := gAlg_identities hδ hα solP solM
  set R₁ := gR₁ solM
  set R₂ := gR₂ solP
  have hvol_fin : volume Ω < ⊤ :=
    lt_of_le_of_lt (measure_mono fun x hx => show x ∈ Metric.ball (0 : Space 3) R₂ by
      simpa [Metric.mem_ball, dist_zero_right] using hx.2) measure_ball_lt_top
  haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hvol_fin⟩
  let G_rad : ℝ → ℝ := fun r => (1 / 4 : ℝ) * gW solP solM r * gW' solP solM r
  let H_rad : ℝ → ℝ := fun r => (7 / 16 : ℝ) * gW' solP solM r ^ 2
  have hG_cont : ContinuousOn G_rad (Set.Icc R₁ R₂) := (continuousOn_const.mul hWc.1).mul hWc.2.1
  have hH_cont : ContinuousOn H_rad (Set.Icc R₁ R₂) := continuousOn_const.mul (hWc.2.1.pow 2)
  have hU8_cont : ContinuousOn (fun r => gW solP solM r ^ 2) (Set.Icc R₁ R₂) := hWc.1.pow 2
  have hHU_cont : ContinuousOn (fun r => H_rad r + gW solP solM r ^ 2) (Set.Icc R₁ R₂) := hH_cont.add hU8_cont
  have hV'2_cont : ContinuousOn (fun r => gV' solP solM r ^ 2) (Set.Icc R₁ R₂) := hVc.2.1.pow 2
  have hG_eq : ∀ r ∈ Set.Icc R₁ R₂, gU solP solM r ^ 7 * gU' solP solM r = G_rad r := fun r hr => by
    dsimp [G_rad]; rw [halg.2.2.2.1 r hr, halg.2.2.2.2.1 r hr]; ring
  have hH_eq : ∀ r ∈ Set.Icc R₁ R₂, 7 * gU solP solM r ^ 6 * gU' solP solM r ^ 2 = H_rad r := fun r hr => by
    dsimp [H_rad]; rw [halg.2.2.2.2.1 r hr]; ring
  have hsum_sq_unit : ∀ x : Space 3, x ≠ 0 → ∑ i : Fin 3, (x i / ‖x‖) ^ 2 = 1 := fun x hx => by
    have hns : ∑ i : Fin 3, (x i) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
    have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    calc ∑ i : Fin 3, (x i / ‖x‖) ^ 2 = (∑ i : Fin 3, (x i) ^ 2) / ‖x‖ ^ 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => div_pow _ _ 2
      _ = ‖x‖ ^ 2 / ‖x‖ ^ 2 := by rw [hns]
      _ = 1 := div_self (pow_ne_zero 2 hne)
  have hLHS_rew :
      ∫ x in Ω, ((∑ i : Fin 3, ((u x) ^ ((6 : ℝ) + 1) * du x i * pderiv i φ x +
        ((6 : ℝ) + 1) * (u x) ^ (6 : ℝ) * (du x i) ^ 2 * φ x)) + (u x) ^ ((6 : ℝ) + 2) * φ x) =
      ∫ x in Ω, ((∑ i : Fin 3, G_rad ‖x‖ * (x i / ‖x‖) * pderiv i φ x) +
        (H_rad ‖x‖ + gW solP solM ‖x‖ ^ 2) * φ x) := by
    refine setIntegral_congr_fun (isOpen_shell R₁ R₂).measurableSet fun x hx => ?_
    have h7 : (6 : ℝ) + 1 = ((7 : ℕ) : ℝ) := by norm_num
    have h6 : (6 : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
    have h8 : (6 : ℝ) + 2 = ((8 : ℕ) : ℝ) := by norm_num
    rw [h7, h8, Real.rpow_natCast, Real.rpow_natCast, h6, Real.rpow_natCast]
    push_cast
    have hmem : ‖x‖ ∈ Set.Icc R₁ R₂ := ⟨hx.1.le, hx.2.le⟩
    have hxne : x ≠ 0 := norm_pos_iff.mp (lt_trans hR.1 hx.1)
    rw [Finset.sum_add_distrib]
    have hA : ∑ i : Fin 3, (u x ^ 7 * du x i * pderiv i φ x) =
        ∑ i : Fin 3, G_rad ‖x‖ * (x i / ‖x‖) * pderiv i φ x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [u, du]; rw [← hG_eq ‖x‖ hmem]; ring
    have hB : ∑ i : Fin 3, ((7 : ℝ) * u x ^ 6 * (du x i) ^ 2 * φ x) = H_rad ‖x‖ * φ x := by
      have h1' : ∀ i : Fin 3, (7 : ℝ) * u x ^ 6 * (du x i) ^ 2 * φ x =
          (H_rad ‖x‖ * φ x) * (x i / ‖x‖) ^ 2 := fun i => by
        dsimp [u, du]; rw [← hH_eq ‖x‖ hmem]; ring
      simp_rw [h1', ← Finset.mul_sum, hsum_sq_unit x hxne, mul_one]
    have hC : u x ^ 8 = gW solP solM ‖x‖ ^ 2 := by
      dsimp [u]; rw [halg.2.2.2.1 ‖x‖ hmem]; ring
    rw [hA, hB, hC]; ring
  have hRHS_rew : ∫ x in Ω, (∑ i : Fin 3, (dv x i) ^ 2) * φ x =
      ∫ x in Ω, gV' solP solM ‖x‖ ^ 2 * φ x := by
    refine setIntegral_congr_fun (isOpen_shell R₁ R₂).measurableSet fun x hx => ?_
    have hxne : x ≠ 0 := norm_pos_iff.mp (lt_trans hR.1 hx.1)
    have h1' : ∑ i : Fin 3, (dv x i) ^ 2 = gV' solP solM ‖x‖ ^ 2 := by
      have h2' : ∀ i : Fin 3, (dv x i) ^ 2 = gV' solP solM ‖x‖ ^ 2 * (x i / ‖x‖) ^ 2 := fun i => by
        dsimp [dv]; ring
      simp_rw [h2', ← Finset.mul_sum, hsum_sq_unit x hxne, mul_one]
    rw [h1']
  rw [hLHS_rew, hRHS_rew]
  have hK : IsCompact (Metric.closedBall (0 : Space 3) R₂) := isCompact_closedBall 0 R₂
  have hint_grad : IntegrableOn (fun x => ∑ i : Fin 3, G_rad ‖x‖ * (x i / ‖x‖) * pderiv i φ x) Ω volume := by
    refine integrable_finset_sum _ fun i _ => ?_
    have hci : ContinuousOn (fun x : Space 3 => G_rad ‖x‖ * (x i / ‖x‖) * pderiv i φ x) Ω :=
      ((hG_cont.comp continuous_norm.continuousOn fun x hx => ⟨hx.1.le, hx.2.le⟩).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn.div continuous_norm.continuousOn
          fun x hx => (lt_trans hR.1 hx.1).ne')).mul (continuous_pderiv hφ i).continuousOn
    obtain ⟨MG, hMG⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont
    obtain ⟨Mφ, hMφ⟩ := hK.exists_bound_of_continuousOn (continuous_pderiv hφ i).continuousOn
    refine Integrable.mono' (integrable_const (max MG 0 * max Mφ 0))
      (hci.aestronglyMeasurable (isOpen_shell R₁ R₂).measurableSet) ?_
    filter_upwards [ae_restrict_mem (isOpen_shell R₁ R₂).measurableSet] with x hx
    have hxi : ‖x i / ‖x‖‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_trans hR.1 hx.1), div_le_one (lt_trans hR.1 hx.1)]
      exact PiLp.norm_apply_le x i
    have hxb : x ∈ Metric.closedBall (0 : Space 3) R₂ := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2.le
    rw [norm_mul, norm_mul]
    calc ‖G_rad ‖x‖‖ * ‖x i / ‖x‖‖ * ‖pderiv i φ x‖
        ≤ (max MG 0 * 1) * max Mφ 0 :=
          mul_le_mul (mul_le_mul ((hMG ‖x‖ ⟨hx.1.le, hx.2.le⟩).trans (le_max_left _ _)) hxi
            (norm_nonneg _) (le_max_right _ _)) ((hMφ x hxb).trans (le_max_left _ _))
            (norm_nonneg _) (mul_nonneg (le_max_right _ _) zero_le_one)
      _ = max MG 0 * max Mφ 0 := by ring
  have hint_mul : IntegrableOn (fun x => (H_rad ‖x‖ + gW solP solM ‖x‖ ^ 2) * φ x) Ω volume := by
    have hc : ContinuousOn (fun x : Space 3 => (H_rad ‖x‖ + gW solP solM ‖x‖ ^ 2) * φ x) Ω :=
      (hHU_cont.comp continuous_norm.continuousOn fun x hx => ⟨hx.1.le, hx.2.le⟩).mul
        hφ.continuous.continuousOn
    obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hHU_cont
    obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn hφ.continuous.continuousOn
    refine Integrable.mono' (integrable_const (max M1 0 * max M2 0))
      (hc.aestronglyMeasurable (isOpen_shell R₁ R₂).measurableSet) ?_
    filter_upwards [ae_restrict_mem (isOpen_shell R₁ R₂).measurableSet] with x hx
    have hxb : x ∈ Metric.closedBall (0 : Space 3) R₂ := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2.le
    rw [norm_mul]
    exact mul_le_mul ((hM1 ‖x‖ ⟨hx.1.le, hx.2.le⟩).trans (le_max_left _ _))
      ((hM2 x hxb).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  rw [integral_add hint_grad hint_mul,
    integral_shell_radial_grad_eq_avg hR.1 hR.2.2.2 hG_cont hφ,
    integral_shell_mul_eq_avg hR.1 hR.2.2.2 hHU_cont hφ,
    integral_shell_mul_eq_avg hR.1 hR.2.2.2 hV'2_cont hφ]
  set Φ : ℝ → ℝ := avgPhi φ
  have hΦ_d : ∀ r : ℝ, HasDerivAt Φ (deriv Φ r) r := fun r => (hasDerivAt_avgPhi hφ r).differentiableAt.hasDerivAt
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun r => (hΦ_d r).continuousAt
  have hΦ'_cont : Continuous (deriv Φ) := continuous_deriv_avgPhi hφ
  have hint1d_A : IntervalIntegrable (fun r => r ^ 2 * G_rad r * deriv Φ r) volume R₁ R₂ :=
    (((continuousOn_id.pow 2).mul hG_cont).mul hΦ'_cont.continuousOn).intervalIntegrable_of_Icc hR.2.2.2.le
  have hint1d_B : IntervalIntegrable (fun r => r ^ 2 * (H_rad r + gW solP solM r ^ 2) * Φ r) volume R₁ R₂ :=
    (((continuousOn_id.pow 2).mul hHU_cont).mul hΦ_cont.continuousOn).intervalIntegrable_of_Icc hR.2.2.2.le
  have hint1d_C : IntervalIntegrable (fun r => r ^ 2 * gV' solP solM r ^ 2 * Φ r) volume R₁ R₂ :=
    (((continuousOn_id.pow 2).mul hV'2_cont).mul hΦ_cont.continuousOn).intervalIntegrable_of_Icc hR.2.2.2.le
  suffices hzero : ∫ r in R₁..R₂, (r ^ 2 * G_rad r * deriv Φ r +
      r ^ 2 * (H_rad r + gW solP solM r ^ 2 - gV' solP solM r ^ 2) * Φ r) = 0 by
    have h1' : (∫ r in R₁..R₂, r ^ 2 * G_rad r * deriv Φ r) +
        (∫ r in R₁..R₂, r ^ 2 * (H_rad r + gW solP solM r ^ 2) * Φ r) -
        (∫ r in R₁..R₂, r ^ 2 * gV' solP solM r ^ 2 * Φ r) = 0 := by
      rw [← intervalIntegral.integral_add hint1d_A hint1d_B,
        ← intervalIntegral.integral_sub (hint1d_A.add hint1d_B) hint1d_C]
      convert hzero using 2; ext r; ring
    have h2' : (∫ r in R₁..R₂, r ^ 2 * G_rad r * deriv Φ r) +
        (∫ r in R₁..R₂, r ^ 2 * (H_rad r + gW solP solM r ^ 2) * Φ r) =
        ∫ r in R₁..R₂, r ^ 2 * gV' solP solM r ^ 2 * Φ r := by linarith
    rw [← mul_add, h2']
  have htot_cont : ContinuousOn (fun r => r ^ 2 * G_rad r * deriv Φ r +
      r ^ 2 * (H_rad r + gW solP solM r ^ 2 - gV' solP solM r ^ 2) * Φ r) (Set.Icc R₁ R₂) :=
    (((continuousOn_id.pow 2).mul hG_cont).mul hΦ'_cont.continuousOn).add
      (((continuousOn_id.pow 2).mul (hHU_cont.sub hV'2_cont)).mul hΦ_cont.continuousOn)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((htot_cont.mono (Set.Icc_subset_Icc_right hR.2.2.1.le)).intervalIntegrable_of_Icc hR.2.1.le)
    ((htot_cont.mono (Set.Icc_subset_Icc_left hR.2.1.le)).intervalIntegrable_of_Icc hR.2.2.1.le)]
  have hFTC_M : ∫ r in R₁..α⁻¹, (r ^ 2 * G_rad r * deriv Φ r +
      r ^ 2 * (H_rad r + gW solP solM r ^ 2 - gV' solP solM r ^ 2) * Φ r) =
      α⁻¹ ^ 2 * G_rad α⁻¹ * Φ α⁻¹ - R₁ ^ 2 * G_rad R₁ * Φ R₁ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.2.1.le
      ((((continuousOn_id.pow 2).mul hG_cont).mul hΦ_cont.continuousOn).mono
        (Set.Icc_subset_Icc_right hR.2.2.1.le))
      (fun r hr => ?_)
      ((htot_cont.mono (Set.Icc_subset_Icc_right hR.2.2.1.le)).intervalIntegrable_of_Icc hR.2.1.le)
    have h1M : 0 < (-1 : ℝ) * (r - α⁻¹) := by linarith [hr.2]
    have h2M : (-1 : ℝ) * (r - α⁻¹) < bEps solM := by
      have : α⁻¹ - bEps solM < r := hr.1; linarith
    have hd1 := hasDerivAt_r2_bU7_bU' solM hσM hδ hα (r := r) h1M h2M
    have hev : (fun s => s ^ 2 * G_rad s) =ᶠ[𝓝 r] fun s => s ^ 2 * (bU solM s ^ 7 * bU' solM s) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      have hmem : s ∈ Set.Icc R₁ R₂ := ⟨hs.1.le, le_trans hs.2.le hR.2.2.1.le⟩
      rw [← hG_eq s hmem]; simp [gU, gU', not_lt.mpr hs.2.le, hs.2]
    have hd2 := (hd1.congr_of_eventuallyEq hev).fun_mul (hΦ_d r)
    refine hd2.congr_deriv ?_
    have hmem : r ∈ Set.Icc R₁ R₂ := ⟨hr.1.le, le_trans hr.2.le hR.2.2.1.le⟩
    have hU_eq : gU solP solM r = bU solM r := by simp [gU, not_lt.mpr hr.2.le, hr.2]
    have hU'_eq : gU' solP solM r = bU' solM r := by simp [gU', not_lt.mpr hr.2.le, hr.2]
    have hV'_eq : gV' solP solM r = bV' solM r := by simp [gV', not_lt.mpr hr.2.le, hr.2]
    rw [← hG_eq r hmem, ← hH_eq r hmem, halg.2.2.2.1 r hmem, hU_eq, hU'_eq, hV'_eq]; ring
  have hFTC_P : ∫ r in α⁻¹..R₂, (r ^ 2 * G_rad r * deriv Φ r +
      r ^ 2 * (H_rad r + gW solP solM r ^ 2 - gV' solP solM r ^ 2) * Φ r) =
      R₂ ^ 2 * G_rad R₂ * Φ R₂ - α⁻¹ ^ 2 * G_rad α⁻¹ * Φ α⁻¹ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.2.2.1.le
      ((((continuousOn_id.pow 2).mul hG_cont).mul hΦ_cont.continuousOn).mono
        (Set.Icc_subset_Icc_left hR.2.1.le))
      (fun r hr => ?_)
      ((htot_cont.mono (Set.Icc_subset_Icc_left hR.2.1.le)).intervalIntegrable_of_Icc hR.2.2.1.le)
    have h1P : 0 < (1 : ℝ) * (r - α⁻¹) := by linarith [hr.1]
    have h2P : (1 : ℝ) * (r - α⁻¹) < bEps solP := by
      have : r < α⁻¹ + bEps solP := hr.2; linarith
    have hd1 := hasDerivAt_r2_bU7_bU' solP hσP hδ hα (r := r) h1P h2P
    have hev : (fun s => s ^ 2 * G_rad s) =ᶠ[𝓝 r] fun s => s ^ 2 * (bU solP s ^ 7 * bU' solP s) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      have hmem : s ∈ Set.Icc R₁ R₂ := ⟨le_trans hR.2.1.le hs.1.le, hs.2.le⟩
      rw [← hG_eq s hmem]; simp [gU, gU', hs.1]
    have hd2 := (hd1.congr_of_eventuallyEq hev).fun_mul (hΦ_d r)
    refine hd2.congr_deriv ?_
    have hmem : r ∈ Set.Icc R₁ R₂ := ⟨le_trans hR.2.1.le hr.1.le, hr.2.le⟩
    have hU_eq : gU solP solM r = bU solP r := by simp [gU, hr.1]
    have hU'_eq : gU' solP solM r = bU' solP r := by simp [gU', hr.1]
    have hV'_eq : gV' solP solM r = bV' solP r := by simp [gV', hr.1]
    rw [← hG_eq r hmem, ← hH_eq r hmem, halg.2.2.2.1 r hmem, hU_eq, hU'_eq, hV'_eq]; ring
  have hG1 : G_rad α⁻¹ = 0 := by simp [G_rad, gW]
  have hGR₁ : G_rad R₁ = 0 := by
    dsimp [G_rad]
    have hW'1 : gW' solP solM R₁ = 0 := by
      have hrew : R₁ = α⁻¹ + (-1 : ℝ) * bEps solM := by dsimp [R₁, gR₁]; ring
      rw [show gW' solP solM R₁ = bW' solM R₁ by simp [gW', not_lt.mpr hR.2.1.le, hR.2.1], hrew]
      exact (bEndpoint_values solM hσM hδ).1
    rw [hW'1, mul_zero]
  have hGR₂ : G_rad R₂ = 0 := by
    dsimp [G_rad]
    have hW'2 : gW' solP solM R₂ = 0 := by
      have hrew : R₂ = α⁻¹ + (1 : ℝ) * bEps solP := by dsimp [R₂, gR₂]; ring
      rw [show gW' solP solM R₂ = bW' solP R₂ by simp [gW', hR.2.2.1], hrew]
      exact (bEndpoint_values solP hσP hδ).1
    rw [hW'2, mul_zero]
  rw [hFTC_M, hFTC_P, hG1, hGR₁, hGR₂]; ring

lemma gWeak_v (hvol : volS / 3 * (gR₂ solP ^ 3 - gR₁ solM ^ 3) = 1)
    (φ : Space 3 → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) :
    let Ω := shell (gR₁ solM) (gR₂ solP)
    let u : Space 3 → ℝ := fun x => gU solP solM ‖x‖
    let v : Space 3 → ℝ := fun x => gV solP solM ‖x‖
    let dv : Space 3 → Fin 3 → ℝ := fun x i => gV' solP solM ‖x‖ * (x i / ‖x‖)
    let trW : Space 3 → ℝ := fun x => gW solP solM ‖x‖
    ∫ x in Ω, ((∑ i : Fin 3, dv x i * pderiv i φ x) + v x * φ x) =
      ∫ x in Ω, (u x) ^ (6 : ℝ) * φ x +
      ∫ x in frontier Ω, (trW x) ^ ((6 : ℝ) / 4) * φ x ∂μH[(2 : ℝ)] := by
  intro Ω u v dv trW
  have hσP : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hσM : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hR := gR_bounds hδ hα solP solM
  have hVc := gV_cont_and_deriv hδ hα solP solM
  have halg := gAlg_identities hδ hα solP solM
  set R₁ := gR₁ solM
  set R₂ := gR₂ solP
  have hvol_fin : volume Ω < ⊤ :=
    lt_of_le_of_lt (measure_mono fun x hx => show x ∈ Metric.ball (0 : Space 3) R₂ by
      simpa [Metric.mem_ball, dist_zero_right] using hx.2) measure_ball_lt_top
  haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hvol_fin⟩
  have hvol_one : (volume Ω).toReal = 1 := by
    have h1 := integral_shell_mul_eq_avg hR.1 hR.2.2.2 (continuousOn_const (c := (1 : ℝ)))
      (contDiff_const (c := (1 : ℝ)))
    have havg1 : ∀ r : ℝ, avgPhi (fun _ : Space 3 => (1 : ℝ)) r = 1 := fun r => by
      unfold avgPhi; simp
    have hL : ∫ _ in shell R₁ R₂, (1 : ℝ) * (1 : ℝ) = (volume Ω).toReal := by
      simp [Ω, Measure.real]; rfl
    have hR' : ∫ r in R₁..R₂, r ^ 2 * 1 * avgPhi (fun _ : Space 3 => (1 : ℝ)) r = (R₂ ^ 3 - R₁ ^ 3) / 3 := by
      simp_rw [mul_one, havg1, mul_one]
      rw [integral_pow (a := R₁) (b := R₂) 2]
      norm_num
    rw [hL, hR'] at h1
    rw [h1]
    calc volS * ((R₂ ^ 3 - R₁ ^ 3) / 3) = volS / 3 * (gR₂ solP ^ 3 - gR₁ solM ^ 3) := by
          dsimp [R₁, R₂]; ring
      _ = 1 := hvol
  have hY3_cont : ContinuousOn (fun r => gY solP solM r ^ 3) (Set.Icc R₁ R₂) := by
    have heq : Set.EqOn (fun r => gY solP solM r ^ 3) (fun r => gU solP solM r ^ 6) (Set.Icc R₁ R₂) :=
      fun r hr => by dsimp only; rw [← halg.2.2.1 r hr]; ring
    exact (halg.2.2.2.2.2.pow 6).congr heq
  have hK : IsCompact (Metric.closedBall (0 : Space 3) R₂) := isCompact_closedBall 0 R₂
  have hint_vgrad : IntegrableOn (fun x => ∑ i : Fin 3, dv x i * pderiv i φ x) Ω volume := by
    refine integrable_finset_sum _ fun i _ => ?_
    have hci : ContinuousOn (fun x : Space 3 => dv x i * pderiv i φ x) Ω :=
      ((hVc.2.1.comp continuous_norm.continuousOn fun x hx => ⟨hx.1.le, hx.2.le⟩).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn.div continuous_norm.continuousOn
          fun x hx => (lt_trans hR.1 hx.1).ne')).mul (continuous_pderiv hφ i).continuousOn
    obtain ⟨MV, hMV⟩ := isCompact_Icc.exists_bound_of_continuousOn hVc.2.1
    obtain ⟨Mφ, hMφ⟩ := hK.exists_bound_of_continuousOn (continuous_pderiv hφ i).continuousOn
    refine Integrable.mono' (integrable_const (max MV 0 * max Mφ 0))
      (hci.aestronglyMeasurable (isOpen_shell R₁ R₂).measurableSet) ?_
    filter_upwards [ae_restrict_mem (isOpen_shell R₁ R₂).measurableSet] with x hx
    have hxi : ‖x i / ‖x‖‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_trans hR.1 hx.1), div_le_one (lt_trans hR.1 hx.1)]
      exact PiLp.norm_apply_le x i
    have hxb : x ∈ Metric.closedBall (0 : Space 3) R₂ := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2.le
    rw [show dv x i * pderiv i φ x = gV' solP solM ‖x‖ * (x i / ‖x‖) * pderiv i φ x from rfl, norm_mul, norm_mul]
    calc ‖gV' solP solM ‖x‖‖ * ‖x i / ‖x‖‖ * ‖pderiv i φ x‖
        ≤ (max MV 0 * 1) * max Mφ 0 :=
          mul_le_mul (mul_le_mul ((hMV ‖x‖ ⟨hx.1.le, hx.2.le⟩).trans (le_max_left _ _)) hxi
            (norm_nonneg _) (le_max_right _ _)) ((hMφ x hxb).trans (le_max_left _ _))
            (norm_nonneg _) (mul_nonneg (le_max_right _ _) zero_le_one)
      _ = max MV 0 * max Mφ 0 := by ring
  have hint_v : IntegrableOn (fun x => v x * φ x) Ω volume := by
    have hc : ContinuousOn (fun x : Space 3 => v x * φ x) Ω :=
      (hVc.1.comp continuous_norm.continuousOn fun x hx => ⟨hx.1.le, hx.2.le⟩).mul hφ.continuous.continuousOn
    obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hVc.1
    obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn hφ.continuous.continuousOn
    refine Integrable.mono' (integrable_const (max M1 0 * max M2 0))
      (hc.aestronglyMeasurable (isOpen_shell R₁ R₂).measurableSet) ?_
    filter_upwards [ae_restrict_mem (isOpen_shell R₁ R₂).measurableSet] with x hx
    have hxb : x ∈ Metric.closedBall (0 : Space 3) R₂ := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2.le
    rw [norm_mul]
    exact mul_le_mul ((hM1 ‖x‖ ⟨hx.1.le, hx.2.le⟩).trans (le_max_left _ _))
      ((hM2 x hxb).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  have hint_u6 : IntegrableOn (fun x => (u x) ^ (6 : ℝ) * φ x) Ω volume := by
    have hint_Y3 : IntegrableOn (fun x => gY solP solM ‖x‖ ^ 3 * φ x) Ω volume := by
      have hc : ContinuousOn (fun x : Space 3 => gY solP solM ‖x‖ ^ 3 * φ x) Ω :=
        (hY3_cont.comp continuous_norm.continuousOn fun x hx => ⟨hx.1.le, hx.2.le⟩).mul hφ.continuous.continuousOn
      obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hY3_cont
      obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn hφ.continuous.continuousOn
      refine Integrable.mono' (integrable_const (max M1 0 * max M2 0))
        (hc.aestronglyMeasurable (isOpen_shell R₁ R₂).measurableSet) ?_
      filter_upwards [ae_restrict_mem (isOpen_shell R₁ R₂).measurableSet] with x hx
      have hxb : x ∈ Metric.closedBall (0 : Space 3) R₂ := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2.le
      rw [norm_mul]
      exact mul_le_mul ((hM1 ‖x‖ ⟨hx.1.le, hx.2.le⟩).trans (le_max_left _ _))
        ((hM2 x hxb).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    refine hint_Y3.congr_fun (fun x hx => ?_) (isOpen_shell R₁ R₂).measurableSet
    have h6 : (6 : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
    rw [h6, Real.rpow_natCast]
    dsimp [u]; rw [show gU solP solM ‖x‖ ^ 6 = (gU solP solM ‖x‖ ^ 2) ^ 3 by ring, halg.2.2.1 ‖x‖ ⟨hx.1.le, hx.2.le⟩]
  have hRHS_split :
      ∫ x in Ω, ((u x) ^ (6 : ℝ) * φ x +
        ∫ y in frontier Ω, (trW y) ^ ((6 : ℝ) / 4) * φ y ∂μH[(2 : ℝ)]) =
      (∫ x in Ω, (u x) ^ (6 : ℝ) * φ x) +
        ∫ y in frontier Ω, (trW y) ^ ((6 : ℝ) / 4) * φ y ∂μH[(2 : ℝ)] := by
    rw [integral_add hint_u6 (integrable_const _), setIntegral_const, smul_eq_mul]
    simp only [Measure.real, hvol_one, one_mul]
  have hu6_eq : ∫ x in Ω, (u x) ^ (6 : ℝ) * φ x = ∫ x in Ω, gY solP solM ‖x‖ ^ 3 * φ x := by
    refine setIntegral_congr_fun (isOpen_shell R₁ R₂).measurableSet fun x hx => ?_
    have h6 : (6 : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
    rw [h6, Real.rpow_natCast]
    dsimp [u]; rw [show gU solP solM ‖x‖ ^ 6 = (gU solP solM ‖x‖ ^ 2) ^ 3 by ring, halg.2.2.1 ‖x‖ ⟨hx.1.le, hx.2.le⟩]
  have htr_pow : ∀ r ∈ Set.Icc R₁ R₂, (gW solP solM r) ^ ((6 : ℝ) / 4) = gY solP solM r ^ 3 := fun r hr => by
    have hW_eq : gW solP solM r = gY solP solM r ^ 2 := by unfold gW gY; split_ifs <;> simp [bW]
    rw [hW_eq, ← Real.rpow_natCast, ← Real.rpow_mul (halg.1 r hr)]
    have h3 : ((2 : ℕ) : ℝ) * ((6 : ℝ) / 4) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3, Real.rpow_natCast]
  have hfr_int : ∫ x in frontier Ω, (trW x) ^ ((6 : ℝ) / 4) * φ x ∂μH[(2 : ℝ)] =
      volS * (R₂ ^ 2 * gV' solP solM R₂ * avgPhi φ R₂ - R₁ ^ 2 * gV' solP solM R₁ * avgPhi φ R₁) := by
    have hdisj : Disjoint (Metric.sphere (0 : Space 3) R₁) (Metric.sphere (0 : Space 3) R₂) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [Metric.mem_sphere, dist_zero_right] at hx1 hx2
      linarith [hR.2.2.2]
    have hfin1 : μH[(2 : ℝ)] (Metric.sphere (0 : Space 3) R₁) < ⊤ := by
      rw [hausdorffMeasure_two_sphere_scale hR.1]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hausdorffMeasure_two_sphere_lt_top
    have hfin2 : μH[(2 : ℝ)] (Metric.sphere (0 : Space 3) R₂) < ⊤ := by
      rw [hausdorffMeasure_two_sphere_scale (lt_trans hR.1 hR.2.2.2)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hausdorffMeasure_two_sphere_lt_top
    have hint_s : ∀ (R : ℝ), 0 < R → R ∈ Set.Icc R₁ R₂ → μH[(2 : ℝ)] (Metric.sphere (0 : Space 3) R) < ⊤ →
        IntegrableOn (fun x => (trW x) ^ ((6 : ℝ) / 4) * φ x) (Metric.sphere (0 : Space 3) R) μH[(2 : ℝ)] := by
      intro R _ _ hfin
      haveI : IsFiniteMeasure (μH[(2 : ℝ)].restrict (Metric.sphere (0 : Space 3) R)) := ⟨by simpa using hfin⟩
      obtain ⟨Mφ, hMφ⟩ := (isCompact_sphere (0 : Space 3) R).exists_bound_of_continuousOn hφ.continuous.continuousOn
      have hconst_int : IntegrableOn (fun x => (gW solP solM R) ^ ((6 : ℝ) / 4) * φ x)
          (Metric.sphere (0 : Space 3) R) μH[(2 : ℝ)] := by
        refine Integrable.mono' (integrable_const (|(gW solP solM R) ^ ((6 : ℝ) / 4)| * max Mφ 0))
          (continuous_const.mul hφ.continuous).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem Metric.isClosed_sphere.measurableSet] with x hx
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((hMφ x hx).trans (le_max_left _ _)) (abs_nonneg _)
      exact hconst_int.congr_fun (fun x hx => by
        simp only [Metric.mem_sphere, dist_zero_right] at hx; simp [trW, hx])
        Metric.isClosed_sphere.measurableSet
    rw [frontier_shell hR.1 hR.2.2.2,
      setIntegral_union hdisj Metric.isClosed_sphere.measurableSet
        (hint_s R₁ hR.1 ⟨le_rfl, hR.2.2.2.le⟩ hfin1)
        (hint_s R₂ (lt_trans hR.1 hR.2.2.2) ⟨hR.2.2.2.le, le_rfl⟩ hfin2)]
    have hs1 : ∫ x in Metric.sphere (0 : Space 3) R₁, (trW x) ^ ((6 : ℝ) / 4) * φ x ∂μH[(2 : ℝ)] =
        gY solP solM R₁ ^ 3 * (mS * R₁ ^ 2 * avgPhi φ R₁) := by
      have heq : ∫ x in Metric.sphere (0 : Space 3) R₁, (trW x) ^ ((6 : ℝ) / 4) * φ x ∂μH[(2 : ℝ)] =
          ∫ x in Metric.sphere (0 : Space 3) R₁, gY solP solM R₁ ^ 3 * φ x ∂μH[(2 : ℝ)] :=
        setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun x hx => by
          simp only [Metric.mem_sphere, dist_zero_right] at hx
          dsimp [trW]; rw [hx, htr_pow R₁ ⟨le_rfl, hR.2.2.2.le⟩]
      rw [heq, integral_const_mul, integral_sphere_eq_avg hφ hR.1]
    have hs2 : ∫ x in Metric.sphere (0 : Space 3) R₂, (trW x) ^ ((6 : ℝ) / 4) * φ x ∂μH[(2 : ℝ)] =
        gY solP solM R₂ ^ 3 * (mS * R₂ ^ 2 * avgPhi φ R₂) := by
      have heq : ∫ x in Metric.sphere (0 : Space 3) R₂, (trW x) ^ ((6 : ℝ) / 4) * φ x ∂μH[(2 : ℝ)] =
          ∫ x in Metric.sphere (0 : Space 3) R₂, gY solP solM R₂ ^ 3 * φ x ∂μH[(2 : ℝ)] :=
        setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun x hx => by
          simp only [Metric.mem_sphere, dist_zero_right] at hx
          dsimp [trW]; rw [hx, htr_pow R₂ ⟨hR.2.2.2.le, le_rfl⟩]
      rw [heq, integral_const_mul, integral_sphere_eq_avg hφ (lt_trans hR.1 hR.2.2.2)]
    have hbc1 : κ * gY solP solM R₁ ^ 3 = -gV' solP solM R₁ := by
      have hrew : R₁ = α⁻¹ + (-1 : ℝ) * bEps solM := by dsimp [R₁, gR₁]; ring
      have h1' : gY solP solM R₁ = bY solM R₁ := by simp [gY, not_lt.mpr hR.2.1.le, hR.2.1]
      have h2' : gV' solP solM R₁ = bV' solM R₁ := by simp [gV', not_lt.mpr hR.2.1.le, hR.2.1]
      rw [h1', h2', hrew]
      have h := (bEndpoint_values solM hσM hδ).2.2
      linarith
    have hbc2 : κ * gY solP solM R₂ ^ 3 = gV' solP solM R₂ := by
      have hrew : R₂ = α⁻¹ + (1 : ℝ) * bEps solP := by dsimp [R₂, gR₂]; ring
      have h1' : gY solP solM R₂ = bY solP R₂ := by simp [gY, hR.2.2.1]
      have h2' : gV' solP solM R₂ = bV' solP R₂ := by simp [gV', hR.2.2.1]
      rw [h1', h2', hrew]
      have h := (bEndpoint_values solP hσP hδ).2.2
      linarith
    have hmS_eq : mS = volS * κ := by unfold κ; field_simp [volS_pos.ne']
    rw [hs1, hs2, hmS_eq]
    calc gY solP solM R₁ ^ 3 * (volS * κ * R₁ ^ 2 * avgPhi φ R₁) +
            gY solP solM R₂ ^ 3 * (volS * κ * R₂ ^ 2 * avgPhi φ R₂)
        = volS * (R₂ ^ 2 * (κ * gY solP solM R₂ ^ 3) * avgPhi φ R₂ +
            R₁ ^ 2 * (κ * gY solP solM R₁ ^ 3) * avgPhi φ R₁) := by ring
      _ = volS * (R₂ ^ 2 * gV' solP solM R₂ * avgPhi φ R₂ - R₁ ^ 2 * gV' solP solM R₁ * avgPhi φ R₁) := by
          rw [hbc1, hbc2]; ring
  rw [hRHS_split, integral_add hint_vgrad hint_v, hu6_eq, hfr_int,
    integral_shell_radial_grad_eq_avg hR.1 hR.2.2.2 hVc.2.1 hφ,
    integral_shell_mul_eq_avg hR.1 hR.2.2.2 hVc.1 hφ,
    integral_shell_mul_eq_avg hR.1 hR.2.2.2 hY3_cont hφ]
  set Φ : ℝ → ℝ := avgPhi φ
  have hΦ_d : ∀ r : ℝ, HasDerivAt Φ (deriv Φ r) r := fun r => (hasDerivAt_avgPhi hφ r).differentiableAt.hasDerivAt
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun r => (hΦ_d r).continuousAt
  have hΦ'_cont : Continuous (deriv Φ) := continuous_deriv_avgPhi hφ
  have hint1d_A : IntervalIntegrable (fun r => r ^ 2 * gV' solP solM r * deriv Φ r) volume R₁ R₂ :=
    (((continuousOn_id.pow 2).mul hVc.2.1).mul hΦ'_cont.continuousOn).intervalIntegrable_of_Icc hR.2.2.2.le
  have hint1d_B : IntervalIntegrable (fun r => r ^ 2 * gV solP solM r * Φ r) volume R₁ R₂ :=
    (((continuousOn_id.pow 2).mul hVc.1).mul hΦ_cont.continuousOn).intervalIntegrable_of_Icc hR.2.2.2.le
  have hint1d_C : IntervalIntegrable (fun r => r ^ 2 * gY solP solM r ^ 3 * Φ r) volume R₁ R₂ :=
    (((continuousOn_id.pow 2).mul hY3_cont).mul hΦ_cont.continuousOn).intervalIntegrable_of_Icc hR.2.2.2.le
  suffices hftc : ∫ r in R₁..R₂, (r ^ 2 * gV' solP solM r * deriv Φ r +
      r ^ 2 * (gV solP solM r - gY solP solM r ^ 3) * Φ r) =
      R₂ ^ 2 * gV' solP solM R₂ * Φ R₂ - R₁ ^ 2 * gV' solP solM R₁ * Φ R₁ by
    have h1' : (∫ r in R₁..R₂, r ^ 2 * gV' solP solM r * deriv Φ r) +
        (∫ r in R₁..R₂, r ^ 2 * gV solP solM r * Φ r) -
        (∫ r in R₁..R₂, r ^ 2 * gY solP solM r ^ 3 * Φ r) =
        R₂ ^ 2 * gV' solP solM R₂ * Φ R₂ - R₁ ^ 2 * gV' solP solM R₁ * Φ R₁ := by
      rw [← intervalIntegral.integral_add hint1d_A hint1d_B,
        ← intervalIntegral.integral_sub (hint1d_A.add hint1d_B) hint1d_C]
      convert hftc using 2; ext r; ring
    have h2' : (∫ r in R₁..R₂, r ^ 2 * gV' solP solM r * deriv Φ r) +
        (∫ r in R₁..R₂, r ^ 2 * gV solP solM r * Φ r) =
        (∫ r in R₁..R₂, r ^ 2 * gY solP solM r ^ 3 * Φ r) +
          (R₂ ^ 2 * gV' solP solM R₂ * Φ R₂ - R₁ ^ 2 * gV' solP solM R₁ * Φ R₁) := by linarith
    rw [← mul_add, ← mul_add, h2']
  have htot_cont : ContinuousOn (fun r => r ^ 2 * gV' solP solM r * deriv Φ r +
      r ^ 2 * (gV solP solM r - gY solP solM r ^ 3) * Φ r) (Set.Icc R₁ R₂) :=
    (((continuousOn_id.pow 2).mul hVc.2.1).mul hΦ'_cont.continuousOn).add
      (((continuousOn_id.pow 2).mul (hVc.1.sub hY3_cont)).mul hΦ_cont.continuousOn)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((htot_cont.mono (Set.Icc_subset_Icc_right hR.2.2.1.le)).intervalIntegrable_of_Icc hR.2.1.le)
    ((htot_cont.mono (Set.Icc_subset_Icc_left hR.2.1.le)).intervalIntegrable_of_Icc hR.2.2.1.le)]
  have hFTC_M : ∫ r in R₁..α⁻¹, (r ^ 2 * gV' solP solM r * deriv Φ r +
      r ^ 2 * (gV solP solM r - gY solP solM r ^ 3) * Φ r) =
      α⁻¹ ^ 2 * gV' solP solM α⁻¹ * Φ α⁻¹ - R₁ ^ 2 * gV' solP solM R₁ * Φ R₁ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.2.1.le
      ((((continuousOn_id.pow 2).mul hVc.2.1).mul hΦ_cont.continuousOn).mono
        (Set.Icc_subset_Icc_right hR.2.2.1.le))
      (fun r hr => ?_)
      ((htot_cont.mono (Set.Icc_subset_Icc_right hR.2.2.1.le)).intervalIntegrable_of_Icc hR.2.1.le)
    have h1M : 0 < (-1 : ℝ) * (r - α⁻¹) := by linarith [hr.2]
    have h2M : (-1 : ℝ) * (r - α⁻¹) < bEps solM := by have : α⁻¹ - bEps solM < r := hr.1; linarith
    have hd1 := hasDerivAt_r2_bV' solM hσM hδ hα (r := r) h1M h2M
    have hev : (fun s => s ^ 2 * gV' solP solM s) =ᶠ[𝓝 r] fun s => s ^ 2 * bV' solM s := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      simp [gV', not_lt.mpr hs.2.le, hs.2]
    have hd2 := (hd1.congr_of_eventuallyEq hev).fun_mul (hΦ_d r)
    refine hd2.congr_deriv ?_
    have hV_eq : gV solP solM r = bV solM r := by simp [gV, not_lt.mpr hr.2.le, hr.2]
    have hV'_eq : gV' solP solM r = bV' solM r := by simp [gV', not_lt.mpr hr.2.le, hr.2]
    have hY_eq : gY solP solM r = bY solM r := by simp [gY, not_lt.mpr hr.2.le, hr.2]
    rw [hV_eq, hV'_eq, hY_eq]; ring
  have hFTC_P : ∫ r in α⁻¹..R₂, (r ^ 2 * gV' solP solM r * deriv Φ r +
      r ^ 2 * (gV solP solM r - gY solP solM r ^ 3) * Φ r) =
      R₂ ^ 2 * gV' solP solM R₂ * Φ R₂ - α⁻¹ ^ 2 * gV' solP solM α⁻¹ * Φ α⁻¹ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.2.2.1.le
      ((((continuousOn_id.pow 2).mul hVc.2.1).mul hΦ_cont.continuousOn).mono
        (Set.Icc_subset_Icc_left hR.2.1.le))
      (fun r hr => ?_)
      ((htot_cont.mono (Set.Icc_subset_Icc_left hR.2.1.le)).intervalIntegrable_of_Icc hR.2.2.1.le)
    have h1P : 0 < (1 : ℝ) * (r - α⁻¹) := by linarith [hr.1]
    have h2P : (1 : ℝ) * (r - α⁻¹) < bEps solP := by have : r < α⁻¹ + bEps solP := hr.2; linarith
    have hd1 := hasDerivAt_r2_bV' solP hσP hδ hα (r := r) h1P h2P
    have hev : (fun s => s ^ 2 * gV' solP solM s) =ᶠ[𝓝 r] fun s => s ^ 2 * bV' solP s := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      simp [gV', hs.1]
    have hd2 := (hd1.congr_of_eventuallyEq hev).fun_mul (hΦ_d r)
    refine hd2.congr_deriv ?_
    have hV_eq : gV solP solM r = bV solP r := by simp [gV, hr.1]
    have hV'_eq : gV' solP solM r = bV' solP r := by simp [gV', hr.1]
    have hY_eq : gY solP solM r = bY solP r := by simp [gY, hr.1]
    rw [hV_eq, hV'_eq, hY_eq]; ring
  rw [hFTC_M, hFTC_P]; ring

lemma gIsWeakCoupledSol (hvol : volS / 3 * (gR₂ solP ^ 3 - gR₁ solM ^ 3) = 1) :
    IsWeakCoupledSol 3 (shell (gR₁ solM) (gR₂ solP))
      (fun x => gU solP solM ‖x‖)
      (fun x => gV solP solM ‖x‖)
      (fun x i => gU' solP solM ‖x‖ * (x i / ‖x‖))
      (fun x i => gV' solP solM ‖x‖ * (x i / ‖x‖))
      (fun x => gW solP solM ‖x‖) := by
  have hσP : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hσM : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hR := gR_bounds hδ hα solP solM
  have hWc := gW_cont_and_deriv hδ hα solP solM
  have hVc := gV_cont_and_deriv hδ hα solP solM
  have halg := gAlg_identities hδ hα solP solM
  set R₁ := gR₁ solM
  set R₂ := gR₂ solP
  let Ω : Set (Space 3) := shell R₁ R₂
  let u : Space 3 → ℝ := fun x => gU solP solM ‖x‖
  let v : Space 3 → ℝ := fun x => gV solP solM ‖x‖
  let du : Space 3 → Fin 3 → ℝ := fun x i => gU' solP solM ‖x‖ * (x i / ‖x‖)
  let dv : Space 3 → Fin 3 → ℝ := fun x i => gV' solP solM ‖x‖ * (x i / ‖x‖)
  let trW : Space 3 → ℝ := fun x => gW solP solM ‖x‖
  have hvol_fin : volume Ω < ⊤ :=
    lt_of_le_of_lt (measure_mono fun x hx => show x ∈ Metric.ball (0 : Space 3) R₂ by
      simpa [Metric.mem_ball, dist_zero_right] using hx.2) measure_ball_lt_top
  haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hvol_fin⟩
  have memLp_of_cont_radial : ∀ (f : ℝ → ℝ), ContinuousOn f (Set.Icc R₁ R₂) →
      MemLp (fun x : Space 3 => f ‖x‖) 2 (volume.restrict Ω) := by
    intro f hf
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    refine MemLp.of_bound
      ((hf.comp continuous_norm.continuousOn fun x hx => ⟨hx.1.le, hx.2.le⟩).aestronglyMeasurable
        (isOpen_shell R₁ R₂).measurableSet) M ?_
    filter_upwards [ae_restrict_mem (isOpen_shell R₁ R₂).measurableSet] with x hx
    exact hM ‖x‖ ⟨hx.1.le, hx.2.le⟩
  have memLp_of_cont_radial_grad : ∀ (f : ℝ → ℝ) (i : Fin 3), ContinuousOn f (Set.Icc R₁ R₂) →
      MemLp (fun x : Space 3 => f ‖x‖ * (x i / ‖x‖)) 2 (volume.restrict Ω) := by
    intro f i hf
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have hcx : ContinuousOn (fun x : Space 3 => x i / ‖x‖) Ω :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn.div continuous_norm.continuousOn
        fun x hx => (lt_trans hR.1 hx.1).ne'
    refine MemLp.of_bound
      (((hf.comp continuous_norm.continuousOn fun x hx => ⟨hx.1.le, hx.2.le⟩).mul hcx).aestronglyMeasurable
        (isOpen_shell R₁ R₂).measurableSet) (max M 0) ?_
    filter_upwards [ae_restrict_mem (isOpen_shell R₁ R₂).measurableSet] with x hx
    have hxi : ‖x i / ‖x‖‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_trans hR.1 hx.1), div_le_one (lt_trans hR.1 hx.1)]
      exact PiLp.norm_apply_le x i
    rw [norm_mul]
    calc ‖f ‖x‖‖ * ‖x i / ‖x‖‖ ≤ max M 0 * 1 :=
          mul_le_mul ((hM ‖x‖ ⟨hx.1.le, hx.2.le⟩).trans (le_max_left _ _)) hxi (norm_nonneg _) (le_max_right _ _)
      _ = max M 0 := mul_one _
  have hw_eq_W : ∀ x ∈ Ω, (u x) ^ (4 : ℝ) = gW solP solM ‖x‖ := fun x hx => by
    have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, Real.rpow_natCast]
    exact (halg.2.2.2.1 ‖x‖ ⟨hx.1.le, hx.2.le⟩).symm
  have hdw_eq_W' : ∀ (x : Space 3), x ∈ Ω → ∀ i : Fin 3,
      (4 : ℝ) * (u x) ^ (3 : ℝ) * du x i = gW' solP solM ‖x‖ * (x i / ‖x‖) := fun x hx i => by
    have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3, Real.rpow_natCast]
    dsimp [u, du]; rw [halg.2.2.2.2.1 ‖x‖ ⟨hx.1.le, hx.2.le⟩]; ring
  unfold IsWeakCoupledSol
  dsimp only
  have hN : (2 * ((3 : ℕ) : ℝ)) / (((3 : ℕ) : ℝ) - 2) = 6 := by norm_num
  rw [hN]
  have h621 : (6 : ℝ) / 2 + 1 = 4 := by norm_num
  have h62 : (6 : ℝ) / 2 = 3 := by norm_num
  rw [h621, h62]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsph0 : volume (Metric.sphere (0 : Space 3) α⁻¹) = 0 :=
      Measure.addHaar_sphere volume (0 : Space 3) α⁻¹
    have hae_ne : ∀ᵐ x ∂(volume.restrict Ω), ‖x‖ ≠ α⁻¹ := by
      rw [ae_restrict_iff' (isOpen_shell R₁ R₂).measurableSet]
      have hzero : volume {x : Space 3 | ¬ (x ∈ Ω → ‖x‖ ≠ α⁻¹)} = 0 :=
        measure_mono_null (fun x hx => by
          simp only [Set.mem_setOf_eq, not_forall, Classical.not_not] at hx
          simpa [Metric.mem_sphere, dist_zero_right] using hx.2) hsph0
      exact measure_mono_null (fun x hx => hx) hzero
    filter_upwards [ae_restrict_mem (isOpen_shell R₁ R₂).measurableSet, hae_ne] with x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := gMemM solM hx.1.le hlt
      have hb := bDecay_bounds solM hσM hδ hm.1 hm.2
      exact ⟨by simpa [gU, not_lt.mpr hlt.le, hlt] using hb.2.2.2.2.2.2.1,
             by simpa [gV, not_lt.mpr hlt.le, hlt] using hb.2.2.2.2.2.2.2⟩
    · have hm := gMemP solP hgt hx.2.le
      have hb := bDecay_bounds solP hσP hδ hm.1 hm.2
      exact ⟨by simpa [gU, hgt] using hb.2.2.2.2.2.2.1,
             by simpa [gV, hgt] using hb.2.2.2.2.2.2.2⟩
  · exact ae_of_all _ fun x => by dsimp [gW]; split_ifs <;> simp [bW, sq_nonneg]
  · exact (memLp_of_cont_radial (gW solP solM) hWc.1).ae_eq (by
      filter_upwards [ae_restrict_mem (isOpen_shell R₁ R₂).measurableSet] with x hx
      exact (hw_eq_W x hx).symm)
  · intro i
    exact (memLp_of_cont_radial_grad (gW' solP solM) i hWc.2.1).ae_eq (by
      filter_upwards [ae_restrict_mem (isOpen_shell R₁ R₂).measurableSet] with x hx
      exact (hdw_eq_W' x hx i).symm)
  · exact memLp_of_cont_radial (gV solP solM) hVc.1
  · intro i; exact memLp_of_cont_radial_grad (gV' solP solM) i hVc.2.1
  · intro i ψ hψ hsupp htsupp
    have hLHS : ∫ x in Ω, ψ x * (4 * (u x) ^ (3 : ℝ) * du x i) =
        ∫ x in Ω, ψ x * (gW' solP solM ‖x‖ * (x i / ‖x‖)) :=
      setIntegral_congr_fun (isOpen_shell R₁ R₂).measurableSet fun x hx => by rw [hdw_eq_W' x hx i]
    have hRHS : ∫ x in Ω, pderiv i ψ x * (u x) ^ (4 : ℝ) =
        ∫ x in Ω, pderiv i ψ x * gW solP solM ‖x‖ :=
      setIntegral_congr_fun (isOpen_shell R₁ R₂).measurableSet fun x hx => by rw [hw_eq_W x hx]
    rw [hLHS, hRHS]
    exact weak_ibp_of_c1 (isOpen_shell R₁ R₂)
      (fun x hx => hasFDerivAt_radial (lt_trans hR.1 hx.1)
        ((hWc.2.2 ‖x‖ ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)))
      (hWc.1.comp continuous_norm.continuousOn fun x hx => ⟨hx.1.le, hx.2.le⟩)
      (fun j => (hWc.2.1.comp continuous_norm.continuousOn fun x hx => ⟨hx.1.le, hx.2.le⟩).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousOn.div continuous_norm.continuousOn
          fun x hx => (lt_trans hR.1 hx.1).ne'))
      i hψ hsupp htsupp
  · intro i ψ hψ hsupp htsupp
    exact weak_ibp_of_c1 (isOpen_shell R₁ R₂)
      (fun x hx => hasFDerivAt_radial (lt_trans hR.1 hx.1)
        ((hVc.2.2 ‖x‖ ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)))
      (hVc.1.comp continuous_norm.continuousOn fun x hx => ⟨hx.1.le, hx.2.le⟩)
      (fun j => (hVc.2.1.comp continuous_norm.continuousOn fun x hx => ⟨hx.1.le, hx.2.le⟩).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousOn.div continuous_norm.continuousOn
          fun x hx => (lt_trans hR.1 hx.1).ne'))
      i hψ hsupp htsupp
  · intro i φ ν hφ hν hdiv
    have hLHS : ∫ x in Ω, (pderiv i φ x * (u x) ^ (4 : ℝ) + φ x * (4 * (u x) ^ (3 : ℝ) * du x i)) =
        ∫ x in Ω, (pderiv i φ x * gW solP solM ‖x‖ + φ x * (gW' solP solM ‖x‖ * (x i / ‖x‖))) :=
      setIntegral_congr_fun (isOpen_shell R₁ R₂).measurableSet fun x hx => by
        rw [hw_eq_W x hx, hdw_eq_W' x hx i]
    rw [hLHS]
    have h2cast : (((3 - 1 : ℕ) : ℝ)) = (2 : ℝ) := by norm_num
    rw [h2cast] at hdiv ⊢
    exact trace_of_radial_c1 hR.1 hR.2.2.2 hWc.2.2 hWc.1 hWc.2.1 i hφ hν hdiv
  · intro φ hφ; exact gWeak_u hδ hα solP solM φ hφ
  · intro φ hφ
    have h2cast : (((3 - 1 : ℕ) : ℝ)) = (2 : ℝ) := by norm_num
    rw [h2cast]
    exact gWeak_v hδ hα solP solM hvol φ hφ

lemma gNotSmooth :
    let Ω := shell (gR₁ solM) (gR₂ solP)
    let u : Space 3 → ℝ := fun x => gU solP solM ‖x‖
    let v : Space 3 → ℝ := fun x => gV solP solM ‖x‖
    ¬ ∃ u_reg v_reg : Space 3 → ℝ,
        ContDiffOn ℝ (∞ : WithTop ℕ∞) u_reg Ω ∧
        ContDiffOn ℝ (∞ : WithTop ℕ∞) v_reg Ω ∧
        u_reg =ᵐ[volume.restrict Ω] u ∧
        v_reg =ᵐ[volume.restrict Ω] v := by
  intro Ω u v
  rintro ⟨u_reg, _, hu_smooth, _, hu_ae, _⟩
  have hσP : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hR := gR_bounds hδ hα solP solM
  have halg := gAlg_identities hδ hα solP solM
  set R₁ := gR₁ solM
  set R₂ := gR₂ solP
  set εP := bEps solP
  have hεP_pos : 0 < εP := bEps_pos solP hδ
  have hr₀_pos : 0 < α⁻¹ := inv_pos.mpr hα.1
  have hu_cont_Ω : ContinuousOn u Ω :=
    halg.2.2.2.2.2.comp continuous_norm.continuousOn fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hu_eq_Ω : ∀ x ∈ Ω, u_reg x = u x := by
    intro x hx
    by_contra hne
    let S : Set (Space 3) := {y ∈ Ω | u_reg y ≠ u y}
    have hS_open : IsOpen S := by
      have hc : ContinuousOn (fun y => u_reg y - u y) Ω := hu_smooth.continuousOn.sub hu_cont_Ω
      rw [isOpen_iff_mem_nhds]
      intro y hy
      have hsub : u_reg y - u y ≠ 0 := sub_ne_zero.mpr hy.2
      have hnhds := (hc.continuousAt ((isOpen_shell R₁ R₂).mem_nhds hy.1)).preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds hsub)
      exact Filter.mem_of_superset (Filter.inter_mem ((isOpen_shell R₁ R₂).mem_nhds hy.1) hnhds)
        fun z ⟨hz1, hz2⟩ => ⟨hz1, sub_ne_zero.mp hz2⟩
    have hS_pos : 0 < volume S := hS_open.measure_pos volume ⟨x, hx, hne⟩
    have hS_zero : volume S = 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' (isOpen_shell R₁ R₂).measurableSet] at hu_ae
      exact measure_mono_null (fun y hy => by
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Classical.not_imp]; exact hy) hu_ae
    exact hS_pos.ne' hS_zero
  let γ : ℝ → Space 3 := fun s => (α⁻¹ + s) • e0
  have hγ0 : γ 0 = α⁻¹ • e0 := by simp [γ]
  have hr₀e0_norm : ‖α⁻¹ • e0‖ = α⁻¹ := by
    rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_pos hr₀_pos]
  have he0_mem : α⁻¹ • e0 ∈ Ω := by
    change R₁ < ‖α⁻¹ • e0‖ ∧ ‖α⁻¹ • e0‖ < R₂; rw [hr₀e0_norm]; exact ⟨hR.2.1, hR.2.2.1⟩
  have hdiff_reg : DifferentiableAt ℝ u_reg (γ 0) := by
    rw [hγ0]
    exact (hu_smooth.differentiableOn (by simp)).differentiableAt ((isOpen_shell R₁ R₂).mem_nhds he0_mem)
  have hγ_d : HasDerivAt γ e0 0 := by
    have h1 : HasDerivAt (fun s : ℝ => α⁻¹ + s) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) α⁻¹).fun_add (hasDerivAt_id 0)
    simpa using h1.smul_const e0
  have hcomp_d : HasDerivAt (u_reg ∘ γ) (fderiv ℝ u_reg (γ 0) e0) 0 :=
    hdiff_reg.hasFDerivAt.comp_hasDerivAt 0 hγ_d
  set L : ℝ := fderiv ℝ u_reg (γ 0) e0
  have hlim := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hcomp_d) 1 zero_lt_one
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlim
  obtain ⟨η, hη, hball⟩ := hlim
  set c : ℝ := (1 / 2 : ℝ) * Real.sqrt (bA solP / εP)
  have hc_pos : 0 < c := by have := bA_pos solP hδ; positivity
  set s : ℝ := min (min (η / 2) (εP / 2)) ((c / (2 * (|L| + 1))) ^ 2)
  have hs_pos : 0 < s := lt_min (lt_min (half_pos hη) (half_pos hεP_pos))
    (sq_pos_of_pos (div_pos hc_pos (by positivity)))
  have hs_lt_η : s < η := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hη)
  have hs_lt_εP : s < εP := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hεP_pos)
  have hγs_norm : ‖γ s‖ = α⁻¹ + s := by
    dsimp [γ]; rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hγs_mem : γ s ∈ Ω := by
    change R₁ < ‖γ s‖ ∧ ‖γ s‖ < R₂; rw [hγs_norm]
    have hR2 : R₂ = α⁻¹ + εP := rfl
    constructor <;> linarith [hR.2.1]
  have hslope_ub : |((u_reg (γ s) - u_reg (γ 0)) / s) - L| < 1 := by
    have h1 := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact hs_lt_η) hs_pos.ne'
    simpa [Function.comp_apply, slope_def_field, Real.dist_eq] using h1
  have hslope_abs : (u_reg (γ s) - u_reg (γ 0)) / s < |L| + 1 := by
    have h1 := (abs_lt.mp hslope_ub).2
    linarith [le_abs_self L]
  have hval0 : u_reg (γ 0) = 0 := by
    rw [hu_eq_Ω (γ 0) (by rwa [hγ0]), hγ0]; simp [u, hr₀e0_norm, gU]
  have hvals : c * Real.sqrt s ≤ u_reg (γ s) := by
    rw [hu_eq_Ω (γ s) hγs_mem]
    dsimp [u]; rw [hγs_norm]
    have hgt : α⁻¹ < α⁻¹ + s := by linarith
    have hm := gMemP solP hgt (by change α⁻¹ + s ≤ α⁻¹ + εP; linarith)
    have hlo := (bDecay_bounds solP hσP hδ hm.1 hm.2).2.2.2.2.2.1
    rw [show gU solP solM (α⁻¹ + s) = bU solP (α⁻¹ + s) by simp [gU, hgt]]
    simpa [c, abs_of_pos hs_pos] using hlo
  have hsqrt_le : Real.sqrt s ≤ c / (2 * (|L| + 1)) := by
    calc Real.sqrt s ≤ Real.sqrt ((c / (2 * (|L| + 1))) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ = c / (2 * (|L| + 1)) := Real.sqrt_sq (div_nonneg hc_pos.le (by positivity))
  have hslope_lb : 2 * (|L| + 1) ≤ (u_reg (γ s) - u_reg (γ 0)) / s := by
    rw [hval0, sub_zero, le_div_iff₀ hs_pos]
    have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs_pos.le
    calc 2 * (|L| + 1) * s = 2 * (|L| + 1) * (Real.sqrt s * Real.sqrt s) := by rw [hsq]
      _ = (2 * (|L| + 1) * Real.sqrt s) * Real.sqrt s := by ring
      _ ≤ (2 * (|L| + 1) * (c / (2 * (|L| + 1)))) * Real.sqrt s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) (Real.sqrt_nonneg s)
      _ = c * Real.sqrt s := by rw [mul_div_cancel₀ c (by positivity)]
      _ ≤ u_reg (γ s) := hvals
  linarith [abs_nonneg L]

end GluedShell

lemma exists_counterexample :
    ∃ (Ω : Set (Space 3)) (u v : Space 3 → ℝ) (du dv : Space 3 → Fin 3 → ℝ) (trW : Space 3 → ℝ),
      IsBoundedSmoothDomain 3 Ω ∧
      IsWeakCoupledSol 3 Ω u v du dv trW ∧
      ¬ ∃ u_reg v_reg : Space 3 → ℝ,
          ContDiffOn ℝ (∞ : WithTop ℕ∞) u_reg Ω ∧
          ContDiffOn ℝ (∞ : WithTop ℕ∞) v_reg Ω ∧
          u_reg =ᵐ[volume.restrict Ω] u ∧
          v_reg =ᵐ[volume.restrict Ω] v := by
  obtain ⟨δ, α, hδ, hα, hvol⟩ := exists_unit_vol_alpha
  let solP : BranchSol 1 δ α := mkBranchSol (by norm_num) hδ ⟨hα.1.le, hα.2⟩
  let solM : BranchSol (-1) δ α := mkBranchSol (by norm_num) hδ ⟨hα.1.le, hα.2⟩
  have hR := gR_bounds hδ hα solP solM
  exact ⟨shell (gR₁ solM) (gR₂ solP),
    fun x => gU solP solM ‖x‖,
    fun x => gV solP solM ‖x‖,
    fun x i => gU' solP solM ‖x‖ * (x i / ‖x‖),
    fun x i => gV' solP solM ‖x‖ * (x i / ‖x‖),
    fun x => gW solP solM ‖x‖,
    isBoundedSmoothDomain_shell hR.1 hR.2.2.2,
    gIsWeakCoupledSol hδ hα solP solM hvol,
    gNotSmooth hδ hα solP solM⟩

end
end MO414368Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414368.main) := by
  intro hmain
  obtain ⟨Ω, u, v, du, dv, trW, hdom, hweak, hnosmooth⟩ := MO414368Disproof.exists_counterexample
  exact hnosmooth (hmain 3 Ω u v du dv trW le_rfl hdom hweak)
