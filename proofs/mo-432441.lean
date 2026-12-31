import OMAStatements.S_mo_432441
import Mathlib

/-! Same four parts, each with one idea. (1) Integration by parts and the first variation: every integral is split by `simp` with continuity as the
side goal, and `E (u + tψ)` is a quadratic polynomial in `t`. (2) One scaling formula for `c φ(l x)` gives both the homogeneity and the scaling
laws. (3) The integrand vanishes, so φ is constant. (4) The frequency comes from `μ sin - k cos`, the quotient from the closed forms of the
integrals of sin² and cos², and uniqueness from the strict monotonicity of `μ tan (μ L)`. -/

open MeasureTheory hiding integral_const_mul integral_add integral_neg
open intervalIntegral Set Real

theorem C {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) : Continuous f ∧ Continuous (deriv f) ∧ ∀ x, HasDerivAt f (deriv f x) x := ⟨h.continuous, h.continuous_deriv le_rfl, fun x ↦ (h.differentiable one_ne_zero x).hasDerivAt⟩

theorem OMA.solution : type_of% @OMA.S_mo_432441.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn a b l R r A B c E D
    have i {f : ℝ → ℝ} (h : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b := h.intervalIntegrable_of_Icc l.le
    refine ⟨fun u v hu hv ↦ ?_, fun α ha u v hu hv p ↦ ?_⟩
    · have ⟨_, _, X⟩ := C hu.deriv'
      have ⟨_, _, Y⟩ := C hv
      have := hu.continuous
      have q := integral_deriv_mul_eq_sub (a := a) (b := b) (fun x _ ↦ X x) (fun x _ ↦ Y x) (i (by fun_prop)) (i (by fun_prop))
      simp only [D]
      simp (disch := exact i (by fun_prop)) only [add_mul, neg_mul, integral_add, integral_neg] at q ⊢
      linear_combination q
    · intro J Q
      have ⟨_, _, X⟩ := C (hu.of_le one_le_two)
      have ⟨_, _, Y⟩ := C hv
      have P : 0 < J u := intervalIntegral_pos_of_pos_on (i (by fun_prop (disch := grind))) (fun x h ↦ rpow_pos_of_pos (p x (Ioo_subset_Icc_self h)) _) l
      have e t : E (fun x ↦ u x + t * v x) = E u + 2 * t * D u v + t ^ 2 * E v := by
        have d x : deriv (fun x ↦ u x + t * v x) x = deriv u x + t * deriv v x := ((X x).add ((Y x).const_mul t)).deriv
        simp only [E, D, d]
        rw [mul_add (2 * t), mul_add (t ^ 2), ← integral_const_mul, ← integral_const_mul, add_add_add_comm _ (_ * _), ← integral_add, add_add_add_comm _ (_ + _), ← integral_add]
        · congr; ext; ring; ring
        all_goals exact i (by fun_prop)
      have ⟨K, k⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s := Icc (-1) 1 ×ˢ Icc a b) (f := fun p : ℝ × ℝ ↦ (α + 1) * ((u p.2 + p.1 * v p.2) ^ α * v p.2)) (by fun_prop (disch := grind))
      have j := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t x ↦ (u x + t * v x) ^ (α + 1)) (Icc_mem_nhds neg_one_lt_zero one_pos) (.of_forall fun t ↦ (i (by fun_prop (disch := grind))).def'.1) (i (by fun_prop (disch := grind))) (Continuous.aestronglyMeasurable (by fun_prop (disch := grind))) (.of_forall fun x h t q ↦ k (t, x) ⟨q, by grind [uIoc_of_le]⟩) (by simp) (.of_forall fun x h t q ↦ (((hasDerivAt_mul_const (v x)).const_add (u x)).rpow_const (p := α + 1) (.inr (by grind))).congr_deriv (by simp; ring))).2
      have q : HasDerivAt (fun t ↦ E fun x ↦ u x + t * v x) (2 * D u v) 0 := by
        simp only [e]
        apply (DifferentiableAt.hasDerivAt (by fun_prop)).congr_deriv
        simp (disch := fun_prop) [deriv_fun_add, deriv_fun_mul]
      refine ⟨P, (q.div (j.rpow_const (.inl ?_)) ?_).congr_deriv ?_⟩
      all_goals simp only [zero_mul, add_zero]
      · exact P.ne'
      all_goals have := rpow_pos_of_pos P (2 / (α + 1))
      · grind
      change (_ * J u ^ _ - E u * (_ * _ * J u ^ _)) / (J u ^ _) ^ 2 = _
      simp only [Q, integral_const_mul]
      rw [rpow_sub_one P.ne', rpow_neg P.le]
      field_simp
  · intro n hn α ha φ c hc E J Q
    rify at hn
    have e c {l : ℝ} (hl : 0 < l) : E (fun x ↦ c * φ (l • x)) = c ^ 2 * l ^ (2 - n : ℝ) * E φ := by
      have h x : ‖fderiv ℝ (fun x ↦ c * φ (l • x)) x‖ ^ 2 = c ^ 2 * l ^ 2 * ‖fderiv ℝ φ (l • x)‖ ^ 2 := by
        change ‖fderiv ℝ (c • fun x ↦ φ (l • x)) x‖ ^ 2 = _
        simp [fderiv_const_smul_field, fderiv_comp_smul, norm_smul, mul_pow, mul_assoc]
      simp [E, h, MeasureTheory.integral_const_mul, Measure.integral_comp_smul_of_nonneg _ (‖fderiv ℝ φ ·‖ ^ 2) _ (hR := hl.le), rpow_sub hl]
      field_simp
    have j c {l : ℝ} (hl : 0 < l) : J (fun x ↦ c * φ (l • x)) = |c| ^ (α + 1) * l ^ (-n : ℝ) * J φ := by
      simp [J, abs_mul, mul_rpow, MeasureTheory.integral_const_mul, Measure.integral_comp_smul_of_nonneg _ (|φ ·| ^ (α + 1)) _ (hR := hl.le), mul_assoc]
    have q {c} (hc : c ≠ 0) {l : ℝ} (hl : 0 < l) : Q (fun x ↦ c * φ (l • x)) = l ^ (2 * n / (α + 1) - (n - 2) : ℝ) * Q φ := by
      simp only [Q]
      rw [e _ hl, j _ hl, show (2 - n : ℝ) = -n * (2 / (α + 1)) + (2 * n / (α + 1) - (n - 2)) by ring, rpow_add hl, mul_rpow, mul_rpow, ← rpow_mul, ← rpow_mul] <;> try positivity
      field_simp
      simp [mul_comm]
    refine ⟨by simpa using q hc one_pos, fun l hl ↦ ⟨?_, ?_, q (by positivity) hl, ?_, ?_, ?_⟩⟩
    · rw [show E _ = _ from e _ hl, ← rpow_natCast, ← rpow_mul hl.le, ← rpow_add hl]
      simp
    · rw [show J _ = _ from j _ hl, abs_of_nonneg, ← rpow_mul, ← rpow_add] <;> try positivity
      ring_nf
    · rw [lt_div_iff₀, sub_pos, lt_div_iff₀] <;> grind
    · rw [eq_div_iff, sub_eq_zero, div_eq_iff] <;> grind
    · rw [div_lt_iff₀, sub_neg, div_lt_iff₀] <;> grind
  · intro n hn a b l R r R0 A B hA hB c E
    rify at hn
    have hc : 0 < c := by apply div_pos <;> linarith
    have k : 0 < (n - 2 : ℝ) / 2 := by linarith
    have i φ x (hx : x ∈ Icc a b) : 0 ≤ deriv φ x ^ 2 + c * R x * φ x ^ 2 := by
      have := R0 x hx
      positivity
    have I φ := integral_nonneg (μ := volume) l.le (i φ)
    refine ⟨fun φ _ ↦ add_nonneg (I φ) (by positivity), fun s φ u ↦ ⟨fun z ↦ ?_, fun z ↦ ?_⟩⟩
    · have z := (add_eq_zero_iff_of_nonneg (I φ) (by positivity)).1 z
      have ⟨C, _, X⟩ := C u
      have W x (hx : x ∈ Icc a b) : deriv φ x = 0 ∧ R x * φ x = 0 := by
        have := R0 x hx
        have : deriv φ x ^ 2 + c * R x * φ x ^ 2 = 0 := by
          by_contra q
          exact (integral_pos l (by fun_prop) (fun y h ↦ i φ y (Ioc_subset_Icc_self h)) ⟨x, hx, (i φ x hx).lt_of_ne' q⟩).ne' z.1
        rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at this
        simpa [hc.ne'] using this
      have K := constant_of_has_deriv_right_zero C.continuousOn fun x h ↦ (W x (Ico_subset_Icc_self h)).1 ▸ (X x).hasDerivWithinAt
      simp [K b (by grind), k.ne', ← add_mul] at z
      grind
    · have : ∫ x in a..b, deriv φ x ^ 2 + c * R x * φ x ^ 2 = 0 := by
        rw [integral_congr_Ioo_of_le (g := 0) l.le fun x h ↦ ?_]
        · simp
        have : φ =ᶠ[nhds x] 0 := Filter.eventually_of_mem (Icc_mem_nhds h.1 h.2) z
        simp [this.deriv_eq, this.eq_of_nhds]
      simp [E, this, z, l.le]
  · intro n hn L h l H
    have k : 0 < ((n - 2 : ℝ) / 2) * h := by
      rify at hn
      exact mul_pos (by linarith) H
    set K := ((n - 2 : ℝ) / 2) * h with r
    have p := pi_pos
    have e : π / (2 * L) * L = π / 2 := by field_simp
    have t {m} (hm : m ∈ Ioo 0 (π / (2 * L))) : m * L < π / 2 := e ▸ mul_lt_mul_of_pos_right hm.2 l
    have M : StrictMonoOn (fun m ↦ m * tan (m * L)) (Ioo 0 (π / (2 * L))) := fun x hx y hy q ↦ have := (mul_pos hx.1 l).le; mul_lt_mul'' q (tan_lt_tan_of_nonneg_of_lt_pi_div_two this (t hy) (by gcongr)) hx.1.le (tan_nonneg_of_nonneg_of_le_pi_div_two this (t hx).le)
    obtain ⟨m, hm, q⟩ := intermediate_value_Ioo (by positivity : 0 ≤ π / (2 * L)) (f := fun m ↦ m * sin (m * L) - K * cos (m * L)) (by fun_prop) (show 0 ∈ _ by simp [e, k]; positivity)
    rw [sub_eq_zero] at q
    have c x (hx : x ∈ Icc (-L) L) : 0 < cos (m * x) := cos_pos_of_mem_Ioo ⟨by nlinarith [t hm, hx.1, hm.1], by nlinarith [t hm, hx.2, hm.1]⟩
    have C := c L (by grind)
    have d : deriv (fun x ↦ cos (m * x)) = fun x ↦ -(m * sin (m * x)) := by
      ext
      simp (disch := fun_prop) [mul_comm]
    have E : m * tan (m * L) = K := by
      rw [tan_eq_sin_div_cos]
      field_simp
      linarith
    refine ⟨m, ⟨hm, E, c, ?_, ?_, ?_, ?_, ?_⟩, fun x hx ↦ M.injOn hx.1 hm (hx.2.1.trans E.symm)⟩
    · intro x
      simp (disch := fun_prop) [d]
      ring
    iterate 2 · simp [d]; grind
    · have := hm.1
      have S := sin_pos_of_pos_of_lt_pi (mul_pos this l) (by grind)
      simp only [d, neg_sq, mul_pow]
      rw [intervalIntegral.integral_const_mul, integral_comp_mul_left (sin · ^ 2) this.ne', integral_comp_mul_left (cos · ^ 2) this.ne']
      simp [integral_sin_sq, integral_cos_sq]
      field_simp
      grind
    · have := hm.1
      gcongr
      exact hm.2
