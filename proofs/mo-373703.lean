import OMAStatements.S_mo_373703
import Mathlib

/-! The Dirichlet Poincaré inequality with constant L²/8 comes from one perfect square: `φ = s tan(s(x - L/2))` with `s² = 8/L²` satisfies
`φ' = s² + φ²`, so `(g' + φ g)² = g'² - s² g² + (φ g²)'`, and no splitting of the interval or Cauchy-Schwarz is needed. The two energy estimates are
one statement (`S`), with rate `2M - 16/L²`, closed by the Grönwall inequality of Mathlib. -/

open OMA.S_mo_373703 Real Set intervalIntegral Function

theorem I {f : ℝ → ℝ} (h : Continuous f) {a b} : IntervalIntegrable f MeasureTheory.volume a b := h.intervalIntegrable _ _

theorem P (g : ℝ → ℝ) (L : ℝ) (l : 0 < L) (h : ContDiff ℝ 1 g) (a : g 0 = 0) (b : g L = 0) : ∫ x in 0..L, g x ^ 2 ≤ L ^ 2 / 8 * ∫ x in 0..L, deriv g x ^ 2 := by
  have c := h.continuous
  have d := h.continuous_deriv le_rfl
  have ⟨s, q, r⟩ : ∃ s > 0, (s * L) ^ 2 = 8 := ⟨√8 / L, by positivity, by simp [l.ne']⟩
  let φ x := s * tan (s * (x - L / 2))
  have e x (m : x ∈ uIcc 0 L) : HasDerivAt φ (s ^ 2 + φ x ^ 2) x := by
    have : cos (s * (x - L / 2)) ≠ 0 := by
      rw [uIcc_of_le l.le] at m
      apply (cos_pos_of_mem_Ioo _).ne'
      have : s * L < 3 := by nlinarith
      constructor <;> nlinarith [pi_gt_three, mul_nonneg q.le m.1, mul_le_mul_of_nonneg_left m.2 q.le]
    refine (((hasDerivAt_tan this).comp x (((hasDerivAt_id' x).sub_const (L / 2)).const_mul s)).const_mul s).congr_deriv ?_
    simp [φ, tan_eq_sin_div_cos]
    field_simp
    grind [sin_sq_add_cos_sq (s * (x - L / 2))]
  have k := HasDerivAt.continuousOn e
  have f := integral_eq_sub_of_hasDerivAt (fun x m ↦ ((e x m).mul ((h.differentiable one_ne_zero x).hasDerivAt.pow 2)).congr_deriv (show _ = (deriv g x + φ x * g x) ^ 2 - (deriv g x ^ 2 - s ^ 2 * g x ^ 2) by simp; ring)) (ContinuousOn.intervalIntegrable (by fun_prop))
  have : 0 ≤ ∫ x in 0..L, (deriv g x + φ x * g x) ^ 2 := integral_nonneg l.le fun _ _ ↦ sq_nonneg _
  rw [integral_sub, integral_sub, integral_const_mul] at f
  · simp [a, b, sub_eq_zero] at f
    rw [f, sub_nonneg] at this
    linear_combination L ^ 2 / 8 * this - (∫ x in 0..L, g x ^ 2) / 8 * r
  all_goals exact ContinuousOn.intervalIntegrable (by fun_prop)

theorem S {w V : ℝ → ℝ → ℝ} {L T M : ℝ} (l : 0 < L) (h : ContDiff ℝ 2 (uncurry w)) (e : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, deriv (fun s ↦ w s x) t - deriv (fun z ↦ deriv (fun r ↦ w t r) z) x + V t x * w t x = 0) (b : ∀ t ∈ Icc 0 T, w t 0 = 0 ∧ w t L = 0) (m : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, -M ≤ V t x) t (H : t ∈ Icc 0 T) : heatEnergy w L t ≤ exp ((2 * M - 16 / L ^ 2) * t) * heatEnergy w L 0 := by
  have c := h.continuous
  have ⟨d, y, D⟩ : ∃ d : ℝ × ℝ → ℝ, Continuous d ∧ ∀ s x, HasDerivAt (fun s ↦ w s x) (d (s, x)) s := ⟨_, (h.continuous_fderiv two_ne_zero).clm_apply continuous_const, fun s x ↦ (h.differentiable two_ne_zero (s, x)).hasFDerivAt.comp_hasDerivAt (f := (·, x)) s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))⟩
  have g : Continuous fun p ↦ 2 * uncurry w p * d p := by fun_prop
  have q s : Continuous (w s) := c.comp (.prodMk_right s)
  have E s : HasDerivAt (heatEnergy w L) (1 / 2 * ∫ x in 0..L, 2 * w s x * d (s, x)) s := by
    have ⟨K, k⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s := Icc (s - 1) (s + 1) ×ˢ Icc 0 L) g.continuousOn
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s x ↦ w s x ^ 2) (Icc_mem_nhds (sub_one_lt s) (lt_add_one s)) (.of_forall fun s ↦ ((q s).pow 2).aestronglyMeasurable) (I ((q s).pow 2)) (g.comp (.prodMk_right s)).aestronglyMeasurable (.of_forall fun x h t q ↦ k (t, x) ⟨q, by grind [uIoc_of_le]⟩) intervalIntegrable_const (.of_forall fun x h t q ↦ by simpa using (D t x).fun_pow 2)).2.const_mul _
  refine (le_gronwallBound_of_liminf_deriv_right_le (K := 2 * M - 16 / L ^ 2) (ε := 0) (HasDerivAt.continuousOn fun s _ ↦ E s) (fun s _ r h ↦ (E s).hasDerivWithinAt.liminf_right_slope_le h) le_rfl (fun s hs ↦ ?_) t H).trans_eq (by simp [gronwallBound_ε0, mul_comm])
  have t := Ico_subset_Icc_self hs
  have u : ContDiff ℝ 2 (w s) := h.comp (contDiff_prodMk_right s)
  have z : ContDiff ℝ 1 (deriv (w s)) := u.deriv'
  have := z.continuous
  have := z.continuous_deriv le_rfl
  have i := P (w s) L l (u.of_le one_le_two) (b s t).1 (b s t).2
  have j := integral_mul_deriv_eq_deriv_mul (a := 0) (b := L) (fun x _ ↦ (u.differentiable two_ne_zero x).hasDerivAt) (fun x _ ↦ (z.differentiable one_ne_zero x).hasDerivAt) (I (by fun_prop)) (I (by fun_prop))
  have n := integral_mono_on (g := fun x ↦ 2 * (w s x * deriv (deriv (w s)) x) + 2 * M * w s x ^ 2) l.le (I (g.comp (.prodMk_right s))) (I (by fun_prop)) fun x k ↦ by
    have p : _ - deriv (deriv (w s)) x + _ = 0 := e s t x k
    rw [(D s x).deriv] at p
    simp only [comp_apply, uncurry_apply_pair]
    linear_combination 2 * w s x ^ 2 * m s t x k + 2 * w s x * p
  rw [integral_add, integral_const_mul, integral_const_mul, j, (b s t).1, (b s t).2] at n
  · simp only [← sq, zero_mul, sub_zero, zero_sub] at n
    have : 8 / L ^ 2 * ∫ x in 0..L, w s x ^ 2 ≤ ∫ x in 0..L, deriv (w s) x ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    simp only [heatEnergy, comp_apply, uncurry_apply_pair] at *
    linear_combination n / 2 + this
  all_goals exact I (by fun_prop)

theorem OMA.solution : type_of% @OMA.S_mo_373703.main := by
  refine ⟨fun w V L T M l _ hM h v e b m ↦ ?_, P, fun w V L T l _ h v e b m t i ↦ ?_, fun a T c l _ h ↦ ?_, fun c L h l ↦ ?_⟩
  · have s := S l h e b m
    have p t : 0 ≤ heatEnergy w L t := mul_nonneg (by simp) (integral_nonneg l.le fun _ _ ↦ sq_nonneg _)
    refine ⟨fun t i ↦ (s t i).trans (by have := p 0; have := i.1; gcongr; simp; positivity), fun z t i x j ↦ ?_⟩
    by_contra q
    have := integral_pos (f := fun x ↦ w t x ^ 2) l ((h.continuous.comp (.prodMk_right t)).pow 2).continuousOn (fun _ _ ↦ sq_nonneg _) ⟨x, j, by positivity⟩
    have y : heatEnergy w L 0 = 0 := by
      rw [heatEnergy, integral_congr (g := 0) fun x j ↦ by simp [z x (by rwa [← uIcc_of_le l.le])]]
      simp
    have s := s t i
    rw [y, heatEnergy] at s
    linarith
  · convert S (M := 0) l h e b (by simpa using m) t i using 3
    ring
  · have d t : HasDerivAt (duhamel a c) (c t - a * duhamel a c t) t := by
      have e : duhamel a c = fun t ↦ exp (-(a * t)) * ∫ s in 0..t, exp (a * s) * c s := by
        ext t
        simp only [duhamel, ← integral_const_mul, ← mul_assoc, ← exp_add]
        ring_nf
      have g : Continuous fun s ↦ exp (a * s) * c s := by fun_prop
      rw [e]
      refine ((hasDerivAt_const_mul a).fun_neg.exp.mul (g.integral_hasStrictDerivAt 0 t).hasDerivAt).congr_deriv ?_
      simp only [exp_neg]
      field_simp
      ring
    have v : Continuous (duhamel a c) := continuous_iff_continuousAt.2 (d · |>.continuousAt)
    have z : duhamel a c 0 = 0 := by simp [duhamel]
    have f := (integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (fun t _ ↦ (d t).fun_pow 2) (I (by fun_prop))).trans (by simp [z] : _ = duhamel a c T ^ 2)
    refine ⟨z, d, ?_⟩
    rw [← f, ← integral_const_mul, ← integral_const_mul, ← integral_add (I (by fun_prop)) (I (by fun_prop))]
    refine integral_mono (by linarith) (I (by fun_prop)) (I (by fun_prop)) fun t ↦ ?_
    simp
    field_simp
    nlinarith [sq_nonneg (c t - a * duhamel a c t)]
  · have s : sinh (√c * L) ≠ 0 := (sinh_pos_iff.2 (by positivity)).ne'
    have r := sq_sqrt h.le
    refine ⟨fun t ↦ ⟨by simp [s], by simp⟩, fun t x ↦ ?_⟩
    simp (disch := fun_prop) [deriv_const_mul]
    grind
