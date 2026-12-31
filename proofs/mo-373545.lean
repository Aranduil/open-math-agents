import OMAStatements.S_mo_373545
open MeasureTheory Metric InnerProductSpace EuclideanSpace Real
open scoped Gradient

open Metric renaming ball_subset_closedBall → B

theorem OMA.solution : type_of% @OMA.S_mo_373545.main := by
  intro n hn
  have hn' : (3 : ℝ) ≤ n := mod_cast hn
  let E := EuclideanSpace ℝ (Fin n)
  intro U N
  have hN : 2 < N := by
    rw [lt_div_iff₀] <;> linarith
  let u (x : E) := ‖x‖ ^ 2
  let R (x : E) := (2 * n - min (u x ^ (N - 1)) 1) / u x
  have r0 x : 0 ≤ R x := div_nonneg (by linarith [min_le_right (u x ^ (N - 1)) 1]) (sq_nonneg _)
  have hU {x : E} (h : x ∈ closedBall 0 1) : u x ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (by simpa using h)
  have hR : LocallyIntegrable R := by
    refine locallyIntegrable_of_norm_le_rpow (C := 2 * n) (α := 2) (by simp [E]; omega) (by simp [E]; linarith) (.of_forall λ x ↦ ?_) (Measurable.aestronglyMeasurable (by unfold R u; fun_prop))
    rw [norm_of_nonneg (r0 x), rpow_neg (norm_nonneg _), ← div_eq_mul_inv]
    norm_cast
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    push_cast
    exact sub_le_self _ (by positivity)
  have K := isCompact_closedBall (0 : E) 1
  have I {g : E → ℝ} (hg : Continuous g) : IntegrableOn (λ x ↦ R x * g x) U :=
    ((hR.integrableOn_isCompact K).mul_continuousOn hg.continuousOn K).mono_set B
  have J {g : E → ℝ} (hg : Continuous g) : IntegrableOn g U :=
    (hg.continuousOn.integrableOn_compact K).mono_set B
  have hu : ContDiff ℝ ⊤ u := contDiff_norm_sq ℝ
  have gc {f : E → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (∇ f) :=
    (toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv (by simp))
  have gu x : ∇ u x = (2 : ℝ) • x := by
    refine (toDual ℝ E).symm_apply_eq.2 ?_
    rw [fderiv_norm_sq_apply]
    ext
    simp
  have ga {f : E → ℝ} (hf : ContDiff ℝ 1 f) x : ∇ (λ x ↦ u x + f x) x = (2 : ℝ) • x + ∇ f x := by
    rw [← gu, gradient, fderiv_fun_add (hu.differentiable (by simp) x) (hf.differentiable (by simp) x), map_add]
    rfl
  let V (f : E → ℝ) x := inner ℝ (∇ u x) (∇ f x) + R x * u x * f x + u x ^ (N - 1) * f x
  have w f (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (hV : tsupport f ⊆ U) : IntegrableOn (V f) U ∧ ∫ x in U, V f x = 0 := by
    have : NeZero n := ⟨by omega⟩
    let d := fderiv ℝ f
    have e : V f =ᵐ[volume.restrict U] λ x ↦ 2 * (d x x + n * f x) := by
      filter_upwards [ae_restrict_mem measurableSet_ball, compl_mem_ae_iff.2 (measure_singleton 0)] with x h k
      have k : u x ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 k)
      simp only [d, V, gu, real_inner_smul_left, R, div_mul_cancel₀ _ k]
      rw [real_inner_comm, gradient, toDual_symm_apply, min_eq_left (rpow_le_one (sq_nonneg _) (hU (B h)) (by linarith))]
      ring
    have s x : d x x = ∑ i, x i * d x (single i 1) := by
      simpa using congr(d x $((basisFun (Fin n) ℝ).sum_repr x)).symm
    have c := hf.continuous.integrable_of_hasCompactSupport hs (μ := volume)
    have t i : Integrable λ x ↦ x i * d x (single i 1) :=
      ((proj i).continuous.mul ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ _).mul_left
    have q := integrable_finsetSum Finset.univ λ i _ ↦ t i
    refine ⟨?_, ?_⟩
    · refine Integrable.congr ?_ e.symm
      simp_rw [s]
      exact ((q.add (c.const_mul _)).const_mul _).integrableOn
    rw [integral_congr_ae e, setIntegral_eq_integral_of_forall_compl_eq_zero λ x h ↦ by
      simp [d, image_eq_zero_of_notMem_tsupport (h ∘ @hV x), fderiv_of_notMem_tsupport ℝ (h ∘ @hV x)]]
    have p i : ∫ x, x i * d x (single i 1) = -∫ x, f x := by
      have H x := (proj (𝕜 := ℝ) i).fderiv (x:=x)
      have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := proj i) (by simp only [H]; simpa using c) (t i)
        (((proj i).continuous.mul hf.continuous).integrable_of_hasCompactSupport hs.mul_left) (by fun_prop) λ x _ ↦ hf.differentiable (by simp) x
      simp only [H] at this
      simpa using this
    simp_rw [s]
    rw [integral_const_mul, integral_add q (c.const_mul _), integral_finsetSum _ λ i _ ↦ t i]
    simp [p, integral_const_mul]
  have T (f : E → ℝ) (hf : ContDiff ℝ 1 f) :=
    (((J ((gc hf).norm.pow 2)).add (I (hf.continuous.pow 2))).const_mul (1 / 2 : ℝ)).add
      (J ((hf.continuous.abs.rpow_const (p := N) λ _ ↦ .inr (by linarith)).const_mul ((n - 2) / (2 * n : ℝ))))
  refine ⟨R, u, by simpa using I continuous_const (g := 1), λ x _ ↦ le_trans (by simp) (r0 x), hu, λ x h ↦ ⟨sq_nonneg _, hU h⟩, λ x h ↦ ?_, λ f a b c ↦ (w f a b c).2, λ f hf hs hU ↦ ?_, ?_⟩
  · simp at h
    simp [u, h]
  · obtain ⟨i,e⟩ := w f hf hs hU
    have H := hu.of_le (le_top (a:=1))
    have t := T u H
    have := integral_mono (t.add i) (T _ (H.add hf)) λ x ↦ ?_
    · rw [integral_add' t i,e,add_zero] at this
      exact this
    have a : 0 ≤ u x := sq_nonneg _
    have c := HolderConjugate.conjExponent (by linarith : 1 < N)
    have y := young_inequality (u x + f x) (u x ^ (N - 1)) c
    rw [abs_of_nonneg (rpow_nonneg a _), ← rpow_mul a, c.sub_one_mul_conj] at y
    have z := rpow_add_one' a (by linarith : N-1+1 ≠ 0)
    simp at z
    have := mul_nonneg (r0 x) (sq_nonneg (f x))
    have g : (n - 2) / (2 * n : ℝ) = N⁻¹ := (inv_div ..).symm
    simp only [div_eq_mul_inv, eq_sub_of_add_eq' c.inv_add_inv_eq_one] at y
    simp only [V, ga hf, gu, Pi.pow_apply, norm_add_sq_real, g, Pi.add_apply, abs_of_nonneg a]
    nlinarith [sq_nonneg ‖∇ f x‖]
  · rintro ⟨c, hc, h⟩
    obtain ⟨x, hx, k⟩ := (Measure.dense_of_ae ((ae_restrict_iff' measurableSet_ball).1 h)).inter_open_nonempty _
      (isOpen_ball.inter (isOpen_lt hu.continuous continuous_const)) ⟨0, mem_ball_self one_pos, by simpa [u]⟩
    exact hx.2.not_ge (k hx.1)
