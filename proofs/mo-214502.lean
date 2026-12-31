import OMAStatements.S_mo_214502
import Mathlib

/-! One lemma `I` for `e = ±1` gives both Riemann invariants, `u_t - e u_x = const` along `x + e s`, and with them the energy is an integral of two
fixed functions over moving intervals. `H`, the derivative of an integral whose two ends move, then serves the energy identity as well as the
d'Alembert formula. Uniqueness is the mean value theorem at the vertex of the cone, where both invariants vanish. -/

open OMA.S_mo_214502 Real Function intervalIntegral Set

theorem H {f l r : ℝ → ℝ} {a b t} (h : Continuous f) (p : HasDerivAt l a t) (q : HasDerivAt r b t) : HasDerivAt (fun t ↦ ∫ y in l t..r t, f y) (f (r t) * b - f (l t) * a) t := by
  have i a b := h.intervalIntegrable (μ := MeasureTheory.volume) a b
  have g x := (h.integral_hasStrictDerivAt 0 x).hasDerivAt
  exact (((g _).comp t q).sub ((g _).comp t p)).congr_of_eventuallyEq (.of_forall fun t ↦ (integral_interval_sub_left (i ..) (i ..)).symm)

theorem I {u : ℝ → ℝ → ℝ} (h : ContDiff ℝ 2 (uncurry u)) (w : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = deriv (fun z ↦ deriv (fun w ↦ u t w) z) x) {e : ℝ} (o : e * e = 1) t x : deriv (fun s ↦ u s x) t - e * deriv (fun z ↦ u t z) x = fderiv ℝ (uncurry u) (0, x - e * t) (1, -e) := by
  have a p := (h.differentiable two_ne_zero p).hasFDerivAt
  have b p := ((h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p).hasFDerivAt
  have α t (x : ℝ) := (hasDerivAt_id' (𝕜 := ℝ) t).prodMk (hasDerivAt_const t x)
  have β (t : ℝ) x := (hasDerivAt_const x t).prodMk (hasDerivAt_id' (𝕜 := ℝ) x)
  have T t x : HasDerivAt (fun s ↦ u s x) _ t := (a (t, x)).comp_hasDerivAt (f := (·, x)) t (α t x)
  have X t x : HasDerivAt (fun s ↦ u t s) _ x := (a (t, x)).comp_hasDerivAt (f := (t, ·)) x (β t x)
  have d {γ : ℝ → ℝ × ℝ} {v s} (g : HasDerivAt γ v s) z : HasDerivAt (fun s ↦ fderiv ℝ (uncurry u) (γ s) z) (fderiv ℝ (fderiv ℝ (uncurry u)) (γ s) v z) s := by simpa using ((b _).comp_hasDerivAt s g).clm_apply (hasDerivAt_const s z)
  have W t x : fderiv ℝ (fderiv ℝ (uncurry u)) (t, x) (1, 0) (1, 0) = fderiv ℝ (fderiv ℝ (uncurry u)) (t, x) (0, 1) (0, 1) := by
    have := w t x
    simp only [(T _ _).deriv, (X _ _).deriv] at this
    rwa [(d (α t x) _).deriv, (d (β t x) _).deriv] at this
  have l {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : ℝ × ℝ →L[ℝ] E) e : L (1, e) = L (1, 0) + e • L (0, 1) := by
    rw [← map_smul, ← map_add]
    simp
  have c s := (d ((hasDerivAt_id' s).prodMk ((hasDerivAt_const_mul e).const_add (x - e * t))) (1, -e)).congr_deriv (show _ = 0 by
    simp [l _ e, l _ (-e), W, (h.contDiffAt.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)]
    grind)
  have := is_const_of_deriv_eq_zero (fun s ↦ (c s).differentiableAt) (fun s ↦ (c s).deriv) t 0
  simp [l _ (-e)] at this
  simp [(T t x).deriv, (X t x).deriv, l _ (-e), ← this]
  ring

theorem R {f : ℝ → ℝ} (h : Continuous f) x : deriv (fun s ↦ dalembert f s x) = fun t ↦ 1 / 2 * (f (x + t) + f (x - t)) := funext fun t ↦ ((H h ((hasDerivAt_id' t).const_sub x) ((hasDerivAt_id' t).const_add x)).const_mul (1 / 2)).deriv.trans (by ring)

theorem OMA.solution : type_of% @OMA.S_mo_214502.main := by
  have A {x y : ℝ} (h : |x| ≤ y) : x ^ 2 ≤ y ^ 2 := by grw [← h, sq_abs]
  refine ⟨fun a h ↦ ?_, fun t x y h g ↦ A (by_contra fun q ↦ g (by simp [riesz1D, q])), fun f h ↦ ?_, fun t x y h a b ↦ ⟨by simp [rieszHalf1D, riesz1D, abs_of_nonneg b], fun g ↦ A (by_contra fun q ↦ g ?_)⟩, fun f h a o ↦ ?_, fun u x T l h w ↦ ?_⟩
  · obtain rfl | h := h.eq_or_lt
    · simp [show waveMode 0 = id by ext; simp [waveMode]]
    have s := sqrt_pos.2 h
    have e : waveMode a = fun t ↦ sin (t * √a) / √a := by
      ext
      simp [waveMode, h.ne']
    have d : deriv (waveMode a) = fun t ↦ cos (t * √a) := by
      ext t
      simp [e, s.ne']
    refine ⟨by simp [e], by simp [d], fun t ↦ ?_, fun t ↦ ?_⟩
    · simp [d]
      rw [e]
      field_simp
      grind [sq_sqrt h.le]
    · grw [e, abs_div, abs_sin_le_abs, abs_mul]
      field_simp; rfl
  · have c := h.continuous
    have d := h.differentiable one_ne_zero
    have X t : deriv (dalembert f t) = _ := funext fun x ↦ ((H c ((hasDerivAt_id' x).sub_const t) ((hasDerivAt_id' x).add_const t)).const_mul (1 / 2)).deriv
    refine ⟨fun x ↦ by simp [dalembert], fun x ↦ by simp [R c]; ring, fun t x ↦ ?_⟩
    simp only [R c, X]
    simp (disch := fun_prop) [deriv_fun_add, deriv_fun_sub, deriv_comp_const_add, deriv_comp_const_sub, deriv_comp_add_const, deriv_comp_sub_const]
    ring
  · have : ¬x + y ≤ t := by grind
    simp [rieszHalf1D, riesz1D, q, this]
  · have c := h.continuous
    have z t : ∫ y in -t..t, f y = 0 := by
      have := integral_comp_neg (a := -t) (b := t) f
      simp [o] at this
      linarith
    refine ⟨fun t ↦ by simp [dalembert, z], fun x ↦ by simp [dalembert], fun x ↦ by simp [R c]; ring, fun t x ↦ ⟨rfl, fun _ _ ↦ ?_⟩⟩
    obtain h | h := abs_cases (x - t)
    · rw [h.1]
    · rw [h.1, ← integral_add_adjacent_intervals (c.intervalIntegrable (x - t) (-(x - t))) (c.intervalIntegrable _ _)]
      simpa using z (-(x - t))
  · have p t x := I h w (one_mul 1) t x
    have q t x := I h w (e := -1) (by simp) t x
    have c := h.continuous_fderiv two_ne_zero
    simp at p q
    let P (e y : ℝ) := fderiv ℝ (uncurry u) (0, y) (1, e) ^ 2
    have i e : Continuous (P e) := by fun_prop
    constructor
    · intro t _
      have f := (hasDerivAt_id' t).const_sub T
      have g := hasDerivAt_id' t
      refine (((H (i (-1)) ((f.const_sub x).sub g) ((f.const_add x).sub g)).add (H (i 1) ((f.const_sub x).add g) ((f.const_add x).add g))).const_mul (1 / 4)).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
      · simp only [P, Pi.sub_apply, Pi.add_apply, ← p, ← q]
        ring
      simp only [Pi.sub_apply, Pi.add_apply]
      rw [coneEnergy, ← integral_comp_sub_right, ← integral_comp_add_right, ← integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), ← integral_const_mul, ← integral_const_mul]
      congr with y
      simp only [P, ← p, ← q]
      ring
    · intro z
      have k y (m : y ∈ Ioo (x - T) (x + T)) : fderiv ℝ (uncurry u) (0, y) (1, -1) = 0 ∧ fderiv ℝ (uncurry u) (0, y) (1, 1) = 0 := by
        have v : deriv (fun s ↦ u 0 s) y = 0 := by
          have : u 0 =ᶠ[nhds y] 0 := Filter.eventually_of_mem (Icc_mem_nhds m.1 m.2) fun y m ↦ (z y m).1
          simpa using this.deriv_eq
        have := z y (Ioo_subset_Icc_self m)
        simpa [this.2, v, eq_comm] using And.intro (p 0 y) (q 0 y)
      have g : ContDiff ℝ 2 fun s ↦ u s x := h.comp (contDiff_prodMk_left x)
      have ⟨s, m, e⟩ := exists_deriv_eq_slope _ l g.continuous.continuousOn (g.differentiable two_ne_zero).differentiableOn
      have := (z x (by grind)).1
      rw [show deriv (fun s ↦ u s x) s = 0 by linarith [(p s x).trans (k _ (by grind)).1, (q s x).trans (k _ (by grind)).2]] at e
      field_simp at e
      grind
