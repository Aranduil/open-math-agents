import OMAStatements.S_mo_491955
import Mathlib

/-! The three conformal metrics are one family, `c log((1 + e|y|²)/k)`: `A` and `B` give its first and second partial derivatives and `R` the curvature
of the sphere and of the hyperbolic disc at once. New elsewhere: Rolle's theorem, applied to `f` and to `f'`, settles the closed case with
constant curvature; `tanh' = 1 - tanh²` turns the cigar soliton into an identity in `tanh`; and `K' = K f'` is read off `f'' = (h'/h) f'`. -/

open OMA.S_mo_491955 Topology Set Real Function

noncomputable abbrev q (e : ℝ) (x : Fin 2 → ℝ) := 1 + e * (x 0 ^ 2 + x 1 ^ 2)

theorem U (x : Fin 2 → ℝ) i j : HasDerivAt (fun s ↦ update x i s j) (if j = i then 1 else 0) (x i) := by
  simpa [Pi.single_apply] using hasDerivAt_pi.1 (hasDerivAt_update x i (x i)) j

theorem A {c e k : ℝ} (h : k ≠ 0) (x : Fin 2 → ℝ) (l : q e x ≠ 0) i : pderiv i (fun y ↦ c * log (q e y / k)) x = 2 * c * e * x i / q e x := by
  refine (((((((U x i 0).fun_pow 2).add ((U x i 1).fun_pow 2)).const_mul e).const_add 1).div_const k).log (by simp; grind)).const_mul c |>.deriv.trans ?_
  fin_cases i <;> simp <;> field_simp

theorem B {c e k : ℝ} (h : k ≠ 0) (x : Fin 2 → ℝ) (l : q e x ≠ 0) i j : pderiv i (pderiv j (fun y ↦ c * log (q e y / k))) x = 2 * c * e * ((if i = j then 1 else 0) / q e x - 2 * e * x i * x j / q e x ^ 2) := by
  have : ∀ᶠ y in 𝓝 x, q e y ≠ 0 := (by fun_prop : Continuous (q e)).continuousAt.eventually_ne l
  have := (((continuous_const (y := x)).update i continuous_id).tendsto' (x i) x (by simp)).eventually (this.mono fun y l ↦ A (c := c) h y l j)
  refine (Filter.EventuallyEq.deriv_eq this).trans ((((U x i j).const_mul (2 * c * e)).div ((((U x i 0).fun_pow 2).add ((U x i 1).fun_pow 2)).const_mul e |>.const_add 1) (by simpa)).deriv.trans ?_)
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

theorem R {e : ℝ} (x : Fin 2 → ℝ) (l : 0 < q e x) : confCurv (fun y ↦ -1 * log (q e y / 2)) x = e := by
  have := exp_log (half_pos l)
  rw [confCurv, lapl2, B two_ne_zero x l.ne', B two_ne_zero x l.ne', show ∀ t : ℝ, -2 * (-1 * t) = t + t by grind, exp_add, this]
  simp
  field_simp
  ring

theorem Y : deriv tanh = fun t ↦ 1 - tanh t ^ 2 := by
  ext t
  rw [funext tanh_eq_sinh_div_cosh]
  refine (((hasDerivAt_sinh t).div (hasDerivAt_cosh t) (cosh_pos t).ne').congr_deriv ?_).deriv
  have := (cosh_pos t).ne'
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_491955.main := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x l ↦ ?_, fun h f a s u v l ↦ ?_, fun s l ↦ ?_, fun a s l ↦ ?_, fun L f K a l u v p q e ↦ ?_, fun L f K a l u p q e ↦ ?_, fun f a u e g ↦ ?_⟩
  · intro r u f
    have l : 0 < q 1 x := by positivity
    have U : u = fun y ↦ -(1 / 2) * log (q 1 y / 1) := by ext; simp [u, q, add_assoc]
    have F : f = fun y ↦ -1 * log (q 1 y / 1) := by ext; simp [f, q, add_assoc]
    have E : exp (-2 * u x) = q 1 x := by
      rw [U, ← exp_log l]
      ring_nf
    have G : exp (2 * u x) = (q 1 x)⁻¹ := by rw [← E, ← exp_neg]; ring_nf
    simp only [confCurv, lapl2, confHess, confChristoffel, E, G]
    rw [U, F]
    simp only [A one_ne_zero x l.ne', B one_ne_zero x l.ne', r, Fin.forall_fin_two]
    simp
    constructorm* _ ∧ _ <;> field_simp <;> ring
  · simpa [q, add_assoc] using R (e := 1) x (by positivity)
  · convert R (e := -1) x (by linarith) using 2
    ext
    ring_nf
  · intro K e g
    have N : ∀ᶠ r in 𝓝 s, 0 < h r := u.continuous.continuousAt.eventually_const_lt l
    have h0 := (u.differentiable three_ne_zero s).hasDerivAt
    have h1 := ((u.deriv' (n := 2)).differentiable two_ne_zero s).hasDerivAt
    have f0 := (v.differentiable three_ne_zero s).hasDerivAt
    have f1 := ((v.deriv' (n := 2)).differentiable two_ne_zero s).hasDerivAt
    have E := ((h1.div h0 l.ne').mul f1).congr_of_eventuallyEq (f₁ := fun r ↦ a - K r) (N.mono fun r l ↦ by simp; linarith [g r l])
    have k : HasDerivAt K (K s * deriv f s) s := by
      refine ((E.const_sub a).congr_of_eventuallyEq (by simp)).congr_deriv ?_
      simp only [Pi.div_apply, show deriv (deriv f) s = deriv h s / h s * deriv f s by linarith [g s l, e s l], K]
      field_simp
      ring
    refine ⟨k.deriv, (((k.const_mul 2).add (f1.pow 2)).sub (f0.const_mul (2 * a))).deriv.trans ?_⟩
    simp
    grind [e s l]
  · have d t : DifferentiableAt ℝ tanh t := differentiableAt_of_deriv_ne_zero (by rw [Y]; grind [tanh_sq_lt_one t])
    have c := (cosh_pos s).ne'
    have t := tanh_eq_sinh_div_cosh s
    have k : 2 / cosh s ^ 2 = 2 * (1 - tanh s ^ 2) := by
      rw [t]
      field_simp
      grind [cosh_sq s]
    have t : tanh s ≠ 0 := by simpa [t, c] using l.ne'
    have f : deriv (fun r ↦ log (cosh r)) = tanh := by
      ext t
      simp (disch := first | exact (cosh_pos _).ne' | fun_prop) [tanh_eq_sinh_div_cosh]
    simp [Y, f, d, k]
    field_simp
    grind
  · simp
    field_simp
    grind
  · have := intervalIntegral.integral_deriv_eq_sub (f := deriv f) (a := 0) (b := L) (fun t _ ↦ u.deriv'.differentiable one_ne_zero t) ((u.deriv'.continuous_deriv le_rfl).intervalIntegrable _ _)
    simp only [show K = fun s ↦ a - deriv (deriv f) s by grind]
    rw [intervalIntegral.integral_sub (by simp) ((u.deriv'.continuous_deriv le_rfl).intervalIntegrable _ _), this, q]
    simp
    field_simp
  · have ⟨x, _, h⟩ := exists_deriv_eq_zero l ((u.continuous_deriv (by norm_num)).continuousOn) q.symm
    have ⟨y, _, k⟩ := exists_deriv_eq_zero l u.continuous.continuousOn p.symm
    have a := e x
    have E t : deriv (deriv f) t = 0 := by grind
    have d := is_const_of_deriv_eq_zero (u.deriv'.differentiable one_ne_zero) E
    exact ⟨by grind, fun s ↦ is_const_of_deriv_eq_zero (u.differentiable two_ne_zero) (fun x ↦ (d x y).trans k) s 0⟩
  · have h : a = 1 := by simpa using (g (π / 2) (by grind [pi_pos])).symm
    have k := g (π / 3) (by grind [pi_pos])
    refine ⟨h, fun s l ↦ ?_⟩
    rw [isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (u.deriv'.differentiable one_ne_zero).differentiableOn (fun t l ↦ by simp; grind [e t l]) l (y := π / 3) (by grind [pi_pos])]
    simpa [h] using k
