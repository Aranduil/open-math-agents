import OMAStatements.S_oeis_a008956_c2

open Finset OMA.S_oeis_a008956_c2

namespace OMA.P_oeis_a008956_c2

open Real

noncomputable def f (x : ℝ) : ℝ := sin (arsinh x)

noncomputable def d (m : ℕ) : ℝ → ℝ := iteratedDeriv m f

lemma first (x : ℝ) : d 1 x = cos (arsinh x) / cosh (arsinh x) := by
  have h := (hasDerivAt_sin (arsinh x)).comp x (hasDerivAt_arsinh x)
  rw [d, iteratedDeriv_one]
  change deriv (fun y : ℝ => sin (arsinh y)) x = _
  simpa only [Function.comp_def, cosh_arsinh, div_eq_mul_inv]
    using h.deriv

lemma baseODE (x : ℝ) : (1 + x ^ 2) * d 2 x + x * d 1 x + d 0 x = 0 := by
  have ha : HasDerivAt arsinh (cosh (arsinh x))⁻¹ x := by
    rw [cosh_arsinh]
    exact hasDerivAt_arsinh x
  have hc := (hasDerivAt_cos (arsinh x)).comp x ha
  have hh := (hasDerivAt_cosh (arsinh x)).comp x ha
  have hd := (hc.fun_div hh (cosh_pos (arsinh x)).ne').deriv
  have hd2 : d 2 x =
      ((-sin (arsinh x) * (cosh (arsinh x))⁻¹) * cosh (arsinh x) -
        cos (arsinh x) * (sinh (arsinh x) * (cosh (arsinh x))⁻¹)) /
        cosh (arsinh x) ^ 2 := by
    unfold d
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ]
    exact (congrArg (fun g => deriv g x) (funext first)).trans hd
  have hs : cosh (arsinh x) ^ 2 = 1 + x ^ 2 := by
    rw [cosh_sq', sinh_arsinh]
  rw [first, hd2, ← hs, sinh_arsinh]
  simp only [d, iteratedDeriv_zero, f]
  field_simp [(cosh_pos (arsinh x)).ne'] <;> ring

lemma hasD (m : ℕ) (x : ℝ) : HasDerivAt (d m) (d (m + 1) x) x := by
  have hc : ContDiff ℝ (m + 1) f := contDiff_sin.comp contDiff_arsinh
  simpa only [d, iteratedDeriv_succ] using
    (hc.differentiable_iteratedDeriv' m x).hasDerivAt

lemma ode (m : ℕ) (x : ℝ) :
    (1 + x ^ 2) * d (m + 2) x + (2 * (m : ℝ) + 1) * x * d (m + 1) x +
      ((m : ℝ) ^ 2 + 1) * d m x = 0 := by
  induction m generalizing x with
  | zero => simpa using baseODE x
  | succ m ih =>
    have hx := hasDerivAt_id' (𝕜 := ℝ) (x := x)
    have h := ((((hx.pow 2).const_add 1).mul (hasD (m + 2) x)).add
      ((hx.const_mul (2 * (m : ℝ) + 1)).mul (hasD (m + 1) x))).add
      ((hasD m x).const_mul ((m : ℝ) ^ 2 + 1))
    have he := h.deriv
    change deriv (fun y : ℝ =>
      (1 + y ^ 2) * d (m + 2) y + (2 * (m : ℝ) + 1) * y * d (m + 1) y +
      ((m : ℝ) ^ 2 + 1) * d m y) x = _ at he
    rw [funext ih, deriv_const] at he
    push_cast
    simp only [Pi.pow_apply] at he
    linear_combination -he

lemma coeffStep (m : ℕ) :
    |sinArsinhCoeff (m + 2)| = ((m : ℝ) ^ 2 + 1) * |sinArsinhCoeff m| := by
  change |d (m + 2) 0| = ((m : ℝ) ^ 2 + 1) * |d m 0|
  have h := ode m 0
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, one_mul, mul_zero, zero_mul] at h
  have hn : d (m + 2) 0 = -(((m : ℝ) ^ 2 + 1) * d m 0) := by linarith
  rw [hn, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) ^ 2 + 1)]

lemma rows (n m : ℕ) (hm : n ≤ m) :
    (∑ k ∈ range (m + 1), (entry n k : ℝ)) = |sinArsinhCoeff (2 * n + 1)| := by
  induction n generalizing m with
  | zero =>
    have h : sinArsinhCoeff 1 = 1 := by
      change d 1 0 = 1
      rw [first]
      simp
    simp [sum_range_succ', entry, h]
  | succ n ih =>
    obtain _ | m := m
    · omega
    have h2 := ih (m + 1) (by omega)
    have h0 : (entry n 0 : ℝ) = 1 := by cases n <;> simp [entry]
    rw [sum_range_succ'] at h2 ⊢
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, coeffStep]
    simp [entry, sum_add_distrib, ← mul_sum, ih m (by omega), h0] at h2 ⊢
    linarith

end OMA.P_oeis_a008956_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a008956_c2.main :=
  fun n => OMA.P_oeis_a008956_c2.rows n n le_rfl
