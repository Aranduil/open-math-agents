import OMAStatements.S_mo_387237_c2
import Mathlib

namespace OMA.P_mo_387237_c2

open OMA.S_mo_387237_c2 Polynomial MeasureTheory Set Filter Topology

/-- `W p = 2 X p - p'`. -/
noncomputable def Wop (p : ℝ[X]) : ℝ[X] := C 2 * X * p - derivative p

/-- `f^(n)(x) = R_n(1/x) exp(-1/x^2)`. -/
noncomputable def R : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => X ^ 2 * Wop (R n)

lemma iter_f (n : ℕ) : ∀ x : ℝ, 0 < x →
    iteratedDeriv n f x = (R n).eval x⁻¹ * Real.exp (-(x⁻¹) ^ 2) := by
  induction n with
  | zero =>
    intro x hx
    simp [f, R, hx.ne', inv_pow, neg_div]
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n f =ᶠ[𝓝 x]
        fun t => (R n).eval t⁻¹ * Real.exp (-(t⁻¹) ^ 2) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht using ih t ht
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.ne'
    have h2 := ((R n).hasDerivAt x⁻¹).comp x h1
    have h3 := ((h1.pow 2).neg).exp
    have h4 : HasDerivAt (fun t : ℝ => (R n).eval t⁻¹ * Real.exp (-(t⁻¹) ^ 2))
        (eval x⁻¹ (derivative (R n)) * -(x ^ 2)⁻¹ * Real.exp (-(x⁻¹) ^ 2) +
          eval x⁻¹ (R n) * (Real.exp (-(x⁻¹) ^ 2) * -(2 * x⁻¹ ^ 1 * -(x ^ 2)⁻¹))) x := by
      have h6 := h2.mul h3
      exact h6
    rw [h4.deriv]
    simp only [R, Wop, eval_mul, eval_sub, eval_pow, eval_X, eval_C]
    field_simp
    ring

/-- The Mellin functional on polynomials: `X^j ↦ Γ((j+s)/2)/2`. -/
noncomputable def L (s : ℂ) (p : ℂ[X]) : ℂ :=
  p.sum fun j a => a * (Complex.Gamma (((j : ℂ) + s) / 2) / 2)

lemma L_add (s : ℂ) (p q : ℂ[X]) : L s (p + q) = L s p + L s q := by
  unfold L
  exact Polynomial.sum_add_index p q _ (by simp) (by intros; ring)

lemma L_monomial (s : ℂ) (j : ℕ) (a : ℂ) :
    L s (monomial j a) = a * (Complex.Gamma (((j : ℂ) + s) / 2) / 2) := by
  unfold L
  rw [Polynomial.sum_monomial_index]
  simp

lemma L_sub (s : ℂ) (p q : ℂ[X]) : L s (p - q) = L s p - L s q := by
  have h := L_add s (p - q) q
  rw [sub_add_cancel] at h
  rw [h]; ring

lemma L_X_sq_mul (s : ℂ) (p : ℂ[X]) : L s (X ^ 2 * p) = L (s + 2) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, L_add, L_add, hp, hq]
  | monomial j a =>
    rw [X_pow_mul_monomial, L_monomial, L_monomial]
    congr 3
    push_cast; ring

lemma L_W (s : ℂ) (hs : s.im ≠ 0) (p : ℂ[X]) :
    L s (C 2 * X * p - derivative p) = (s - 1) * L (s - 1) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have : C (2 : ℂ) * X * (p + q) - derivative (p + q)
        = (C 2 * X * p - derivative p) + (C 2 * X * q - derivative q) := by
      rw [derivative_add]; ring
    rw [this, L_add, L_add, hp, hq]; ring
  | monomial j a =>
    have h1 : C (2 : ℂ) * X * monomial j a = monomial (j + 1) (2 * a) := by
      rw [mul_assoc, X_mul_monomial, C_mul_monomial]
    rw [h1, derivative_monomial, L_sub, L_monomial, L_monomial, L_monomial]
    rcases j with _ | k
    · have hz : (s - 1) / 2 ≠ 0 := by
        intro h
        apply hs
        have := congrArg Complex.im h
        simp at this
        linarith
      have := Complex.Gamma_add_one ((s - 1) / 2) hz
      have e1 : (((0 + 1 : ℕ) : ℂ) + s) / 2 = (s - 1) / 2 + 1 := by push_cast; ring
      have e2 : (((0 : ℕ) : ℂ) + (s - 1)) / 2 = (s - 1) / 2 := by push_cast; ring
      rw [e1, e2, this]
      push_cast; ring
    · have hz : ((k : ℂ) + s) / 2 ≠ 0 := by
        intro h
        apply hs
        have := congrArg Complex.im h
        simp at this
        linarith
      have := Complex.Gamma_add_one (((k : ℂ) + s) / 2) hz
      have e1 : (((k + 1 + 1 : ℕ) : ℂ) + s) / 2 = ((k : ℂ) + s) / 2 + 1 := by push_cast; ring
      have e2 : (((k + 1 - 1 : ℕ) : ℂ) + s) / 2 = ((k : ℂ) + s) / 2 := by
        simp
      have e3 : (((k + 1 : ℕ) : ℂ) + (s - 1)) / 2 = ((k : ℂ) + s) / 2 := by push_cast; ring
      rw [e1, e2, e3, this]
      push_cast; ring

/-- The polynomials over `ℂ`. -/
noncomputable def Rc : ℕ → ℂ[X]
  | 0 => 1
  | n + 1 => X ^ 2 * (C 2 * X * Rc n - derivative (Rc n))

lemma L_Rc (n : ℕ) : ∀ s : ℂ, s.im ≠ 0 →
    L s (Rc n) = (∏ k ∈ Finset.range n, (s + 1 + k)) * (Complex.Gamma ((s + n) / 2) / 2) := by
  induction n with
  | zero =>
    intro s _
    have : (Rc 0) = monomial 0 (1 : ℂ) := by simp [Rc]
    rw [this, L_monomial]; simp
  | succ n ih =>
    intro s hs
    have hs2 : (s + 2).im ≠ 0 := by simpa using hs
    have hs1 : (s + 2 - 1).im ≠ 0 := by simpa using hs
    rw [Rc, L_X_sq_mul, L_W _ hs2, ih _ hs1, Finset.prod_range_succ']
    have e : (s + 2 - 1 + (n : ℂ)) / 2 = (s + ((n + 1 : ℕ) : ℂ)) / 2 := by push_cast; ring
    rw [e]
    have : ∀ k : ℕ, s + 2 - 1 + 1 + (k : ℂ) = s + 1 + ((k + 1 : ℕ) : ℂ) := by
      intro k; push_cast; ring
    simp only [this]
    push_cast; ring

/-- The Gaussian. -/
noncomputable def G (u : ℝ) : ℂ := (Real.exp (-(u ^ 2)) : ℂ)

lemma mellin_G (s : ℂ) (hs : 0 < s.re) :
    MellinConvergent G s ∧ mellin G s = Complex.Gamma (s / 2) / 2 := by
  have hG : G = fun t : ℝ => (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ)) (t ^ (2 : ℝ)) := by
    funext t; simp [G]
  have hs2 : 0 < (s / 2).re := by simp; linarith
  have e : s / ((2 : ℝ) : ℂ) = s / 2 := by simp
  constructor
  · rw [hG, MellinConvergent.comp_rpow (f := fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ)) (s := s)
      (a := 2) two_ne_zero, e]
    have := Complex.GammaIntegral_convergent hs2
    unfold MellinConvergent
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp [mul_comm]
  · rw [hG, mellin_comp_rpow (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ)) s 2, e, ← Complex.GammaIntegral_eq_mellin, ← Complex.Gamma_eq_integral hs2]
    simp
    ring

lemma link (p : ℂ[X]) : ∀ s : ℂ, 0 < s.re →
    IntegrableOn (fun u : ℝ => p.eval (u : ℂ) * ((u : ℂ) ^ (s - 1) * G u)) (Ioi 0) ∧
    ∫ u : ℝ in Ioi 0, p.eval (u : ℂ) * ((u : ℂ) ^ (s - 1) * G u) = L s p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro s hs
    obtain ⟨ip, ep⟩ := hp s hs
    obtain ⟨iq, eq⟩ := hq s hs
    have : (fun u : ℝ => (p + q).eval (u : ℂ) * ((u : ℂ) ^ (s - 1) * G u)) =
        fun u : ℝ => p.eval (u : ℂ) * ((u : ℂ) ^ (s - 1) * G u) +
          q.eval (u : ℂ) * ((u : ℂ) ^ (s - 1) * G u) := by
      funext u; rw [eval_add]; ring
    rw [this]
    refine ⟨ip.add iq, ?_⟩
    rw [integral_add ip iq, ep, eq, L_add]
  | monomial j a =>
    intro s hs
    have hjs : 0 < ((j : ℂ) + s).re := by simp; positivity
    obtain ⟨hc, hm⟩ := mellin_G ((j : ℂ) + s) hjs
    have key : ∀ u ∈ Ioi (0 : ℝ), (monomial j a).eval (u : ℂ) * ((u : ℂ) ^ (s - 1) * G u) =
        a * ((u : ℂ) ^ ((j : ℂ) + s - 1) • G u) := by
      intro u hu
      have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hu)
      rw [eval_monomial, smul_eq_mul, add_sub_assoc, Complex.cpow_add _ _ hu0,
        Complex.cpow_natCast]
      ring
    constructor
    · refine (IntegrableOn.congr_fun ?_ (fun u hu => (key u hu).symm) measurableSet_Ioi)
      exact (hc.const_mul a)
    · rw [setIntegral_congr_fun measurableSet_Ioi key, integral_const_mul, L_monomial]
      congr 1

lemma gamma_shift (z : ℂ) (hz : z.im ≠ 0) (m : ℕ) :
    |z.im| ^ m * ‖Complex.Gamma z‖ ≤ ‖Complex.Gamma (z + m)‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hne : z + (m : ℂ) ≠ 0 := by
      intro h
      apply hz
      have := congrArg Complex.im h
      simpa using this
    have e : z + ((m + 1 : ℕ) : ℂ) = z + m + 1 := by push_cast; ring
    rw [e, Complex.Gamma_add_one _ hne, norm_mul, pow_succ]
    have h1 : |z.im| ≤ ‖z + (m : ℂ)‖ := by
      have := Complex.abs_im_le_norm (z + (m : ℂ))
      simpa using this
    calc |z.im| ^ m * |z.im| * ‖Complex.Gamma z‖
        = |z.im| * (|z.im| ^ m * ‖Complex.Gamma z‖) := by ring
      _ ≤ ‖z + (m : ℂ)‖ * ‖Complex.Gamma (z + m)‖ := by
        apply mul_le_mul h1 ih (by positivity) (by positivity)

lemma normSq_gamma_half (y : ℝ) :
    ‖Complex.Gamma (1 / 2 + y * Complex.I)‖ ^ 2 * Real.cosh (Real.pi * y) = Real.pi := by
  have h := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + y * Complex.I)
  have e1 : (1 : ℂ) - (1 / 2 + y * Complex.I) = (starRingEnd ℂ) (1 / 2 + y * Complex.I) := by
    simp [Complex.ext_iff]; norm_num
  have e2 : Complex.sin (Real.pi * (1 / 2 + y * Complex.I))
      = ((Real.cosh (Real.pi * y) : ℝ) : ℂ) := by
    have : (Real.pi : ℂ) * (1 / 2 + y * Complex.I)
        = ((Real.pi * y : ℝ) : ℂ) * Complex.I + Real.pi / 2 := by push_cast; ring
    rw [this, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [e1, Complex.Gamma_conj, Complex.mul_conj, e2] at h
  have hc : (0 : ℝ) < Real.cosh (Real.pi * y) := Real.cosh_pos _
  have h2 : ((Complex.normSq (Complex.Gamma (1 / 2 + y * Complex.I)) *
      Real.cosh (Real.pi * y) : ℝ) : ℂ) = (Real.pi : ℂ) := by
    rw [Complex.ofReal_mul, h]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hc.ne')
  have h3 := Complex.ofReal_injective h2
  rw [Complex.normSq_eq_norm_sq] at h3
  exact h3

lemma normSq_gamma_I (y : ℝ) (hy : y ≠ 0) :
    ‖Complex.Gamma (y * Complex.I)‖ ^ 2 * (y * Real.sinh (Real.pi * y)) = Real.pi := by
  have h := Complex.Gamma_mul_Gamma_one_sub (y * Complex.I)
  have hne : -(y * Complex.I) ≠ 0 := by
    simp [hy]
  have e1 : (1 : ℂ) - y * Complex.I = -(y * Complex.I) + 1 := by ring
  have e0 : -(y * Complex.I) = (starRingEnd ℂ) (y * Complex.I) := by
    simp
  have e2 : Complex.sin (Real.pi * (y * Complex.I))
      = ((Real.sinh (Real.pi * y) : ℝ) : ℂ) * Complex.I := by
    have : (Real.pi : ℂ) * (y * Complex.I) = ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.sin_mul_I, Complex.ofReal_sinh]
  rw [e1, Complex.Gamma_add_one _ hne, e0, Complex.Gamma_conj, ← e0, e2] at h
  have hs : Real.sinh (Real.pi * y) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]
    exact mul_ne_zero Real.pi_ne_zero hy
  have hsC : ((Real.sinh (Real.pi * y) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  have h2 : ((Complex.normSq (Complex.Gamma (y * Complex.I)) *
      (y * Real.sinh (Real.pi * y)) : ℝ) : ℂ) = (Real.pi : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, ← Complex.mul_conj]
    have h' : Complex.Gamma (y * Complex.I) * (starRingEnd ℂ) (Complex.Gamma (y * Complex.I))
        * (-(y * Complex.I)) = Real.pi / (((Real.sinh (Real.pi * y) : ℝ) : ℂ) * Complex.I) := by
      rw [← h]; ring
    have h'' := congrArg (fun w => w * (((Real.sinh (Real.pi * y) : ℝ) : ℂ) * Complex.I)) h'
    beta_reduce at h''
    rw [div_mul_cancel₀ _ (mul_ne_zero hsC Complex.I_ne_zero)] at h''
    linear_combination h'' + (Complex.Gamma (y * Complex.I) * (starRingEnd ℂ) (Complex.Gamma (y * Complex.I)) * y * ((Real.sinh (Real.pi * y) : ℝ) : ℂ)) * Complex.I_sq
  have h3 := Complex.ofReal_injective h2
  rw [Complex.normSq_eq_norm_sq] at h3
  exact h3

lemma gamma_lb (n : ℕ) (hn : 2 ≤ n) (y : ℝ) (hy : 1 ≤ y) :
    y ^ (n - 2) * Real.exp (-(Real.pi * y)) ≤
      ‖Complex.Gamma (((n : ℂ) - 1) / 2 + y * Complex.I)‖ ^ 2 := by
  have hy0 : 0 < y := by linarith
  have hpy : 0 < Real.pi * y := mul_pos Real.pi_pos hy0
  have hexp : 0 < Real.exp (-(Real.pi * y)) := Real.exp_pos _
  have hee : Real.exp (-(Real.pi * y)) * Real.exp (Real.pi * y) = 1 := by
    rw [← Real.exp_add]; simp
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · -- n = 2m
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hz : (1 / 2 + y * Complex.I).im ≠ 0 := by simp; linarith
    have h1 := gamma_shift (1 / 2 + y * Complex.I) hz k
    have e : (((2 * (k + 1) : ℕ) : ℂ) - 1) / 2 + y * Complex.I
        = 1 / 2 + y * Complex.I + (k : ℂ) := by push_cast; ring
    rw [e]
    have him : (1 / 2 + y * Complex.I).im = y := by simp
    rw [him, abs_of_pos hy0] at h1
    have hb := normSq_gamma_half y
    have hcosh : Real.cosh (Real.pi * y) ≤ Real.exp (Real.pi * y) := by
      rw [Real.cosh_eq]
      have : Real.exp (-(Real.pi * y)) ≤ Real.exp (Real.pi * y) :=
        Real.exp_le_exp.2 (by linarith)
      linarith
    have hg : Real.exp (-(Real.pi * y)) ≤ ‖Complex.Gamma (1 / 2 + y * Complex.I)‖ ^ 2 := by
      have hq : 0 ≤ ‖Complex.Gamma (1 / 2 + y * Complex.I)‖ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hcosh hq, Real.exp_pos (Real.pi * y)]
    have e2 : 2 * (k + 1) - 2 = 2 * k := by omega
    rw [e2]
    calc y ^ (2 * k) * Real.exp (-(Real.pi * y))
        ≤ y ^ (2 * k) * ‖Complex.Gamma (1 / 2 + y * Complex.I)‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_left hg (by positivity)
      _ = (y ^ k * ‖Complex.Gamma (1 / 2 + y * Complex.I)‖) ^ 2 := by ring
      _ ≤ _ := by
          apply pow_le_pow_left₀ (by positivity) h1
  · -- n = 2m+1
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hz : ((y : ℂ) * Complex.I).im ≠ 0 := by simp; linarith
    have h1 := gamma_shift (y * Complex.I) hz (k + 1)
    have e : (((2 * (k + 1) + 1 : ℕ) : ℂ) - 1) / 2 + y * Complex.I
        = y * Complex.I + ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [e]
    have him : ((y : ℂ) * Complex.I).im = y := by simp
    rw [him, abs_of_pos hy0] at h1
    have hb := normSq_gamma_I y hy0.ne'
    have hsinh : Real.sinh (Real.pi * y) ≤ Real.exp (Real.pi * y) := by
      rw [Real.sinh_eq]
      linarith [Real.exp_pos (Real.pi * y), Real.exp_pos (-(Real.pi * y))]
    have hg : Real.exp (-(Real.pi * y)) ≤ y * ‖Complex.Gamma (y * Complex.I)‖ ^ 2 := by
      have hq : 0 ≤ ‖Complex.Gamma (y * Complex.I)‖ ^ 2 * y := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsinh hq, Real.exp_pos (Real.pi * y)]
    have e2 : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
    rw [e2]
    calc y ^ (2 * k + 1) * Real.exp (-(Real.pi * y))
        ≤ y ^ (2 * k + 1) * (y * ‖Complex.Gamma (y * Complex.I)‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left hg (by positivity)
      _ = (y ^ (k + 1) * ‖Complex.Gamma (y * Complex.I)‖) ^ 2 := by ring
      _ ≤ _ := by
          apply pow_le_pow_left₀ (by positivity) h1

lemma map_R (n : ℕ) : (R n).map (algebraMap ℝ ℂ) = Rc n := by
  induction n with
  | zero => simp [R, Rc]
  | succ n ih =>
    have hd : (derivative (R n)).map (algebraMap ℝ ℂ) = derivative (Rc n) := by
      rw [← derivative_map, ih]
    simp only [R, Rc, Wop, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X,
      Polynomial.map_C, hd, ih]
    simp

lemma coeff_Wop (p : ℝ[X]) (j : ℕ) :
    (Wop p).coeff j = 2 * (if 1 ≤ j then p.coeff (j - 1) else 0) - p.coeff (j + 1) * (j + 1) := by
  unfold Wop
  rw [coeff_sub, coeff_derivative, mul_assoc, coeff_C_mul]
  rcases j with _ | k
  · simp
  · simp

lemma coeff_bounds (n : ℕ) :
    (∀ j, |(R n).coeff j| ≤ 3 ^ n * (n.factorial : ℝ)) ∧ (∀ j, 3 * n < j → (R n).coeff j = 0) ∧
    (∀ j, |(Wop (R n)).coeff j| ≤ 3 ^ (n + 1) * ((n + 1).factorial : ℝ)) ∧
    (∀ j, 3 * n + 1 < j → (Wop (R n)).coeff j = 0) := by
  have step : ∀ n : ℕ, (∀ j, |(R n).coeff j| ≤ 3 ^ n * (n.factorial : ℝ)) →
      (∀ j, 3 * n < j → (R n).coeff j = 0) →
      (∀ j, |(Wop (R n)).coeff j| ≤ 3 ^ (n + 1) * ((n + 1).factorial : ℝ)) ∧
      (∀ j, 3 * n + 1 < j → (Wop (R n)).coeff j = 0) := by
    intro n h1 h2
    have hK : (0 : ℝ) ≤ 3 ^ n * (n.factorial : ℝ) := by positivity
    constructor
    · intro j
      rw [coeff_Wop]
      have ha : |(if 1 ≤ j then (R n).coeff (j - 1) else 0)| ≤ 3 ^ n * (n.factorial : ℝ) := by
        split_ifs
        · exact h1 _
        · simp
      have hb : |(R n).coeff (j + 1) * ((j : ℝ) + 1)| ≤ 3 * n * (3 ^ n * (n.factorial : ℝ)) := by
        by_cases hj : 3 * n < j + 1
        · rw [h2 _ hj]; simp; positivity
        · rw [abs_mul]
          have hj' : ((j : ℝ) + 1) ≤ 3 * n := by
            have : j + 1 ≤ 3 * n := by omega
            exact_mod_cast this
          have : |((j : ℝ) + 1)| = (j : ℝ) + 1 := abs_of_nonneg (by positivity)
          rw [this]
          calc |(R n).coeff (j + 1)| * ((j : ℝ) + 1)
              ≤ (3 ^ n * (n.factorial : ℝ)) * (3 * n) :=
                mul_le_mul (h1 _) hj' (by positivity) hK
            _ = _ := by ring
      have habs := abs_sub (2 * (if 1 ≤ j then (R n).coeff (j - 1) else 0))
        ((R n).coeff (j + 1) * ((j : ℝ) + 1))
      rw [abs_mul] at habs
      have h2' : |(2 : ℝ)| = 2 := by norm_num
      rw [h2'] at habs
      have hfac : ((n + 1).factorial : ℝ) = (n + 1) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac, pow_succ]
      nlinarith [hK]
    · intro j hj
      rw [coeff_Wop]
      have h3 : (R n).coeff (j + 1) = 0 := h2 _ (by omega)
      have h4 : (if 1 ≤ j then (R n).coeff (j - 1) else 0) = 0 := by
        split_ifs
        · exact h2 _ (by omega)
        · rfl
      rw [h3, h4]; simp
  induction n with
  | zero =>
    have h1 : ∀ j, |(R 0).coeff j| ≤ 3 ^ 0 * ((0 : ℕ).factorial : ℝ) := by
      intro j
      simp only [R, coeff_one]
      split_ifs <;> simp
    have h2 : ∀ j, 3 * 0 < j → (R 0).coeff j = 0 := by
      intro j hj
      simp only [R, coeff_one]
      rw [if_neg (by omega)]
    exact ⟨h1, h2, step 0 h1 h2⟩
  | succ n ih =>
    obtain ⟨_, _, h3, h4⟩ := ih
    have h1 : ∀ j, |(R (n + 1)).coeff j| ≤ 3 ^ (n + 1) * ((n + 1).factorial : ℝ) := by
      intro j
      simp only [R, coeff_X_pow_mul']
      split_ifs
      · exact h3 _
      · simp
    have h2 : ∀ j, 3 * (n + 1) < j → (R (n + 1)).coeff j = 0 := by
      intro j hj
      simp only [R, coeff_X_pow_mul']
      rw [if_pos (by omega)]
      exact h4 _ (by omega)
    exact ⟨h1, h2, step (n + 1) h1 h2⟩

lemma eval_Wop_le (m : ℕ) (c u : ℝ) (hc : 1 ≤ c) (hu0 : 0 ≤ u) (hu : u ≤ c) :
    |(Wop (R m)).eval u| ≤ (3 * m + 2) * (3 ^ (m + 1) * ((m + 1).factorial : ℝ)) * c ^ (3 * m + 1) := by
  obtain ⟨_, _, h3, h4⟩ := coeff_bounds m
  have hdeg : (Wop (R m)).natDegree < 3 * m + 2 := by
    have := (natDegree_le_iff_coeff_eq_zero (p := Wop (R m)) (n := 3 * m + 1)).2 h4
    omega
  rw [eval_eq_sum_range' hdeg]
  calc |∑ i ∈ Finset.range (3 * m + 2), (Wop (R m)).coeff i * u ^ i|
      ≤ ∑ i ∈ Finset.range (3 * m + 2), |(Wop (R m)).coeff i * u ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (3 * m + 2),
          (3 ^ (m + 1) * ((m + 1).factorial : ℝ)) * c ^ (3 * m + 1) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 i)]
        have hi' : i ≤ 3 * m + 1 := by
          have := Finset.mem_range.1 hi; omega
        have h5 : u ^ i ≤ c ^ (3 * m + 1) :=
          (pow_le_pow_left₀ hu0 hu i).trans (pow_le_pow_right₀ hc hi')
        exact mul_le_mul (h3 i) h5 (pow_nonneg hu0 i) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring

lemma eval_bridge (m : ℕ) (u : ℝ) :
    (((Wop (R m)).eval u : ℝ) : ℂ) = (C 2 * X * Rc m - derivative (Rc m)).eval (u : ℂ) := by
  have hmap : (Wop (R m)).map (algebraMap ℝ ℂ) = C 2 * X * Rc m - derivative (Rc m) := by
    have hd : (derivative (R m)).map (algebraMap ℝ ℂ) = derivative (Rc m) := by
      rw [← derivative_map, map_R]
    simp only [Wop, Polynomial.map_mul, Polynomial.map_sub, map_X, Polynomial.map_C,
      hd, map_R]
    simp
  rw [← hmap, eval_map]
  exact (eval₂_at_apply (algebraMap ℝ ℂ) u).symm

lemma integrable_F (m : ℕ) (τ : ℝ) :
    IntegrableOn (fun u : ℝ => (((Wop (R m)).eval u : ℝ) : ℂ) *
      ((u : ℂ) ^ ((τ : ℂ) * Complex.I) * G u)) (Ioi 0) := by
  have hs : 0 < ((1 : ℂ) + (τ : ℂ) * Complex.I).re := by simp
  obtain ⟨hi, -⟩ := link (C 2 * X * Rc m - derivative (Rc m)) (1 + (τ : ℂ) * Complex.I) hs
  have e1 : (1 : ℂ) + (τ : ℂ) * Complex.I - 1 = (τ : ℂ) * Complex.I := by ring
  rw [e1] at hi
  simpa only [eval_bridge] using hi

/-- The exact value of the weighted integral. -/
lemma integral_value (m : ℕ) (τ : ℝ) (hτ : τ ≠ 0) :
    ∫ u : ℝ in Ioi 0, (((Wop (R m)).eval u : ℝ) : ℂ) * ((u : ℂ) ^ ((τ : ℂ) * Complex.I) * G u) =
      (∏ k ∈ Finset.range (m + 1), ((τ : ℂ) * Complex.I + k)) *
        (Complex.Gamma ((((m + 1 : ℕ) : ℂ) - 1) / 2 + ((τ / 2 : ℝ) : ℂ) * Complex.I) / 2) := by
  have hs : 0 < ((1 : ℂ) + (τ : ℂ) * Complex.I).re := by simp
  obtain ⟨-, hl⟩ := link (C 2 * X * Rc m - derivative (Rc m)) (1 + (τ : ℂ) * Complex.I) hs
  have e1 : (1 : ℂ) + (τ : ℂ) * Complex.I - 1 = (τ : ℂ) * Complex.I := by ring
  rw [e1] at hl
  simp only [eval_bridge]
  rw [hl]
  have e2 : (1 : ℂ) + (τ : ℂ) * Complex.I = ((τ : ℂ) * Complex.I - 1) + 2 := by ring
  have him : ((τ : ℂ) * Complex.I - 1).im ≠ 0 := by simpa using hτ
  rw [e2, ← L_X_sq_mul, ← Rc, L_Rc _ _ him]
  have e3 : ∀ k : ℕ, (τ : ℂ) * Complex.I - 1 + 1 + (k : ℂ) = (τ : ℂ) * Complex.I + k := by
    intro k; ring
  simp only [e3]
  congr 3
  push_cast; ring
/-- Lower bound for the weighted integral with `τ = 2 n`. -/
lemma integral_lower (m : ℕ) (hm : 1 ≤ m) :
    (2 * ((m + 1 : ℕ) : ℝ)) ^ (2 * (m + 1)) * ((m + 1 : ℕ) : ℝ) ^ (m + 1 - 2) *
        Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ))) / 4 ≤
      ‖∫ u : ℝ in Ioi 0, (((Wop (R m)).eval u : ℝ) : ℂ) *
        ((u : ℂ) ^ (((2 * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * G u)‖ ^ 2 := by
  set N : ℝ := ((m + 1 : ℕ) : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast Nat.succ_pos m
  have hτ : 2 * N ≠ 0 := by positivity
  rw [integral_value m (2 * N) hτ]
  have e : (2 * N / 2 : ℝ) = N := by ring
  rw [e, norm_mul, norm_div]
  have hg := gamma_lb (m + 1) (by omega) N hN1
  have hp : (2 * N) ^ (m + 1) ≤ ‖∏ k ∈ Finset.range (m + 1), (((2 * N : ℝ) : ℂ) * Complex.I + k)‖ := by
    rw [norm_prod]
    calc (2 * N) ^ (m + 1) = ∏ _k ∈ Finset.range (m + 1), (2 * N) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ _ := by
          apply Finset.prod_le_prod
          · intro i _; positivity
          · intro i _
            have h := Complex.abs_im_le_norm (((2 * N : ℝ) : ℂ) * Complex.I + (i : ℂ))
            have him : (((2 * N : ℝ) : ℂ) * Complex.I + (i : ℂ)).im = 2 * N := by simp
            rw [him, abs_of_pos (by positivity)] at h
            exact h
  have hp2 : (2 * N) ^ (2 * (m + 1)) ≤
      ‖∏ k ∈ Finset.range (m + 1), (((2 * N : ℝ) : ℂ) * Complex.I + k)‖ ^ 2 := by
    rw [mul_comm 2 (m + 1), pow_mul]
    exact pow_le_pow_left₀ (by positivity) hp 2
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have hexp : 0 < Real.exp (-(Real.pi * N)) := Real.exp_pos _
  have hpos : 0 ≤ N ^ (m + 1 - 2) * Real.exp (-(Real.pi * N)) := by positivity
  calc (2 * N) ^ (2 * (m + 1)) * N ^ (m + 1 - 2) * Real.exp (-(Real.pi * N)) / 4
      = (2 * N) ^ (2 * (m + 1)) * ((N ^ (m + 1 - 2) * Real.exp (-(Real.pi * N))) / 4) := by ring
    _ ≤ ‖∏ k ∈ Finset.range (m + 1), (((2 * N : ℝ) : ℂ) * Complex.I + k)‖ ^ 2 *
        (‖Complex.Gamma ((((m + 1 : ℕ) : ℂ) - 1) / 2 + (N : ℂ) * Complex.I)‖ ^ 2 / 4) := by
        apply mul_le_mul hp2 _ (by positivity) (by positivity)
        apply div_le_div_of_nonneg_right hg (by norm_num)
    _ = _ := by ring

/-- Upper bound for the weighted integral, if the derivative is at most `B` on `(0, a]`. -/
lemma integral_upper (m : ℕ) (a B τ : ℝ) (ha : 0 < a)
    (hB : ∀ x : ℝ, 0 < x → x ≤ a → |iteratedDeriv (m + 1) f x| ≤ B) :
    ‖∫ u : ℝ in Ioi 0, (((Wop (R m)).eval u : ℝ) : ℂ) *
        ((u : ℂ) ^ ((τ : ℂ) * Complex.I) * G u)‖ ≤
      B * a + (3 * m + 2) * (3 ^ (m + 1) * ((m + 1).factorial : ℝ)) *
        (max 1 a⁻¹) ^ (3 * m + 1) * a⁻¹ := by
  set F : ℝ → ℂ := fun u => (((Wop (R m)).eval u : ℝ) : ℂ) *
        ((u : ℂ) ^ ((τ : ℂ) * Complex.I) * G u) with hF
  set c : ℝ := max 1 a⁻¹ with hc
  set K : ℝ := (3 * m + 2) * (3 ^ (m + 1) * ((m + 1).factorial : ℝ)) * c ^ (3 * m + 1) with hK
  have hc1 : 1 ≤ c := le_max_left _ _
  have hai : 0 < a⁻¹ := inv_pos.2 ha
  have hnorm : ∀ u : ℝ, 0 < u → ‖F u‖ = |(Wop (R m)).eval u| * Real.exp (-(u ^ 2)) := by
    intro u hu
    simp only [hF, G, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]
    simp [abs_of_pos (Real.exp_pos _)]
  -- integrability
  have hint : IntegrableOn F (Ioi 0) := integrable_F m τ
  have hsplit : Ioc (0 : ℝ) a⁻¹ ∪ Ioi a⁻¹ = Ioi 0 := Ioc_union_Ioi_eq_Ioi hai.le
  have h1 : IntegrableOn F (Ioc 0 a⁻¹) := hint.mono_set Ioc_subset_Ioi_self
  have h2 : IntegrableOn F (Ioi a⁻¹) := hint.mono_set (Ioi_subset_Ioi hai.le)
  rw [← hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2]
  have b1 : ‖∫ u in Ioc 0 a⁻¹, F u‖ ≤ K * a⁻¹ := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) a⁻¹) (f := F)
      (C := K) (by simp) (fun u hu => by
        rw [hnorm u hu.1]
        have h5 := eval_Wop_le m c u hc1 hu.1.le (hu.2.trans (le_max_right _ _))
        have h6 : Real.exp (-(u ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg u])
        calc |(Wop (R m)).eval u| * Real.exp (-(u ^ 2)) ≤ K * 1 :=
              mul_le_mul h5 h6 (Real.exp_pos _).le (by positivity)
          _ = K := mul_one K)
    simpa [Real.volume_real_Ioc_of_le hai.le] using this
  have b2 : ‖∫ u in Ioi a⁻¹, F u‖ ≤ B * a := by
    have hgi : IntegrableOn (fun u : ℝ => B * u ^ (-2 : ℝ)) (Ioi a⁻¹) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hai).const_mul B
    have hle : ∀ᵐ u ∂(volume.restrict (Ioi a⁻¹)), ‖F u‖ ≤ B * u ^ (-2 : ℝ) := by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun u hu => ?_)
      have hu0 : 0 < u := hai.trans hu
      rw [hnorm u hu0]
      have hx : u⁻¹ ≤ a := by
        rw [inv_le_comm₀ hu0 ha]; exact (le_of_lt hu)
      have h7 := hB u⁻¹ (inv_pos.2 hu0) hx
      rw [iter_f (m + 1) u⁻¹ (inv_pos.2 hu0), inv_inv] at h7
      simp only [R, eval_mul, eval_pow, eval_X] at h7
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos hu0 2)] at h7
      have e : u ^ (-2 : ℝ) = (u ^ 2)⁻¹ := by
        rw [Real.rpow_neg hu0.le]; norm_num
      rw [e]
      have hu2 : 0 < u ^ 2 := pow_pos hu0 2
      rw [← div_eq_mul_inv, le_div_iff₀ hu2]
      linarith
    have := norm_integral_le_of_norm_le hgi hle
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hai] at this
    have e : -a⁻¹ ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1) = a := by
      have : ((-2 : ℝ) + 1) = -1 := by norm_num
      rw [this, Real.rpow_neg_one, inv_inv]; ring
    rw [e] at this
    exact this
  calc ‖(∫ u in Ioc 0 a⁻¹, F u) + ∫ u in Ioi a⁻¹, F u‖
      ≤ ‖∫ u in Ioc 0 a⁻¹, F u‖ + ‖∫ u in Ioi a⁻¹, F u‖ := norm_add_le _ _
    _ ≤ K * a⁻¹ + B * a := add_le_add b1 b2
    _ = _ := by ring
lemma exp_pow_le (n : ℕ) : Real.exp 1 * (n : ℝ) ^ (n + 1) ≤ ((n : ℝ) + 1) ^ (n + 1) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set t : ℝ := ((n : ℝ) + 1)⁻¹ with ht
  have h1 : 1 - t ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t); linarith
  have h2 : (n : ℝ) = (1 - t) * ((n : ℝ) + 1) := by
    rw [ht]; field_simp; ring
  have h3 : (n : ℝ) ≤ Real.exp (-t) * ((n : ℝ) + 1) := by
    calc (n : ℝ) = (1 - t) * ((n : ℝ) + 1) := h2
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hpos.le
  have h4 : (n : ℝ) ^ (n + 1) ≤ (Real.exp (-t) * ((n : ℝ) + 1)) ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity) h3 _
  have h5 : Real.exp (-t) ^ (n + 1) = Real.exp (-1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [ht]; push_cast; field_simp
  rw [mul_pow, h5] at h4
  have h6 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp 1 * (n : ℝ) ^ (n + 1)
      ≤ Real.exp 1 * (Real.exp (-1) * ((n : ℝ) + 1) ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    _ = (Real.exp 1 * Real.exp (-1)) * ((n : ℝ) + 1) ^ (n + 1) := by ring
    _ = _ := by rw [h6, one_mul]

lemma fact_le (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) * Real.exp n ≤ Real.exp 1 * (n : ℝ) ^ (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h1 := exp_pow_le n
    have e1 : Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp n * Real.exp 1 := by
      rw [← Real.exp_add]; push_cast; ring_nf
    have e2 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [e1, e2]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc ((n : ℝ) + 1) * (n.factorial : ℝ) * (Real.exp n * Real.exp 1)
        = ((n : ℝ) + 1) * Real.exp 1 * ((n.factorial : ℝ) * Real.exp n) := by ring
      _ ≤ ((n : ℝ) + 1) * Real.exp 1 * (Real.exp 1 * (n : ℝ) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((n : ℝ) + 1) * Real.exp 1 * (Real.exp 1 * (n : ℝ) ^ (n + 1)) := rfl
      _ ≤ ((n : ℝ) + 1) * Real.exp 1 * ((n : ℝ) + 1) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Real.exp 1 * (((n + 1 : ℕ) : ℝ)) ^ (n + 1 + 1) := by push_cast; ring

lemma final_ineq (X Y LB : ℝ) (h1 : 4 * X ^ 2 ≤ LB) (h2 : Y ^ 2 < X ^ 2) : (X + Y) ^ 2 < LB := by
  nlinarith [sq_nonneg (X - Y)]

lemma numeric (a : ℝ) (ha : 0 < a) : ∃ n₀ : ℕ, ∀ m : ℕ, n₀ ≤ m → 1 ≤ m ∧
    (((m + 1).factorial : ℝ) ^ ((3 : ℝ) / 2) * a +
      (3 * m + 2) * (3 ^ (m + 1) * ((m + 1).factorial : ℝ)) *
        (max 1 a⁻¹) ^ (3 * m + 1) * a⁻¹) ^ 2 <
    (2 * ((m + 1 : ℕ) : ℝ)) ^ (2 * (m + 1)) * ((m + 1 : ℕ) : ℝ) ^ (m + 1 - 2) *
        Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ))) / 4 := by
  set c : ℝ := max 1 a⁻¹ with hc
  have hc1 : 1 ≤ c := le_max_left _ _
  have he3 : 0 < Real.exp 1 ^ 3 := by positivity
  -- E1
  have hE1 : ∃ n1 : ℕ, ∀ n : ℕ, n1 ≤ n → 16 * a ^ 2 * Real.exp 1 ^ 3 * (n : ℝ) ^ 5 ≤ 3 ^ n := by
    have ht := tendsto_pow_const_div_const_pow_of_one_lt 5 (by norm_num : (1 : ℝ) < 3)
    have hε : (0 : ℝ) < (16 * a ^ 2 * Real.exp 1 ^ 3)⁻¹ := by positivity
    obtain ⟨n1, h⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
    refine ⟨n1, fun n hn => ?_⟩
    have h' := h n hn
    have h3 : (0 : ℝ) < 3 ^ n := by positivity
    rw [div_lt_iff₀ h3] at h'
    have hq : (0 : ℝ) < 16 * a ^ 2 * Real.exp 1 ^ 3 := by positivity
    have := mul_lt_mul_of_pos_left h' hq
    rw [← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] at this
    exact this.le
  -- E2
  have hE2 : ∃ n2 : ℕ, ∀ n : ℕ, n2 ≤ n → 9 * (36 * c ^ 6) ^ n < a ^ 4 * (n.factorial : ℝ) := by
    have ht := FloorSemiring.tendsto_pow_div_factorial_atTop (36 * c ^ 6 : ℝ)
    have hε : (0 : ℝ) < a ^ 4 / 9 := by positivity
    obtain ⟨n2, h⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
    refine ⟨n2, fun n hn => ?_⟩
    have h' := h n hn
    have h3 : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    rw [div_lt_iff₀ h3] at h'
    linarith
  obtain ⟨n1, h1⟩ := hE1
  obtain ⟨n2, h2⟩ := hE2
  refine ⟨max (max n1 n2) 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmn1 : n1 ≤ m + 1 := by
    have := le_trans (le_trans (le_max_left n1 n2) (le_max_left _ 1)) hm; omega
  have hmn2 : n2 ≤ m + 1 := by
    have := le_trans (le_trans (le_max_right n1 n2) (le_max_left _ 1)) hm; omega
  refine ⟨hm1, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have E1 := h1 (k + 1 + 1) hmn1
  have E2 := h2 (k + 1 + 1) hmn2
  set N : ℝ := ((k + 1 + 1 : ℕ) : ℝ) with hN
  set Fa : ℝ := ((k + 1 + 1).factorial : ℝ) with hFa
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Nat.succ_pos _
  have hN0 : 0 < N := by linarith
  have hFa0 : 0 < Fa := by rw [hFa]; positivity
  have hexpN : 0 < Real.exp N := Real.exp_pos _
  apply final_ineq
  · -- (i)
    have hX : (Fa ^ ((3 : ℝ) / 2) * a) ^ 2 = Fa ^ 3 * a ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (Fa ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hFa0.le]
      norm_num
    rw [hX]
    have hS := fact_le (k + 1 + 1) (by omega)
    rw [← hN, ← hFa] at hS
    have hS3 : Fa ^ 3 * Real.exp N ^ 3 ≤ Real.exp 1 ^ 3 * N ^ (3 * k + 9) := by
      have := pow_le_pow_left₀ (by positivity) hS 3
      calc Fa ^ 3 * Real.exp N ^ 3 = (Fa * Real.exp N) ^ 3 := by ring
        _ ≤ (Real.exp 1 * N ^ (k + 1 + 1 + 1)) ^ 3 := this
        _ = _ := by ring
    have hP : (3 : ℝ) ^ (k + 1 + 1) ≤
        4 ^ (k + 1 + 1) * (Real.exp (-(Real.pi * N)) * Real.exp N ^ 3) := by
      have e1 : Real.exp (-(Real.pi * N)) * Real.exp N ^ 3 = Real.exp (3 - Real.pi) ^ (k + 1 + 1) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, hN]
        congr 1; push_cast; ring
      rw [e1, ← mul_pow]
      apply pow_le_pow_left₀ (by norm_num)
      have := Real.add_one_le_exp (3 - Real.pi)
      have hpi := Real.pi_lt_d2
      norm_num at hpi
      linarith
    have e2 : k + 1 + 1 - 2 = k := by omega
    rw [e2]
    have hNk : 0 < N ^ (3 * k + 4) := by positivity
    have key : 4 * (Fa ^ 3 * a ^ 2) * Real.exp N ^ 3 ≤
        (2 * N) ^ (2 * (k + 1 + 1)) * N ^ k * Real.exp (-(Real.pi * N)) / 4 * Real.exp N ^ 3 := by
      calc 4 * (Fa ^ 3 * a ^ 2) * Real.exp N ^ 3
          = 4 * a ^ 2 * (Fa ^ 3 * Real.exp N ^ 3) := by ring
        _ ≤ 4 * a ^ 2 * (Real.exp 1 ^ 3 * N ^ (3 * k + 9)) :=
            mul_le_mul_of_nonneg_left hS3 (by positivity)
        _ = (16 * a ^ 2 * Real.exp 1 ^ 3 * N ^ 5) * N ^ (3 * k + 4) / 4 := by ring
        _ ≤ 3 ^ (k + 1 + 1) * N ^ (3 * k + 4) / 4 := by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_right E1 hNk.le
        _ ≤ (4 ^ (k + 1 + 1) * (Real.exp (-(Real.pi * N)) * Real.exp N ^ 3)) * N ^ (3 * k + 4) / 4 := by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_right hP hNk.le
        _ = _ := by
            have : (2 * N) ^ (2 * (k + 1 + 1)) = 4 ^ (k + 1 + 1) * N ^ (2 * k + 4) := by
              rw [mul_pow, pow_mul]; norm_num; ring
            rw [this]; ring
    exact le_of_mul_le_mul_right key (by positivity)
  · -- (ii)
    have hX : (Fa ^ ((3 : ℝ) / 2) * a) ^ 2 = Fa ^ 3 * a ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (Fa ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hFa0.le]
      norm_num
    rw [hX]
    have hK : (3 * ((k + 1 : ℕ) : ℝ) + 2) * (3 ^ (k + 1 + 1) * Fa) * c ^ (3 * (k + 1) + 1) ≤
        3 * N * (3 ^ (k + 1 + 1) * Fa) * c ^ (3 * (k + 1 + 1)) := by
      have ha1 : (3 * ((k + 1 : ℕ) : ℝ) + 2) ≤ 3 * N := by rw [hN]; push_cast; linarith
      have ha2 : c ^ (3 * (k + 1) + 1) ≤ c ^ (3 * (k + 1 + 1)) :=
        pow_le_pow_right₀ hc1 (by omega)
      apply mul_le_mul _ ha2 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right ha1 (by positivity)
    have hN2 : N ^ 2 ≤ 4 ^ (k + 1 + 1) := by
      have : N ≤ 2 ^ (k + 1 + 1) := by
        rw [hN]; exact_mod_cast (Nat.lt_two_pow_self (n := k + 1 + 1)).le
      calc N ^ 2 ≤ (2 ^ (k + 1 + 1)) ^ 2 := pow_le_pow_left₀ hN0.le this 2
        _ = _ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hK0 : 0 ≤ (3 * ((k + 1 : ℕ) : ℝ) + 2) * (3 ^ (k + 1 + 1) * Fa) * c ^ (3 * (k + 1) + 1) := by
      positivity
    have hai : 0 < a⁻¹ := inv_pos.2 ha
    have hc0 : 0 < c := by linarith
    calc ((3 * ((k + 1 : ℕ) : ℝ) + 2) * (3 ^ (k + 1 + 1) * Fa) * c ^ (3 * (k + 1) + 1) * a⁻¹) ^ 2
        = ((3 * ((k + 1 : ℕ) : ℝ) + 2) * (3 ^ (k + 1 + 1) * Fa) * c ^ (3 * (k + 1) + 1)) ^ 2
            * (a⁻¹) ^ 2 := by ring
      _ ≤ (3 * N * (3 ^ (k + 1 + 1) * Fa) * c ^ (3 * (k + 1 + 1))) ^ 2 * (a⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK0 hK 2) (by positivity)
      _ = N ^ 2 * (9 * (9 * c ^ 6) ^ (k + 1 + 1) * Fa ^ 2 * (a⁻¹) ^ 2) := by
          have h9 : ((3 : ℝ) ^ (k + 1 + 1)) ^ 2 = 9 ^ (k + 1 + 1) := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have hc6 : (c ^ (3 * (k + 1 + 1))) ^ 2 = (c ^ 6) ^ (k + 1 + 1) := by
            rw [← pow_mul, ← pow_mul]; congr 1; ring
          rw [mul_pow 9 (c ^ 6), ← h9, ← hc6]; ring
      _ ≤ 4 ^ (k + 1 + 1) * (9 * (9 * c ^ 6) ^ (k + 1 + 1) * Fa ^ 2 * (a⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_right hN2 (by positivity)
      _ = (9 * (36 * c ^ 6) ^ (k + 1 + 1)) * (Fa ^ 2 * (a⁻¹) ^ 2) := by
          rw [show (36 : ℝ) * c ^ 6 = 4 * (9 * c ^ 6) by ring, mul_pow 4]; ring
      _ < (a ^ 4 * Fa) * (Fa ^ 2 * (a⁻¹) ^ 2) :=
          mul_lt_mul_of_pos_right E2 (by positivity)
      _ = Fa ^ 3 * a ^ 2 := by field_simp

theorem key_theorem : ∀ a : ℝ, 0 < a → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
    ∃ x : ℝ, 0 < x ∧ x ≤ a ∧ ((n.factorial : ℝ)) ^ ((3 : ℝ) / 2) ≤ |iteratedDeriv n f x| := by
  intro a ha
  obtain ⟨n₀, h⟩ := numeric a ha
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hm1, hlt⟩ := h m (by omega)
  by_contra hcon
  push Not at hcon
  have hB : ∀ x : ℝ, 0 < x → x ≤ a →
      |iteratedDeriv (m + 1) f x| ≤ ((m + 1).factorial : ℝ) ^ ((3 : ℝ) / 2) :=
    fun x hx hxa => (hcon x hx hxa).le
  have hup := integral_upper m a _ (2 * ((m + 1 : ℕ) : ℝ)) ha hB
  have hlo := integral_lower m hm1
  have hnn : 0 ≤ ‖∫ u : ℝ in Ioi 0, (((Wop (R m)).eval u : ℝ) : ℂ) *
        ((u : ℂ) ^ (((2 * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * G u)‖ := norm_nonneg _
  have hsq := pow_le_pow_left₀ hnn hup 2
  linarith

end OMA.P_mo_387237_c2

theorem OMA.solution : type_of% @OMA.S_mo_387237_c2.main := OMA.P_mo_387237_c2.key_theorem
