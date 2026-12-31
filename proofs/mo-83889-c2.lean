import OMAStatements.S_mo_83889_c2

namespace OMA.P_mo_83889_c2

open Polynomial MeasureTheory

/-- Complex Hermite polynomials in two commuting letters, by recursion. -/
noncomputable def h {R : Type*} [CommRing R] (a b : R) : ℕ → ℕ → R
  | 0, m => a ^ m
  | n + 1, m => b * h a b n m - (m : R) * h a b n (m - 1)

theorem h_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b : R) (n m : ℕ) :
    f (h a b n m) = h (f a) (f b) n m := by
  induction n generalizing m with
  | zero => simp [h]
  | succ n ih => simp [h, ih]

theorem h_sum {R : Type*} [CommRing R] (a b : R) (n m : ℕ) :
    h a b n m = ∑ k ∈ Finset.range (n + 1),
      (-1) ^ k * (k.factorial : R) * (m.choose k : R) * (n.choose k : R) *
        a ^ (m - k) * b ^ (n - k) := by
  induction n generalizing m with
  | zero => simp [h]
  | succ n ih =>
    rw [h, ih, ih, Finset.sum_range_succ' _ (n + 1)]
    have e1 : ∀ k ∈ Finset.range (n + 1),
        (-1) ^ (k + 1) * ((k + 1).factorial : R) * (m.choose (k + 1) : R) *
          ((n + 1).choose (k + 1) : R) * a ^ (m - (k + 1)) * b ^ (n + 1 - (k + 1)) =
        (-1) ^ (k + 1) * ((k + 1).factorial : R) * (m.choose (k + 1) : R) *
          (n.choose (k + 1) : R) * a ^ (m - (k + 1)) * b ^ (n - k) -
        (m : R) * ((-1) ^ k * (k.factorial : R) * ((m - 1).choose k : R) * (n.choose k : R) *
          a ^ (m - 1 - k) * b ^ (n - k)) := by
      intro k _
      have e2 : ((k : R) + 1) * (m.choose (k + 1) : R) = (m : R) * ((m - 1).choose k : R) := by
        cases m with
        | zero => simp
        | succ m =>
          have := Nat.add_one_mul_choose_eq m k
          have h2 : (((m + 1) * m.choose k : ℕ) : R) = (((m + 1).choose (k + 1) * (k + 1) : ℕ) : R) := by
            rw [this]
          push_cast at h2
          simp only [Nat.add_sub_cancel]
          push_cast
          rw [h2]; ring
      have e3 : m - (k + 1) = m - 1 - k := by omega
      have e4 : n + 1 - (k + 1) = n - k := by omega
      rw [Nat.choose_succ_succ, Nat.factorial_succ, e3, e4]
      push_cast
      linear_combination (-1) ^ (k + 1) * (k.factorial : R) * (n.choose k : R) *
        a ^ (m - 1 - k) * b ^ (n - k) * e2
    rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have e5 : b * ∑ k ∈ Finset.range (n + 1),
        (-1) ^ k * (k.factorial : R) * (m.choose k : R) * (n.choose k : R) *
          a ^ (m - k) * b ^ (n - k) =
        ∑ k ∈ Finset.range (n + 1), (-1) ^ (k + 1) * ((k + 1).factorial : R) *
          (m.choose (k + 1) : R) * (n.choose (k + 1) : R) * a ^ (m - (k + 1)) * b ^ (n - k) +
          a ^ m * b ^ (n + 1) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ _ n]
      simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero, mul_add,
        Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        have : n - k = (n - (k + 1)) + 1 := by have := Finset.mem_range.1 hk; omega
        rw [this]; ring
      · simp; ring
    rw [e5]
    simp
    ring

/-- The diagonal is the Laguerre polynomial. -/
theorem h_diag (a b : ℂ) (n : ℕ) (y : ℝ) (hy : a * b = (y : ℂ)) :
    h a b n n = (-1) ^ n * (n.factorial : ℂ) * (OMA.S_mo_83889_c2.L n y : ℂ) := by
  rw [h_sum, OMA.S_mo_83889_c2.L, ← Finset.sum_range_reflect]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by have := Finset.mem_range.1 hk; omega
  have e2 : n - (n - k) = k := by omega
  rw [e2, Nat.choose_symm hk', ← hy]
  have e3 : ((n.choose k : ℂ)) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  have e4 : (-1 : ℂ) ^ n * (-1) ^ k = (-1) ^ (n - k) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk'
    rw [Nat.add_sub_cancel_left, pow_add]
    have : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    linear_combination (-1 : ℂ) ^ d * this
  have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [← e3, ← e4]
  field_simp
  ring

noncomputable def A (β : ℝ) : ℂ[X] := C (β : ℂ) - C Complex.I * X
noncomputable def B (β : ℝ) : ℂ[X] := C (β : ℂ) + C Complex.I * X

theorem h_deriv (β : ℝ) (n m : ℕ) :
    derivative (h (A β) (B β) n m) =
      C Complex.I * ((n : ℂ[X]) * h (A β) (B β) (n - 1) m - (m : ℂ[X]) * h (A β) (B β) n (m - 1)) := by
  have dA : derivative (A β) = - C Complex.I := by simp [A]
  have dB : derivative (B β) = C Complex.I := by simp [B]
  induction n generalizing m with
  | zero =>
    simp only [h, derivative_pow, dA]
    simp
    ring
  | succ n ih =>
    have key : (n : ℂ[X]) * h (A β) (B β) n m = (n : ℂ[X]) * (B β * h (A β) (B β) (n - 1) m -
        (m : ℂ[X]) * h (A β) (B β) (n - 1) (m - 1)) := by
      cases n with
      | zero => simp
      | succ n => simp [h]
    simp only [h, derivative_sub, derivative_mul, dB, ih, derivative_natCast, Nat.add_sub_cancel]
    push_cast
    linear_combination (-C Complex.I) * key

noncomputable def E (α : ℝ) (x : ℝ) : ℂ := Complex.exp (-(x : ℂ) ^ 2 / 2 + Complex.I * x * α)

noncomputable def J (α : ℝ) (p : ℂ[X]) : ℂ := ∫ x : ℝ, p.eval (x : ℂ) * E α x

theorem E_cont (α : ℝ) : Continuous (E α) := by unfold E; fun_prop

theorem E_norm (α x : ℝ) : ‖E α x‖ = Real.exp (-(1 / 2) * x ^ 2) := by
  rw [E, Complex.norm_exp]
  congr 1
  have : -(x : ℂ) ^ 2 / 2 + Complex.I * x * α = ((-(1 / 2) * x ^ 2 : ℝ) : ℂ) + ((x * α : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  simp

theorem int_poly (α : ℝ) (p : ℂ[X]) : Integrable (fun x : ℝ => p.eval (x : ℂ) * E α x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add, add_mul]
    exact hp.add hq
  | monomial k c =>
    have h1 : Integrable (fun x : ℝ => x ^ k * Real.exp (-(1 / 2) * x ^ 2)) := by
      have := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (k : ℝ))
        (by have : (0 : ℝ) ≤ k := k.cast_nonneg
            linarith)
      simpa [Real.rpow_natCast] using this
    have h2 : Integrable (fun x : ℝ => (x : ℂ) ^ k * E α x) := by
      refine h1.mono (by have := E_cont α; fun_prop) (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, norm_mul, E_norm, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
      simp
    simpa [mul_assoc] using h2.const_mul c

theorem J_add (α : ℝ) (p q : ℂ[X]) : J α (p + q) = J α p + J α q := by
  simp only [J, eval_add, add_mul]
  exact integral_add (int_poly α p) (int_poly α q)

theorem J_C (α : ℝ) (c : ℂ) (p : ℂ[X]) : J α (C c * p) = c * J α p := by
  simp only [J, eval_mul, eval_C, mul_assoc]
  exact integral_const_mul _ _

theorem J_sub (α : ℝ) (p q : ℂ[X]) : J α (p - q) = J α p - J α q := by
  have : p - q = p + C (-1) * q := by simp; ring
  rw [this, J_add, J_C]; ring

theorem J_nat (α : ℝ) (k : ℕ) (p : ℂ[X]) : J α ((k : ℂ[X]) * p) = k * J α p := by
  rw [← J_C]; simp

theorem J_X (α : ℝ) (p : ℂ[X]) :
    J α (X * p) = J α (derivative p) + Complex.I * α * J α p := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => p.eval (x : ℂ) * E α x)
      ((derivative p + C (Complex.I * α) * p - X * p).eval (x : ℂ) * E α x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => p.eval (x : ℂ)) ((derivative p).eval (x : ℂ)) x :=
      (p.hasDerivAt (x : ℂ)).comp_ofReal
    have h2 : HasDerivAt (fun z : ℂ => -z ^ 2 / 2 + Complex.I * z * α)
        (-(x : ℂ) + Complex.I * α) (x : ℂ) := by
      have := (((hasDerivAt_id (x : ℂ)).pow 2).neg.div_const 2).add
        (((hasDerivAt_id (x : ℂ)).const_mul Complex.I).mul_const (α : ℂ))
      convert! this using 1
      simp
      ring
    have h3 : HasDerivAt (E α) (E α x * (-(x : ℂ) + Complex.I * α)) x := h2.cexp.comp_ofReal
    convert! h1.mul h3 using 1
    simp
    ring
  have := integral_eq_zero_of_hasDerivAt_of_integrable hd (int_poly α _) (int_poly α p)
  change J α _ = 0 at this
  rw [J_sub, J_add, J_C] at this
  linear_combination -this

theorem J_one (α : ℝ) : J α 1 = ((Real.sqrt (2 * Real.pi) * Real.exp (-α ^ 2 / 2) : ℝ) : ℂ) := by
  have := fourierIntegral_gaussian (b := 1 / 2) (by norm_num) (α : ℂ)
  have h1 : J α 1 = ∫ x : ℝ, Complex.exp (Complex.I * α * x) * Complex.exp (-(1 / 2) * (x : ℂ) ^ 2) := by
    unfold J E
    congr 1
    ext x
    rw [← Complex.exp_add]
    simp
    ring_nf
  rw [h1, this]
  push_cast
  congr 1
  · rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    congr 1
    ring
  · congr 1
    ring

/-- Real probabilists' Hermite polynomials as complex numbers. -/
noncomputable def He (n : ℕ) (t : ℝ) : ℂ := ((aeval t (hermite n) : ℝ) : ℂ)

theorem hermite_deriv (n : ℕ) : derivative (hermite n) = (n : ℤ[X]) * hermite (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : (n : ℤ[X]) * hermite n = (n : ℤ[X]) * (X * hermite (n - 1) - derivative (hermite (n - 1))) := by
      cases n with
      | zero => simp
      | succ n => rw [hermite_succ, Nat.add_sub_cancel]
    rw [hermite_succ, derivative_sub, derivative_mul, ih, derivative_mul]
    simp only [derivative_X, derivative_natCast, Nat.add_sub_cancel]
    push_cast
    linear_combination -this

theorem He_succ (n : ℕ) (t : ℝ) : He (n + 1) t = t * He n t - n * He (n - 1) t := by
  unfold He
  rw [hermite_succ, hermite_deriv]
  simp

theorem He_zero (t : ℝ) : He 0 t = 1 := by simp [He]

theorem J_A (α β : ℝ) (p : ℂ[X]) :
    J α (A β * p) = ((α + β : ℝ) : ℂ) * J α p - Complex.I * J α (derivative p) := by
  have : A β * p = C (β : ℂ) * p - C Complex.I * (X * p) := by unfold A; ring
  rw [this, J_sub, J_C, J_C, J_X]
  push_cast
  linear_combination (-α * J α p) * Complex.I_mul_I

theorem J_B (α β : ℝ) (p : ℂ[X]) :
    J α (B β * p) = -((α - β : ℝ) : ℂ) * J α p + Complex.I * J α (derivative p) := by
  have : B β * p = C (β : ℂ) * p + C Complex.I * (X * p) := by unfold B; ring
  rw [this, J_add, J_C, J_C, J_X]
  push_cast
  linear_combination (α * J α p) * Complex.I_mul_I

theorem J_h_zero (α β : ℝ) (m : ℕ) :
    J α (h (A β) (B β) 0 m) = He m (α + β) * J α 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp [h, He_zero]
    | succ m =>
      have e : h (A β) (B β) 0 (m + 1) = A β * h (A β) (B β) 0 m := by simp [h, pow_succ']
      rw [e, J_A, h_deriv, J_C, J_sub, J_nat, J_nat, ih m (by omega), ih (m - 1) (by omega), He_succ]
      push_cast
      linear_combination (m * He (m - 1) (α + β) * J α 1) * Complex.I_mul_I

theorem J_h (α β : ℝ) (n m : ℕ) :
    J α (h (A β) (B β) n m) = (-1) ^ n * He m (α + β) * He n (α - β) * J α 1 := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    cases n with
    | zero => simp [J_h_zero, He_zero]
    | succ n =>
      have key : (n : ℂ) * J α (h (A β) (B β) (n - 1) m) =
          -(n * ((-1) ^ n * He m (α + β) * He (n - 1) (α - β) * J α 1)) := by
        cases n with
        | zero => simp
        | succ n =>
          rw [Nat.add_sub_cancel, ih n (by omega)]
          ring
      rw [h, J_sub, J_B, h_deriv, J_C, J_sub, J_nat, J_nat, ih n (by omega) m, He_succ]
      linear_combination -key + ((n : ℂ) * J α (h (A β) (B β) (n - 1) m) -
        m * J α (h (A β) (B β) n (m - 1))) * Complex.I_mul_I

end OMA.P_mo_83889_c2

open OMA.P_mo_83889_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_83889_c2.main := by
  intro n α β
  have h1 := J_h α β n n
  have h2 : J α (h (A β) (B β) n n) = (-1) ^ n * (n.factorial : ℂ) *
      ∫ x : ℝ, (OMA.S_mo_83889_c2.L n (x ^ 2 + β ^ 2) : ℂ) *
        Complex.exp (-(x : ℂ) ^ 2 / 2 + Complex.I * x * α) := by
    rw [J, ← MeasureTheory.integral_const_mul]
    congr 1
    ext x
    have h3 := h_map (Polynomial.evalRingHom (x : ℂ)) (A β) (B β) n n
    rw [Polynomial.coe_evalRingHom] at h3
    rw [h3, h_diag _ _ n (x ^ 2 + β ^ 2), E]
    · ring
    · simp [A, B]
      linear_combination (-(x : ℂ) ^ 2) * Complex.I_mul_I
  rw [h2, J_one] at h1
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hs : ((-1 : ℂ)) ^ n ≠ 0 := by simp
  have h4 : (n.factorial : ℂ) * ∫ x : ℝ, (OMA.S_mo_83889_c2.L n (x ^ 2 + β ^ 2) : ℂ) *
        Complex.exp (-(x : ℂ) ^ 2 / 2 + Complex.I * x * α) =
      He n (α + β) * He n (α - β) *
        ((Real.sqrt (2 * Real.pi) * Real.exp (-α ^ 2 / 2) : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hs
    linear_combination h1
  apply mul_left_cancel₀ hf
  rw [h4]
  unfold He
  push_cast
  field_simp
