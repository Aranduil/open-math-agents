import OMAStatements.S_oeis_a167230

open OMA.S_oeis_a167230 Finset

private def dw (z : ℝ) (r c : Bool) : ℝ := if c = true → r = true then if r ≠ c then z else 1 else 0

theorem OMA.solution : type_of% @OMA.S_oeis_a167230.main := by
  refine ⟨fun w r c hr hc => ?_, fun w r c => ?_⟩
  · have dig (a b : ℕ) : (a % 2).choose (b % 2) = if b % 2 = 1 → a % 2 = 1 then 1 else 0 := by
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb]
    rw [show r.choose c % 2 = _ from Choose.lucas_theorem_nat (p := 2) hr hc, ← Fin.prod_univ_eq_prod_range]
    simp_rw [dig]; rw [Fintype.prod_ite_zero]
    simp only [S, contained, bits, decide_eq_true_eq, prod_const_one]; split <;> simp_all
  · have pw (z : ℝ) (a b : Bits w) : ∏ i, dw z (a i) (b i) = if contained a b then z ^ diff a b else 0 := by
      unfold dw; rw [Fintype.prod_ite_zero]; simp only [prod_ite, prod_const, one_pow, mul_one, diff]
      by_cases h : contained a b
      · rw [if_pos h, if_pos (show ∀ i, b i = true → a i = true from h)]
      · rw [if_neg h, if_neg (show ¬ ∀ i, b i = true → a i = true from h)]
    have pE : ∀ (m : ℕ) (a b : Bits w), (S w ^ m) a b = if contained a b then (m : ℝ) ^ diff a b else 0 := fun m a b => by
      rw [← pw]; induction m generalizing a b with
      | zero =>
        have hz (x y : Bool) : dw 0 x y = if x = y then 1 else 0 := by cases x <;> cases y <;> simp [dw]
        simp only [pow_zero, Matrix.one_apply, Nat.cast_zero, hz, Fintype.prod_ite_zero, prod_const_one, funext_iff]
      | succ m ih =>
        have hS (x y : Bits w) : S w x y = ∏ i, dw 1 (x i) (y i) := by simp [pw, S]
        rw [pow_succ, Matrix.mul_apply]; simp_rw [ih, hS, ← prod_mul_distrib]
        rw [← Fintype.prod_sum fun (i : Fin w) (x : Bool) => dw m (a i) x * dw 1 x (b i)]
        exact prod_congr rfl fun i _ => by cases a i <;> cases b i <;> simp [dw, add_comm]
    have mom : ∀ d : ℕ, HasSum (fun k : ℕ => (k : ℝ) ^ d / k.factorial) (Real.exp 1 * (d.bell : ℝ)) := fun d => by
      induction d using Nat.strong_induction_on with
      | h d ih =>
        cases d with
        | zero => simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
        | succ d =>
          rw [← hasSum_nat_add_iff' 1]
          simp only [sum_range_one, Nat.cast_zero, zero_pow (Nat.succ_ne_zero d), zero_div, sub_zero]
          convert hasSum_sum (s := range (d + 1)) fun i _ => (ih (d - i) (by omega)).mul_right (d.choose i : ℝ) using 1 <;> try rfl
          · funext k; simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
            rw [mul_comm ((k : ℝ) + 1) k.factorial, mul_div_mul_right _ _ (by positivity), add_comm (k : ℝ) 1, add_pow, sum_div]
            simp [div_mul_eq_mul_div₀]
          · rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]; push_cast; simp [mul_sum, mul_left_comm, mul_comm, mul_assoc]
    have entry : (∑' m : ℕ, (m.factorial : ℝ)⁻¹ * (S w ^ m) r c) = NormedSpace.exp (S w) r c := by
      open scoped Matrix.Norms.Operator in
        exact (Pi.hasSum.mp (Pi.hasSum.mp (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (S w)) r) c).tsum_eq
    rw [← entry]
    by_cases h : contained r c
    · simp [pE, h, ← div_eq_inv_mul, (mom _).tsum_eq, Real.exp_neg]
    · simp [pE, h]
