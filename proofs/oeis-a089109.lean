import OMAStatements.S_oeis_a089109
open PowerSeries

-- Problem: A089109: Convoluted convolved Fibonacci numbers G_5^(r).
-- Upstream: formal-conjectures statements/oeis-a089109.lean:0 (declaration OMA.S_oeis_a089109.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- The inverse relation directly recurs on the coefficients of each power.
-- Expansion X ↦ X^d shows that the divisor sum depends only on d = 1, 2.

open OMA.S_oeis_a089109 in
theorem OMA.solution : type_of% @OMA.S_oeis_a089109.main := by
  have inv : f 1 * (1-X-X^2) = 1 := by
    simp only [f, pow_one]
    exact PowerSeries.inv_mul_cancel _ (by simp)
  have terms (m : ℕ) :
      coeff 0 (f 1 ^ m) = 1 ∧ coeff 1 (f 1 ^ m) = m ∧
      coeff 2 (f 1 ^ m) = (m : ℚ)*(m+3)/2 ∧
      coeff 3 (f 1 ^ m) = (m : ℚ)*(m+1)*(m+8)/6 ∧
      coeff 4 (f 1 ^ m) = (m : ℚ)*(m+1)*(m^2+17*m+42)/24 := by
    induction m with
    | zero => norm_num [coeff_one]
    | succ m ih =>
      have step : f 1 ^ (m+1) * (1-X-X^2) = f 1 ^ m := by
        rw [pow_succ, mul_assoc, inv, mul_one]
      obtain ⟨h0,h1,h2,h3,h4⟩ := ih
      have e0 := congrArg (coeff 0) step
      have e1 := congrArg (coeff 1) step
      have e2 := congrArg (coeff 2) step
      have e3 := congrArg (coeff 3) step
      have e4 := congrArg (coeff 4) step
      simp only [sq, mul_sub, mul_one, ← mul_assoc, map_sub, coeff_succ_mul_X,
        coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, mul_zero,
        sub_zero] at e0 e1 e2 e3 e4
      simp only [← coeff_zero_eq_constantCoeff_apply] at e0 e1 e2
      push_cast
      refine ⟨e0.trans h0, ?_, ?_, ?_, ?_⟩
      · linear_combination e1 + h1 + e0 + h0
      · linear_combination e2 + h2 + e1 + h1 + 2*(e0+h0)
      · linear_combination e3 + h3 + e2 + h2 + 2*(e1+h1) + 3*(e0+h0)
      · linear_combination e4 + h4 + e3 + h3 + 2*(e2+h2) + 3*(e1+h1) + 5*(e0+h0)
  have scale (d m : ℕ) (hd : d ≠ 0) :
      coeff 4 (f d ^ m) = if d ∣ 4 then coeff (4/d) (f 1 ^ m) else 0 := by
    have e : f d = expand d hd (f 1) := by
      rw [f]
      apply (inv_eq_iff_mul_eq_one (by simp [hd])).mpr
      simpa only [map_mul, map_sub, map_pow, map_one, expand_X] using
        congrArg (expand d hd) inv
    rw [e, ← map_pow, coeff_expand]
  have mu4 : ArithmeticFunction.moebius 4 = 0 := by
    apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
    intro h
    simpa [Nat.isUnit_iff] using h 2 ⟨1, by norm_num⟩
  have hclosed : ∀ n : ℕ, 1 ≤ n →
      a n = (66 - 18 * (-1) ^ n + (115 - 3 * (-1) ^ n) * (n : ℚ) + 36 * (n : ℚ) ^ 2 +
        2 * (n : ℚ) ^ 3) / 48 := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have cut : ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius d : ℚ) * coeff 4 (f d ^ (n / d)) =
        coeff 4 (f 1 ^ n) - if 2 ∣ n then coeff 2 (f 1 ^ (n/2)) else 0 := by
      calc
        _ = ∑ d ∈ n.divisors, ((if d = 1 then coeff 4 (f 1 ^ n) else 0) -
              if d = 2 then coeff 2 (f 1 ^ (n/2)) else 0) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd0 := (Nat.pos_of_mem_divisors hd).ne'
          by_cases h : d ∣ 4
          · have := Nat.le_of_dvd (by decide : 0 < 4) h
            have : d = 1 ∨ d = 2 ∨ d = 4 := by
              interval_cases d <;> norm_num at *
            rcases this with rfl | rfl | rfl <;> norm_num [ArithmeticFunction.moebius_apply_prime Nat.prime_two,
              ArithmeticFunction.moebius_apply_one, scale 2 _ (by decide), mu4]
          · simp [scale d _ hd0, h, show d ≠ 1 by rintro rfl; norm_num at h,
              show d ≠ 2 by rintro rfl; norm_num at h]
        _ = _ := by simp [Finset.sum_sub_distrib, Nat.mem_divisors, hn0]
    rw [a, W, mul_assoc, coeff_C_mul, coeff_succ_X_mul, map_sum]
    simp only [coeff_C_mul, cut, (terms n).2.2.2.2, (terms (n/2)).2.2.1]
    rcases Nat.even_or_odd n with he | ho
    · rw [if_pos he.two_dvd, he.neg_one_pow, Nat.cast_div he.two_dvd (by norm_num)]
      field_simp
      ring
    · rw [if_neg (show ¬2 ∣ n from fun h => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h)), ho.neg_one_pow]
      field_simp
      ring
  refine ⟨hclosed, ?_⟩
  have h0 : a 0 = 0 := by simp [a, W]
  rw [show ((X-1)^4 * (X+1)^2 : PowerSeries ℚ) =
    1-2*X-X^2+4*X^3-X^4-2*X^5+X^6 by ring]
  ext (_|_|_|_|_|_|_|m) <;>
    simp (disch := omega) [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X,
      ← map_ofNat (C : ℚ →+* _), h0, hclosed] <;> ring
