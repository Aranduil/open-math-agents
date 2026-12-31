import OMAStatements.S_oeis_a246778

-- Proof idea: with P = prime(n) < Q = prime(n+1) and n >= 1, raising to the power n+1 gives
-- Q^(1/(n+1)) < P^(1/n) iff Q < P^(1+1/n). Equality Q = P^(1+1/n) is impossible (it would give
-- Q^n = P^(n+1), so P | Q), hence Q < P^(1+1/n) iff Q <= floor(P^(1+1/n)), and
-- a(n) - A001223(n) = floor(P^(1+1/n)) - Q. Strict decrease on n >= 1 follows from the steps.

open OMA.S_oeis_a246778 in
theorem OMA.solution : type_of% @OMA.S_oeis_a246778.main := by
  have hstep : ∀ n : ℕ, 1 ≤ n →
      ((prime (n + 1) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) < (prime n : ℝ) ^ (1 / (n : ℝ)) ↔
        0 ≤ a n - gap n) := by
    intro n hn
    set P := prime n
    set Q := prime (n + 1)
    have hPp : P.Prime := Nat.prime_nth_prime (n - 1)
    have hQp : Q.Prime := Nat.prime_nth_prime n
    have hPQ : P < Q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hz : (0 : ℝ) < n + 1 := by linarith
    have hP0 : (0 : ℝ) < P := Nat.cast_pos.mpr hPp.pos
    have hQ0 : (0 : ℝ) < Q := Nat.cast_pos.mpr hQp.pos
    have hne : (Q : ℝ) ≠ (P : ℝ) ^ (1 + 1 / (n : ℝ)) := by
      intro h
      have h2 : (Q : ℝ) ^ n = (P : ℝ) ^ (n + 1) := by
        rw [h, ← Real.rpow_natCast, ← Real.rpow_mul hP0.le,
          add_mul, one_mul, one_div_mul_cancel hn0.ne', ← Nat.cast_add_one, Real.rpow_natCast]
      have h3 : Q ^ n = P ^ (n + 1) := by exact_mod_cast h2
      exact hPQ.ne ((Nat.prime_dvd_prime_iff_eq hPp hQp).1
        (hPp.dvd_of_dvd_pow (h3 ▸ dvd_pow_self P n.succ_ne_zero)))
    rw [show a n - gap n = ⌊(P : ℝ) ^ (1 + 1 / (n : ℝ))⌋ - Q by unfold a gap; ring,
      sub_nonneg, Int.le_floor, Nat.cast_add_one,
      ← Real.rpow_lt_rpow_iff (Real.rpow_nonneg hQ0.le _) (Real.rpow_nonneg hP0.le _) hz,
      ← Real.rpow_mul hQ0.le, one_div_mul_cancel hz.ne', Real.rpow_one,
      ← Real.rpow_mul hP0.le, mul_add, one_div_mul_cancel hn0.ne', mul_one]
    push_cast
    exact ⟨le_of_lt, fun h => h.lt_of_ne hne⟩
  exact ⟨fun hF n hn => (hstep n hn).1 (hF hn (Nat.le_succ_of_le hn) n.lt_succ_self),
    fun hA => strictAntiOn_Ici_of_lt_pred fun m hm => by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact (hstep k (by omega)).2 (hA k (by omega))⟩
