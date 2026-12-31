import OMAStatements.S_oeis_a192031

open OMA.S_oeis_a192031 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a192031.main := by
  have g (c q : ℕ) : a (6 + c + 4 * q) = row (4 + ((c / 4 + q : ℕ) : ℚ)) (c % 4) := by
    unfold a
    rw [if_neg (by omega), if_neg (by omega), show 6 + c + 4 * q - 6 = c + 4 * q by omega,
      Nat.add_mul_div_left _ _ (by norm_num), Nat.add_mul_mod_self_left]
  have r0 (n) (hn : 17 ≤ n) : a n - a (n-1) + a (n-2) - a (n-3) - 2*a (n-4) + 2*a (n-5) - 2*a (n-6) + 2*a (n-7) + a (n-8) - a (n-9) + a (n-10) - a (n-11) = 0 := by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 6 + (11 + r) + 4 * q :=
      ⟨(n - 17) / 4, (n - 17) % 4, Nat.mod_lt _ (by norm_num), by omega⟩
    simp (disch := omega) only [show ∀ j ≤ 11, 6 + (11 + r) + 4 * q - j = 6 + (11 + r - j) + 4 * q by omega, g]
    interval_cases r <;> simp [row] <;> ring
  refine ⟨?_, fun n hn => by linarith [r0 n (by omega)]⟩
  ring_nf
  ext (_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|m) <;>
    simp [←map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_assoc] <;>
      try (norm_num [a,row]; done)
  have h := r0 (m+17) (by omega)
  simp at h
  linarith
