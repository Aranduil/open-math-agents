import OMAStatements.S_oeis_a330715

open OMA.S_oeis_a330715 in
theorem OMA.solution : type_of% @OMA.S_oeis_a330715.main := by
  have key (k : ℕ) : a (2 * k + 6) = k ^ 2 + 3 ∧ a (2 * k + 7) = k ^ 2 + k + 4 ∧
      a (2 * k + 8) = k ^ 2 + 2 * k + 4 ∧ a (2 * k + 9) = k ^ 2 + 3 * k + 6 := by
    induction k with
    | zero => simp [a]
    | succ k ih =>
      obtain ⟨-, h7, h8, h9⟩ := ih
      have h : a (2 * k + 10) = k ^ 2 + 4 * k + 7 := by
        rw [a, h9, h7, h8, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by
          have := Nat.le_self_pow (by decide : 2 ≠ 0) k
          omega)]
        omega
      refine ⟨h8.trans (by ring), h9.trans (by ring), h.trans (by ring), ?_⟩
      rw [Nat.mul_succ, a, h, h8, h9, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      ring_nf
      omega
  have c (n : ℕ) (hn : 5 < n) : 8 * (a n : ℤ) = 99 - 3 * (-1) ^ n - 24 * n + 2 * n ^ 2 := by
    obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 6 ∨ n = 2 * k + 7 := ⟨(n - 6) / 2, by omega⟩
    all_goals simp [(key k).1, (key k).2.1, pow_add, pow_mul] <;> ring
  refine ⟨fun n hn => ?_, c⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  show (a (m + 4) : ℤ) = 2 * a (m + 3) - 2 * a (m + 1) + a m
  have := c (m+4) (by omega)
  have := c (m+3) (by omega)
  have := c (m+1) (by omega)
  have := c m (by omega)
  norm_num [pow_add] at *
  linarith
