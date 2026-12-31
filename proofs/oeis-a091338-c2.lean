import OMAStatements.S_oeis_a091338_c2

open OMA.S_oeis_a091338_c2

private theorem even_step (n : ℕ) (h : 0 < n) (he : n % 2 = 0) :
    a n = -a (n / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  unfold a
  rw [kronecker, if_pos he]
  change (-1 : ℤ) * _ = -_
  ring

private theorem odd_step (n : ℕ) (ho : n % 2 = 1) :
    a n = if n % 3 = 0 then 0 else if n % 12 = 1 ∨ n % 12 = 11 then 1 else -1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  unfold a
  rw [kronecker, if_neg (by omega)]
  change jacobiSym ((3 : ℕ) : ℤ) (k + 1) = _
  rw [jacobiSym.mod_right' 3 (Nat.odd_iff.mpr ho)]
  change jacobiSym 3 ((k + 1) % 12) = _
  have hmod : (k + 1) % 3 = ((k + 1) % 12) % 3 := by omega
  rw [hmod]
  have hlt : (k + 1) % 12 < 12 := Nat.mod_lt _ (by omega)
  have hodd : ((k + 1) % 12) % 2 = 1 := by omega
  interval_cases hr : (k + 1) % 12 <;> first | (exfalso; omega) | norm_num

private theorem zero_iff (n : ℕ) (hn : 1 ≤ n) : a n = 0 ↔ n % 3 = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n % 2 = 0
    · rw [even_step n (by omega) he, neg_eq_zero, ih (n / 2) (by omega) (by omega)]
      omega
    · rw [odd_step n (by omega)]
      split_ifs <;> simp_all

private theorem value (n : ℕ) (hn : 1 ≤ n)
    (h : n % 12 = 1 ∨ n % 12 = 11 ∨ n % 12 = 5 ∨ n % 12 = 7 ∨
      n % 48 = 4 ∨ n % 48 = 44 ∨ n % 48 = 20 ∨ n % 48 = 28) :
    a n = if n % 12 = 1 ∨ n % 12 = 11 ∨ n % 48 = 4 ∨ n % 48 = 44 then 1 else -1 := by
  by_cases he : n % 2 = 0
  · rw [even_step n (by omega) he, even_step (n / 2) (by omega) (by omega),
      neg_neg, odd_step (n / 2 / 2) (by omega)]
    split_ifs <;> omega
  · rw [odd_step n (by omega)]
    split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a091338_c2.main := by
  refine ⟨zero_iff, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn h
    rw [value n hn (by omega), if_pos h]
  · intro n hn h
    rw [value n hn (by omega), if_neg (by omega)]
  · rw [even_step 2 (by omega) (by omega), odd_step (2 / 2) (by omega)]
    decide
  · intro n
    rw [even_step (12 * n + 10) (by omega) (by omega),
      even_step (12 * n + 2) (by omega) (by omega),
      odd_step ((12 * n + 10) / 2) (by omega), odd_step ((12 * n + 2) / 2) (by omega)]
    split_ifs <;> omega
  · intro n
    rw [even_step (12 * n + 14) (by omega) (by omega),
      even_step (12 * n + 10) (by omega) (by omega),
      odd_step ((12 * n + 14) / 2) (by omega), odd_step ((12 * n + 10) / 2) (by omega)]
    split_ifs <;> omega
  · intro n
    simpa only [show (24 * n + 8) / 2 = 12 * n + 4 by omega] using
      even_step (24 * n + 8) (by omega) (by omega)
  · intro n
    simpa only [show (24 * n + 16) / 2 = 12 * n + 8 by omega] using
      even_step (24 * n + 16) (by omega) (by omega)
