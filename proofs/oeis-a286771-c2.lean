import OMAStatements.S_oeis_a286771_c2

open OMA.S_oeis_a286771_c2
open PowerSeries

private theorem outside (n : ℕ) (x y : ℤ)
    (h : (n : ℤ) < |x| ∨ (n : ℤ) < |y|) :
    state n x y = decide (n % 2 = 1) := by
  induction n generalizing x y with
  | zero =>
    simp only [Nat.zero_mod, Nat.zero_ne_one, decide_false, state]
    rw [decide_eq_false_iff_not]
    rintro ⟨rfl, rfl⟩
    simpa using h
  | succ n ih =>
    push_cast at h
    have hx (d : ℤ) (hd : -1 ≤ d ∧ d ≤ 1) :
        (n : ℤ) < |x + d| ∨ (n : ℤ) < |y| := by
      rcases h with h | h
      · left
        rw [lt_abs] at h ⊢
        omega
      · exact Or.inr (by omega)
    have hy (d : ℤ) (hd : -1 ≤ d ∧ d ≤ 1) :
        (n : ℤ) < |x| ∨ (n : ℤ) < |y + d| := by
      rcases h with h | h
      · exact Or.inl (by omega)
      · right
        rw [lt_abs] at h ⊢
        omega
    have hc := ih x y (by simpa using hx 0 (by norm_num))
    rw [state, step, hc, sub_eq_add_neg x, sub_eq_add_neg y,
      ih _ _ (hx (-1) (by norm_num)), ih _ _ (hx 1 (by norm_num)),
      ih _ _ (hy (-1) (by norm_num)), ih _ _ (hy 1 (by norm_num))]
    by_cases hn : n % 2 = 1
    · have hh : (n + 1) % 2 ≠ 1 := by omega
      simp only [hn, hh, decide_true, decide_false]
      decide
    · have hh : (n + 1) % 2 = 1 := by omega
      simp only [hn, hh, decide_true, decide_false]
      decide

private theorem cycle : state 5 = state 3 := by
  funext x y
  by_cases h : (5 : ℤ) < |x| ∨ (5 : ℤ) < |y|
  · rw [outside 5 x y h, outside 3 x y (h.imp (by omega) (by omega))]
  · push_neg at h
    rw [abs_le] at h
    rw [abs_le] at h
    obtain ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩ := h
    interval_cases x <;> interval_cases y <;> decide

private theorem period (n : ℕ) : state (n + 5) = state (n + 3) := by
  induction n with
  | zero => exact cycle
  | succ n => exact congrArg step ‹state (n + 5) = state (n + 3)›

private theorem stages (n : ℕ) : state (n + 3) = if n % 2 = 0 then state 3 else state 4 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih _ =>
    rw [show n + 2 + 3 = n + 5 by omega, period, ih,
      show (n + 2) % 2 = n % 2 by omega]

private theorem diag3 (i : ℕ) : state 3 (i : ℤ) i = decide (i ≠ 0) := by
  by_cases h : i ≤ 3
  · interval_cases i <;> decide
  · rw [outside 3 _ _ (Or.inl (by rw [abs_of_nonneg (by positivity)]; omega))]
    simp [show i ≠ 0 by omega]

private theorem diag4 (i : ℕ) : state 4 (i : ℤ) i = decide (i = 0) := by
  by_cases h : i ≤ 4
  · interval_cases i <;> decide
  · rw [outside 4 _ _ (Or.inl (by rw [abs_of_nonneg (by positivity)]; omega))]
    simp [show i ≠ 0 by omega]

private theorem even_a (n : ℕ) (hn : 2 < n) (he : n % 2 = 0) : a n = 10 ^ n := by
  have hs : state n = state 4 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [stages, if_neg (by omega)]
  simp only [a, hs, diag4]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

private def rep (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, 10 ^ i

private theorem rep_spec (n : ℕ) : 9 * rep n + 1 = 10 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep, Finset.sum_range_succ, ← rep, pow_succ]
    omega

private theorem odd_rep (n : ℕ) (hn : 2 < n) (ho : n % 2 = 1) : a n = rep n := by
  have hs : state n = state 3 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [stages, if_pos (by omega)]
  rw [a, Finset.sum_range_succ']
  simp only [hs, diag3, ne_eq, Nat.succ_ne_zero, not_false_eq_true, decide_true,
    Bool.toNat_true, one_mul, not_true_eq_false, decide_false, Bool.toNat_false, zero_mul]
  change (∑ i ∈ Finset.range n, 10 ^ (n - (i + 1))) + 0 = rep n
  rw [add_zero, rep, ← Finset.sum_range_reflect (fun i => (10 : ℕ) ^ i) n]
  exact Finset.sum_congr rfl (fun i _ => congrArg (fun j : ℕ => 10 ^ j) (by omega))

private theorem rec_a (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = 101 * a (n - 2) - 100 * a (n - 4) := by
  have p : (10 : ℤ) ^ n = 100 * 10 ^ (n - 2) := by
    rw [← mul_comm, ← show (10 : ℤ) ^ 2 = 100 by decide, ← pow_add]
    congr 1
    omega
  have q : (10 : ℤ) ^ (n - 2) = 100 * 10 ^ (n - 4) := by
    rw [← mul_comm, ← show (10 : ℤ) ^ 2 = 100 by decide, ← pow_add]
    congr 1
    omega
  by_cases he : n % 2 = 0
  · rw [even_a n (by omega) he, even_a (n - 2) (by omega) (by omega),
      even_a (n - 4) (by omega) (by omega)]
    push_cast
    omega
  · rw [odd_rep n (by omega) (by omega), odd_rep (n - 2) (by omega) (by omega),
      odd_rep (n - 4) (by omega) (by omega)]
    have spec (k : ℕ) : 9 * (rep k : ℤ) + 1 = 10 ^ k := by exact_mod_cast rep_spec k
    have := spec n
    have := spec (n - 2)
    have := spec (n - 4)
    omega

private theorem coeff_weight (f : PowerSeries ℤ) (c : ℤ) (k n : ℕ) :
    coeff n (f * (C c * X ^ k)) = if k ≤ n then coeff (n - k) f * c else 0 := by
  rw [← mul_assoc, coeff_mul_X_pow']
  split <;> simp only [coeff_mul_C]

theorem OMA.solution : type_of% @OMA.S_oeis_a286771_c2.main := by
  refine ⟨?_, even_a, ?_, rec_a⟩
  · have hp : ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) : PowerSeries ℤ) =
        1 - C 101 * X ^ 2 + C 100 * X ^ 4 := by
      simp only [map_ofNat]
      ring
    have hq : (1 + X - 101 * X ^ 2 + 10 * X ^ 3 + 10100 * X ^ 4 - 10000 * X ^ 6 :
        PowerSeries ℤ) =
        1 + X - C 101 * X ^ 2 + C 10 * X ^ 3 + C 10100 * X ^ 4 - C 10000 * X ^ 6 := by
      simp only [map_ofNat]
    rw [hp, hq]
    apply PowerSeries.ext
    intro n
    simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_weight, coeff_mk,
      coeff_one, coeff_X, coeff_C_mul_X_pow]
    by_cases hn : n ≤ 6
    · have h₀ : a 0 = 1 := by decide
      have h₁ : a 1 = 1 := by decide
      have h₂ : a 2 = 0 := by decide
      have h₃ : a 3 = 111 := by decide
      have h₄ : a 4 = 10000 := by decide
      have h₅ : a 5 = 11111 := by decide
      have h₆ : a 6 = 1000000 := by decide
      interval_cases n <;> norm_num [h₀, h₁, h₂, h₃, h₄, h₅, h₆]
    · simp only [if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega),
        if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
        if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
        if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 6 by omega)]
      have hr := rec_a n (by omega)
      omega
  · intro n hn ho
    rw [odd_rep n hn ho]
    have := rep_spec n
    omega
