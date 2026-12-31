import OMAStatements.S_oeis_a287199_c2

open OMA.S_oeis_a287199_c2
open PowerSeries

private def bg : ℕ → Bool
  | 0 => false
  | n + 1 => !(bg n)

private theorem far (n : ℕ) (x y : ℤ)
    (h : x < -(n : ℤ) ∨ (n : ℤ) < x ∨ y < -(n : ℤ) ∨ (n : ℤ) < y) :
    state n x y = bg n := by
  induction n generalizing x y with
  | zero =>
    rw [state, bg]
    exact decide_eq_false (by omega)
  | succ n ih =>
    push_cast at h
    rw [state, step, bg, ih x y (by omega), ih (x-1) y (by omega),
      ih (x+1) y (by omega), ih x (y-1) (by omega), ih x (y+1) (by omega)]
    cases bg n <;> rfl

private theorem cycle : state 4 = state 2 := by
  funext x y
  by_cases hx : -4 ≤ x ∧ x ≤ 4
  · by_cases hy : -4 ≤ y ∧ y ≤ 4
    · obtain ⟨hx₁, hx₂⟩ := hx
      obtain ⟨hy₁, hy₂⟩ := hy
      interval_cases x <;> interval_cases y <;> decide
    · rw [far 4 x y (by omega), far 2 x y (by omega)]
      rfl
  · rw [far 4 x y (by omega), far 2 x y (by omega)]
    rfl

private theorem periodic (n : ℕ) : state (n + 4) = state (n + 2) := by
  induction n with
  | zero => exact cycle
  | succ n ih => change step (state (n + 4)) = step (state (n + 2)); rw [ih]

private theorem stage (n : ℕ) (hn : 2 ≤ n) :
    state n = if n % 2 = 0 then state 2 else state 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn' : n < 4
    · interval_cases n <;> rfl
    · have he : n - 4 + 4 = n := by omega
      have hh : n - 4 + 2 < n := by omega
      have hm : (n - 4 + 2) % 2 = n % 2 := by omega
      calc
        state n = state (n - 4 + 2) := he ▸ periodic (n - 4)
        _ = _ := by rw [ih _ hh (by omega), hm]

private theorem even_cell (i : ℕ) : state 2 i i = decide (i = 0) := by
  by_cases hi : i ≤ 2
  · interval_cases i <;> decide
  · rw [far 2 _ _ (by omega), decide_eq_false (by omega)]
    rfl

private theorem odd_cell (i : ℕ) : state 3 i i = decide (2 ≤ i) := by
  by_cases hi : i ≤ 3
  · interval_cases i <;> decide
  · rw [far 3 _ _ (by omega), decide_eq_true (by omega)]
    rfl

private theorem even_a (n : ℕ) (hn : 1 < n) (hp : n % 2 = 0) : a n = 2^n := by
  unfold a
  rw [stage n hn, if_pos hp]
  simp only [even_cell]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi h
    simp [h]
  · simp

private theorem geometric (k : ℕ) :
    ∑ i ∈ Finset.range k, 2 ^ (k - 1 - i) = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have he (i : ℕ) : k - (i + 1) = k - 1 - i := by omega
    simp only [Nat.sub_zero, Nat.add_sub_cancel]
    have hs : (∑ i ∈ Finset.range k, (2 : ℕ) ^ (k - (i + 1))) =
        ∑ i ∈ Finset.range k, 2 ^ (k - 1 - i) :=
      Finset.sum_congr rfl fun i _ => congrArg (fun t : ℕ => (2 : ℕ)^t) (he i)
    rw [hs, ih, pow_succ]
    have ht : 1 ≤ (2 : ℕ)^k := Nat.one_le_two_pow
    omega

private theorem odd_a (n : ℕ) (hn : 1 < n) (hp : n % 2 = 1) : a n = 2^(n-1)-1 := by
  have h : n - 1 + 1 + 1 = n + 1 := by omega
  unfold a
  rw [stage n hn, if_neg (by omega), ← h, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [odd_cell]
  have he (i : ℕ) : n - (i + 1 + 1) = n - 1 - 1 - i := by omega
  simpa [he] using geometric (n - 1)

private theorem rec_a (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = 5 * a (n - 2) - 4 * a (n - 4) := by
  have powers (m : ℕ) (hm : 4 ≤ m) :
      (2 : ℤ)^m = 5 * 2^(m-2) - 4 * 2^(m-4) := by
    have h₂ : m = m - 4 + 2 + 2 := by omega
    have h₁ : m - 2 = m - 4 + 2 := by omega
    conv_lhs => rw [h₂]
    rw [h₁]
    ring
  by_cases hp : n % 2 = 0
  · rw [even_a n (by omega) hp, even_a _ (by omega) (by omega),
      even_a _ (by omega) (by omega)]
    push_cast
    exact powers n (by omega)
  · rw [odd_a n (by omega) (by omega), odd_a _ (by omega) (by omega),
      odd_a _ (by omega) (by omega)]
    push_cast [Nat.cast_sub (Nat.one_le_two_pow)]
    have h₂ : n - 2 - 1 = n - 1 - 2 := by omega
    have h₄ : n - 4 - 1 = n - 1 - 4 := by omega
    rw [h₂, h₄]
    linarith [powers (n-1) (by omega)]

private theorem shift (F : PowerSeries ℤ) (n k : ℕ) :
    coeff n (F * X ^ k) = if k ≤ n then coeff (n-k) F else 0 := by
  exact coeff_mul_X_pow' F k n

theorem OMA.solution : type_of% @OMA.S_oeis_a287199_c2.main := by
  refine ⟨?_, even_a, odd_a, rec_a⟩
  let F := PowerSeries.mk (fun n => (a n : ℤ))
  change F * _ = _
  have hd : ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) : PowerSeries ℤ) =
      1 - X^2 * C (5 : ℤ) + X^4 * C (4 : ℤ) := by norm_num <;> ring
  have hnumer : (1 + 3 * X - X^2 - 12 * X^3 + 12 * X^5 : PowerSeries ℤ) =
      1 + C (3 : ℤ) * X - X^2 - C (12 : ℤ) * X^3 + C (12 : ℤ) * X^5 := by
    norm_num
  have hc (n k : ℕ) (c : ℤ) :
      coeff n (F * (X^k * C c)) = c * (if k ≤ n then (a (n-k) : ℤ) else 0) := by
    rw [← mul_assoc, coeff_mul_C, shift, mul_comm]
    simp [F]
  rw [hd, hnumer, mul_add, mul_sub, mul_one]
  ext n
  simp only [map_add, map_sub, hc, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
  simp only [F, coeff_mk]
  by_cases hn : n < 6
  · interval_cases n <;> norm_num <;> decide
  · have h := rec_a n (by omega)
    have ne (k : ℕ) (hk : k < 6) : n ≠ k := by omega
    simp [show 2 ≤ n by omega, show 4 ≤ n by omega, ne 0 (by decide),
      ne 1 (by decide), ne 2 (by decide), ne 3 (by decide), ne 5 (by decide)]
    linarith
