import OMAStatements.S_oeis_a265428

-- Rule 188 fixes the origin and the active cells to its right have just one
-- missing residue class. A shift of four steps adds exactly three cells.
open OMA.S_oeis_a265428 PowerSeries Finset

lemma localRule (l c r) :
    rule l c r ↔ (l ∧ ¬ c) ∨ (¬ l ∧ c) ∨ (l ∧ c ∧ r) := by
  decide +revert

lemma pattern (n : ℕ) : ∀ i : ℤ, state n i ↔
    0 ≤ i ∧ i ≤ n ∧ (i = 0 ∨ (i + n) % 4 ≠ 3) := by
  induction n with
  | zero => intro i; simp [state]; omega
  | succ n h =>
    intro i
    simp only [state, localRule, h, Nat.cast_succ]
    omega

def v (n i : ℕ) := if i = 0 ∨ (i+n)%4 ≠ 3 then 1 else 0

lemma rows (n : ℕ) : a n = ∑ i ∈ range (n+1), v n i := by
  rw [a, show 2*n+1=n+(n+1) by omega, sum_range_add]
  rw [sum_eq_zero (s:=range n) (by
    intro i hi
    have := mem_range.mp hi
    exact if_neg (by rw [pattern]; omega)), zero_add]
  refine sum_congr rfl λ i hi ↦ ?_
  have := mem_range.mp hi
  exact if_congr (by rw [pattern]; omega) rfl rfl

lemma shift (n : ℕ) : a (n+4) = a n + 3 := by
  rw [rows, rows, show n+4+1=n+1+4 by omega, sum_range_add]
  congr 1
  · exact sum_congr rfl λ i _ ↦ by unfold v; split_ifs <;> omega
  · simp [sum_range_succ, v]
    split_ifs <;> omega

lemma recu (n : ℕ) (h : 4 < n) :
    (a n : ℤ) = a (n-1) + a (n-4) - a (n-5) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
  have := shift m
  have := shift (m+1)
  grind

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a265428.main := by
  have init : ∀ i < 5, a i = [1,2,2,4,4].getD i 0 := λ i h ↦ by rw [rows]; interval_cases i <;> decide
  refine ⟨?_, recu, ?_⟩
  · intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n < 4
      · interval_cases n <;> norm_num [init, Complex.I_sq, pow_succ] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt h)
      have t : Complex.I ^ 4 = 1 := by rw [show 4 = 2*2 by decide, pow_mul, Complex.I_sq]; norm_num
      rw [shift, Nat.cast_add, ih m (by omega)]
      have u : (-Complex.I)^4 = 1 := by rw [neg_pow, t]; norm_num
      simp only [pow_add, t, u, Nat.cast_add]
      norm_num
      <;> ring
  · rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp),
      show ((1-X)^2*(1+X)*(1+X^2) : ℚ⟦X⟧) = 1-X^1-X^4+X^5 by ring]
    ext n
    simp only [← map_ofNat C, mul_add, mul_sub, mul_one, map_sub, map_add, coeff_mul_X_pow',
      coeff_mk, coeff_C_mul, coeff_X_pow, coeff_one, coeff_C, coeff_X]
    by_cases h : n < 5
    · interval_cases n <;> norm_num [init]
    · have := recu n (by omega)
      qify at this
      simp (disch := omega) only [if_pos, if_neg]
      linarith
