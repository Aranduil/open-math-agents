import OMAStatements.S_oeis_a057083

-- Credit: @oh-meh
open OMA.S_oeis_a057083 Finset

private def b (n r : ℕ) : ℤ :=
  ∑ j ∈ range (n + 1), (-1) ^ j * (n.choose (3 * j + r) : ℤ)

private theorem truncate_b (n r : ℕ) :
    (∑ j ∈ range (n / 3 + 1), (-1) ^ j * (n.choose (3 * j + r) : ℤ)) = b n r := by
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  simp [Nat.choose_eq_zero_of_lt (show n < 3 * j + r by
    simp at hj
    omega)]

private theorem b_next (n r : ℕ) : b (n + 1) (r + 1) = b n r + b n (r + 1) := by
  unfold b
  rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n + 1 < 3 * (n + 1) + (r + 1))]
  simp [← Nat.add_assoc, Nat.choose_succ_succ, mul_add, sum_add_distrib]

-- Shifting the residue by three negates the tail of the alternating sum.
private theorem b_wrap (n : ℕ) : b (n + 1) 0 = b n 0 - b n 2 := by
  have h (m : ℕ) : b m 3 = 1 - b m 0 := by
    unfold b
    rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : m < 3 * m + 3)]
    rw [sum_range_succ' (fun j => (-1 : ℤ) ^ j * m.choose (3 * j + 0))]
    simp [mul_add, pow_succ, sum_neg_distrib]
  have := b_next n 2
  rw [h, h] at this
  omega

private theorem b_two (n : ℕ) : b n 2 = z n := by
  match n with
  | 0 | 1 | 2 | 3 => decide
  | n + 4 =>
    have := b_two (n + 3)
    have := b_two (n + 2)
    simp [b_next, b_wrap, z, a] at *
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a057083.main := by
  intro K V _ _ _ M hM n
  rw [show A057681 n = b n 0 from truncate_b n 0,
    show A057682 n = b n 1 from truncate_b n 1, ← b_two]
  induction n with
  | zero => simp [b]
  | succ n ih =>
    rw [pow_succ, ih, b_wrap, b_next n 0, b_next n 1]
    simp only [mul_sub, mul_one, add_mul, sub_mul, smul_mul_assoc, one_mul,
      ← pow_succ, hM, add_zsmul, sub_zsmul]
    rw [← sq M]
    abel
