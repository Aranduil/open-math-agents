import OMAStatements.S_oeis_a111779

open OMA.S_oeis_a111779 Finset

private def cc (k : ℕ) : ℚ := ((2 * k).choose k : ℚ) / 4 ^ k

private def b (n j : ℕ) : ℚ := ((n - j - 1).choose 4 : ℚ)

private theorem cc_succ (k : ℕ) : (2 * (k : ℚ) + 2) * cc (k + 1) = (2 * k + 1) * cc k := by
  have h := Nat.succ_mul_centralBinom_succ k
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  have h' : ((k : ℚ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℚ) =
      2 * (2 * k + 1) * ((2 * k).choose k : ℚ) := by exact_mod_cast h
  unfold cc
  rw [pow_succ]
  field_simp
  linear_combination 2 * h'

private theorem step (n j : ℕ) :
    ((n : ℚ) - j - 5) * b n j = (n - (j : ℚ) - 1) * b n (j+1) := by
  unfold b
  by_cases h : j + 5 ≤ n
  · have H := Nat.choose_mul_succ_eq (n - j - 2) 4
    rw [show n - j - 2 + 1 = n - j - 1 by omega] at H
    rw [show n - (j+1) - 1 = n - j - 2 by omega]
    have K := congrArg (Nat.cast : ℕ → ℚ) H
    simp only [Nat.cast_mul, Nat.cast_sub (show 4 ≤ n-j-1 by omega),
      Nat.cast_sub (show 1 ≤ n-j by omega), Nat.cast_sub (show j ≤ n by omega),
      Nat.cast_one, Nat.cast_ofNat] at K
    linear_combination -K
  · simp [Nat.choose_eq_zero_of_lt (by omega : n-j-1 < 4),
      Nat.choose_eq_zero_of_lt (by omega : n-(j+1)-1 < 4)]

theorem OMA.solution : type_of% @OMA.S_oeis_a111779.main := by
  intro n hn
  let f (j : ℕ) := ∑ k ∈ range n, cc k * b n (2*k+j)
  have expand (j : ℕ) (hj : j ≤ 2) :
      a (n-j) = ((n-j).factorial : ℚ) / Nat.factorial 5 * f j := by
    unfold a f
    congr 1
    refine Eq.trans ?_ (sum_subset (range_mono (by omega : (n-j-5)/2+1 ≤ n)) ?_)
    · apply sum_congr rfl
      intro k _
      unfold cc b
      rw [show n-j-2*k = n-(2*k+j) by omega]
      ring
    · intro k _ hk
      simp only [mem_range] at hk
      simp [b, Nat.choose_eq_zero_of_lt (by omega : n-(2*k+j)-1 < 4)]
  -- After removing the factorials the recurrence is a single finite difference.
  have recf : (-(n : ℚ)+5)*f 0 + 5*f 1 + (n-1 : ℚ)*f 2 = 0 := by
    let t (k : ℕ) := 2 * (k : ℚ) * cc k * b n (2*k)
    unfold f
    simp only [mul_sum, ← sum_add_distrib, add_zero]
    trans ∑ k ∈ range n, (t (k+1) - t k)
    · apply sum_congr rfl
      intro k _
      have h := step n (2*k)
      have g := step n (2*k+1)
      unfold t
      rw [show 2*(k+1) = 2*k+2 by omega]
      push_cast at h g ⊢
      linear_combination -cc k * h - cc k * g - b n (2*k+2) * cc_succ k
    · rw [sum_range_sub]
      simp [t, b, Nat.choose_eq_zero_of_lt (by omega : n - 2*n - 1 < 4)]
  rw [show a n = _ from expand 0 (by omega), expand 1 (by omega), expand 2 (by omega)]
  obtain ⟨m, hm⟩ : ∃ m, n=m+2 := ⟨n-2, by omega⟩
  rw [hm] at recf ⊢
  simp only [Nat.sub_zero, Nat.add_sub_cancel, show m+2-1=m+1 by omega, Nat.factorial_succ]
  push_cast at recf ⊢
  linear_combination (((m : ℚ)+2)*(m+1)*m.factorial / 120) * recf
