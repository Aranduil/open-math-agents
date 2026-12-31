import OMAStatements.S_oeis_a207323


open OMA.S_oeis_a207323 Finset

private theorem down (N k : ℕ) :
    (N.choose k : ℚ) = ((N+1).choose k : ℚ) * (N+1-k : ℚ) / (N+1) := by
  rw [eq_div_iff (by positivity)]
  rcases Nat.lt_or_ge (N+1) k with h | h
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : N < k)]
  · simpa [Nat.cast_sub h] using congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq N k)

private theorem recurrence (n : ℕ) :
    -9 * ((n : ℚ)+1)^2 * A002893 n + (10*(n : ℚ)^2+30*n+23) * A002893 (n+1)
      - ((n : ℚ)+2)^2 * A002893 (n+2) = 0 := by
  have extend (j : ℕ) (hj : j ≤ n+2) :
      (A002893 j : ℚ) = ∑ k ∈ range (n+3), ((j.choose k : ℚ)^2 * (k.centralBinom : ℚ)) := by
    simp only [A002893, Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, Nat.centralBinom_eq_two_mul_choose]
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    simp only [mem_range] at hk
    simp [Nat.choose_eq_zero_of_lt (by omega : j < k)]
  -- Write the shifted binomial as a difference, so Pascal's rule performs the step in k.
  let t (k : ℕ) := ((k : ℚ) * k.centralBinom) * (4*((n : ℚ)+2)-3*k) *
    (((n+2).choose k : ℚ) - (n+1).choose k)^2
  rw [extend n (by omega), extend (n+1) (by omega), extend (n+2) le_rfl]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  trans ∑ k ∈ range (n+3), (t (k+1) - t k)
  · apply sum_congr rfl
    intro k _
    unfold t
    rw [Nat.choose_succ_succ' (n+1) k]
    push_cast
    have hc : ((k : ℚ)+1) * (k+1).centralBinom = 2*(2*k+1 : ℚ) * k.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    rw [hc]
    rw [down n k, down (n+1) k]
    push_cast
    field_simp
    ring
  · rw [sum_range_sub]
    simp [t, Nat.choose_eq_zero_of_lt (by omega : n+1 < n+3)]

theorem OMA.solution : type_of% @OMA.S_oeis_a207323.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  apply Int.cast_injective (α := ℚ)
  have r₁ := recurrence (m+1)
  have r₂ := recurrence (m+2)
  simp [a, sum_range_succ] at r₁ r₂ ⊢
  linear_combination -((m : ℚ)+3) * r₂ + 3*((m : ℚ)+1) * r₁
