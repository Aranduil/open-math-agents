import OMAStatements.S_oeis_a110707

-- Credit: @vavo. Use the factored Franel certificate and combine three instances of the recurrence.
open OMA.S_oeis_a110707 Finset

private theorem down (N k : ℕ) :
    (N.choose k : ℚ) = ((N+1).choose k : ℚ) * (N+1-k : ℚ) / (N+1) := by
  rw [eq_div_iff (by positivity)]
  rcases Nat.lt_or_ge (N+1) k with h | h
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : N < k)]
  · simpa [Nat.cast_sub h] using congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq N k)

private theorem recurrence (n : ℕ) :
    8 * ((n : ℚ)+1)^2 * franel n + (7*(n : ℚ)^2+21*n+16) * franel (n+1)
      - ((n : ℚ)+2)^2 * franel (n+2) = 0 := by
  have extend (j : ℕ) (hj : j ≤ n+2) :
      (franel j : ℚ) = ∑ k ∈ range (n+3), (j.choose k : ℚ)^3 := by
    simp only [franel, Nat.cast_sum, Nat.cast_pow]
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    simp only [mem_range] at hk
    simp [Nat.choose_eq_zero_of_lt (by omega : j < k)]
  -- Write the shifted binomial as a difference, so Pascal's rule performs the step in k.
  let p (N k : ℚ) := (14*N-10)*N^2 - (27*N-15)*N*k + (18*N-6)*k^2 - 4*k^3
  let t (k : ℕ) := p (n+2) k * (((n+2).choose k : ℚ) - (n+1).choose k)^3 / (n+1)
  rw [extend n (by omega), extend (n+1) (by omega), extend (n+2) le_rfl]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  trans ∑ k ∈ range (n+3), (t (k+1) - t k)
  · apply sum_congr rfl
    intro k _
    unfold t p
    rw [Nat.choose_succ_succ' (n+1) k]
    push_cast
    rw [down n k, down (n+1) k]
    push_cast
    field_simp
    ring
  · rw [sum_range_sub]
    simp [t, Nat.choose_eq_zero_of_lt (by omega : n+1 < n+3)]

theorem OMA.solution : type_of% @OMA.S_oeis_a110707.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  apply Int.cast_injective (α := ℚ)
  have r₁ := recurrence (m+1)
  have r₂ := recurrence (m+2)
  simp [a] at r₁ r₂ ⊢
  linear_combination -2 * recurrence m - 4 * r₁ - 2 * r₂
