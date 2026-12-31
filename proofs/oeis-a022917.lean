import OMAStatements.S_oeis_a022917

open OMA.S_oeis_a022917 in
theorem OMA.solution : type_of% @OMA.S_oeis_a022917.main := by
  let D (N : ℕ) := (N / 4).factorial * ((N + 1) / 4).factorial *
    ((N + 2) / 4).factorial * ((N + 3) / 4).factorial
  have d (N : ℕ) : D N ∣ N.factorial := by
    have h := Nat.prod_factorial_dvd_factorial_sum Finset.univ (fun i : Fin 4 => (N + i) / 4)
    simp only [Fin.prod_univ_four, Fin.sum_univ_four] at h
    change D N ∣ (N / 4 + (N + 1) / 4 + (N + 2) / 4 + (N + 3) / 4).factorial at h
    grind
  have r (N : ℕ) : (a N : ℚ) = (N.factorial : ℚ) / D N := by
    change (((N.factorial / D N : ℕ) : ℤ) : ℚ) = _
    simp_all
  have t (N : ℕ) : (a (N + 1) : ℚ) = ((N + 1 : ℕ) : ℚ) * (a N : ℚ) / ((N / 4 + 1 : ℕ) : ℚ) := by
    have s : D (N + 1) = (N / 4 + 1) * D N := by
      unfold D
      rw [show (N + 1 + 3) / 4 = N / 4 + 1 by omega, Nat.factorial_succ]
      simp only [Nat.add_assoc, Nat.reduceAdd]
      ring
    rw [r (N + 1), r N, s, Nat.factorial_succ]
    push_cast
    rw [mul_div_assoc', div_div, mul_comm (D N : ℚ)]
  intro n h
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' h
  apply Int.cast_injective (α := ℚ)
  simp only [Nat.reduceSubDiff, Nat.add_sub_cancel]
  push_cast
  rw [t (N + 4), t (N + 3), t (N + 2), t (N + 1), t N]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ N = 4*q+r := ⟨N/4, N%4, by omega⟩
  interval_cases r <;>
  · simp [Nat.add_assoc, Nat.mul_add_div (by decide : 0 < 4)]
    field_simp
    ring
