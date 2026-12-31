import OMAStatements.S_oeis_a085781

open OMA.S_oeis_a085781 in
theorem OMA.solution : type_of% @OMA.S_oeis_a085781.main := by
  have t (j : ℕ) : a j = (j + 1).centralBinom - 2 ^ j := by
    rw [a, Nat.centralBinom, show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Nat.choose_succ_succ (2 * j + 1),
      Nat.choose_symm_half]
    push_cast
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.reduceSubDiff, Nat.add_sub_cancel, t]
  have h := Nat.succ_mul_centralBinom_succ
  zify at h
  linear_combination (norm := (push_cast; ring)) h (k + 3) - 4 * h (k + 2) + 4 * h (k + 1)
