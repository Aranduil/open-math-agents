import OMAStatements.S_oeis_a025245

/-! Apply the recurrence for the unscaled sequence at n+3 and divide by two. The generating function argument is adapted from A025244 on main.
Based on the earlier proof in the Left to Solve repository. -/
open PowerSeries Finset OMA.S_oeis_a025245

theorem OMA.solution : type_of% @OMA.S_oeis_a025245.main := by
  intro s hb hc hd hs n hn
  have H : ∀ a : ℕ → ℚ, a 1 = 1 →
    a 2 = 1 →
    a 3 = 2 →
    (∀ n : ℕ, 4 ≤ n → a n = ∑ k ∈ Finset.Icc 1 (n - 3), a k * a (n - k)) →
    ∀ n : ℕ, 6 ≤ n →
      ((n : ℚ)) * a n + (3 - 2 * (n : ℚ)) * a (n - 1) +
        (3 - (n : ℚ)) * a (n - 2) + (27 - 6 * (n : ℚ)) * a (n - 3) +
        (-6 + (n : ℚ)) * a (n - 4) = 0 := by
    rintro a _ _ _ h (_|_|_|_|_|_|m) _
    repeat omega
    let B := mk (a <| · + 1)
    have H n : a (n + 4) = ∑ x ∈ range (n + 1), a (x + 1) * a (n + 2 - x + 1) := by
      rw [h _ le_add_self]
      apply sum_nbij' (· - 1) (· + 1) <;> grind
    have w : X * (X * (B * B)) = X * (B + X * (B + X * B)) - (X + X * (X + X * (X + X))) := by
      ext (_ | _ | _ | _ | n) <;> simp [B, H, *, coeff_mul _ B, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, coeff_X] <;> ring
    have g := congr(d⁄dX ℚ $w)
    simp at g
    set D := d⁄dX ℚ B
    have E := congrArg (coeff (m + 5)) (by linear_combination (2 * X * B - 1 - X - X ^ 2) * g - (4 * B + 4 * X * D - 2 - 4 * X) * w : B + X * (D + X * (X * (3 • B + X * (X * D - B - 6 • D) - D) - 2 • D) - B) = 1 + X + 3 • X ^ 2 - 2 • X ^ 4)
    simp [B, D, coeff_derivative, coeff_X, coeff_X_pow, -nsmul_eq_mul] at E ⊢
    linear_combination E
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have r := H (fun i => (s i : ℚ)) (by simp [hb]) (by simp [hc]) (by simp [hd])
    (fun i hi => by rw [hs i hi]; simp) (k + 8) (by omega)
  simp only [a, Nat.reduceSubDiff] at r ⊢
  push_cast at r ⊢
  linarith
