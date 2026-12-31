import OMAStatements.S_oeis_a135231

open PowerSeries OMA.S_oeis_a135231 Finset

private theorem closed (n : ℕ) (hn : 0 < n) : a n = A001045 (n+1)+1 := by
  -- Sum the Pascal rows first. The signed triangular factor then gives a geometric sum.
  have jac (m : ℕ) : (2 : ℤ)^m - (-1)^m = 3*A001045 m := by
    induction m using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more m h g =>
      rw [A001045, pow_succ, pow_succ (-1 : ℤ) (m+1)]
      simp only [pow_succ] at g ⊢
      linear_combination 2*h + g
  have signed : ∑ j ∈ range (n+1), S n j * 2^j = A001045 (n+1) := by
    have g := geom_sum₂_mul (2 : ℤ) (-1) (n+1)
    rw [jac] at g
    simp only [Nat.add_sub_cancel] at g
    rw [sum_congr rfl fun j hj => show S n j * 2^j = 2^j * (-1)^(n-j) by
      rw [S, if_pos (Nat.le_of_lt_succ (mem_range.mp hj)), mul_comm]]
    omega
  have h (i) : ∑ k ∈ range (n+1), ∑ j ∈ range (n+1), A103451 n i * S i j * j.choose k =
      A103451 n i * ∑ j ∈ range (n+1), S i j * 2^j := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_sum, ← sum_subset (range_mono (mem_range.1 hj)) fun k _ hk =>
      by simp_all [Nat.choose_eq_zero_of_lt], ← Nat.cast_sum, Nat.sum_range_choose]
    push_cast
    ring
  unfold a T
  rw [sum_comm, sum_eq_add 0 n (by omega) (fun c _ h =>
    sum_eq_zero fun k _ => sum_eq_zero fun j _ => by simp [A103451, h]) (by simp) (by simp), h, h, signed]
  simp [A103451, S, add_comm]

theorem OMA.solution : type_of% @OMA.S_oeis_a135231.main := by
  have recu (m : ℕ) : a (m+4) = 2*a (m+3)+a (m+2)-2*a (m+1) := by
    simp (disch := omega) [closed, A001045]
    ring
  refine ⟨?_, ?_, closed⟩
  · rw [show (X-1)*(X+1)*(2*X-1 : ℤ⟦X⟧) = X^3*2-X^2-X*2+1 by ring]
    ext n
    rcases n with _|_|_|_|n <;>
      simp [mul_add, mul_sub, ← mul_assoc, ← map_ofNat C, -eq_intCast, pow_succ, coeff_succ_mul_X, coeff_X, recu] <;>
      first | rfl | ring
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact recu m