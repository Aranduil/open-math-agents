import OMAStatements.S_oeis_a268965

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a268965.lean (via LTS Wiki)
-- For Colin Barker's formula the zero-edge and one-edge counts evolve together.
-- Doubling the latter keeps both counts in terms of the same power of two.
open OMA.S_oeis_a268965 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a268965.main := by
  have counts (k : ℕ) : ∀ x, count k x 0 = 2^k ∧ 2 * count k x 1 = k * 2^k := by
    induction k with
    | zero => intro x; simp [count]
    | succ k ih =>
      intro x
      rw [count, count]
      constructor <;> fin_cases x <;> norm_num [colors, pow_succ] <;>
        (try split_ifs) <;> first | omega | linarith [ih 0, ih 1, ih 2]
  have f (n : ℕ) : a (n+1) = 4^n * (6*n+9) := by
    rw [a]
    simp only [colors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have h := counts (2*n+1)
    norm_num [pow_succ, pow_mul] at h
    linarith [h 0, h 1, h 2]
  have step (n : ℕ) : a (n+3) + 16 * a (n+1) = 8 * a (n+2) := by
    rw [f (n+2), f n, f (n+1)]
    simp only [pow_succ]
    ring
  refine ⟨step, ?_, f⟩
  let F := PowerSeries.mk (fun n => (a n : ℚ))
  change (1-4*X)^2 * F = _
  rw [show (1-4*X)^2 * F = F - C 8 * (F * X^1) + C 16 * (F * X^2) by
        simp only [map_ofNat]; ring,
    show (3*X*(3-4*X) : ℚ⟦X⟧) = C 9 * X^1 - C 12 * X^2 by
        simp only [map_ofNat]; ring]
  ext n
  simp only [F, map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_mk]
  by_cases hn : n < 3
  · interval_cases n <;> norm_num [show a 0 = 0 by rfl, show a 1 = 9 from f 0, show a 2 = 60 from f 1]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
    have h : (a (m+3) : ℚ) + 16 * a (m+1) = 8 * a (m+2) := by exact_mod_cast step m
    simp
    linarith
