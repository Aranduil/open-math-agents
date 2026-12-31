import OMAStatements.S_oeis_a380066

open Finset PowerSeries OMA.S_oeis_a380066

theorem OMA.solution : type_of% @OMA.S_oeis_a380066.main := by
  intro A hA0 hEq
  have hr r := hEq (r+1)
  simp only [Nat.succ_ne_zero, if_false, zero_add] at hr
  conv at hr => intro r; lhs; rw [add_mul, one_mul, map_add, coeff_succ_X_mul, add_comm]
  have h0 : coeff 0 (A + 1) = 2 := by simp [hA0]
  have heven r : 2 ∣ coeff r (A + 1) := by
    induction r with
    | zero => rw [h0]
    | succ m ih => have := hr m; omega
  have h4 r (F : ℕ → PowerSeries ℤ) : 2 * 2 ∣ 2 * ∑ n ∈ Icc 1 r, coeff r ((1 + X) * (A + 1) * F n) := by
    refine mul_dvd_mul_left 2 (dvd_sum fun n _ => ?_)
    rw [mul_assoc, mul_comm (1 + X), mul_assoc, coeff_mul]
    exact dvd_sum fun p _ => dvd_mul_of_dvd_left (heven p.1) _
  have key m : coeff m (A + 1) % 4 = 2 := by
    induction m with
    | zero => rw [h0]; rfl
    | succ m ih =>
      have aux (a b S : ℤ) (h : a + b = S) (hS : 2 * 2 ∣ S) (ha : a % 4 = 2) : b % 4 = 2 := by omega
      exact aux _ _ _ (hr _) (h4 _ _) ih
  rintro (_|m) h
  · omega
  · simpa using key (m+1)
