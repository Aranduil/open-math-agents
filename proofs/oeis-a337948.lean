import OMAStatements.S_oeis_a337948
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/59d08b3af3ca1eb04aacd30409a3b28dbebafe09/proofs/oeis-a337950.lean (induction on the coefficients of the product)
open PowerSeries Finset Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a337948.main := by
  intro A S a b h n
  have t j (d : ¬4 ∣ j) : 3 ∣ coeff j S := by
    rw [b _ (by omega)]
    apply dvd_sum
    intro m _
    split
    next e =>
      have o : Odd m := not_even_iff_odd.1 fun ⟨q,c⟩ => d ⟨q^2, by grind⟩
      have r : (3:ℤ) ∣ 2^m+1 := by simpa using o.add_dvd_pow_add_pow (2:ℤ) 1
      exact (r.mul_left _).mul_right _
    exact dvd_zero _
  have u m (d : ¬4 ∣ m) : 3 ∣ coeff m A := by
    induction m using Nat.strongRecOn with | _ m ih =>
    obtain _|m := m
    · simp at d
    have r : 3 ∣ coeff (m+1) (A*S) := by
      rw [h,neg_mul,map_neg,coeff_succ_X_mul,coeff_derivative,dvd_neg]
      exact (t _ d).mul_right _
    rw [coeff_mul,sum_antidiagonal_succ',dvd_add_left] at r
    · simpa [a] using r
    apply dvd_sum
    intro p hp
    simp at hp
    grind [Dvd.dvd.mul_left, Dvd.dvd.mul_right]
  refine ⟨?_,?_,?_⟩ <;> apply u <;> omega
