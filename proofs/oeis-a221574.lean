import OMAStatements.S_oeis_a221574

open OMA.S_oeis_a221574 Finset

def c (n y : ℕ) : ℕ := ∑ x ∈ range (n + 1), if x = y + 1 ∨ y = x + 1 then 0 else 1

lemma g (n y : ℕ) : c n y = n + 1 - (if y < n then 1 else 0) - if 0 < y ∧ y ≤ n + 1 then 1 else 0 := by
  induction n <;> simp_all [c, sum_range_succ] <;> grind

lemma e (n : ℕ) : a n = ∑ y ∈ range (n + 1), c n y * c n y := by
  simp only [a, card_filter, c, sum_product, sum_mul_sum]
  rw [sum_comm]
  congr! 3
  grind

lemma p (m : ℕ) : a (m + 1) = m ^ 3 + 2 * (m + 1) ^ 2 := by
  rw [e, sum_range_succ, sum_range_succ', sum_const_nat (m := m * m) fun i hi => ?_] <;> simp_all [g, le_of_lt]
  ring

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a221574.main := by
  constructor
  · rintro (_|_|_|_|_|k) h <;> simp [p] at * <;> ring
  · ext (_ | _ | _ | _ | _ | n) <;>
      simp [mul_sub, mul_add, ← mul_assoc, pow_succ, coeff_X, p,
        ← map_ofNat (C : ℚ →+* _)] <;> ring
