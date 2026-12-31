import OMAReductions.R_Erdos686_erdos_686_variants_four_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_four_R1_H2_R1.H2 := by
  intro k a b hka hab
  have e (x c : ℕ) : k.factorial * (x ^ k * c.choose k) = ∏ i ∈ Finset.range k, x * (c - i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]; ring
  have key (x y c d : ℕ) (h : ∀ i < k, x * (c - i) ≤ y * (d - i)) :
      x ^ k * c.choose k ≤ y ^ k * d.choose k := Nat.le_of_mul_le_mul_left (by
    rw [e, e]; exact Finset.prod_le_prod' fun i hi => h i (Finset.mem_range.1 hi)) k.factorial_pos
  refine ⟨key _ _ _ _ fun i hi => ?_, key _ _ _ _ fun i hi => ?_⟩ <;>
    zify [show i ≤ a by omega, show i ≤ b by omega, show k ≤ a + 1 by omega,
      show k ≤ b + 1 by omega] at hab hi ⊢ <;> nlinarith
