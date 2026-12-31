import OMAReductions.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1

-- Step oeis-a330775.R2.H2.R1.H2.R1.H2.R1.H1
-- Credit: @s618392

-- 595 < x < 596 ^ 2 coprime to 595! is prime; the kernel finds even m < 65 for each p (primality of p unused).
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p a b _
  have P : ∀ x, x.Coprime (595).factorial → 595 < x → x < 596 ^ 2 → x.Prime := fun x h u v =>
    by_contra fun g => by
      have := Nat.pow_le_pow_left ((Nat.coprime_factorial_iff (show x ≠ 1 by omega)).1 h) 2
      have := Nat.minFac_sq_le_self (by omega) g
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reducePow] at *
      omega
  have H : ∀ i < 300, ∃ m < 65, 0 < m ∧ m % 2 = 0 ∧ m * (i + 5301) + 1 < 596 ^ 2 ∧
      (m * (i + 5301) + 1).Coprime (595).factorial := by
    decide +kernel
  obtain ⟨m, l, c, d, e, f⟩ := H (p - 5301) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at e f
  exact ⟨m, Nat.even_iff.2 d, c, by omega, P _ f (by nlinarith) e⟩
