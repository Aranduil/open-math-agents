import OMAReductions.R_oeis_a292084_R1_H2_R1_H2_R1

-- Step oeis-a292084.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a292084.R1.H2.R1.H2.R1
-- Credit: @s618392

-- x coprime to m! with m < x < (m + 1) ^ 2 is prime; the kernel finds q and p = ((2n-1)q-1)/2.
theorem OMA.solution : OMA.R_oeis_a292084_R1_H2_R1_H2_R1.H1 := by
  intro n a b c
  have P : ∀ x m, x.Coprime m.factorial → 0 < m → m < x → x < (m + 1) ^ 2 → x.Prime := fun x m h _ u v =>
    by_contra fun g => by
      have := Nat.pow_le_pow_left ((Nat.coprime_factorial_iff (show x ≠ 1 by omega)).1 h) 2
      have := Nat.minFac_sq_le_self (by omega) g
      simp only [Nat.succ_eq_add_one] at *
      omega
  have h : ∀ i : Fin 150, ∃ q : Fin 1802, q.1 % 4 = 3 ∧ q.1 ≤ 4 * (153 + 2 * i.1) - 3 ∧
      q.1.Coprime (q.1 - 1).factorial ∧ (305 + 4 * i.1) * q.1 % 2 = 1 ∧
      900 < ((305 + 4 * i.1) * q.1 - 1) / 2 ∧
      (((305 + 4 * i.1) * q.1 - 1) / 2).Coprime (900).factorial := by
    decide +kernel
  obtain ⟨q, d, e, f, g, k, l⟩ := h ⟨(n - 153) / 2, by omega⟩
  simp only [show 153 + 2 * ((n - 153) / 2) = n by omega,
    show 305 + 4 * ((n - 153) / 2) = 2 * n - 1 by omega] at e g k l
  have : 3 ≤ q.1 := by omega
  have : (2 * n - 1) * q ≤ 901 * 1801 := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨_, q, P _ 900 l (by omega) k (by omega), P _ _ f (by omega) (by omega) (by rw [Nat.sub_add_cancel (by omega)]; nlinarith), d, e, by omega⟩
