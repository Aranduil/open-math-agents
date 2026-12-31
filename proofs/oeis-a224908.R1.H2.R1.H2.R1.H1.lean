import OMAReductions.R_oeis_a224908_R1_H2_R1_H2_R1

-- Step oeis-a224908.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a224908.R1.H2.R1.H2.R1
-- Credit: @s618392

-- x coprime to 225! with 225 < x < 226 ^ 2 is prime; the kernel finds q for each odd p.
theorem OMA.solution : OMA.R_oeis_a224908_R1_H2_R1_H2_R1.H1 := by
  intro p a b c
  have P : ∀ x, x.Coprime (225).factorial → 225 < x → x < 226 ^ 2 → x.Prime := fun x h u v =>
    by_contra fun g => by
      have := Nat.pow_le_pow_left ((Nat.coprime_factorial_iff (show x ≠ 1 by omega)).1 h) 2
      have := Nat.minFac_sq_le_self (by omega) g
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reducePow] at *
      omega
  have h : ∀ i : Fin 300, (25151 + i.1) % 2 = 1 → ∃ q : Fin 422, 225 < q.1 ∧
      q.1.Coprime (225).factorial ∧ (25151 + i.1 + q.1 + 1).Coprime (225).factorial := by
    decide +kernel
  obtain ⟨q, d, e, f⟩ := h ⟨p - 25151, by omega⟩ (by
    have := Nat.odd_iff.mp (c.odd_of_ne_two (by omega)); simp only; omega)
  simp only [show 25151 + (p - 25151) = p by omega] at f
  exact ⟨q, P _ e d (by omega), by omega, P _ f (by omega) (by omega)⟩
