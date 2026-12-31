import OMAReductions.R_oeis_a090531_R1_H1_R1

-- Step oeis-a090531.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a090531.R1.H1.R1
-- Credit: @s618392

-- x coprime to 241! with 241 < x < 242 ^ 2 is prime; the kernel finds m = d t with m ± 1 such.
theorem OMA.solution : OMA.R_oeis_a090531_R1_H1_R1.H1 := by
  intro d a s b
  have P : ∀ x, x.Coprime (241).factorial → 241 < x → x < 242 ^ 2 → x.Prime := fun x h u v =>
    by_contra fun g => by
      have := Nat.pow_le_pow_left ((Nat.coprime_factorial_iff (show x ≠ 1 by omega)).1 h) 2
      have := Nat.minFac_sq_le_self (by omega) g
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reducePow] at *
      omega
  have h : ∀ i : Fin 301, 0 < i.1 → ¬ i.1 ∣ (8).factorial → ∃ t : Fin 259, 242 < i.1 * t.1 ∧
      i.1 * t.1 < 58563 ∧ (i.1 * t.1 - 1).Coprime (241).factorial ∧
      (i.1 * t.1 + 1).Coprime (241).factorial := by
    decide +kernel
  obtain ⟨t, c, e, f, g⟩ := h ⟨d, by omega⟩ (Nat.pos_of_ne_zero (by rintro rfl; exact not_squarefree_zero s)) b
  simp only at c e f g
  exact ⟨d * t, by omega, ⟨t, rfl⟩, P _ f (by omega) (by omega), P _ g (by omega) (by omega)⟩
