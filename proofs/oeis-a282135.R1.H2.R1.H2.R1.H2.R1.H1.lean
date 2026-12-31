import OMAReductions.R_oeis_a282135_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a282135.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a282135.R1.H2.R1.H2.R1.H2.R1
-- Credit: @s618392

-- The kernel finds x with 6x + 1 and 6(k - x) + 1 coprime to 54!, so prime (both are < 55²).
theorem OMA.solution : OMA.R_oeis_a282135_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k a b _ _
  have h : ∀ i : Fin 300, ∃ x : Fin 250, 8 < x.1 ∧ 2 * x.1 < 201 + i.1 ∧
      (6 * x.1 + 1).Coprime (54).factorial ∧ (6 * (201 + i.1 - x.1) + 1).Coprime (54).factorial := by
    decide +kernel
  obtain ⟨x, c, d, e, f⟩ := h ⟨k - 201, by omega⟩
  simp only [show 201 + (k - 201) = k by omega] at d f
  have p : ∀ n, 54 < n → n < 3025 → n.Coprime (54).factorial → n.Prime := fun n u v w =>
    by_contra fun g => by
      have := (Nat.coprime_factorial_iff (by omega)).1 w
      have := Nat.minFac_sq_le_self (by omega) g
      nlinarith
  exact ⟨x, k - x, p _ (by omega) (by omega) e, p _ (by omega) (by omega) f, by omega, by omega⟩
