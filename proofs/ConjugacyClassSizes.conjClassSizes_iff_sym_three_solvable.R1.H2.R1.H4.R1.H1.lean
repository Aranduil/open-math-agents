import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R1_H2_R1_H4_R1

-- Credit: @Genbox

theorem OMA.solution : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R1_H2_R1_H4_R1.H1 := by
  intro G _ _ _ a b c hu ha hb hc h
  rw [Nat.card_eq_fintype_card] at h
  have hlow : 2^3 * 3^1 * 5^1 ≤ Fintype.card G := calc
    2^3 * 3^1 * 5^1 ≤ 2^a * 3^b * 5^c := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha)
        (Nat.pow_le_pow_right (by decide) hb))
      (Nat.pow_le_pow_right (by decide) hc)
    _ = Fintype.card G := h.symm
  exact False.elim ((by decide : ¬ (2^3 * 3^1 * 5^1 ≤ (10 : ℕ))) (hlow.trans hu))
