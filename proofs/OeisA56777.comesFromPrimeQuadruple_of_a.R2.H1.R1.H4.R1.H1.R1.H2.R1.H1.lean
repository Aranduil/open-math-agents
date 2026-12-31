import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R1_H1_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/- The two factors lie in the same residue class, so their strict
ordering puts the cubed factor at least four above the smaller one. -/

theorem OMA.solution :
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro n p q b _ hi _ _ _ _ _ _ _ _ _ _ hpq hp hq hb he
  have hmin : 3 * 7 ^ 3 ≤ n + 12 := by
    rw [he]
    apply Nat.mul_le_mul (by omega : 3 ≤ p)
    exact (Nat.pow_le_pow_left (by omega : 7 ≤ q) 3).trans
      (Nat.pow_le_pow_right (by omega) hb)
  omega
