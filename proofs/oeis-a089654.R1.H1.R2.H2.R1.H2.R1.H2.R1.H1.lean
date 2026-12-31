import OMAReductions.R_oeis_a089654_R1_H1_R2_H2_R1_H2_R1_H2_R1

-- Proof oeis-a089654.R1.H1.R2.H2.R1.H2.R1.H2.R1.H1:
-- Vacuous: n ≤ 638 implies 2 * n + 1 ≤ 1277 < 58389717721335,
-- contradicting (2 * n + 1) % 58389717721335 = 0.
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution :
    OMA.R_oeis_a089654_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hhi _ hmod _
  have hlt : 2 * n + 1 < 58389717721335 := by linarith
  have heq : (2 * n + 1) % 58389717721335 = 2 * n + 1 := Nat.mod_eq_of_lt hlt
  rw [heq] at hmod
  exact Nat.succ_ne_zero (2 * n) hmod
