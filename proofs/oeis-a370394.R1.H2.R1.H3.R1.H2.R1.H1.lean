import OMAReductions.R_oeis_a370394_R1_H2_R1_H3_R1_H2_R1

-- Proof oeis-a370394.R1.H2.R1.H3.R1.H2.R1.H1:
-- Vacuous: n ≤ 300 contradicts n % 486 = 405.
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution : OMA.R_oeis_a370394_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n hle hmod _
  omega
