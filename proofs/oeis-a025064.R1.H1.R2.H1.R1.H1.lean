import OMAReductions.R_oeis_a025064_R1_H1_R2_H1_R1

-- Proof oeis-a025064.R1.H1.R2.H1.R1.H1:
-- Vacuous: the hypotheses assert both q ≤ 300 and 924 < q.
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution : OMA.R_oeis_a025064_R1_H1_R2_H1_R1.H1 := by
  intro q hq _ hgt _
  omega
