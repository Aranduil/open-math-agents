import OMAReductions.R_oeis_a339676_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Step oeis-a339676.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a339676.R1.H2.R1.H2.R1.H3.R1.H1.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/693b236f67ca8f1079df4e65b62cb0edd898735d/reductions/oeis-a339676.R1.H2.R1.H2.R1.H3.R1.H1.R1.lean

theorem OMA.solution : OMA.R_oeis_a339676_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro n k hlo _ _ hhi
  have h : False := by omega
  exact h.elim
