import OMAReductions.R_Erdos87_erdos_87_parts_ii_R1_H2_R2

-- Step Erdos87.erdos_87.parts.ii.R1.H2.R2.H1: hypothesis H1 of reduction Erdos87.erdos_87.parts.ii.R1.H2.R2
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402442 (parent reduction)
-- For each ordering the greedy cut yields a red and a blue support meeting
-- at one vertex. Counting the orders covered by each pair gives the weight bound.

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_ii_R1_H2_R2.H1 := by
  exact OMA.R_Erdos87_erdos_87_parts_ii_R1_H2_R2.support_bound

