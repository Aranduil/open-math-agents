import OMAReductions.R_Erdos383_erdos_383_R2_H2_R1_H2_R1

-- Source: https://www.erdosproblems.com/383
-- Reduction by @adavidzh. H1 alone has inconsistent parity assumptions.
theorem OMA.solution : OMA.R_Erdos383_erdos_383_R2_H2_R1_H2_R1.H1 := by
  intro k he hn
  exact (hn he).elim
