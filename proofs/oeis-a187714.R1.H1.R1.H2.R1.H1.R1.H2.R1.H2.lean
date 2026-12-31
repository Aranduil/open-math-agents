import OMAReductions.R_oeis_a187714_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a187714.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a187714.R1.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a187714_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a187714_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2
  repeat (first | intro h | refine ⟨0, ?_⟩)
  exfalso
  first | omega | tauto
