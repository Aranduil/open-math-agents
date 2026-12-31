import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1
  intro z0 hh0 hh1
  exfalso
  exact hh1 hh0
