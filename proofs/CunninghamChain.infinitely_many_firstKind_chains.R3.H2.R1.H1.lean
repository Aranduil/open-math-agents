-- Credit: @GusEllerm

import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R3_H2_R1

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R3_H2_R1.H1 :=
  fun _ _ h1 h2 => False.elim (h2 h1)
