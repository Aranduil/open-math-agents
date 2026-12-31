import OMAReductions.R_oeis_a085068_R3_H2_R1_H2_R1

/-!
# Proof of oeis-a085068.R3.H2.R1.H2.R1.H1

Applies the packing lemma `OMA.R_oeis_a085068_R3_H2_R1_H2_R1.packing` established in the
parent reduction.
-/

theorem OMA.solution : OMA.R_oeis_a085068_R3_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a085068_R3_H2_R1_H2_R1.packing
