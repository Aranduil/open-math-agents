import OMAReductions.R_oeis_a109783_R1_H1_R1_H2_R1

/-!
# Proof of oeis-a109783.R1.H1.R1.H2.R1.H1

The cumulative positive deviation bound for surviving branches at depth `K` is
established directly by `OMA.R_oeis_a109783_R1_H1_R1_H2_R1.cost` in the parent
reduction file.
-/

theorem OMA.solution : OMA.R_oeis_a109783_R1_H1_R1_H2_R1.H1 :=
  OMA.R_oeis_a109783_R1_H1_R1_H2_R1.cost
