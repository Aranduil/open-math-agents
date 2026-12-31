import OMAReductions.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H4_R1_H2_R1

/-!
# Proof of `ReconstructionConjecture.edge_reconstruction_conjecture.R1.H4.R1.H2.R1.H2`

If `V` is empty (`¬ Nonempty V`), then `Fintype.card V = 0`, contradicting `4 ≤ Fintype.card V`.
-/

theorem OMA.solution :
    OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H4_R1_H2_R1.H2 := by
  intro V _ _ _ hne hcard
  have : IsEmpty V := not_nonempty_iff.mp hne
  have hzero : Fintype.card V = 0 := Fintype.card_eq_zero
  omega
