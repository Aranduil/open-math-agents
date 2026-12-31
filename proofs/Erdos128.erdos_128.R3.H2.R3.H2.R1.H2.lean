import OMAReductions.R_Erdos128_erdos_128_R3_H2_R3_H2_R1

/-!
# Proof of `Erdos128.erdos_128.R3.H2.R3.H2.R1.H2`

The hypothesis `∃ z : V, 3 * (G.neighborFinset z).card < Fintype.card V` exhibits an element of `V`,
contradicting `¬ Nonempty V`.
-/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H2_R3_H2_R1.H2 := by
  intro _ _ _ _ _ hne _ _ _ _ _ _ _ _ _ hz
  rcases hz with ⟨z, _⟩
  exact (hne ⟨z⟩).elim
