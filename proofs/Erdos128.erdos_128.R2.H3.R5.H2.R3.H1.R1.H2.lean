import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R3_H1_R1

theorem OMA.solution :
    OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R3_H1_R1.H2 := by
  intro V _ _ G _ hne _ hcard
  have : IsEmpty V := not_nonempty_iff.mp hne
  have h0 : Fintype.card V = 0 := Fintype.card_eq_zero
  have : IsEmpty (Fin (Fintype.card V)) := ⟨fun i => by have := i.isLt; omega⟩
  have h : {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < 0} = ∅ := Set.eq_empty_of_isEmpty _
  rw [h, Set.ncard_empty] at hcard
  omega
