import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R2_H2_R1_H2_R1

-- In an odd-regular graph every vertex has odd degree.
-- The handshaking lemma then forces the order to be even.
theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro n Δ hn _ G _ _ hreg _ hodd
  have h : Even n := by
    simpa [hreg, hodd] using G.even_card_odd_degree_vertices
  exact (hn (Nat.even_iff.mp h)).elim
