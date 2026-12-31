import OMAReductions.R_oeis_a007850_R1_H3_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a007850_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hle _ _ _ hcard _
  have hsub : n.primeFactors ⊆ Finset.range (n + 1) := by
    intro p hp
    rw [Finset.mem_range]
    rcases Nat.mem_primeFactors.mp hp with ⟨_, hdvd, hne⟩
    exact Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd)
  have hc : n.primeFactors.card ≤ (Finset.range (n + 1)).card := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  omega
