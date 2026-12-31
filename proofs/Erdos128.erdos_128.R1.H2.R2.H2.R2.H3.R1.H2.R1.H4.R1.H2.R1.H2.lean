import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H4_R1_H2_R1

-- Step Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H2.R1.H4.R1.H2.R1.H2: hypothesis H2 of reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H2.R1.H4.R1.H2.R1
-- Credit: @sturdy4days

/-! For a graph on the empty type, the empty set has the required size and edge count. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro V _ G _ h
  have : IsEmpty V := not_nonempty_iff.mp h
  have he : (G.induce (∅ : Set V)).edgeSet = ∅ := Set.eq_empty_of_isEmpty _
  dsimp only
  intros
  exact ⟨∅, by simp, by simp [he]⟩
