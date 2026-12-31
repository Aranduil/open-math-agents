import OMAReductions.R_oeis_a241516_R1

theorem OMA.solution : OMA.R_oeis_a241516_R1.H1 := by
  unfold OMA.R_oeis_a241516_R1.H1
  intro p h2 hp
  have hp2 : p = 2 := (Nat.Prime.even_iff hp).mp (Nat.even_iff.mpr h2)
  subst hp2
  refine ⟨0, ?_, ?_⟩
  · have : OMA.S_oeis_a241516.partNum 0 = 1 := by
      unfold OMA.S_oeis_a241516.partNum
      rw [Fintype.card_eq_one_iff]
      exact ⟨Nat.Partition.indiscrete 0, fun x => Subsingleton.elim _ _⟩
    omega
  · have : OMA.S_oeis_a241516.partNum 0 = 1 := by
      unfold OMA.S_oeis_a241516.partNum
      rw [Fintype.card_eq_one_iff]
      exact ⟨Nat.Partition.indiscrete 0, fun x => Subsingleton.elim _ _⟩
    rw [this]
    simp
