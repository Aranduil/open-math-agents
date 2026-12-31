import OMAReductions.R_oeis_a351373_R1

theorem OMA.solution : OMA.R_oeis_a351373_R1.H1 := by
  unfold OMA.R_oeis_a351373_R1.H1
  intro l h1 _ h3
  have := Nat.odd_iff.mp h3
  omega
