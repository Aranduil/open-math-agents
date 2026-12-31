import OMAReductions.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H2_R1

/-!
Proof of `Bunyakovsky.bunyakovsky_conjecture.R1.H2.R2.H2.R1.H2` from the contradiction
`¬ Nonempty (ℤ[X])`.
-/

theorem OMA.solution : OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H2_R1.H2 := by
  intro g hne
  exact (hne ⟨g⟩).elim
