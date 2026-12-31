import OMAReductions.R_PartitionParity_ono_polynomial_R1_H1_R1_H2_R1

/-!
Proof of `PartitionParity.ono.polynomial.R1.H1.R1.H2.R1.H2` from the contradiction `¬ Nonempty (ℕ[X])`.
-/

theorem OMA.solution : OMA.R_PartitionParity_ono_polynomial_R1_H1_R1_H2_R1.H2 := by
  intro P hne
  exact (hne ⟨P⟩).elim
