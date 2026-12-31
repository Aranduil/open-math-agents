import OMAReductions.R_oeis_a239546_R2_H1_R1_H2_R1_H1_R1

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a239546_R2_H1_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a239546_R2_H1_R1_H2_R1_H1_R1.H2
  intro m hlo hhi hp hodd
  exfalso
  have h : ∀ i : Fin 150, (451 + i.val) % 2 = 1 → ¬ (∑ d ∈ Nat.properDivisors (451 + i.val), d = 451 + i.val) := by
    decide +kernel
  obtain ⟨i, rfl⟩ : ∃ i, m = 451 + i := ⟨m - 451, by omega⟩
  exact h ⟨i, by omega⟩ (Nat.odd_iff.mp hodd) hp.1
