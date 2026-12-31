import OMAReductions.R_Erdos28_erdos_28_R3_H2_R2_H2_R1

-- Credit: @ordinarybob

/-!
# Proof of `Erdos28.erdos_28.R3.H2.R2.H2.R1.H2`

The hypotheses `¬ B.Nonempty` and `(0 : ℕ) ∈ B` are immediately contradictory.
-/

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R3_H2_R2_H2_R1.H2 := by
  intro B C hne h0
  exact absurd ⟨0, h0⟩ hne
