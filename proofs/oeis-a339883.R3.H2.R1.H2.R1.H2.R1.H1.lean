import OMAReductions.R_oeis_a339883_R3_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a339883

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a339883_R3_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a339883_R3_H2_R1_H2_R1_H2_R1.H1
  intro x hlo hhi hs _
  have h : ∀ i : Fin 600, ¬ IsStart (601 + i.val) := by
    unfold IsStart
    decide +kernel
  exact absurd (show IsStart (601 + (x - 601)) by rw [show 601 + (x - 601) = x by omega]; exact hs) (h ⟨x - 601, by omega⟩)
