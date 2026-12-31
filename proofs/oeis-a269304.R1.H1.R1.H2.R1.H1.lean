import OMAReductions.R_oeis_a269304_R1_H1_R1_H2_R1

open OMA.S_oeis_a269304

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a269304_R1_H1_R1_H2_R1.H1 := by
  intro y h1 h2 _
  have key : ∀ j : Fin 25, (step (12 * j.val + 5)) % 6 ≠ 5 ∨ (step (step (12 * j.val + 5))) % 6 ≠ 5 := by
    decide +kernel
  have e : y = 12 * (y / 12) + 5 := by omega
  rcases key ⟨y / 12, by omega⟩ with h | h
  · exact ⟨1, by rw [e]; exact h⟩
  · exact ⟨2, by rw [e]; exact h⟩
