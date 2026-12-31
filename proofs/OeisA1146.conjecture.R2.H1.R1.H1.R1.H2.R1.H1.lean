import OMAReductions.R_OeisA1146_conjecture_R2_H1_R1_H1_R1_H2_R1

-- Credit: @vavo

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem finite_check : ∀ i : Fin 300,
    ¬ ((i.val + 301) ^ 4 - 1 ∣ 2 ^ (i.val + 301) - 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA1146_conjecture_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro k q lo hi _ _ hd
  let i : Fin 300 := ⟨k - 301, by omega⟩
  have eq : i.val + 301 = k := by dsimp [i]; omega
  have h := finite_check i
  rw [eq] at h
  exact (h hd).elim
