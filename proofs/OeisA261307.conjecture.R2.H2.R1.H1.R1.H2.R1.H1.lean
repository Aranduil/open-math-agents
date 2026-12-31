import OMAReductions.R_OeisA261307_conjecture_R2_H2_R1_H1_R1_H2_R1

-- Credit: @vavo

open OeisA261307

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem nonzero : ∀ i : Fin 300, a (301+i.val) ≠ 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA261307_conjecture_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro m q S k lo hi _ zero
  let i : Fin 300 := ⟨m-301, by omega⟩
  have e : 301+i.val = m := by simp only [i]; omega
  exact False.elim (nonzero i (e.symm ▸ zero))
