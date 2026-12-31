import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1_H1_R1_H1_R1_H2_R1

/- The hypotheses are contradictory: r ≤ 600, r ∈ S, and every element of S is at least 2626. -/

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  delta OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1_H1_R1_H1_R1_H2_R1.H1
  intro r _ h2 _
  refine ⟨0, ?_⟩
  intro n _ _ S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr _ _ _ _ _ _ _ _ _ _ hbig
  exfalso
  have hb : 2626 ≤ r := hbig r hr
  have hle : 2626 ≤ 600 := Nat.le_trans hb h2
  exact (by decide : ¬ (2626 ≤ 600)) hle
