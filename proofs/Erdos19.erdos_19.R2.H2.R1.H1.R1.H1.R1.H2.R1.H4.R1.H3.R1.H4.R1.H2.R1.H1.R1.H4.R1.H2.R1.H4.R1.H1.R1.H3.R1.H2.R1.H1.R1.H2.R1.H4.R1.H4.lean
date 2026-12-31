import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
open private SubA0E0Decide.maskToForb SubA0E0Decide.or10 SubA0E0Decide.checkEwTree SubA0E0Decide.checkPairV7
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1

set_option maxHeartbeats 4000000 in
private lemma c1 : SubA0E0Decide.checkEwTree 13 19 1 207 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2 : SubA0E0Decide.checkEwTree 13 19 2 207 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3 : SubA0E0Decide.checkEwTree 13 19 3 207 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4 : SubA0E0Decide.checkEwTree 13 19 4 207 9 0 = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 13) (SubA0E0Decide.maskToForb 19) = 207 by decide, c1, c2, c3, c4]
  rfl
