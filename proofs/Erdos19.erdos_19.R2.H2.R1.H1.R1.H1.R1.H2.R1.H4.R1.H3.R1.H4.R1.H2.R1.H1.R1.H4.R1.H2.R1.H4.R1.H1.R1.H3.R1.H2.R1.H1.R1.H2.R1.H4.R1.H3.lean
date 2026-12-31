import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
open private SubA0E0Decide.maskToForb SubA0E0Decide.or10 SubA0E0Decide.checkEwTree SubA0E0Decide.checkPairV7
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1

set_option maxHeartbeats 4000000 in
private lemma c1 : SubA0E0Decide.checkEwTree 12 11 1 165 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c2 : SubA0E0Decide.checkEwTree 12 11 2 165 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c3 : SubA0E0Decide.checkEwTree 12 11 3 165 9 0 = false := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma c4 : SubA0E0Decide.checkEwTree 12 11 4 165 9 0 = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  unfold OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 SubA0E0Decide.checkPairV7
  dsimp only
  rw [show SubA0E0Decide.or10 (SubA0E0Decide.maskToForb 12) (SubA0E0Decide.maskToForb 11) = 165 by decide, c1, c2, c3, c4]
  rfl
