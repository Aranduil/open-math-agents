import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1

/-! Verify q=0 triples 0..27. -/

open private C00EightProof_EightPotentialEnumerate.checkWindow from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1
open C00EightProof_EightPotentialEnumerate (checkWindow)

set_option maxHeartbeats 8000000 in
private theorem atTriple0 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 0 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple1 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 1 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple2 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 2 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple3 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 3 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple4 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 4 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple5 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 5 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple6 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 6 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple7 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 7 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple8 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 8 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple9 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 9 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple10 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 10 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple11 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 11 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple12 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 12 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple13 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 13 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple14 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 14 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple15 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 15 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple16 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 16 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple17 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 17 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple18 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 18 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple19 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 19 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple20 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 20 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple21 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 21 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple22 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 22 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple23 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 23 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple24 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 24 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple25 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 25 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple26 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 26 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem atTriple27 : checkWindow OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.witnesses0 0 27 1 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.H1 := by
  intro i hi
  fin_cases i
  · exact atTriple0
  · exact atTriple1
  · exact atTriple2
  · exact atTriple3
  · exact atTriple4
  · exact atTriple5
  · exact atTriple6
  · exact atTriple7
  · exact atTriple8
  · exact atTriple9
  · exact atTriple10
  · exact atTriple11
  · exact atTriple12
  · exact atTriple13
  · exact atTriple14
  · exact atTriple15
  · exact atTriple16
  · exact atTriple17
  · exact atTriple18
  · exact atTriple19
  · exact atTriple20
  · exact atTriple21
  · exact atTriple22
  · exact atTriple23
  · exact atTriple24
  · exact atTriple25
  · exact atTriple26
  · exact atTriple27
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
