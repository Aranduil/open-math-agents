import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-! Verify one quarter of the color group search. -/

open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.checkQuarter from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
open OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1 (checkQuarter)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem checked0 : checkQuarter 0 0 = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem checked1 : checkQuarter 0 1 = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem checked2 : checkQuarter 0 2 = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem quarterProof : (n : Nat) → n < 3 → checkQuarter 0 n = true
  | 0, _ => checked0
  | 1, _ => checked1
  | 2, _ => checked2
  | n + 3, h => False.elim (by omega)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 :=
  fun i => quarterProof i.val i.isLt
