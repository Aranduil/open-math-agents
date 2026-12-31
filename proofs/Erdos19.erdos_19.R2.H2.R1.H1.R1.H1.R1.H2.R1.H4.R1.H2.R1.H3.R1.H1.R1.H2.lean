import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1

/-! Kernel check of certificate rows 768 through 1727. -/
namespace E19FramePairsH2
open E19FramePairs
open private checkRange cert from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_768_48 : checkRange cert 768 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_816_48 : checkRange cert 816 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_864_48 : checkRange cert 864 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_912_48 : checkRange cert 912 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_960_48 : checkRange cert 960 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_1008_48 : checkRange cert 1008 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_1056_48 : checkRange cert 1056 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_1104_48 : checkRange cert 1104 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_1152_48 : checkRange cert 1152 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_1200_48 : checkRange cert 1200 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_1248_48 : checkRange cert 1248 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_1296_48 : checkRange cert 1296 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_1344_48 : checkRange cert 1344 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_1392_48 : checkRange cert 1392 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_1440_48 : checkRange cert 1440 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_1488_48 : checkRange cert 1488 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_1536_48 : checkRange cert 1536 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_1584_48 : checkRange cert 1584 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_1632_48 : checkRange cert 1632 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_1680_48 : checkRange cert 1680 48 = true := by decide +kernel

theorem checked_range : checkRange cert 768 960 = true := by
  have h := c_768_48
  have h : checkRange cert 768 96 = true := checkRange_add rfl rfl h c_816_48
  have h : checkRange cert 768 144 = true := checkRange_add rfl rfl h c_864_48
  have h : checkRange cert 768 192 = true := checkRange_add rfl rfl h c_912_48
  have h : checkRange cert 768 240 = true := checkRange_add rfl rfl h c_960_48
  have h : checkRange cert 768 288 = true := checkRange_add rfl rfl h c_1008_48
  have h : checkRange cert 768 336 = true := checkRange_add rfl rfl h c_1056_48
  have h : checkRange cert 768 384 = true := checkRange_add rfl rfl h c_1104_48
  have h : checkRange cert 768 432 = true := checkRange_add rfl rfl h c_1152_48
  have h : checkRange cert 768 480 = true := checkRange_add rfl rfl h c_1200_48
  have h : checkRange cert 768 528 = true := checkRange_add rfl rfl h c_1248_48
  have h : checkRange cert 768 576 = true := checkRange_add rfl rfl h c_1296_48
  have h : checkRange cert 768 624 = true := checkRange_add rfl rfl h c_1344_48
  have h : checkRange cert 768 672 = true := checkRange_add rfl rfl h c_1392_48
  have h : checkRange cert 768 720 = true := checkRange_add rfl rfl h c_1440_48
  have h : checkRange cert 768 768 = true := checkRange_add rfl rfl h c_1488_48
  have h : checkRange cert 768 816 = true := checkRange_add rfl rfl h c_1536_48
  have h : checkRange cert 768 864 = true := checkRange_add rfl rfl h c_1584_48
  have h : checkRange cert 768 912 = true := checkRange_add rfl rfl h c_1632_48
  have h : checkRange cert 768 960 = true := checkRange_add rfl rfl h c_1680_48
  exact h

end E19FramePairsH2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 :=
  E19FramePairsH2.checked_range
