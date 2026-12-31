import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1

/-! Kernel check of certificate rows 1728 through 3071. -/
namespace E19FramePairsH3
open E19FramePairs
open private checkRange cert from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_1728_96 : checkRange cert 1728 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_1824_96 : checkRange cert 1824 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_1920_96 : checkRange cert 1920 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_2016_96 : checkRange cert 2016 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_2112_96 : checkRange cert 2112 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_2208_96 : checkRange cert 2208 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_2304_96 : checkRange cert 2304 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_2400_96 : checkRange cert 2400 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_2496_96 : checkRange cert 2496 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_2592_96 : checkRange cert 2592 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_2688_96 : checkRange cert 2688 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_2784_96 : checkRange cert 2784 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_2880_96 : checkRange cert 2880 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_2976_96 : checkRange cert 2976 96 = true := by decide +kernel

theorem checked_range : checkRange cert 1728 1344 = true := by
  have h := c_1728_96
  have h : checkRange cert 1728 192 = true := checkRange_add rfl rfl h c_1824_96
  have h : checkRange cert 1728 288 = true := checkRange_add rfl rfl h c_1920_96
  have h : checkRange cert 1728 384 = true := checkRange_add rfl rfl h c_2016_96
  have h : checkRange cert 1728 480 = true := checkRange_add rfl rfl h c_2112_96
  have h : checkRange cert 1728 576 = true := checkRange_add rfl rfl h c_2208_96
  have h : checkRange cert 1728 672 = true := checkRange_add rfl rfl h c_2304_96
  have h : checkRange cert 1728 768 = true := checkRange_add rfl rfl h c_2400_96
  have h : checkRange cert 1728 864 = true := checkRange_add rfl rfl h c_2496_96
  have h : checkRange cert 1728 960 = true := checkRange_add rfl rfl h c_2592_96
  have h : checkRange cert 1728 1056 = true := checkRange_add rfl rfl h c_2688_96
  have h : checkRange cert 1728 1152 = true := checkRange_add rfl rfl h c_2784_96
  have h : checkRange cert 1728 1248 = true := checkRange_add rfl rfl h c_2880_96
  have h : checkRange cert 1728 1344 = true := checkRange_add rfl rfl h c_2976_96
  exact h

end E19FramePairsH3

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 :=
  E19FramePairsH3.checked_range
