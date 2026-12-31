import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1

/-! Kernel check of certificate rows 0 through 767. -/
namespace E19FramePairsH1
open E19FramePairs
open private checkRange cert from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_0_48 : checkRange cert 0 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_48_48 : checkRange cert 48 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_96_48 : checkRange cert 96 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_144_48 : checkRange cert 144 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_192_48 : checkRange cert 192 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_240_48 : checkRange cert 240 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_288_48 : checkRange cert 288 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_336_48 : checkRange cert 336 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_384_48 : checkRange cert 384 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_432_48 : checkRange cert 432 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_480_48 : checkRange cert 480 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_528_48 : checkRange cert 528 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_576_48 : checkRange cert 576 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_624_48 : checkRange cert 624 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_672_48 : checkRange cert 672 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
private theorem c_720_48 : checkRange cert 720 48 = true := by decide +kernel

theorem checked_range : checkRange cert 0 768 = true := by
  have h := c_0_48
  have h : checkRange cert 0 96 = true := checkRange_add rfl rfl h c_48_48
  have h : checkRange cert 0 144 = true := checkRange_add rfl rfl h c_96_48
  have h : checkRange cert 0 192 = true := checkRange_add rfl rfl h c_144_48
  have h : checkRange cert 0 240 = true := checkRange_add rfl rfl h c_192_48
  have h : checkRange cert 0 288 = true := checkRange_add rfl rfl h c_240_48
  have h : checkRange cert 0 336 = true := checkRange_add rfl rfl h c_288_48
  have h : checkRange cert 0 384 = true := checkRange_add rfl rfl h c_336_48
  have h : checkRange cert 0 432 = true := checkRange_add rfl rfl h c_384_48
  have h : checkRange cert 0 480 = true := checkRange_add rfl rfl h c_432_48
  have h : checkRange cert 0 528 = true := checkRange_add rfl rfl h c_480_48
  have h : checkRange cert 0 576 = true := checkRange_add rfl rfl h c_528_48
  have h : checkRange cert 0 624 = true := checkRange_add rfl rfl h c_576_48
  have h : checkRange cert 0 672 = true := checkRange_add rfl rfl h c_624_48
  have h : checkRange cert 0 720 = true := checkRange_add rfl rfl h c_672_48
  have h : checkRange cert 0 768 = true := checkRange_add rfl rfl h c_720_48
  exact h

end E19FramePairsH1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 :=
  E19FramePairsH1.checked_range
