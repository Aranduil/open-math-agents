import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H1_R1_H2_R1
import Mathlib

open private OMA.R_mo_191889_R3_H3_R1.compositeIndex
  OMA.R_mo_191889_R3_H3_R1.block
  OMA.R_mo_191889_R3_H3_R1.block_sound
  from OMAReductions.R_mo_191889_R3_H3_R1

private abbrev B := OMA.R_mo_191889_R3_H3_R1.block OMA.R_mo_191889_R3_H3_R1.compositeIndex
private abbrev R (l h : ℕ) := ∀ i : ℕ, l ≤ i → i < h → OMA.R_mo_191889_R3_H3_R1.compositeIndex i = true
private theorem seg {l n : ℕ} (h : B l n = true) : R l (l+2^n) :=
  fun _ lo hi => OMA.R_mo_191889_R3_H3_R1.block_sound h lo hi
private theorem joinSeg {l m h : ℕ} (a : R l m) (b : R m h) : R l h := by
  intro i il ih
  rcases lt_or_ge i m with e|e
  · exact a i il e
  · exact b i e ih

private theorem c0 : B 793919 12 = true := by decide +kernel
private theorem c1 : B 798015 12 = true := by decide +kernel
private theorem c2 : B 802111 12 = true := by decide +kernel
private theorem c3 : B 806207 12 = true := by decide +kernel
private theorem c4 : B 810303 12 = true := by decide +kernel
private theorem c5 : B 814399 12 = true := by decide +kernel
private theorem c6 : B 818495 12 = true := by decide +kernel
private theorem c7 : B 822591 12 = true := by decide +kernel
private theorem c8 : B 826687 12 = true := by decide +kernel
private theorem c9 : B 830783 12 = true := by decide +kernel
private theorem c10 : B 834879 12 = true := by decide +kernel
private theorem c11 : B 838975 12 = true := by decide +kernel
private theorem c12 : B 843071 12 = true := by decide +kernel
private theorem c13 : B 847167 12 = true := by decide +kernel
private theorem c14 : B 851263 12 = true := by decide +kernel
private theorem c15 : B 855359 12 = true := by decide +kernel
private theorem c16 : B 859455 12 = true := by decide +kernel
private theorem c17 : B 863551 12 = true := by decide +kernel
private theorem c18 : B 867647 12 = true := by decide +kernel
private theorem c19 : B 871743 12 = true := by decide +kernel
private theorem c20 : B 875839 12 = true := by decide +kernel
private theorem c21 : B 879935 12 = true := by decide +kernel
private theorem c22 : B 884031 12 = true := by decide +kernel
private theorem c23 : B 888127 12 = true := by decide +kernel
private theorem c24 : B 892223 12 = true := by decide +kernel
private theorem c25 : B 896319 12 = true := by decide +kernel
private theorem c26 : B 900415 12 = true := by decide +kernel
private theorem c27 : B 904511 12 = true := by decide +kernel
private theorem c28 : B 908607 12 = true := by decide +kernel
private theorem c29 : B 912703 12 = true := by decide +kernel
private theorem c30 : B 916799 12 = true := by decide +kernel
private theorem c31 : B 920895 12 = true := by decide +kernel
private theorem c32 : B 924991 12 = true := by decide +kernel
private theorem c33 : B 929087 12 = true := by decide +kernel
private theorem c34 : B 933183 12 = true := by decide +kernel
private theorem c35 : B 937279 12 = true := by decide +kernel
private theorem c36 : B 941375 12 = true := by decide +kernel
private theorem c37 : B 945471 12 = true := by decide +kernel
private theorem c38 : B 949567 12 = true := by decide +kernel
private theorem c39 : B 953663 12 = true := by decide +kernel
private theorem c40 : B 957759 12 = true := by decide +kernel
private theorem c41 : B 961855 12 = true := by decide +kernel
private theorem c42 : B 965951 12 = true := by decide +kernel
private theorem c43 : B 970047 12 = true := by decide +kernel
private theorem c44 : B 974143 12 = true := by decide +kernel
private theorem c45 : B 978239 12 = true := by decide +kernel
private theorem c46 : B 982335 12 = true := by decide +kernel
private theorem c47 : B 986431 12 = true := by decide +kernel
private theorem c48 : B 990527 12 = true := by decide +kernel
private theorem c49 : B 994623 12 = true := by decide +kernel
private theorem c50 : B 998719 12 = true := by decide +kernel
private theorem c51 : B 1002815 12 = true := by decide +kernel
private theorem c52 : B 1006911 12 = true := by decide +kernel
private theorem c53 : B 1011007 12 = true := by decide +kernel
private theorem c54 : B 1015103 12 = true := by decide +kernel
private theorem c55 : B 1019199 12 = true := by decide +kernel
private theorem c56 : B 1023295 12 = true := by decide +kernel
private theorem c57 : B 1027391 12 = true := by decide +kernel
private theorem c58 : B 1031487 12 = true := by decide +kernel
private theorem c59 : B 1035583 12 = true := by decide +kernel
private theorem c60 : B 1039679 12 = true := by decide +kernel
private theorem c61 : B 1043775 12 = true := by decide +kernel
private theorem c62 : B 1047871 12 = true := by decide +kernel
private theorem c63 : B 1051967 12 = true := by decide +kernel
private theorem c64 : B 1056063 12 = true := by decide +kernel
private theorem c65 : B 1060159 12 = true := by decide +kernel
private theorem c66 : B 1064255 12 = true := by decide +kernel
private theorem c67 : B 1068351 12 = true := by decide +kernel
private theorem c68 : B 1072447 12 = true := by decide +kernel
private theorem c69 : B 1076543 12 = true := by decide +kernel
private theorem c70 : B 1080639 12 = true := by decide +kernel
private theorem c71 : B 1084735 12 = true := by decide +kernel
private theorem c72 : B 1088831 12 = true := by decide +kernel
private theorem c73 : B 1092927 12 = true := by decide +kernel
private theorem c74 : B 1097023 12 = true := by decide +kernel
private theorem c75 : B 1101119 12 = true := by decide +kernel
private theorem c76 : B 1105215 12 = true := by decide +kernel
private theorem c77 : B 1109311 12 = true := by decide +kernel
private theorem c78 : B 1113407 12 = true := by decide +kernel
private theorem c79 : B 1117503 12 = true := by decide +kernel
private theorem c80 : B 1121599 12 = true := by decide +kernel
private theorem c81 : B 1125695 11 = true := by decide +kernel
private theorem c82 : B 1127743 9 = true := by decide +kernel
private theorem c83 : B 1128255 6 = true := by decide +kernel
private theorem c84 : B 1128319 5 = true := by decide +kernel
private theorem c85 : B 1128351 4 = true := by decide +kernel
private theorem c86 : B 1128367 3 = true := by decide +kernel
private theorem c87 : B 1128375 1 = true := by decide +kernel
private theorem c88 : B 1128377 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H1_R1_H2_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))) (joinSeg (seg c80) (joinSeg (seg c81) (seg c82)))) (joinSeg (joinSeg (seg c83) (joinSeg (seg c84) (seg c85))) (joinSeg (seg c86) (joinSeg (seg c87) (seg c88))))))))
