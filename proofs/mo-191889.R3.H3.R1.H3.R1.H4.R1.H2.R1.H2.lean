import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @vavo

-- Adapted from proofs/mo-191889.R3.H3.R1.H1.R1.H1.R1.H1.lean.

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

private theorem c0 : B 9824324 12 = true := by decide +kernel
private theorem c1 : B 9828420 12 = true := by decide +kernel
private theorem c2 : B 9832516 12 = true := by decide +kernel
private theorem c3 : B 9836612 12 = true := by decide +kernel
private theorem c4 : B 9840708 12 = true := by decide +kernel
private theorem c5 : B 9844804 12 = true := by decide +kernel
private theorem c6 : B 9848900 12 = true := by decide +kernel
private theorem c7 : B 9852996 12 = true := by decide +kernel
private theorem c8 : B 9857092 12 = true := by decide +kernel
private theorem c9 : B 9861188 12 = true := by decide +kernel
private theorem c10 : B 9865284 12 = true := by decide +kernel
private theorem c11 : B 9869380 12 = true := by decide +kernel
private theorem c12 : B 9873476 12 = true := by decide +kernel
private theorem c13 : B 9877572 12 = true := by decide +kernel
private theorem c14 : B 9881668 12 = true := by decide +kernel
private theorem c15 : B 9885764 12 = true := by decide +kernel
private theorem c16 : B 9889860 12 = true := by decide +kernel
private theorem c17 : B 9893956 12 = true := by decide +kernel
private theorem c18 : B 9898052 12 = true := by decide +kernel
private theorem c19 : B 9902148 12 = true := by decide +kernel
private theorem c20 : B 9906244 12 = true := by decide +kernel
private theorem c21 : B 9910340 12 = true := by decide +kernel
private theorem c22 : B 9914436 12 = true := by decide +kernel
private theorem c23 : B 9918532 12 = true := by decide +kernel
private theorem c24 : B 9922628 12 = true := by decide +kernel
private theorem c25 : B 9926724 12 = true := by decide +kernel
private theorem c26 : B 9930820 12 = true := by decide +kernel
private theorem c27 : B 9934916 12 = true := by decide +kernel
private theorem c28 : B 9939012 12 = true := by decide +kernel
private theorem c29 : B 9943108 12 = true := by decide +kernel
private theorem c30 : B 9947204 12 = true := by decide +kernel
private theorem c31 : B 9951300 12 = true := by decide +kernel
private theorem c32 : B 9955396 12 = true := by decide +kernel
private theorem c33 : B 9959492 12 = true := by decide +kernel
private theorem c34 : B 9963588 12 = true := by decide +kernel
private theorem c35 : B 9967684 12 = true := by decide +kernel
private theorem c36 : B 9971780 12 = true := by decide +kernel
private theorem c37 : B 9975876 12 = true := by decide +kernel
private theorem c38 : B 9979972 12 = true := by decide +kernel
private theorem c39 : B 9984068 12 = true := by decide +kernel
private theorem c40 : B 9988164 12 = true := by decide +kernel
private theorem c41 : B 9992260 12 = true := by decide +kernel
private theorem c42 : B 9996356 12 = true := by decide +kernel
private theorem c43 : B 10000452 12 = true := by decide +kernel
private theorem c44 : B 10004548 12 = true := by decide +kernel
private theorem c45 : B 10008644 12 = true := by decide +kernel
private theorem c46 : B 10012740 12 = true := by decide +kernel
private theorem c47 : B 10016836 12 = true := by decide +kernel
private theorem c48 : B 10020932 12 = true := by decide +kernel
private theorem c49 : B 10025028 12 = true := by decide +kernel
private theorem c50 : B 10029124 12 = true := by decide +kernel
private theorem c51 : B 10033220 12 = true := by decide +kernel
private theorem c52 : B 10037316 12 = true := by decide +kernel
private theorem c53 : B 10041412 12 = true := by decide +kernel
private theorem c54 : B 10045508 12 = true := by decide +kernel
private theorem c55 : B 10049604 12 = true := by decide +kernel
private theorem c56 : B 10053700 12 = true := by decide +kernel
private theorem c57 : B 10057796 12 = true := by decide +kernel
private theorem c58 : B 10061892 12 = true := by decide +kernel
private theorem c59 : B 10065988 12 = true := by decide +kernel
private theorem c60 : B 10070084 12 = true := by decide +kernel
private theorem c61 : B 10074180 12 = true := by decide +kernel
private theorem c62 : B 10078276 12 = true := by decide +kernel
private theorem c63 : B 10082372 12 = true := by decide +kernel
private theorem c64 : B 10086468 12 = true := by decide +kernel
private theorem c65 : B 10090564 12 = true := by decide +kernel
private theorem c66 : B 10094660 12 = true := by decide +kernel
private theorem c67 : B 10098756 12 = true := by decide +kernel
private theorem c68 : B 10102852 12 = true := by decide +kernel
private theorem c69 : B 10106948 12 = true := by decide +kernel
private theorem c70 : B 10111044 12 = true := by decide +kernel
private theorem c71 : B 10115140 12 = true := by decide +kernel
private theorem c72 : B 10119236 12 = true := by decide +kernel
private theorem c73 : B 10123332 12 = true := by decide +kernel
private theorem c74 : B 10127428 12 = true := by decide +kernel
private theorem c75 : B 10131524 12 = true := by decide +kernel
private theorem c76 : B 10135620 12 = true := by decide +kernel
private theorem c77 : B 10139716 12 = true := by decide +kernel
private theorem c78 : B 10143812 12 = true := by decide +kernel
private theorem c79 : B 10147908 12 = true := by decide +kernel
private theorem c80 : B 10152004 12 = true := by decide +kernel
private theorem c81 : B 10156100 11 = true := by decide +kernel
private theorem c82 : B 10158148 9 = true := by decide +kernel
private theorem c83 : B 10158660 6 = true := by decide +kernel
private theorem c84 : B 10158724 5 = true := by decide +kernel
private theorem c85 : B 10158756 4 = true := by decide +kernel
private theorem c86 : B 10158772 3 = true := by decide +kernel
private theorem c87 : B 10158780 2 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H4_R1_H2_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (seg c78)) (joinSeg (seg c79) (joinSeg (seg c80) (seg c81)))) (joinSeg (joinSeg (seg c82) (joinSeg (seg c83) (seg c84))) (joinSeg (seg c85) (joinSeg (seg c86) (seg c87))))))))
