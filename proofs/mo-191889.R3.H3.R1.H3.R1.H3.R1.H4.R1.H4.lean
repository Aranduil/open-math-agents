import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H3_R1_H4_R1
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

private theorem c0 : B 8820946 12 = true := by decide +kernel
private theorem c1 : B 8825042 12 = true := by decide +kernel
private theorem c2 : B 8829138 12 = true := by decide +kernel
private theorem c3 : B 8833234 12 = true := by decide +kernel
private theorem c4 : B 8837330 12 = true := by decide +kernel
private theorem c5 : B 8841426 12 = true := by decide +kernel
private theorem c6 : B 8845522 12 = true := by decide +kernel
private theorem c7 : B 8849618 12 = true := by decide +kernel
private theorem c8 : B 8853714 12 = true := by decide +kernel
private theorem c9 : B 8857810 12 = true := by decide +kernel
private theorem c10 : B 8861906 12 = true := by decide +kernel
private theorem c11 : B 8866002 12 = true := by decide +kernel
private theorem c12 : B 8870098 12 = true := by decide +kernel
private theorem c13 : B 8874194 12 = true := by decide +kernel
private theorem c14 : B 8878290 12 = true := by decide +kernel
private theorem c15 : B 8882386 12 = true := by decide +kernel
private theorem c16 : B 8886482 12 = true := by decide +kernel
private theorem c17 : B 8890578 12 = true := by decide +kernel
private theorem c18 : B 8894674 12 = true := by decide +kernel
private theorem c19 : B 8898770 12 = true := by decide +kernel
private theorem c20 : B 8902866 12 = true := by decide +kernel
private theorem c21 : B 8906962 12 = true := by decide +kernel
private theorem c22 : B 8911058 12 = true := by decide +kernel
private theorem c23 : B 8915154 12 = true := by decide +kernel
private theorem c24 : B 8919250 12 = true := by decide +kernel
private theorem c25 : B 8923346 12 = true := by decide +kernel
private theorem c26 : B 8927442 12 = true := by decide +kernel
private theorem c27 : B 8931538 12 = true := by decide +kernel
private theorem c28 : B 8935634 12 = true := by decide +kernel
private theorem c29 : B 8939730 12 = true := by decide +kernel
private theorem c30 : B 8943826 12 = true := by decide +kernel
private theorem c31 : B 8947922 12 = true := by decide +kernel
private theorem c32 : B 8952018 12 = true := by decide +kernel
private theorem c33 : B 8956114 12 = true := by decide +kernel
private theorem c34 : B 8960210 12 = true := by decide +kernel
private theorem c35 : B 8964306 12 = true := by decide +kernel
private theorem c36 : B 8968402 12 = true := by decide +kernel
private theorem c37 : B 8972498 12 = true := by decide +kernel
private theorem c38 : B 8976594 12 = true := by decide +kernel
private theorem c39 : B 8980690 12 = true := by decide +kernel
private theorem c40 : B 8984786 12 = true := by decide +kernel
private theorem c41 : B 8988882 12 = true := by decide +kernel
private theorem c42 : B 8992978 12 = true := by decide +kernel
private theorem c43 : B 8997074 12 = true := by decide +kernel
private theorem c44 : B 9001170 12 = true := by decide +kernel
private theorem c45 : B 9005266 12 = true := by decide +kernel
private theorem c46 : B 9009362 12 = true := by decide +kernel
private theorem c47 : B 9013458 12 = true := by decide +kernel
private theorem c48 : B 9017554 12 = true := by decide +kernel
private theorem c49 : B 9021650 12 = true := by decide +kernel
private theorem c50 : B 9025746 12 = true := by decide +kernel
private theorem c51 : B 9029842 12 = true := by decide +kernel
private theorem c52 : B 9033938 12 = true := by decide +kernel
private theorem c53 : B 9038034 12 = true := by decide +kernel
private theorem c54 : B 9042130 12 = true := by decide +kernel
private theorem c55 : B 9046226 12 = true := by decide +kernel
private theorem c56 : B 9050322 12 = true := by decide +kernel
private theorem c57 : B 9054418 12 = true := by decide +kernel
private theorem c58 : B 9058514 12 = true := by decide +kernel
private theorem c59 : B 9062610 12 = true := by decide +kernel
private theorem c60 : B 9066706 12 = true := by decide +kernel
private theorem c61 : B 9070802 12 = true := by decide +kernel
private theorem c62 : B 9074898 12 = true := by decide +kernel
private theorem c63 : B 9078994 12 = true := by decide +kernel
private theorem c64 : B 9083090 12 = true := by decide +kernel
private theorem c65 : B 9087186 12 = true := by decide +kernel
private theorem c66 : B 9091282 12 = true := by decide +kernel
private theorem c67 : B 9095378 12 = true := by decide +kernel
private theorem c68 : B 9099474 12 = true := by decide +kernel
private theorem c69 : B 9103570 12 = true := by decide +kernel
private theorem c70 : B 9107666 12 = true := by decide +kernel
private theorem c71 : B 9111762 12 = true := by decide +kernel
private theorem c72 : B 9115858 12 = true := by decide +kernel
private theorem c73 : B 9119954 12 = true := by decide +kernel
private theorem c74 : B 9124050 12 = true := by decide +kernel
private theorem c75 : B 9128146 12 = true := by decide +kernel
private theorem c76 : B 9132242 12 = true := by decide +kernel
private theorem c77 : B 9136338 12 = true := by decide +kernel
private theorem c78 : B 9140434 12 = true := by decide +kernel
private theorem c79 : B 9144530 12 = true := by decide +kernel
private theorem c80 : B 9148626 12 = true := by decide +kernel
private theorem c81 : B 9152722 11 = true := by decide +kernel
private theorem c82 : B 9154770 9 = true := by decide +kernel
private theorem c83 : B 9155282 6 = true := by decide +kernel
private theorem c84 : B 9155346 5 = true := by decide +kernel
private theorem c85 : B 9155378 4 = true := by decide +kernel
private theorem c86 : B 9155394 3 = true := by decide +kernel
private theorem c87 : B 9155402 1 = true := by decide +kernel
private theorem c88 : B 9155404 0 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H3_R1_H4_R1.H4 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))) (joinSeg (seg c80) (joinSeg (seg c81) (seg c82)))) (joinSeg (joinSeg (seg c83) (joinSeg (seg c84) (seg c85))) (joinSeg (seg c86) (joinSeg (seg c87) (seg c88))))))))
