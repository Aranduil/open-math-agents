import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H3_R1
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

private theorem c0 : B 6814189 12 = true := by decide +kernel
private theorem c1 : B 6818285 12 = true := by decide +kernel
private theorem c2 : B 6822381 12 = true := by decide +kernel
private theorem c3 : B 6826477 12 = true := by decide +kernel
private theorem c4 : B 6830573 12 = true := by decide +kernel
private theorem c5 : B 6834669 12 = true := by decide +kernel
private theorem c6 : B 6838765 12 = true := by decide +kernel
private theorem c7 : B 6842861 12 = true := by decide +kernel
private theorem c8 : B 6846957 12 = true := by decide +kernel
private theorem c9 : B 6851053 12 = true := by decide +kernel
private theorem c10 : B 6855149 12 = true := by decide +kernel
private theorem c11 : B 6859245 12 = true := by decide +kernel
private theorem c12 : B 6863341 12 = true := by decide +kernel
private theorem c13 : B 6867437 12 = true := by decide +kernel
private theorem c14 : B 6871533 12 = true := by decide +kernel
private theorem c15 : B 6875629 12 = true := by decide +kernel
private theorem c16 : B 6879725 12 = true := by decide +kernel
private theorem c17 : B 6883821 12 = true := by decide +kernel
private theorem c18 : B 6887917 12 = true := by decide +kernel
private theorem c19 : B 6892013 12 = true := by decide +kernel
private theorem c20 : B 6896109 12 = true := by decide +kernel
private theorem c21 : B 6900205 12 = true := by decide +kernel
private theorem c22 : B 6904301 12 = true := by decide +kernel
private theorem c23 : B 6908397 12 = true := by decide +kernel
private theorem c24 : B 6912493 12 = true := by decide +kernel
private theorem c25 : B 6916589 12 = true := by decide +kernel
private theorem c26 : B 6920685 12 = true := by decide +kernel
private theorem c27 : B 6924781 12 = true := by decide +kernel
private theorem c28 : B 6928877 12 = true := by decide +kernel
private theorem c29 : B 6932973 12 = true := by decide +kernel
private theorem c30 : B 6937069 12 = true := by decide +kernel
private theorem c31 : B 6941165 12 = true := by decide +kernel
private theorem c32 : B 6945261 12 = true := by decide +kernel
private theorem c33 : B 6949357 12 = true := by decide +kernel
private theorem c34 : B 6953453 12 = true := by decide +kernel
private theorem c35 : B 6957549 12 = true := by decide +kernel
private theorem c36 : B 6961645 12 = true := by decide +kernel
private theorem c37 : B 6965741 12 = true := by decide +kernel
private theorem c38 : B 6969837 12 = true := by decide +kernel
private theorem c39 : B 6973933 12 = true := by decide +kernel
private theorem c40 : B 6978029 12 = true := by decide +kernel
private theorem c41 : B 6982125 12 = true := by decide +kernel
private theorem c42 : B 6986221 12 = true := by decide +kernel
private theorem c43 : B 6990317 12 = true := by decide +kernel
private theorem c44 : B 6994413 12 = true := by decide +kernel
private theorem c45 : B 6998509 12 = true := by decide +kernel
private theorem c46 : B 7002605 12 = true := by decide +kernel
private theorem c47 : B 7006701 12 = true := by decide +kernel
private theorem c48 : B 7010797 12 = true := by decide +kernel
private theorem c49 : B 7014893 12 = true := by decide +kernel
private theorem c50 : B 7018989 12 = true := by decide +kernel
private theorem c51 : B 7023085 12 = true := by decide +kernel
private theorem c52 : B 7027181 12 = true := by decide +kernel
private theorem c53 : B 7031277 12 = true := by decide +kernel
private theorem c54 : B 7035373 12 = true := by decide +kernel
private theorem c55 : B 7039469 12 = true := by decide +kernel
private theorem c56 : B 7043565 12 = true := by decide +kernel
private theorem c57 : B 7047661 12 = true := by decide +kernel
private theorem c58 : B 7051757 12 = true := by decide +kernel
private theorem c59 : B 7055853 12 = true := by decide +kernel
private theorem c60 : B 7059949 12 = true := by decide +kernel
private theorem c61 : B 7064045 12 = true := by decide +kernel
private theorem c62 : B 7068141 12 = true := by decide +kernel
private theorem c63 : B 7072237 12 = true := by decide +kernel
private theorem c64 : B 7076333 12 = true := by decide +kernel
private theorem c65 : B 7080429 12 = true := by decide +kernel
private theorem c66 : B 7084525 12 = true := by decide +kernel
private theorem c67 : B 7088621 12 = true := by decide +kernel
private theorem c68 : B 7092717 12 = true := by decide +kernel
private theorem c69 : B 7096813 12 = true := by decide +kernel
private theorem c70 : B 7100909 12 = true := by decide +kernel
private theorem c71 : B 7105005 12 = true := by decide +kernel
private theorem c72 : B 7109101 12 = true := by decide +kernel
private theorem c73 : B 7113197 12 = true := by decide +kernel
private theorem c74 : B 7117293 12 = true := by decide +kernel
private theorem c75 : B 7121389 12 = true := by decide +kernel
private theorem c76 : B 7125485 12 = true := by decide +kernel
private theorem c77 : B 7129581 12 = true := by decide +kernel
private theorem c78 : B 7133677 12 = true := by decide +kernel
private theorem c79 : B 7137773 12 = true := by decide +kernel
private theorem c80 : B 7141869 12 = true := by decide +kernel
private theorem c81 : B 7145965 11 = true := by decide +kernel
private theorem c82 : B 7148013 9 = true := by decide +kernel
private theorem c83 : B 7148525 6 = true := by decide +kernel
private theorem c84 : B 7148589 5 = true := by decide +kernel
private theorem c85 : B 7148621 4 = true := by decide +kernel
private theorem c86 : B 7148637 3 = true := by decide +kernel
private theorem c87 : B 7148645 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H3_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (seg c78)) (joinSeg (seg c79) (joinSeg (seg c80) (seg c81)))) (joinSeg (joinSeg (seg c82) (joinSeg (seg c83) (seg c84))) (joinSeg (seg c85) (joinSeg (seg c86) (seg c87))))))))
