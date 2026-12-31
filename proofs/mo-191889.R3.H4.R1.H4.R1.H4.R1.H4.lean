import OMAReductions.R_mo_191889_R3_H4_R1_H4_R1_H4_R1
import Mathlib

open private OMA.R_mo_191889_R3_H4_R1.atShape
  OMA.R_mo_191889_R3_H4_R1.block
  OMA.R_mo_191889_R3_H4_R1.block_sound
  from OMAReductions.R_mo_191889_R3_H4_R1

private abbrev B := OMA.R_mo_191889_R3_H4_R1.block OMA.R_mo_191889_R3_H4_R1.atShape
private abbrev R (l h : ℕ) := ∀ i : ℕ, l ≤ i → i < h → OMA.R_mo_191889_R3_H4_R1.atShape i = true
private theorem seg {l n : ℕ} (h : B l n = true) : R l (l+2^n) :=
  fun _ lo hi => OMA.R_mo_191889_R3_H4_R1.block_sound h lo hi
private theorem joinSeg {l m h : ℕ} (a : R l m) (b : R m h) : R l h := by
  intro i il ih
  rcases lt_or_ge i m with e|e
  · exact a i il e
  · exact b i e ih

private theorem c0 : B 69361 6 = true := by decide +kernel
private theorem c1 : B 69425 6 = true := by decide +kernel
private theorem c2 : B 69489 6 = true := by decide +kernel
private theorem c3 : B 69553 6 = true := by decide +kernel
private theorem c4 : B 69617 6 = true := by decide +kernel
private theorem c5 : B 69681 6 = true := by decide +kernel
private theorem c6 : B 69745 6 = true := by decide +kernel
private theorem c7 : B 69809 6 = true := by decide +kernel
private theorem c8 : B 69873 6 = true := by decide +kernel
private theorem c9 : B 69937 6 = true := by decide +kernel
private theorem c10 : B 70001 6 = true := by decide +kernel
private theorem c11 : B 70065 6 = true := by decide +kernel
private theorem c12 : B 70129 6 = true := by decide +kernel
private theorem c13 : B 70193 6 = true := by decide +kernel
private theorem c14 : B 70257 6 = true := by decide +kernel
private theorem c15 : B 70321 6 = true := by decide +kernel
private theorem c16 : B 70385 6 = true := by decide +kernel
private theorem c17 : B 70449 6 = true := by decide +kernel
private theorem c18 : B 70513 6 = true := by decide +kernel
private theorem c19 : B 70577 6 = true := by decide +kernel
private theorem c20 : B 70641 6 = true := by decide +kernel
private theorem c21 : B 70705 6 = true := by decide +kernel
private theorem c22 : B 70769 6 = true := by decide +kernel
private theorem c23 : B 70833 6 = true := by decide +kernel
private theorem c24 : B 70897 6 = true := by decide +kernel
private theorem c25 : B 70961 6 = true := by decide +kernel
private theorem c26 : B 71025 6 = true := by decide +kernel
private theorem c27 : B 71089 6 = true := by decide +kernel
private theorem c28 : B 71153 6 = true := by decide +kernel
private theorem c29 : B 71217 6 = true := by decide +kernel
private theorem c30 : B 71281 6 = true := by decide +kernel
private theorem c31 : B 71345 6 = true := by decide +kernel
private theorem c32 : B 71409 6 = true := by decide +kernel
private theorem c33 : B 71473 6 = true := by decide +kernel
private theorem c34 : B 71537 6 = true := by decide +kernel
private theorem c35 : B 71601 6 = true := by decide +kernel
private theorem c36 : B 71665 6 = true := by decide +kernel
private theorem c37 : B 71729 6 = true := by decide +kernel
private theorem c38 : B 71793 6 = true := by decide +kernel
private theorem c39 : B 71857 6 = true := by decide +kernel
private theorem c40 : B 71921 6 = true := by decide +kernel
private theorem c41 : B 71985 6 = true := by decide +kernel
private theorem c42 : B 72049 6 = true := by decide +kernel
private theorem c43 : B 72113 6 = true := by decide +kernel
private theorem c44 : B 72177 6 = true := by decide +kernel
private theorem c45 : B 72241 6 = true := by decide +kernel
private theorem c46 : B 72305 6 = true := by decide +kernel
private theorem c47 : B 72369 6 = true := by decide +kernel
private theorem c48 : B 72433 6 = true := by decide +kernel
private theorem c49 : B 72497 6 = true := by decide +kernel
private theorem c50 : B 72561 6 = true := by decide +kernel
private theorem c51 : B 72625 6 = true := by decide +kernel
private theorem c52 : B 72689 6 = true := by decide +kernel
private theorem c53 : B 72753 6 = true := by decide +kernel
private theorem c54 : B 72817 6 = true := by decide +kernel
private theorem c55 : B 72881 6 = true := by decide +kernel
private theorem c56 : B 72945 6 = true := by decide +kernel
private theorem c57 : B 73009 6 = true := by decide +kernel
private theorem c58 : B 73073 6 = true := by decide +kernel
private theorem c59 : B 73137 6 = true := by decide +kernel
private theorem c60 : B 73201 6 = true := by decide +kernel
private theorem c61 : B 73265 6 = true := by decide +kernel
private theorem c62 : B 73329 6 = true := by decide +kernel
private theorem c63 : B 73393 6 = true := by decide +kernel
private theorem c64 : B 73457 6 = true := by decide +kernel
private theorem c65 : B 73521 6 = true := by decide +kernel
private theorem c66 : B 73585 6 = true := by decide +kernel
private theorem c67 : B 73649 6 = true := by decide +kernel
private theorem c68 : B 73713 6 = true := by decide +kernel
private theorem c69 : B 73777 6 = true := by decide +kernel
private theorem c70 : B 73841 6 = true := by decide +kernel
private theorem c71 : B 73905 6 = true := by decide +kernel
private theorem c72 : B 73969 6 = true := by decide +kernel
private theorem c73 : B 74033 6 = true := by decide +kernel
private theorem c74 : B 74097 6 = true := by decide +kernel
private theorem c75 : B 74161 6 = true := by decide +kernel
private theorem c76 : B 74225 6 = true := by decide +kernel
private theorem c77 : B 74289 6 = true := by decide +kernel
private theorem c78 : B 74353 6 = true := by decide +kernel
private theorem c79 : B 74417 6 = true := by decide +kernel
private theorem c80 : B 74481 6 = true := by decide +kernel
private theorem c81 : B 74545 6 = true := by decide +kernel
private theorem c82 : B 74609 6 = true := by decide +kernel
private theorem c83 : B 74673 6 = true := by decide +kernel
private theorem c84 : B 74737 6 = true := by decide +kernel
private theorem c85 : B 74801 6 = true := by decide +kernel
private theorem c86 : B 74865 6 = true := by decide +kernel
private theorem c87 : B 74929 6 = true := by decide +kernel
private theorem c88 : B 74993 6 = true := by decide +kernel
private theorem c89 : B 75057 6 = true := by decide +kernel
private theorem c90 : B 75121 6 = true := by decide +kernel
private theorem c91 : B 75185 6 = true := by decide +kernel
private theorem c92 : B 75249 6 = true := by decide +kernel
private theorem c93 : B 75313 6 = true := by decide +kernel
private theorem c94 : B 75377 6 = true := by decide +kernel
private theorem c95 : B 75441 6 = true := by decide +kernel
private theorem c96 : B 75505 6 = true := by decide +kernel
private theorem c97 : B 75569 6 = true := by decide +kernel
private theorem c98 : B 75633 6 = true := by decide +kernel
private theorem c99 : B 75697 6 = true := by decide +kernel
private theorem c100 : B 75761 6 = true := by decide +kernel
private theorem c101 : B 75825 6 = true := by decide +kernel
private theorem c102 : B 75889 6 = true := by decide +kernel
private theorem c103 : B 75953 6 = true := by decide +kernel
private theorem c104 : B 76017 6 = true := by decide +kernel
private theorem c105 : B 76081 6 = true := by decide +kernel
private theorem c106 : B 76145 6 = true := by decide +kernel
private theorem c107 : B 76209 6 = true := by decide +kernel
private theorem c108 : B 76273 6 = true := by decide +kernel
private theorem c109 : B 76337 6 = true := by decide +kernel
private theorem c110 : B 76401 6 = true := by decide +kernel
private theorem c111 : B 76465 6 = true := by decide +kernel
private theorem c112 : B 76529 6 = true := by decide +kernel
private theorem c113 : B 76593 6 = true := by decide +kernel
private theorem c114 : B 76657 6 = true := by decide +kernel
private theorem c115 : B 76721 6 = true := by decide +kernel
private theorem c116 : B 76785 6 = true := by decide +kernel
private theorem c117 : B 76849 6 = true := by decide +kernel
private theorem c118 : B 76913 6 = true := by decide +kernel
private theorem c119 : B 76977 6 = true := by decide +kernel
private theorem c120 : B 77041 6 = true := by decide +kernel
private theorem c121 : B 77105 6 = true := by decide +kernel
private theorem c122 : B 77169 6 = true := by decide +kernel
private theorem c123 : B 77233 6 = true := by decide +kernel
private theorem c124 : B 77297 6 = true := by decide +kernel
private theorem c125 : B 77361 6 = true := by decide +kernel
private theorem c126 : B 77425 6 = true := by decide +kernel
private theorem c127 : B 77489 6 = true := by decide +kernel
private theorem c128 : B 77553 6 = true := by decide +kernel
private theorem c129 : B 77617 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H4_R1_H4_R1.H4 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (seg c7)))) (joinSeg (joinSeg (joinSeg (seg c8) (seg c9)) (joinSeg (seg c10) (seg c11))) (joinSeg (joinSeg (seg c12) (seg c13)) (joinSeg (seg c14) (seg c15))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c16) (seg c17)) (joinSeg (seg c18) (seg c19))) (joinSeg (joinSeg (seg c20) (seg c21)) (joinSeg (seg c22) (seg c23)))) (joinSeg (joinSeg (joinSeg (seg c24) (seg c25)) (joinSeg (seg c26) (seg c27))) (joinSeg (joinSeg (seg c28) (seg c29)) (joinSeg (seg c30) (seg c31)))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c32) (seg c33)) (joinSeg (seg c34) (seg c35))) (joinSeg (joinSeg (seg c36) (seg c37)) (joinSeg (seg c38) (seg c39)))) (joinSeg (joinSeg (joinSeg (seg c40) (seg c41)) (joinSeg (seg c42) (seg c43))) (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (seg c47))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c48) (seg c49)) (joinSeg (seg c50) (seg c51))) (joinSeg (joinSeg (seg c52) (seg c53)) (joinSeg (seg c54) (seg c55)))) (joinSeg (joinSeg (joinSeg (seg c56) (seg c57)) (joinSeg (seg c58) (seg c59))) (joinSeg (joinSeg (seg c60) (seg c61)) (joinSeg (seg c62) (joinSeg (seg c63) (seg c64)))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c65) (seg c66)) (joinSeg (seg c67) (seg c68))) (joinSeg (joinSeg (seg c69) (seg c70)) (joinSeg (seg c71) (seg c72)))) (joinSeg (joinSeg (joinSeg (seg c73) (seg c74)) (joinSeg (seg c75) (seg c76))) (joinSeg (joinSeg (seg c77) (seg c78)) (joinSeg (seg c79) (seg c80))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c81) (seg c82)) (joinSeg (seg c83) (seg c84))) (joinSeg (joinSeg (seg c85) (seg c86)) (joinSeg (seg c87) (seg c88)))) (joinSeg (joinSeg (joinSeg (seg c89) (seg c90)) (joinSeg (seg c91) (seg c92))) (joinSeg (joinSeg (seg c93) (seg c94)) (joinSeg (seg c95) (seg c96)))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c97) (seg c98)) (joinSeg (seg c99) (seg c100))) (joinSeg (joinSeg (seg c101) (seg c102)) (joinSeg (seg c103) (seg c104)))) (joinSeg (joinSeg (joinSeg (seg c105) (seg c106)) (joinSeg (seg c107) (seg c108))) (joinSeg (joinSeg (seg c109) (seg c110)) (joinSeg (seg c111) (seg c112))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c113) (seg c114)) (joinSeg (seg c115) (seg c116))) (joinSeg (joinSeg (seg c117) (seg c118)) (joinSeg (seg c119) (seg c120)))) (joinSeg (joinSeg (joinSeg (seg c121) (seg c122)) (joinSeg (seg c123) (seg c124))) (joinSeg (joinSeg (seg c125) (seg c126)) (joinSeg (seg c127) (joinSeg (seg c128) (seg c129)))))))))
