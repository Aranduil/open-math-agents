import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H3_R1_H4_R1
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

private theorem c0 : B 8486486 12 = true := by decide +kernel
private theorem c1 : B 8490582 12 = true := by decide +kernel
private theorem c2 : B 8494678 12 = true := by decide +kernel
private theorem c3 : B 8498774 12 = true := by decide +kernel
private theorem c4 : B 8502870 12 = true := by decide +kernel
private theorem c5 : B 8506966 12 = true := by decide +kernel
private theorem c6 : B 8511062 12 = true := by decide +kernel
private theorem c7 : B 8515158 12 = true := by decide +kernel
private theorem c8 : B 8519254 12 = true := by decide +kernel
private theorem c9 : B 8523350 12 = true := by decide +kernel
private theorem c10 : B 8527446 12 = true := by decide +kernel
private theorem c11 : B 8531542 12 = true := by decide +kernel
private theorem c12 : B 8535638 12 = true := by decide +kernel
private theorem c13 : B 8539734 12 = true := by decide +kernel
private theorem c14 : B 8543830 12 = true := by decide +kernel
private theorem c15 : B 8547926 12 = true := by decide +kernel
private theorem c16 : B 8552022 12 = true := by decide +kernel
private theorem c17 : B 8556118 12 = true := by decide +kernel
private theorem c18 : B 8560214 12 = true := by decide +kernel
private theorem c19 : B 8564310 12 = true := by decide +kernel
private theorem c20 : B 8568406 12 = true := by decide +kernel
private theorem c21 : B 8572502 12 = true := by decide +kernel
private theorem c22 : B 8576598 12 = true := by decide +kernel
private theorem c23 : B 8580694 12 = true := by decide +kernel
private theorem c24 : B 8584790 12 = true := by decide +kernel
private theorem c25 : B 8588886 12 = true := by decide +kernel
private theorem c26 : B 8592982 12 = true := by decide +kernel
private theorem c27 : B 8597078 12 = true := by decide +kernel
private theorem c28 : B 8601174 12 = true := by decide +kernel
private theorem c29 : B 8605270 12 = true := by decide +kernel
private theorem c30 : B 8609366 12 = true := by decide +kernel
private theorem c31 : B 8613462 12 = true := by decide +kernel
private theorem c32 : B 8617558 12 = true := by decide +kernel
private theorem c33 : B 8621654 12 = true := by decide +kernel
private theorem c34 : B 8625750 12 = true := by decide +kernel
private theorem c35 : B 8629846 12 = true := by decide +kernel
private theorem c36 : B 8633942 12 = true := by decide +kernel
private theorem c37 : B 8638038 12 = true := by decide +kernel
private theorem c38 : B 8642134 12 = true := by decide +kernel
private theorem c39 : B 8646230 12 = true := by decide +kernel
private theorem c40 : B 8650326 12 = true := by decide +kernel
private theorem c41 : B 8654422 12 = true := by decide +kernel
private theorem c42 : B 8658518 12 = true := by decide +kernel
private theorem c43 : B 8662614 12 = true := by decide +kernel
private theorem c44 : B 8666710 12 = true := by decide +kernel
private theorem c45 : B 8670806 12 = true := by decide +kernel
private theorem c46 : B 8674902 12 = true := by decide +kernel
private theorem c47 : B 8678998 12 = true := by decide +kernel
private theorem c48 : B 8683094 12 = true := by decide +kernel
private theorem c49 : B 8687190 12 = true := by decide +kernel
private theorem c50 : B 8691286 12 = true := by decide +kernel
private theorem c51 : B 8695382 12 = true := by decide +kernel
private theorem c52 : B 8699478 12 = true := by decide +kernel
private theorem c53 : B 8703574 12 = true := by decide +kernel
private theorem c54 : B 8707670 12 = true := by decide +kernel
private theorem c55 : B 8711766 12 = true := by decide +kernel
private theorem c56 : B 8715862 12 = true := by decide +kernel
private theorem c57 : B 8719958 12 = true := by decide +kernel
private theorem c58 : B 8724054 12 = true := by decide +kernel
private theorem c59 : B 8728150 12 = true := by decide +kernel
private theorem c60 : B 8732246 12 = true := by decide +kernel
private theorem c61 : B 8736342 12 = true := by decide +kernel
private theorem c62 : B 8740438 12 = true := by decide +kernel
private theorem c63 : B 8744534 12 = true := by decide +kernel
private theorem c64 : B 8748630 12 = true := by decide +kernel
private theorem c65 : B 8752726 12 = true := by decide +kernel
private theorem c66 : B 8756822 12 = true := by decide +kernel
private theorem c67 : B 8760918 12 = true := by decide +kernel
private theorem c68 : B 8765014 12 = true := by decide +kernel
private theorem c69 : B 8769110 12 = true := by decide +kernel
private theorem c70 : B 8773206 12 = true := by decide +kernel
private theorem c71 : B 8777302 12 = true := by decide +kernel
private theorem c72 : B 8781398 12 = true := by decide +kernel
private theorem c73 : B 8785494 12 = true := by decide +kernel
private theorem c74 : B 8789590 12 = true := by decide +kernel
private theorem c75 : B 8793686 12 = true := by decide +kernel
private theorem c76 : B 8797782 12 = true := by decide +kernel
private theorem c77 : B 8801878 12 = true := by decide +kernel
private theorem c78 : B 8805974 12 = true := by decide +kernel
private theorem c79 : B 8810070 12 = true := by decide +kernel
private theorem c80 : B 8814166 12 = true := by decide +kernel
private theorem c81 : B 8818262 11 = true := by decide +kernel
private theorem c82 : B 8820310 9 = true := by decide +kernel
private theorem c83 : B 8820822 6 = true := by decide +kernel
private theorem c84 : B 8820886 5 = true := by decide +kernel
private theorem c85 : B 8820918 4 = true := by decide +kernel
private theorem c86 : B 8820934 3 = true := by decide +kernel
private theorem c87 : B 8820942 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H3_R1_H4_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (seg c78)) (joinSeg (seg c79) (joinSeg (seg c80) (seg c81)))) (joinSeg (joinSeg (seg c82) (joinSeg (seg c83) (seg c84))) (joinSeg (seg c85) (joinSeg (seg c86) (seg c87))))))))
