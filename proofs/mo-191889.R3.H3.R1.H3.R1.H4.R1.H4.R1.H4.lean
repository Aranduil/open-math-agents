import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H4_R1_H4_R1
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

private theorem c0 : B 12165541 12 = true := by decide +kernel
private theorem c1 : B 12169637 12 = true := by decide +kernel
private theorem c2 : B 12173733 12 = true := by decide +kernel
private theorem c3 : B 12177829 12 = true := by decide +kernel
private theorem c4 : B 12181925 12 = true := by decide +kernel
private theorem c5 : B 12186021 12 = true := by decide +kernel
private theorem c6 : B 12190117 12 = true := by decide +kernel
private theorem c7 : B 12194213 12 = true := by decide +kernel
private theorem c8 : B 12198309 12 = true := by decide +kernel
private theorem c9 : B 12202405 12 = true := by decide +kernel
private theorem c10 : B 12206501 12 = true := by decide +kernel
private theorem c11 : B 12210597 12 = true := by decide +kernel
private theorem c12 : B 12214693 12 = true := by decide +kernel
private theorem c13 : B 12218789 12 = true := by decide +kernel
private theorem c14 : B 12222885 12 = true := by decide +kernel
private theorem c15 : B 12226981 12 = true := by decide +kernel
private theorem c16 : B 12231077 12 = true := by decide +kernel
private theorem c17 : B 12235173 12 = true := by decide +kernel
private theorem c18 : B 12239269 12 = true := by decide +kernel
private theorem c19 : B 12243365 12 = true := by decide +kernel
private theorem c20 : B 12247461 12 = true := by decide +kernel
private theorem c21 : B 12251557 12 = true := by decide +kernel
private theorem c22 : B 12255653 12 = true := by decide +kernel
private theorem c23 : B 12259749 12 = true := by decide +kernel
private theorem c24 : B 12263845 12 = true := by decide +kernel
private theorem c25 : B 12267941 12 = true := by decide +kernel
private theorem c26 : B 12272037 12 = true := by decide +kernel
private theorem c27 : B 12276133 12 = true := by decide +kernel
private theorem c28 : B 12280229 12 = true := by decide +kernel
private theorem c29 : B 12284325 12 = true := by decide +kernel
private theorem c30 : B 12288421 12 = true := by decide +kernel
private theorem c31 : B 12292517 12 = true := by decide +kernel
private theorem c32 : B 12296613 12 = true := by decide +kernel
private theorem c33 : B 12300709 12 = true := by decide +kernel
private theorem c34 : B 12304805 12 = true := by decide +kernel
private theorem c35 : B 12308901 12 = true := by decide +kernel
private theorem c36 : B 12312997 12 = true := by decide +kernel
private theorem c37 : B 12317093 12 = true := by decide +kernel
private theorem c38 : B 12321189 12 = true := by decide +kernel
private theorem c39 : B 12325285 12 = true := by decide +kernel
private theorem c40 : B 12329381 12 = true := by decide +kernel
private theorem c41 : B 12333477 12 = true := by decide +kernel
private theorem c42 : B 12337573 12 = true := by decide +kernel
private theorem c43 : B 12341669 12 = true := by decide +kernel
private theorem c44 : B 12345765 12 = true := by decide +kernel
private theorem c45 : B 12349861 12 = true := by decide +kernel
private theorem c46 : B 12353957 12 = true := by decide +kernel
private theorem c47 : B 12358053 12 = true := by decide +kernel
private theorem c48 : B 12362149 12 = true := by decide +kernel
private theorem c49 : B 12366245 12 = true := by decide +kernel
private theorem c50 : B 12370341 12 = true := by decide +kernel
private theorem c51 : B 12374437 12 = true := by decide +kernel
private theorem c52 : B 12378533 12 = true := by decide +kernel
private theorem c53 : B 12382629 12 = true := by decide +kernel
private theorem c54 : B 12386725 12 = true := by decide +kernel
private theorem c55 : B 12390821 12 = true := by decide +kernel
private theorem c56 : B 12394917 12 = true := by decide +kernel
private theorem c57 : B 12399013 12 = true := by decide +kernel
private theorem c58 : B 12403109 12 = true := by decide +kernel
private theorem c59 : B 12407205 12 = true := by decide +kernel
private theorem c60 : B 12411301 12 = true := by decide +kernel
private theorem c61 : B 12415397 12 = true := by decide +kernel
private theorem c62 : B 12419493 12 = true := by decide +kernel
private theorem c63 : B 12423589 12 = true := by decide +kernel
private theorem c64 : B 12427685 12 = true := by decide +kernel
private theorem c65 : B 12431781 12 = true := by decide +kernel
private theorem c66 : B 12435877 12 = true := by decide +kernel
private theorem c67 : B 12439973 12 = true := by decide +kernel
private theorem c68 : B 12444069 12 = true := by decide +kernel
private theorem c69 : B 12448165 12 = true := by decide +kernel
private theorem c70 : B 12452261 12 = true := by decide +kernel
private theorem c71 : B 12456357 12 = true := by decide +kernel
private theorem c72 : B 12460453 12 = true := by decide +kernel
private theorem c73 : B 12464549 12 = true := by decide +kernel
private theorem c74 : B 12468645 12 = true := by decide +kernel
private theorem c75 : B 12472741 12 = true := by decide +kernel
private theorem c76 : B 12476837 12 = true := by decide +kernel
private theorem c77 : B 12480933 12 = true := by decide +kernel
private theorem c78 : B 12485029 12 = true := by decide +kernel
private theorem c79 : B 12489125 12 = true := by decide +kernel
private theorem c80 : B 12493221 12 = true := by decide +kernel
private theorem c81 : B 12497317 11 = true := by decide +kernel
private theorem c82 : B 12499365 9 = true := by decide +kernel
private theorem c83 : B 12499877 6 = true := by decide +kernel
private theorem c84 : B 12499941 5 = true := by decide +kernel
private theorem c85 : B 12499973 4 = true := by decide +kernel
private theorem c86 : B 12499989 3 = true := by decide +kernel
private theorem c87 : B 12499997 1 = true := by decide +kernel
private theorem c88 : B 12499999 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H4_R1_H4_R1.H4 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))) (joinSeg (seg c80) (joinSeg (seg c81) (seg c82)))) (joinSeg (joinSeg (seg c83) (joinSeg (seg c84) (seg c85))) (joinSeg (seg c86) (joinSeg (seg c87) (seg c88))))))))
