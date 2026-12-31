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

private theorem c0 : B 11496622 12 = true := by decide +kernel
private theorem c1 : B 11500718 12 = true := by decide +kernel
private theorem c2 : B 11504814 12 = true := by decide +kernel
private theorem c3 : B 11508910 12 = true := by decide +kernel
private theorem c4 : B 11513006 12 = true := by decide +kernel
private theorem c5 : B 11517102 12 = true := by decide +kernel
private theorem c6 : B 11521198 12 = true := by decide +kernel
private theorem c7 : B 11525294 12 = true := by decide +kernel
private theorem c8 : B 11529390 12 = true := by decide +kernel
private theorem c9 : B 11533486 12 = true := by decide +kernel
private theorem c10 : B 11537582 12 = true := by decide +kernel
private theorem c11 : B 11541678 12 = true := by decide +kernel
private theorem c12 : B 11545774 12 = true := by decide +kernel
private theorem c13 : B 11549870 12 = true := by decide +kernel
private theorem c14 : B 11553966 12 = true := by decide +kernel
private theorem c15 : B 11558062 12 = true := by decide +kernel
private theorem c16 : B 11562158 12 = true := by decide +kernel
private theorem c17 : B 11566254 12 = true := by decide +kernel
private theorem c18 : B 11570350 12 = true := by decide +kernel
private theorem c19 : B 11574446 12 = true := by decide +kernel
private theorem c20 : B 11578542 12 = true := by decide +kernel
private theorem c21 : B 11582638 12 = true := by decide +kernel
private theorem c22 : B 11586734 12 = true := by decide +kernel
private theorem c23 : B 11590830 12 = true := by decide +kernel
private theorem c24 : B 11594926 12 = true := by decide +kernel
private theorem c25 : B 11599022 12 = true := by decide +kernel
private theorem c26 : B 11603118 12 = true := by decide +kernel
private theorem c27 : B 11607214 12 = true := by decide +kernel
private theorem c28 : B 11611310 12 = true := by decide +kernel
private theorem c29 : B 11615406 12 = true := by decide +kernel
private theorem c30 : B 11619502 12 = true := by decide +kernel
private theorem c31 : B 11623598 12 = true := by decide +kernel
private theorem c32 : B 11627694 12 = true := by decide +kernel
private theorem c33 : B 11631790 12 = true := by decide +kernel
private theorem c34 : B 11635886 12 = true := by decide +kernel
private theorem c35 : B 11639982 12 = true := by decide +kernel
private theorem c36 : B 11644078 12 = true := by decide +kernel
private theorem c37 : B 11648174 12 = true := by decide +kernel
private theorem c38 : B 11652270 12 = true := by decide +kernel
private theorem c39 : B 11656366 12 = true := by decide +kernel
private theorem c40 : B 11660462 12 = true := by decide +kernel
private theorem c41 : B 11664558 12 = true := by decide +kernel
private theorem c42 : B 11668654 12 = true := by decide +kernel
private theorem c43 : B 11672750 12 = true := by decide +kernel
private theorem c44 : B 11676846 12 = true := by decide +kernel
private theorem c45 : B 11680942 12 = true := by decide +kernel
private theorem c46 : B 11685038 12 = true := by decide +kernel
private theorem c47 : B 11689134 12 = true := by decide +kernel
private theorem c48 : B 11693230 12 = true := by decide +kernel
private theorem c49 : B 11697326 12 = true := by decide +kernel
private theorem c50 : B 11701422 12 = true := by decide +kernel
private theorem c51 : B 11705518 12 = true := by decide +kernel
private theorem c52 : B 11709614 12 = true := by decide +kernel
private theorem c53 : B 11713710 12 = true := by decide +kernel
private theorem c54 : B 11717806 12 = true := by decide +kernel
private theorem c55 : B 11721902 12 = true := by decide +kernel
private theorem c56 : B 11725998 12 = true := by decide +kernel
private theorem c57 : B 11730094 12 = true := by decide +kernel
private theorem c58 : B 11734190 12 = true := by decide +kernel
private theorem c59 : B 11738286 12 = true := by decide +kernel
private theorem c60 : B 11742382 12 = true := by decide +kernel
private theorem c61 : B 11746478 12 = true := by decide +kernel
private theorem c62 : B 11750574 12 = true := by decide +kernel
private theorem c63 : B 11754670 12 = true := by decide +kernel
private theorem c64 : B 11758766 12 = true := by decide +kernel
private theorem c65 : B 11762862 12 = true := by decide +kernel
private theorem c66 : B 11766958 12 = true := by decide +kernel
private theorem c67 : B 11771054 12 = true := by decide +kernel
private theorem c68 : B 11775150 12 = true := by decide +kernel
private theorem c69 : B 11779246 12 = true := by decide +kernel
private theorem c70 : B 11783342 12 = true := by decide +kernel
private theorem c71 : B 11787438 12 = true := by decide +kernel
private theorem c72 : B 11791534 12 = true := by decide +kernel
private theorem c73 : B 11795630 12 = true := by decide +kernel
private theorem c74 : B 11799726 12 = true := by decide +kernel
private theorem c75 : B 11803822 12 = true := by decide +kernel
private theorem c76 : B 11807918 12 = true := by decide +kernel
private theorem c77 : B 11812014 12 = true := by decide +kernel
private theorem c78 : B 11816110 12 = true := by decide +kernel
private theorem c79 : B 11820206 12 = true := by decide +kernel
private theorem c80 : B 11824302 12 = true := by decide +kernel
private theorem c81 : B 11828398 11 = true := by decide +kernel
private theorem c82 : B 11830446 9 = true := by decide +kernel
private theorem c83 : B 11830958 6 = true := by decide +kernel
private theorem c84 : B 11831022 5 = true := by decide +kernel
private theorem c85 : B 11831054 4 = true := by decide +kernel
private theorem c86 : B 11831070 3 = true := by decide +kernel
private theorem c87 : B 11831078 1 = true := by decide +kernel
private theorem c88 : B 11831080 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H4_R1_H4_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))) (joinSeg (seg c80) (joinSeg (seg c81) (seg c82)))) (joinSeg (joinSeg (seg c83) (joinSeg (seg c84) (seg c85))) (joinSeg (seg c86) (joinSeg (seg c87) (seg c88))))))))
