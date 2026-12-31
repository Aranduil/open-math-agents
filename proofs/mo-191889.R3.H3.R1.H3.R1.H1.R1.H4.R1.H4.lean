import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H1_R1_H4_R1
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

private theorem c0 : B 3135135 12 = true := by decide +kernel
private theorem c1 : B 3139231 12 = true := by decide +kernel
private theorem c2 : B 3143327 12 = true := by decide +kernel
private theorem c3 : B 3147423 12 = true := by decide +kernel
private theorem c4 : B 3151519 12 = true := by decide +kernel
private theorem c5 : B 3155615 12 = true := by decide +kernel
private theorem c6 : B 3159711 12 = true := by decide +kernel
private theorem c7 : B 3163807 12 = true := by decide +kernel
private theorem c8 : B 3167903 12 = true := by decide +kernel
private theorem c9 : B 3171999 12 = true := by decide +kernel
private theorem c10 : B 3176095 12 = true := by decide +kernel
private theorem c11 : B 3180191 12 = true := by decide +kernel
private theorem c12 : B 3184287 12 = true := by decide +kernel
private theorem c13 : B 3188383 12 = true := by decide +kernel
private theorem c14 : B 3192479 12 = true := by decide +kernel
private theorem c15 : B 3196575 12 = true := by decide +kernel
private theorem c16 : B 3200671 12 = true := by decide +kernel
private theorem c17 : B 3204767 12 = true := by decide +kernel
private theorem c18 : B 3208863 12 = true := by decide +kernel
private theorem c19 : B 3212959 12 = true := by decide +kernel
private theorem c20 : B 3217055 12 = true := by decide +kernel
private theorem c21 : B 3221151 12 = true := by decide +kernel
private theorem c22 : B 3225247 12 = true := by decide +kernel
private theorem c23 : B 3229343 12 = true := by decide +kernel
private theorem c24 : B 3233439 12 = true := by decide +kernel
private theorem c25 : B 3237535 12 = true := by decide +kernel
private theorem c26 : B 3241631 12 = true := by decide +kernel
private theorem c27 : B 3245727 12 = true := by decide +kernel
private theorem c28 : B 3249823 12 = true := by decide +kernel
private theorem c29 : B 3253919 12 = true := by decide +kernel
private theorem c30 : B 3258015 12 = true := by decide +kernel
private theorem c31 : B 3262111 12 = true := by decide +kernel
private theorem c32 : B 3266207 12 = true := by decide +kernel
private theorem c33 : B 3270303 12 = true := by decide +kernel
private theorem c34 : B 3274399 12 = true := by decide +kernel
private theorem c35 : B 3278495 12 = true := by decide +kernel
private theorem c36 : B 3282591 12 = true := by decide +kernel
private theorem c37 : B 3286687 12 = true := by decide +kernel
private theorem c38 : B 3290783 12 = true := by decide +kernel
private theorem c39 : B 3294879 12 = true := by decide +kernel
private theorem c40 : B 3298975 12 = true := by decide +kernel
private theorem c41 : B 3303071 12 = true := by decide +kernel
private theorem c42 : B 3307167 12 = true := by decide +kernel
private theorem c43 : B 3311263 12 = true := by decide +kernel
private theorem c44 : B 3315359 12 = true := by decide +kernel
private theorem c45 : B 3319455 12 = true := by decide +kernel
private theorem c46 : B 3323551 12 = true := by decide +kernel
private theorem c47 : B 3327647 12 = true := by decide +kernel
private theorem c48 : B 3331743 12 = true := by decide +kernel
private theorem c49 : B 3335839 12 = true := by decide +kernel
private theorem c50 : B 3339935 12 = true := by decide +kernel
private theorem c51 : B 3344031 12 = true := by decide +kernel
private theorem c52 : B 3348127 12 = true := by decide +kernel
private theorem c53 : B 3352223 12 = true := by decide +kernel
private theorem c54 : B 3356319 12 = true := by decide +kernel
private theorem c55 : B 3360415 12 = true := by decide +kernel
private theorem c56 : B 3364511 12 = true := by decide +kernel
private theorem c57 : B 3368607 12 = true := by decide +kernel
private theorem c58 : B 3372703 12 = true := by decide +kernel
private theorem c59 : B 3376799 12 = true := by decide +kernel
private theorem c60 : B 3380895 12 = true := by decide +kernel
private theorem c61 : B 3384991 12 = true := by decide +kernel
private theorem c62 : B 3389087 12 = true := by decide +kernel
private theorem c63 : B 3393183 12 = true := by decide +kernel
private theorem c64 : B 3397279 12 = true := by decide +kernel
private theorem c65 : B 3401375 12 = true := by decide +kernel
private theorem c66 : B 3405471 12 = true := by decide +kernel
private theorem c67 : B 3409567 12 = true := by decide +kernel
private theorem c68 : B 3413663 12 = true := by decide +kernel
private theorem c69 : B 3417759 12 = true := by decide +kernel
private theorem c70 : B 3421855 12 = true := by decide +kernel
private theorem c71 : B 3425951 12 = true := by decide +kernel
private theorem c72 : B 3430047 12 = true := by decide +kernel
private theorem c73 : B 3434143 12 = true := by decide +kernel
private theorem c74 : B 3438239 12 = true := by decide +kernel
private theorem c75 : B 3442335 12 = true := by decide +kernel
private theorem c76 : B 3446431 12 = true := by decide +kernel
private theorem c77 : B 3450527 12 = true := by decide +kernel
private theorem c78 : B 3454623 12 = true := by decide +kernel
private theorem c79 : B 3458719 12 = true := by decide +kernel
private theorem c80 : B 3462815 12 = true := by decide +kernel
private theorem c81 : B 3466911 11 = true := by decide +kernel
private theorem c82 : B 3468959 9 = true := by decide +kernel
private theorem c83 : B 3469471 6 = true := by decide +kernel
private theorem c84 : B 3469535 5 = true := by decide +kernel
private theorem c85 : B 3469567 4 = true := by decide +kernel
private theorem c86 : B 3469583 3 = true := by decide +kernel
private theorem c87 : B 3469591 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H1_R1_H4_R1.H4 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (seg c78)) (joinSeg (seg c79) (joinSeg (seg c80) (seg c81)))) (joinSeg (joinSeg (seg c82) (joinSeg (seg c83) (seg c84))) (joinSeg (seg c85) (joinSeg (seg c86) (seg c87))))))))
