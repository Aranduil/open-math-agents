import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H2_R1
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

private theorem c0 : B 3469595 12 = true := by decide +kernel
private theorem c1 : B 3473691 12 = true := by decide +kernel
private theorem c2 : B 3477787 12 = true := by decide +kernel
private theorem c3 : B 3481883 12 = true := by decide +kernel
private theorem c4 : B 3485979 12 = true := by decide +kernel
private theorem c5 : B 3490075 12 = true := by decide +kernel
private theorem c6 : B 3494171 12 = true := by decide +kernel
private theorem c7 : B 3498267 12 = true := by decide +kernel
private theorem c8 : B 3502363 12 = true := by decide +kernel
private theorem c9 : B 3506459 12 = true := by decide +kernel
private theorem c10 : B 3510555 12 = true := by decide +kernel
private theorem c11 : B 3514651 12 = true := by decide +kernel
private theorem c12 : B 3518747 12 = true := by decide +kernel
private theorem c13 : B 3522843 12 = true := by decide +kernel
private theorem c14 : B 3526939 12 = true := by decide +kernel
private theorem c15 : B 3531035 12 = true := by decide +kernel
private theorem c16 : B 3535131 12 = true := by decide +kernel
private theorem c17 : B 3539227 12 = true := by decide +kernel
private theorem c18 : B 3543323 12 = true := by decide +kernel
private theorem c19 : B 3547419 12 = true := by decide +kernel
private theorem c20 : B 3551515 12 = true := by decide +kernel
private theorem c21 : B 3555611 12 = true := by decide +kernel
private theorem c22 : B 3559707 12 = true := by decide +kernel
private theorem c23 : B 3563803 12 = true := by decide +kernel
private theorem c24 : B 3567899 12 = true := by decide +kernel
private theorem c25 : B 3571995 12 = true := by decide +kernel
private theorem c26 : B 3576091 12 = true := by decide +kernel
private theorem c27 : B 3580187 12 = true := by decide +kernel
private theorem c28 : B 3584283 12 = true := by decide +kernel
private theorem c29 : B 3588379 12 = true := by decide +kernel
private theorem c30 : B 3592475 12 = true := by decide +kernel
private theorem c31 : B 3596571 12 = true := by decide +kernel
private theorem c32 : B 3600667 12 = true := by decide +kernel
private theorem c33 : B 3604763 12 = true := by decide +kernel
private theorem c34 : B 3608859 12 = true := by decide +kernel
private theorem c35 : B 3612955 12 = true := by decide +kernel
private theorem c36 : B 3617051 12 = true := by decide +kernel
private theorem c37 : B 3621147 12 = true := by decide +kernel
private theorem c38 : B 3625243 12 = true := by decide +kernel
private theorem c39 : B 3629339 12 = true := by decide +kernel
private theorem c40 : B 3633435 12 = true := by decide +kernel
private theorem c41 : B 3637531 12 = true := by decide +kernel
private theorem c42 : B 3641627 12 = true := by decide +kernel
private theorem c43 : B 3645723 12 = true := by decide +kernel
private theorem c44 : B 3649819 12 = true := by decide +kernel
private theorem c45 : B 3653915 12 = true := by decide +kernel
private theorem c46 : B 3658011 12 = true := by decide +kernel
private theorem c47 : B 3662107 12 = true := by decide +kernel
private theorem c48 : B 3666203 12 = true := by decide +kernel
private theorem c49 : B 3670299 12 = true := by decide +kernel
private theorem c50 : B 3674395 12 = true := by decide +kernel
private theorem c51 : B 3678491 12 = true := by decide +kernel
private theorem c52 : B 3682587 12 = true := by decide +kernel
private theorem c53 : B 3686683 12 = true := by decide +kernel
private theorem c54 : B 3690779 12 = true := by decide +kernel
private theorem c55 : B 3694875 12 = true := by decide +kernel
private theorem c56 : B 3698971 12 = true := by decide +kernel
private theorem c57 : B 3703067 12 = true := by decide +kernel
private theorem c58 : B 3707163 12 = true := by decide +kernel
private theorem c59 : B 3711259 12 = true := by decide +kernel
private theorem c60 : B 3715355 12 = true := by decide +kernel
private theorem c61 : B 3719451 12 = true := by decide +kernel
private theorem c62 : B 3723547 12 = true := by decide +kernel
private theorem c63 : B 3727643 12 = true := by decide +kernel
private theorem c64 : B 3731739 12 = true := by decide +kernel
private theorem c65 : B 3735835 12 = true := by decide +kernel
private theorem c66 : B 3739931 12 = true := by decide +kernel
private theorem c67 : B 3744027 12 = true := by decide +kernel
private theorem c68 : B 3748123 12 = true := by decide +kernel
private theorem c69 : B 3752219 12 = true := by decide +kernel
private theorem c70 : B 3756315 12 = true := by decide +kernel
private theorem c71 : B 3760411 12 = true := by decide +kernel
private theorem c72 : B 3764507 12 = true := by decide +kernel
private theorem c73 : B 3768603 12 = true := by decide +kernel
private theorem c74 : B 3772699 12 = true := by decide +kernel
private theorem c75 : B 3776795 12 = true := by decide +kernel
private theorem c76 : B 3780891 12 = true := by decide +kernel
private theorem c77 : B 3784987 12 = true := by decide +kernel
private theorem c78 : B 3789083 12 = true := by decide +kernel
private theorem c79 : B 3793179 12 = true := by decide +kernel
private theorem c80 : B 3797275 12 = true := by decide +kernel
private theorem c81 : B 3801371 11 = true := by decide +kernel
private theorem c82 : B 3803419 9 = true := by decide +kernel
private theorem c83 : B 3803931 6 = true := by decide +kernel
private theorem c84 : B 3803995 5 = true := by decide +kernel
private theorem c85 : B 3804027 4 = true := by decide +kernel
private theorem c86 : B 3804043 3 = true := by decide +kernel
private theorem c87 : B 3804051 1 = true := by decide +kernel
private theorem c88 : B 3804053 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H2_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))) (joinSeg (seg c80) (joinSeg (seg c81) (seg c82)))) (joinSeg (joinSeg (seg c83) (joinSeg (seg c84) (seg c85))) (joinSeg (seg c86) (joinSeg (seg c87) (seg c88))))))))
