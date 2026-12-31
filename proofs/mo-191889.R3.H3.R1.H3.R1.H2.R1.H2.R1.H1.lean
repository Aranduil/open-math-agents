import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H2_R1_H2_R1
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

private theorem c0 : B 3804054 12 = true := by decide +kernel
private theorem c1 : B 3808150 12 = true := by decide +kernel
private theorem c2 : B 3812246 12 = true := by decide +kernel
private theorem c3 : B 3816342 12 = true := by decide +kernel
private theorem c4 : B 3820438 12 = true := by decide +kernel
private theorem c5 : B 3824534 12 = true := by decide +kernel
private theorem c6 : B 3828630 12 = true := by decide +kernel
private theorem c7 : B 3832726 12 = true := by decide +kernel
private theorem c8 : B 3836822 12 = true := by decide +kernel
private theorem c9 : B 3840918 12 = true := by decide +kernel
private theorem c10 : B 3845014 12 = true := by decide +kernel
private theorem c11 : B 3849110 12 = true := by decide +kernel
private theorem c12 : B 3853206 12 = true := by decide +kernel
private theorem c13 : B 3857302 12 = true := by decide +kernel
private theorem c14 : B 3861398 12 = true := by decide +kernel
private theorem c15 : B 3865494 12 = true := by decide +kernel
private theorem c16 : B 3869590 12 = true := by decide +kernel
private theorem c17 : B 3873686 12 = true := by decide +kernel
private theorem c18 : B 3877782 12 = true := by decide +kernel
private theorem c19 : B 3881878 12 = true := by decide +kernel
private theorem c20 : B 3885974 12 = true := by decide +kernel
private theorem c21 : B 3890070 12 = true := by decide +kernel
private theorem c22 : B 3894166 12 = true := by decide +kernel
private theorem c23 : B 3898262 12 = true := by decide +kernel
private theorem c24 : B 3902358 12 = true := by decide +kernel
private theorem c25 : B 3906454 12 = true := by decide +kernel
private theorem c26 : B 3910550 12 = true := by decide +kernel
private theorem c27 : B 3914646 12 = true := by decide +kernel
private theorem c28 : B 3918742 12 = true := by decide +kernel
private theorem c29 : B 3922838 12 = true := by decide +kernel
private theorem c30 : B 3926934 12 = true := by decide +kernel
private theorem c31 : B 3931030 12 = true := by decide +kernel
private theorem c32 : B 3935126 12 = true := by decide +kernel
private theorem c33 : B 3939222 12 = true := by decide +kernel
private theorem c34 : B 3943318 12 = true := by decide +kernel
private theorem c35 : B 3947414 12 = true := by decide +kernel
private theorem c36 : B 3951510 12 = true := by decide +kernel
private theorem c37 : B 3955606 12 = true := by decide +kernel
private theorem c38 : B 3959702 12 = true := by decide +kernel
private theorem c39 : B 3963798 12 = true := by decide +kernel
private theorem c40 : B 3967894 12 = true := by decide +kernel
private theorem c41 : B 3971990 12 = true := by decide +kernel
private theorem c42 : B 3976086 12 = true := by decide +kernel
private theorem c43 : B 3980182 12 = true := by decide +kernel
private theorem c44 : B 3984278 12 = true := by decide +kernel
private theorem c45 : B 3988374 12 = true := by decide +kernel
private theorem c46 : B 3992470 12 = true := by decide +kernel
private theorem c47 : B 3996566 12 = true := by decide +kernel
private theorem c48 : B 4000662 12 = true := by decide +kernel
private theorem c49 : B 4004758 12 = true := by decide +kernel
private theorem c50 : B 4008854 12 = true := by decide +kernel
private theorem c51 : B 4012950 12 = true := by decide +kernel
private theorem c52 : B 4017046 12 = true := by decide +kernel
private theorem c53 : B 4021142 12 = true := by decide +kernel
private theorem c54 : B 4025238 12 = true := by decide +kernel
private theorem c55 : B 4029334 12 = true := by decide +kernel
private theorem c56 : B 4033430 12 = true := by decide +kernel
private theorem c57 : B 4037526 12 = true := by decide +kernel
private theorem c58 : B 4041622 12 = true := by decide +kernel
private theorem c59 : B 4045718 12 = true := by decide +kernel
private theorem c60 : B 4049814 12 = true := by decide +kernel
private theorem c61 : B 4053910 12 = true := by decide +kernel
private theorem c62 : B 4058006 12 = true := by decide +kernel
private theorem c63 : B 4062102 12 = true := by decide +kernel
private theorem c64 : B 4066198 12 = true := by decide +kernel
private theorem c65 : B 4070294 12 = true := by decide +kernel
private theorem c66 : B 4074390 12 = true := by decide +kernel
private theorem c67 : B 4078486 12 = true := by decide +kernel
private theorem c68 : B 4082582 12 = true := by decide +kernel
private theorem c69 : B 4086678 12 = true := by decide +kernel
private theorem c70 : B 4090774 12 = true := by decide +kernel
private theorem c71 : B 4094870 12 = true := by decide +kernel
private theorem c72 : B 4098966 12 = true := by decide +kernel
private theorem c73 : B 4103062 12 = true := by decide +kernel
private theorem c74 : B 4107158 12 = true := by decide +kernel
private theorem c75 : B 4111254 12 = true := by decide +kernel
private theorem c76 : B 4115350 12 = true := by decide +kernel
private theorem c77 : B 4119446 12 = true := by decide +kernel
private theorem c78 : B 4123542 12 = true := by decide +kernel
private theorem c79 : B 4127638 12 = true := by decide +kernel
private theorem c80 : B 4131734 12 = true := by decide +kernel
private theorem c81 : B 4135830 11 = true := by decide +kernel
private theorem c82 : B 4137878 9 = true := by decide +kernel
private theorem c83 : B 4138390 6 = true := by decide +kernel
private theorem c84 : B 4138454 5 = true := by decide +kernel
private theorem c85 : B 4138486 4 = true := by decide +kernel
private theorem c86 : B 4138502 3 = true := by decide +kernel
private theorem c87 : B 4138510 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H2_R1_H2_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (seg c78)) (joinSeg (seg c79) (joinSeg (seg c80) (seg c81)))) (joinSeg (joinSeg (seg c82) (joinSeg (seg c83) (seg c84))) (joinSeg (seg c85) (joinSeg (seg c86) (seg c87))))))))
