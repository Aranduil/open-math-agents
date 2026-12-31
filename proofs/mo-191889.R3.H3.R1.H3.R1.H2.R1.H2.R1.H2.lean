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

private theorem c0 : B 4138514 12 = true := by decide +kernel
private theorem c1 : B 4142610 12 = true := by decide +kernel
private theorem c2 : B 4146706 12 = true := by decide +kernel
private theorem c3 : B 4150802 12 = true := by decide +kernel
private theorem c4 : B 4154898 12 = true := by decide +kernel
private theorem c5 : B 4158994 12 = true := by decide +kernel
private theorem c6 : B 4163090 12 = true := by decide +kernel
private theorem c7 : B 4167186 12 = true := by decide +kernel
private theorem c8 : B 4171282 12 = true := by decide +kernel
private theorem c9 : B 4175378 12 = true := by decide +kernel
private theorem c10 : B 4179474 12 = true := by decide +kernel
private theorem c11 : B 4183570 12 = true := by decide +kernel
private theorem c12 : B 4187666 12 = true := by decide +kernel
private theorem c13 : B 4191762 12 = true := by decide +kernel
private theorem c14 : B 4195858 12 = true := by decide +kernel
private theorem c15 : B 4199954 12 = true := by decide +kernel
private theorem c16 : B 4204050 12 = true := by decide +kernel
private theorem c17 : B 4208146 12 = true := by decide +kernel
private theorem c18 : B 4212242 12 = true := by decide +kernel
private theorem c19 : B 4216338 12 = true := by decide +kernel
private theorem c20 : B 4220434 12 = true := by decide +kernel
private theorem c21 : B 4224530 12 = true := by decide +kernel
private theorem c22 : B 4228626 12 = true := by decide +kernel
private theorem c23 : B 4232722 12 = true := by decide +kernel
private theorem c24 : B 4236818 12 = true := by decide +kernel
private theorem c25 : B 4240914 12 = true := by decide +kernel
private theorem c26 : B 4245010 12 = true := by decide +kernel
private theorem c27 : B 4249106 12 = true := by decide +kernel
private theorem c28 : B 4253202 12 = true := by decide +kernel
private theorem c29 : B 4257298 12 = true := by decide +kernel
private theorem c30 : B 4261394 12 = true := by decide +kernel
private theorem c31 : B 4265490 12 = true := by decide +kernel
private theorem c32 : B 4269586 12 = true := by decide +kernel
private theorem c33 : B 4273682 12 = true := by decide +kernel
private theorem c34 : B 4277778 12 = true := by decide +kernel
private theorem c35 : B 4281874 12 = true := by decide +kernel
private theorem c36 : B 4285970 12 = true := by decide +kernel
private theorem c37 : B 4290066 12 = true := by decide +kernel
private theorem c38 : B 4294162 12 = true := by decide +kernel
private theorem c39 : B 4298258 12 = true := by decide +kernel
private theorem c40 : B 4302354 12 = true := by decide +kernel
private theorem c41 : B 4306450 12 = true := by decide +kernel
private theorem c42 : B 4310546 12 = true := by decide +kernel
private theorem c43 : B 4314642 12 = true := by decide +kernel
private theorem c44 : B 4318738 12 = true := by decide +kernel
private theorem c45 : B 4322834 12 = true := by decide +kernel
private theorem c46 : B 4326930 12 = true := by decide +kernel
private theorem c47 : B 4331026 12 = true := by decide +kernel
private theorem c48 : B 4335122 12 = true := by decide +kernel
private theorem c49 : B 4339218 12 = true := by decide +kernel
private theorem c50 : B 4343314 12 = true := by decide +kernel
private theorem c51 : B 4347410 12 = true := by decide +kernel
private theorem c52 : B 4351506 12 = true := by decide +kernel
private theorem c53 : B 4355602 12 = true := by decide +kernel
private theorem c54 : B 4359698 12 = true := by decide +kernel
private theorem c55 : B 4363794 12 = true := by decide +kernel
private theorem c56 : B 4367890 12 = true := by decide +kernel
private theorem c57 : B 4371986 12 = true := by decide +kernel
private theorem c58 : B 4376082 12 = true := by decide +kernel
private theorem c59 : B 4380178 12 = true := by decide +kernel
private theorem c60 : B 4384274 12 = true := by decide +kernel
private theorem c61 : B 4388370 12 = true := by decide +kernel
private theorem c62 : B 4392466 12 = true := by decide +kernel
private theorem c63 : B 4396562 12 = true := by decide +kernel
private theorem c64 : B 4400658 12 = true := by decide +kernel
private theorem c65 : B 4404754 12 = true := by decide +kernel
private theorem c66 : B 4408850 12 = true := by decide +kernel
private theorem c67 : B 4412946 12 = true := by decide +kernel
private theorem c68 : B 4417042 12 = true := by decide +kernel
private theorem c69 : B 4421138 12 = true := by decide +kernel
private theorem c70 : B 4425234 12 = true := by decide +kernel
private theorem c71 : B 4429330 12 = true := by decide +kernel
private theorem c72 : B 4433426 12 = true := by decide +kernel
private theorem c73 : B 4437522 12 = true := by decide +kernel
private theorem c74 : B 4441618 12 = true := by decide +kernel
private theorem c75 : B 4445714 12 = true := by decide +kernel
private theorem c76 : B 4449810 12 = true := by decide +kernel
private theorem c77 : B 4453906 12 = true := by decide +kernel
private theorem c78 : B 4458002 12 = true := by decide +kernel
private theorem c79 : B 4462098 12 = true := by decide +kernel
private theorem c80 : B 4466194 12 = true := by decide +kernel
private theorem c81 : B 4470290 11 = true := by decide +kernel
private theorem c82 : B 4472338 9 = true := by decide +kernel
private theorem c83 : B 4472850 6 = true := by decide +kernel
private theorem c84 : B 4472914 5 = true := by decide +kernel
private theorem c85 : B 4472946 4 = true := by decide +kernel
private theorem c86 : B 4472962 3 = true := by decide +kernel
private theorem c87 : B 4472970 1 = true := by decide +kernel
private theorem c88 : B 4472972 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H2_R1_H2_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))) (joinSeg (seg c80) (joinSeg (seg c81) (seg c82)))) (joinSeg (joinSeg (seg c83) (joinSeg (seg c84) (seg c85))) (joinSeg (seg c86) (joinSeg (seg c87) (seg c88))))))))
