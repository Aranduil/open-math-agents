import OMAReductions.R_mo_191889_R3_H3_R1_H2_R1_H2_R1
import Mathlib

open private OMA.R_mo_191889_R3_H3_R1.onIndex
  OMA.R_mo_191889_R3_H3_R1.block
  OMA.R_mo_191889_R3_H3_R1.block_sound
  from OMAReductions.R_mo_191889_R3_H3_R1

private abbrev B := OMA.R_mo_191889_R3_H3_R1.block OMA.R_mo_191889_R3_H3_R1.onIndex
private abbrev R (l h : ℕ) := ∀ i : ℕ, l ≤ i → i < h → OMA.R_mo_191889_R3_H3_R1.onIndex i = true
private theorem seg {l n : ℕ} (h : B l n = true) : R l (l+2^n) :=
  fun _ lo hi => OMA.R_mo_191889_R3_H3_R1.block_sound h lo hi
private theorem joinSeg {l m h : ℕ} (a : R l m) (b : R m h) : R l h := by
  intro i il ih
  rcases lt_or_ge i m with e|e
  · exact a i il e
  · exact b i e ih

private theorem c0 : B 3932692 14 = true := by decide +kernel
private theorem c1 : B 3949076 14 = true := by decide +kernel
private theorem c2 : B 3965460 14 = true := by decide +kernel
private theorem c3 : B 3981844 14 = true := by decide +kernel
private theorem c4 : B 3998228 14 = true := by decide +kernel
private theorem c5 : B 4014612 14 = true := by decide +kernel
private theorem c6 : B 4030996 14 = true := by decide +kernel
private theorem c7 : B 4047380 14 = true := by decide +kernel
private theorem c8 : B 4063764 14 = true := by decide +kernel
private theorem c9 : B 4080148 14 = true := by decide +kernel
private theorem c10 : B 4096532 14 = true := by decide +kernel
private theorem c11 : B 4112916 14 = true := by decide +kernel
private theorem c12 : B 4129300 14 = true := by decide +kernel
private theorem c13 : B 4145684 14 = true := by decide +kernel
private theorem c14 : B 4162068 14 = true := by decide +kernel
private theorem c15 : B 4178452 14 = true := by decide +kernel
private theorem c16 : B 4194836 14 = true := by decide +kernel
private theorem c17 : B 4211220 14 = true := by decide +kernel
private theorem c18 : B 4227604 14 = true := by decide +kernel
private theorem c19 : B 4243988 14 = true := by decide +kernel
private theorem c20 : B 4260372 14 = true := by decide +kernel
private theorem c21 : B 4276756 14 = true := by decide +kernel
private theorem c22 : B 4293140 14 = true := by decide +kernel
private theorem c23 : B 4309524 14 = true := by decide +kernel
private theorem c24 : B 4325908 14 = true := by decide +kernel
private theorem c25 : B 4342292 14 = true := by decide +kernel
private theorem c26 : B 4358676 14 = true := by decide +kernel
private theorem c27 : B 4375060 14 = true := by decide +kernel
private theorem c28 : B 4391444 14 = true := by decide +kernel
private theorem c29 : B 4407828 14 = true := by decide +kernel
private theorem c30 : B 4424212 14 = true := by decide +kernel
private theorem c31 : B 4440596 14 = true := by decide +kernel
private theorem c32 : B 4456980 14 = true := by decide +kernel
private theorem c33 : B 4473364 14 = true := by decide +kernel
private theorem c34 : B 4489748 14 = true := by decide +kernel
private theorem c35 : B 4506132 14 = true := by decide +kernel
private theorem c36 : B 4522516 14 = true := by decide +kernel
private theorem c37 : B 4538900 14 = true := by decide +kernel
private theorem c38 : B 4555284 14 = true := by decide +kernel
private theorem c39 : B 4571668 14 = true := by decide +kernel
private theorem c40 : B 4588052 14 = true := by decide +kernel
private theorem c41 : B 4604436 14 = true := by decide +kernel
private theorem c42 : B 4620820 14 = true := by decide +kernel
private theorem c43 : B 4637204 14 = true := by decide +kernel
private theorem c44 : B 4653588 14 = true := by decide +kernel
private theorem c45 : B 4669972 14 = true := by decide +kernel
private theorem c46 : B 4686356 14 = true := by decide +kernel
private theorem c47 : B 4702740 14 = true := by decide +kernel
private theorem c48 : B 4719124 14 = true := by decide +kernel
private theorem c49 : B 4735508 14 = true := by decide +kernel
private theorem c50 : B 4751892 14 = true := by decide +kernel
private theorem c51 : B 4768276 14 = true := by decide +kernel
private theorem c52 : B 4784660 14 = true := by decide +kernel
private theorem c53 : B 4801044 14 = true := by decide +kernel
private theorem c54 : B 4817428 14 = true := by decide +kernel
private theorem c55 : B 4833812 14 = true := by decide +kernel
private theorem c56 : B 4850196 14 = true := by decide +kernel
private theorem c57 : B 4866580 14 = true := by decide +kernel
private theorem c58 : B 4882964 10 = true := by decide +kernel
private theorem c59 : B 4883988 9 = true := by decide +kernel
private theorem c60 : B 4884500 6 = true := by decide +kernel
private theorem c61 : B 4884564 5 = true := by decide +kernel
private theorem c62 : B 4884596 4 = true := by decide +kernel
private theorem c63 : B 4884612 1 = true := by decide +kernel
private theorem c64 : B 4884614 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H2_R1_H2_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (seg c7)))) (joinSeg (joinSeg (joinSeg (seg c8) (seg c9)) (joinSeg (seg c10) (seg c11))) (joinSeg (joinSeg (seg c12) (seg c13)) (joinSeg (seg c14) (seg c15))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c16) (seg c17)) (joinSeg (seg c18) (seg c19))) (joinSeg (joinSeg (seg c20) (seg c21)) (joinSeg (seg c22) (seg c23)))) (joinSeg (joinSeg (joinSeg (seg c24) (seg c25)) (joinSeg (seg c26) (seg c27))) (joinSeg (joinSeg (seg c28) (seg c29)) (joinSeg (seg c30) (seg c31)))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c32) (seg c33)) (joinSeg (seg c34) (seg c35))) (joinSeg (joinSeg (seg c36) (seg c37)) (joinSeg (seg c38) (seg c39)))) (joinSeg (joinSeg (joinSeg (seg c40) (seg c41)) (joinSeg (seg c42) (seg c43))) (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (seg c47))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c48) (seg c49)) (joinSeg (seg c50) (seg c51))) (joinSeg (joinSeg (seg c52) (seg c53)) (joinSeg (seg c54) (seg c55)))) (joinSeg (joinSeg (joinSeg (seg c56) (seg c57)) (joinSeg (seg c58) (seg c59))) (joinSeg (joinSeg (seg c60) (seg c61)) (joinSeg (seg c62) (joinSeg (seg c63) (seg c64))))))))
