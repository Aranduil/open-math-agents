import OMAReductions.R_mo_191889_R3_H4_R1_H3_R1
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

private theorem c0 : B 25624 6 = true := by decide +kernel
private theorem c1 : B 25688 6 = true := by decide +kernel
private theorem c2 : B 25752 6 = true := by decide +kernel
private theorem c3 : B 25816 6 = true := by decide +kernel
private theorem c4 : B 25880 6 = true := by decide +kernel
private theorem c5 : B 25944 6 = true := by decide +kernel
private theorem c6 : B 26008 6 = true := by decide +kernel
private theorem c7 : B 26072 6 = true := by decide +kernel
private theorem c8 : B 26136 6 = true := by decide +kernel
private theorem c9 : B 26200 6 = true := by decide +kernel
private theorem c10 : B 26264 6 = true := by decide +kernel
private theorem c11 : B 26328 6 = true := by decide +kernel
private theorem c12 : B 26392 6 = true := by decide +kernel
private theorem c13 : B 26456 6 = true := by decide +kernel
private theorem c14 : B 26520 6 = true := by decide +kernel
private theorem c15 : B 26584 6 = true := by decide +kernel
private theorem c16 : B 26648 6 = true := by decide +kernel
private theorem c17 : B 26712 6 = true := by decide +kernel
private theorem c18 : B 26776 6 = true := by decide +kernel
private theorem c19 : B 26840 6 = true := by decide +kernel
private theorem c20 : B 26904 6 = true := by decide +kernel
private theorem c21 : B 26968 6 = true := by decide +kernel
private theorem c22 : B 27032 6 = true := by decide +kernel
private theorem c23 : B 27096 6 = true := by decide +kernel
private theorem c24 : B 27160 6 = true := by decide +kernel
private theorem c25 : B 27224 6 = true := by decide +kernel
private theorem c26 : B 27288 6 = true := by decide +kernel
private theorem c27 : B 27352 6 = true := by decide +kernel
private theorem c28 : B 27416 6 = true := by decide +kernel
private theorem c29 : B 27480 6 = true := by decide +kernel
private theorem c30 : B 27544 6 = true := by decide +kernel
private theorem c31 : B 27608 6 = true := by decide +kernel
private theorem c32 : B 27672 6 = true := by decide +kernel
private theorem c33 : B 27736 6 = true := by decide +kernel
private theorem c34 : B 27800 6 = true := by decide +kernel
private theorem c35 : B 27864 5 = true := by decide +kernel
private theorem c36 : B 27896 2 = true := by decide +kernel
private theorem c37 : B 27900 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H3_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (joinSeg (seg c7) (seg c8))))) (joinSeg (joinSeg (joinSeg (seg c9) (seg c10)) (joinSeg (seg c11) (joinSeg (seg c12) (seg c13)))) (joinSeg (joinSeg (seg c14) (seg c15)) (joinSeg (seg c16) (joinSeg (seg c17) (seg c18)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c19) (seg c20)) (joinSeg (seg c21) (seg c22))) (joinSeg (joinSeg (seg c23) (seg c24)) (joinSeg (seg c25) (joinSeg (seg c26) (seg c27))))) (joinSeg (joinSeg (joinSeg (seg c28) (seg c29)) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32)))) (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))))))
