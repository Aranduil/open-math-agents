import OMAReductions.R_mo_191889_R3_H4_R1_H2_R1_H2_R1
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

private theorem c0 : B 5336 5 = true := by decide +kernel
private theorem c1 : B 5368 5 = true := by decide +kernel
private theorem c2 : B 5400 5 = true := by decide +kernel
private theorem c3 : B 5432 5 = true := by decide +kernel
private theorem c4 : B 5464 5 = true := by decide +kernel
private theorem c5 : B 5496 5 = true := by decide +kernel
private theorem c6 : B 5528 5 = true := by decide +kernel
private theorem c7 : B 5560 5 = true := by decide +kernel
private theorem c8 : B 5592 5 = true := by decide +kernel
private theorem c9 : B 5624 5 = true := by decide +kernel
private theorem c10 : B 5656 5 = true := by decide +kernel
private theorem c11 : B 5688 5 = true := by decide +kernel
private theorem c12 : B 5720 5 = true := by decide +kernel
private theorem c13 : B 5752 5 = true := by decide +kernel
private theorem c14 : B 5784 5 = true := by decide +kernel
private theorem c15 : B 5816 5 = true := by decide +kernel
private theorem c16 : B 5848 5 = true := by decide +kernel
private theorem c17 : B 5880 5 = true := by decide +kernel
private theorem c18 : B 5912 5 = true := by decide +kernel
private theorem c19 : B 5944 5 = true := by decide +kernel
private theorem c20 : B 5976 5 = true := by decide +kernel
private theorem c21 : B 6008 5 = true := by decide +kernel
private theorem c22 : B 6040 5 = true := by decide +kernel
private theorem c23 : B 6072 5 = true := by decide +kernel
private theorem c24 : B 6104 5 = true := by decide +kernel
private theorem c25 : B 6136 5 = true := by decide +kernel
private theorem c26 : B 6168 5 = true := by decide +kernel
private theorem c27 : B 6200 5 = true := by decide +kernel
private theorem c28 : B 6232 5 = true := by decide +kernel
private theorem c29 : B 6264 5 = true := by decide +kernel
private theorem c30 : B 6296 5 = true := by decide +kernel
private theorem c31 : B 6328 5 = true := by decide +kernel
private theorem c32 : B 6360 5 = true := by decide +kernel
private theorem c33 : B 6392 5 = true := by decide +kernel
private theorem c34 : B 6424 5 = true := by decide +kernel
private theorem c35 : B 6456 5 = true := by decide +kernel
private theorem c36 : B 6488 5 = true := by decide +kernel
private theorem c37 : B 6520 5 = true := by decide +kernel
private theorem c38 : B 6552 5 = true := by decide +kernel
private theorem c39 : B 6584 5 = true := by decide +kernel
private theorem c40 : B 6616 5 = true := by decide +kernel
private theorem c41 : B 6648 5 = true := by decide +kernel
private theorem c42 : B 6680 5 = true := by decide +kernel
private theorem c43 : B 6712 5 = true := by decide +kernel
private theorem c44 : B 6744 5 = true := by decide +kernel
private theorem c45 : B 6776 5 = true := by decide +kernel
private theorem c46 : B 6808 5 = true := by decide +kernel
private theorem c47 : B 6840 5 = true := by decide +kernel
private theorem c48 : B 6872 5 = true := by decide +kernel
private theorem c49 : B 6904 5 = true := by decide +kernel
private theorem c50 : B 6936 5 = true := by decide +kernel
private theorem c51 : B 6968 5 = true := by decide +kernel
private theorem c52 : B 7000 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H2_R1_H2_R1.H4 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (joinSeg (seg c1) (seg c2))) (joinSeg (seg c3) (joinSeg (seg c4) (seg c5)))) (joinSeg (joinSeg (seg c6) (joinSeg (seg c7) (seg c8))) (joinSeg (joinSeg (seg c9) (seg c10)) (joinSeg (seg c11) (seg c12))))) (joinSeg (joinSeg (joinSeg (seg c13) (joinSeg (seg c14) (seg c15))) (joinSeg (seg c16) (joinSeg (seg c17) (seg c18)))) (joinSeg (joinSeg (seg c19) (joinSeg (seg c20) (seg c21))) (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (seg c25)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c26) (joinSeg (seg c27) (seg c28))) (joinSeg (seg c29) (joinSeg (seg c30) (seg c31)))) (joinSeg (joinSeg (seg c32) (joinSeg (seg c33) (seg c34))) (joinSeg (joinSeg (seg c35) (seg c36)) (joinSeg (seg c37) (seg c38))))) (joinSeg (joinSeg (joinSeg (seg c39) (joinSeg (seg c40) (seg c41))) (joinSeg (joinSeg (seg c42) (seg c43)) (joinSeg (seg c44) (seg c45)))) (joinSeg (joinSeg (seg c46) (joinSeg (seg c47) (seg c48))) (joinSeg (joinSeg (seg c49) (seg c50)) (joinSeg (seg c51) (seg c52)))))))
