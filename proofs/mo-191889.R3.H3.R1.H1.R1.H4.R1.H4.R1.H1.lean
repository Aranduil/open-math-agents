import OMAReductions.R_mo_191889_R3_H3_R1_H1_R1_H4_R1_H4_R1
import Mathlib

open private OMA.R_mo_191889_R3_H3_R1.boxIndex
  OMA.R_mo_191889_R3_H3_R1.block
  OMA.R_mo_191889_R3_H3_R1.block_sound
  from OMAReductions.R_mo_191889_R3_H3_R1

private abbrev B := OMA.R_mo_191889_R3_H3_R1.block OMA.R_mo_191889_R3_H3_R1.boxIndex
private abbrev R (l h : ℕ) := ∀ i : ℕ, l ≤ i → i < h → OMA.R_mo_191889_R3_H3_R1.boxIndex i = true
private theorem seg {l n : ℕ} (h : B l n = true) : R l (l+2^n) :=
  fun _ lo hi => OMA.R_mo_191889_R3_H3_R1.block_sound h lo hi
private theorem joinSeg {l m h : ℕ} (a : R l m) (b : R m h) : R l h := by
  intro i il ih
  rcases lt_or_ge i m with e|e
  · exact a i il e
  · exact b i e ih

private theorem c0 : B 68158 9 = true := by decide +kernel
private theorem c1 : B 68670 9 = true := by decide +kernel
private theorem c2 : B 69182 9 = true := by decide +kernel
private theorem c3 : B 69694 9 = true := by decide +kernel
private theorem c4 : B 70206 9 = true := by decide +kernel
private theorem c5 : B 70718 9 = true := by decide +kernel
private theorem c6 : B 71230 9 = true := by decide +kernel
private theorem c7 : B 71742 9 = true := by decide +kernel
private theorem c8 : B 72254 9 = true := by decide +kernel
private theorem c9 : B 72766 9 = true := by decide +kernel
private theorem c10 : B 73278 9 = true := by decide +kernel
private theorem c11 : B 73790 9 = true := by decide +kernel
private theorem c12 : B 74302 9 = true := by decide +kernel
private theorem c13 : B 74814 9 = true := by decide +kernel
private theorem c14 : B 75326 9 = true := by decide +kernel
private theorem c15 : B 75838 9 = true := by decide +kernel
private theorem c16 : B 76350 9 = true := by decide +kernel
private theorem c17 : B 76862 9 = true := by decide +kernel
private theorem c18 : B 77374 9 = true := by decide +kernel
private theorem c19 : B 77886 9 = true := by decide +kernel
private theorem c20 : B 78398 9 = true := by decide +kernel
private theorem c21 : B 78910 9 = true := by decide +kernel
private theorem c22 : B 79422 9 = true := by decide +kernel
private theorem c23 : B 79934 9 = true := by decide +kernel
private theorem c24 : B 80446 9 = true := by decide +kernel
private theorem c25 : B 80958 9 = true := by decide +kernel
private theorem c26 : B 81470 9 = true := by decide +kernel
private theorem c27 : B 81982 9 = true := by decide +kernel
private theorem c28 : B 82494 9 = true := by decide +kernel
private theorem c29 : B 83006 9 = true := by decide +kernel
private theorem c30 : B 83518 9 = true := by decide +kernel
private theorem c31 : B 84030 9 = true := by decide +kernel
private theorem c32 : B 84542 9 = true := by decide +kernel
private theorem c33 : B 85054 9 = true := by decide +kernel
private theorem c34 : B 85566 9 = true := by decide +kernel
private theorem c35 : B 86078 9 = true := by decide +kernel
private theorem c36 : B 86590 9 = true := by decide +kernel
private theorem c37 : B 87102 9 = true := by decide +kernel
private theorem c38 : B 87614 9 = true := by decide +kernel
private theorem c39 : B 88126 9 = true := by decide +kernel
private theorem c40 : B 88638 9 = true := by decide +kernel
private theorem c41 : B 89150 9 = true := by decide +kernel
private theorem c42 : B 89662 9 = true := by decide +kernel
private theorem c43 : B 90174 9 = true := by decide +kernel
private theorem c44 : B 90686 9 = true := by decide +kernel
private theorem c45 : B 91198 9 = true := by decide +kernel
private theorem c46 : B 91710 9 = true := by decide +kernel
private theorem c47 : B 92222 9 = true := by decide +kernel
private theorem c48 : B 92734 9 = true := by decide +kernel
private theorem c49 : B 93246 9 = true := by decide +kernel
private theorem c50 : B 93758 5 = true := by decide +kernel
private theorem c51 : B 93790 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H1_R1_H4_R1_H4_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (joinSeg (seg c1) (seg c2))) (joinSeg (seg c3) (joinSeg (seg c4) (seg c5)))) (joinSeg (joinSeg (seg c6) (joinSeg (seg c7) (seg c8))) (joinSeg (joinSeg (seg c9) (seg c10)) (joinSeg (seg c11) (seg c12))))) (joinSeg (joinSeg (joinSeg (seg c13) (joinSeg (seg c14) (seg c15))) (joinSeg (seg c16) (joinSeg (seg c17) (seg c18)))) (joinSeg (joinSeg (seg c19) (joinSeg (seg c20) (seg c21))) (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (seg c25)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c26) (joinSeg (seg c27) (seg c28))) (joinSeg (seg c29) (joinSeg (seg c30) (seg c31)))) (joinSeg (joinSeg (seg c32) (joinSeg (seg c33) (seg c34))) (joinSeg (joinSeg (seg c35) (seg c36)) (joinSeg (seg c37) (seg c38))))) (joinSeg (joinSeg (joinSeg (seg c39) (joinSeg (seg c40) (seg c41))) (joinSeg (seg c42) (joinSeg (seg c43) (seg c44)))) (joinSeg (joinSeg (seg c45) (joinSeg (seg c46) (seg c47))) (joinSeg (joinSeg (seg c48) (seg c49)) (joinSeg (seg c50) (seg c51)))))))
