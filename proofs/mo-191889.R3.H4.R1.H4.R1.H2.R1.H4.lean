import OMAReductions.R_mo_191889_R3_H4_R1_H4_R1_H2_R1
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

private theorem c0 : B 49785 6 = true := by decide +kernel
private theorem c1 : B 49849 6 = true := by decide +kernel
private theorem c2 : B 49913 6 = true := by decide +kernel
private theorem c3 : B 49977 6 = true := by decide +kernel
private theorem c4 : B 50041 6 = true := by decide +kernel
private theorem c5 : B 50105 6 = true := by decide +kernel
private theorem c6 : B 50169 6 = true := by decide +kernel
private theorem c7 : B 50233 6 = true := by decide +kernel
private theorem c8 : B 50297 6 = true := by decide +kernel
private theorem c9 : B 50361 6 = true := by decide +kernel
private theorem c10 : B 50425 6 = true := by decide +kernel
private theorem c11 : B 50489 6 = true := by decide +kernel
private theorem c12 : B 50553 6 = true := by decide +kernel
private theorem c13 : B 50617 6 = true := by decide +kernel
private theorem c14 : B 50681 6 = true := by decide +kernel
private theorem c15 : B 50745 6 = true := by decide +kernel
private theorem c16 : B 50809 6 = true := by decide +kernel
private theorem c17 : B 50873 6 = true := by decide +kernel
private theorem c18 : B 50937 6 = true := by decide +kernel
private theorem c19 : B 51001 6 = true := by decide +kernel
private theorem c20 : B 51065 6 = true := by decide +kernel
private theorem c21 : B 51129 6 = true := by decide +kernel
private theorem c22 : B 51193 6 = true := by decide +kernel
private theorem c23 : B 51257 6 = true := by decide +kernel
private theorem c24 : B 51321 6 = true := by decide +kernel
private theorem c25 : B 51385 6 = true := by decide +kernel
private theorem c26 : B 51449 6 = true := by decide +kernel
private theorem c27 : B 51513 6 = true := by decide +kernel
private theorem c28 : B 51577 6 = true := by decide +kernel
private theorem c29 : B 51641 6 = true := by decide +kernel
private theorem c30 : B 51705 6 = true := by decide +kernel
private theorem c31 : B 51769 6 = true := by decide +kernel
private theorem c32 : B 51833 6 = true := by decide +kernel
private theorem c33 : B 51897 6 = true := by decide +kernel
private theorem c34 : B 51961 6 = true := by decide +kernel
private theorem c35 : B 52025 6 = true := by decide +kernel
private theorem c36 : B 52089 6 = true := by decide +kernel
private theorem c37 : B 52153 6 = true := by decide +kernel
private theorem c38 : B 52217 6 = true := by decide +kernel
private theorem c39 : B 52281 6 = true := by decide +kernel
private theorem c40 : B 52345 6 = true := by decide +kernel
private theorem c41 : B 52409 6 = true := by decide +kernel
private theorem c42 : B 52473 6 = true := by decide +kernel
private theorem c43 : B 52537 6 = true := by decide +kernel
private theorem c44 : B 52601 6 = true := by decide +kernel
private theorem c45 : B 52665 6 = true := by decide +kernel
private theorem c46 : B 52729 6 = true := by decide +kernel
private theorem c47 : B 52793 6 = true := by decide +kernel
private theorem c48 : B 52857 6 = true := by decide +kernel
private theorem c49 : B 52921 6 = true := by decide +kernel
private theorem c50 : B 52985 6 = true := by decide +kernel
private theorem c51 : B 53049 6 = true := by decide +kernel
private theorem c52 : B 53113 3 = true := by decide +kernel
private theorem c53 : B 53121 2 = true := by decide +kernel
private theorem c54 : B 53125 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H4_R1_H2_R1.H4 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (joinSeg (seg c1) (seg c2))) (joinSeg (seg c3) (joinSeg (seg c4) (seg c5)))) (joinSeg (joinSeg (seg c6) (joinSeg (seg c7) (seg c8))) (joinSeg (joinSeg (seg c9) (seg c10)) (joinSeg (seg c11) (seg c12))))) (joinSeg (joinSeg (joinSeg (seg c13) (joinSeg (seg c14) (seg c15))) (joinSeg (joinSeg (seg c16) (seg c17)) (joinSeg (seg c18) (seg c19)))) (joinSeg (joinSeg (seg c20) (joinSeg (seg c21) (seg c22))) (joinSeg (joinSeg (seg c23) (seg c24)) (joinSeg (seg c25) (seg c26)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (joinSeg (seg c30) (seg c31)) (joinSeg (seg c32) (seg c33)))) (joinSeg (joinSeg (seg c34) (joinSeg (seg c35) (seg c36))) (joinSeg (joinSeg (seg c37) (seg c38)) (joinSeg (seg c39) (seg c40))))) (joinSeg (joinSeg (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))) (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (seg c47)))) (joinSeg (joinSeg (seg c48) (joinSeg (seg c49) (seg c50))) (joinSeg (joinSeg (seg c51) (seg c52)) (joinSeg (seg c53) (seg c54)))))))
