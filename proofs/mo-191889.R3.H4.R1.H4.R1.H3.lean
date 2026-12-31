import OMAReductions.R_mo_191889_R3_H4_R1_H4_R1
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

private theorem c0 : B 53127 6 = true := by decide +kernel
private theorem c1 : B 53191 6 = true := by decide +kernel
private theorem c2 : B 53255 6 = true := by decide +kernel
private theorem c3 : B 53319 6 = true := by decide +kernel
private theorem c4 : B 53383 6 = true := by decide +kernel
private theorem c5 : B 53447 6 = true := by decide +kernel
private theorem c6 : B 53511 6 = true := by decide +kernel
private theorem c7 : B 53575 6 = true := by decide +kernel
private theorem c8 : B 53639 6 = true := by decide +kernel
private theorem c9 : B 53703 6 = true := by decide +kernel
private theorem c10 : B 53767 6 = true := by decide +kernel
private theorem c11 : B 53831 6 = true := by decide +kernel
private theorem c12 : B 53895 6 = true := by decide +kernel
private theorem c13 : B 53959 6 = true := by decide +kernel
private theorem c14 : B 54023 6 = true := by decide +kernel
private theorem c15 : B 54087 6 = true := by decide +kernel
private theorem c16 : B 54151 6 = true := by decide +kernel
private theorem c17 : B 54215 6 = true := by decide +kernel
private theorem c18 : B 54279 6 = true := by decide +kernel
private theorem c19 : B 54343 6 = true := by decide +kernel
private theorem c20 : B 54407 6 = true := by decide +kernel
private theorem c21 : B 54471 6 = true := by decide +kernel
private theorem c22 : B 54535 6 = true := by decide +kernel
private theorem c23 : B 54599 6 = true := by decide +kernel
private theorem c24 : B 54663 6 = true := by decide +kernel
private theorem c25 : B 54727 6 = true := by decide +kernel
private theorem c26 : B 54791 6 = true := by decide +kernel
private theorem c27 : B 54855 6 = true := by decide +kernel
private theorem c28 : B 54919 6 = true := by decide +kernel
private theorem c29 : B 54983 6 = true := by decide +kernel
private theorem c30 : B 55047 6 = true := by decide +kernel
private theorem c31 : B 55111 6 = true := by decide +kernel
private theorem c32 : B 55175 6 = true := by decide +kernel
private theorem c33 : B 55239 6 = true := by decide +kernel
private theorem c34 : B 55303 6 = true := by decide +kernel
private theorem c35 : B 55367 6 = true := by decide +kernel
private theorem c36 : B 55431 6 = true := by decide +kernel
private theorem c37 : B 55495 6 = true := by decide +kernel
private theorem c38 : B 55559 6 = true := by decide +kernel
private theorem c39 : B 55623 6 = true := by decide +kernel
private theorem c40 : B 55687 6 = true := by decide +kernel
private theorem c41 : B 55751 6 = true := by decide +kernel
private theorem c42 : B 55815 6 = true := by decide +kernel
private theorem c43 : B 55879 6 = true := by decide +kernel
private theorem c44 : B 55943 6 = true := by decide +kernel
private theorem c45 : B 56007 6 = true := by decide +kernel
private theorem c46 : B 56071 6 = true := by decide +kernel
private theorem c47 : B 56135 6 = true := by decide +kernel
private theorem c48 : B 56199 6 = true := by decide +kernel
private theorem c49 : B 56263 6 = true := by decide +kernel
private theorem c50 : B 56327 6 = true := by decide +kernel
private theorem c51 : B 56391 6 = true := by decide +kernel
private theorem c52 : B 56455 6 = true := by decide +kernel
private theorem c53 : B 56519 6 = true := by decide +kernel
private theorem c54 : B 56583 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H4_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (joinSeg (seg c1) (seg c2))) (joinSeg (seg c3) (joinSeg (seg c4) (seg c5)))) (joinSeg (joinSeg (seg c6) (joinSeg (seg c7) (seg c8))) (joinSeg (joinSeg (seg c9) (seg c10)) (joinSeg (seg c11) (seg c12))))) (joinSeg (joinSeg (joinSeg (seg c13) (joinSeg (seg c14) (seg c15))) (joinSeg (joinSeg (seg c16) (seg c17)) (joinSeg (seg c18) (seg c19)))) (joinSeg (joinSeg (seg c20) (joinSeg (seg c21) (seg c22))) (joinSeg (joinSeg (seg c23) (seg c24)) (joinSeg (seg c25) (seg c26)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (joinSeg (seg c30) (seg c31)) (joinSeg (seg c32) (seg c33)))) (joinSeg (joinSeg (seg c34) (joinSeg (seg c35) (seg c36))) (joinSeg (joinSeg (seg c37) (seg c38)) (joinSeg (seg c39) (seg c40))))) (joinSeg (joinSeg (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))) (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (seg c47)))) (joinSeg (joinSeg (seg c48) (joinSeg (seg c49) (seg c50))) (joinSeg (joinSeg (seg c51) (seg c52)) (joinSeg (seg c53) (seg c54)))))))
