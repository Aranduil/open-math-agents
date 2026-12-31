import OMAReductions.R_mo_191889_R3_H3_R1_H1_R1_H2_R1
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

private theorem c0 : B 2773 4 = true := by decide +kernel
private theorem c1 : B 2789 4 = true := by decide +kernel
private theorem c2 : B 2805 4 = true := by decide +kernel
private theorem c3 : B 2821 4 = true := by decide +kernel
private theorem c4 : B 2837 4 = true := by decide +kernel
private theorem c5 : B 2853 4 = true := by decide +kernel
private theorem c6 : B 2869 4 = true := by decide +kernel
private theorem c7 : B 2885 4 = true := by decide +kernel
private theorem c8 : B 2901 4 = true := by decide +kernel
private theorem c9 : B 2917 4 = true := by decide +kernel
private theorem c10 : B 2933 4 = true := by decide +kernel
private theorem c11 : B 2949 4 = true := by decide +kernel
private theorem c12 : B 2965 4 = true := by decide +kernel
private theorem c13 : B 2981 4 = true := by decide +kernel
private theorem c14 : B 2997 4 = true := by decide +kernel
private theorem c15 : B 3013 4 = true := by decide +kernel
private theorem c16 : B 3029 4 = true := by decide +kernel
private theorem c17 : B 3045 4 = true := by decide +kernel
private theorem c18 : B 3061 4 = true := by decide +kernel
private theorem c19 : B 3077 4 = true := by decide +kernel
private theorem c20 : B 3093 4 = true := by decide +kernel
private theorem c21 : B 3109 4 = true := by decide +kernel
private theorem c22 : B 3125 4 = true := by decide +kernel
private theorem c23 : B 3141 4 = true := by decide +kernel
private theorem c24 : B 3157 4 = true := by decide +kernel
private theorem c25 : B 3173 4 = true := by decide +kernel
private theorem c26 : B 3189 4 = true := by decide +kernel
private theorem c27 : B 3205 4 = true := by decide +kernel
private theorem c28 : B 3221 4 = true := by decide +kernel
private theorem c29 : B 3237 4 = true := by decide +kernel
private theorem c30 : B 3253 4 = true := by decide +kernel
private theorem c31 : B 3269 3 = true := by decide +kernel
private theorem c32 : B 3277 2 = true := by decide +kernel
private theorem c33 : B 3281 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H1_R1_H2_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (seg c7)))) (joinSeg (joinSeg (joinSeg (seg c8) (seg c9)) (joinSeg (seg c10) (seg c11))) (joinSeg (joinSeg (seg c12) (seg c13)) (joinSeg (seg c14) (joinSeg (seg c15) (seg c16)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c17) (seg c18)) (joinSeg (seg c19) (seg c20))) (joinSeg (joinSeg (seg c21) (seg c22)) (joinSeg (seg c23) (seg c24)))) (joinSeg (joinSeg (joinSeg (seg c25) (seg c26)) (joinSeg (seg c27) (seg c28))) (joinSeg (joinSeg (seg c29) (seg c30)) (joinSeg (seg c31) (joinSeg (seg c32) (seg c33)))))))
