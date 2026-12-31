import OMAReductions.R_mo_191889_R3_H3_R1_H1_R1_H3_R1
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

private theorem c0 : B 4798 5 = true := by decide +kernel
private theorem c1 : B 4830 5 = true := by decide +kernel
private theorem c2 : B 4862 5 = true := by decide +kernel
private theorem c3 : B 4894 5 = true := by decide +kernel
private theorem c4 : B 4926 5 = true := by decide +kernel
private theorem c5 : B 4958 5 = true := by decide +kernel
private theorem c6 : B 4990 5 = true := by decide +kernel
private theorem c7 : B 5022 5 = true := by decide +kernel
private theorem c8 : B 5054 5 = true := by decide +kernel
private theorem c9 : B 5086 5 = true := by decide +kernel
private theorem c10 : B 5118 5 = true := by decide +kernel
private theorem c11 : B 5150 5 = true := by decide +kernel
private theorem c12 : B 5182 5 = true := by decide +kernel
private theorem c13 : B 5214 5 = true := by decide +kernel
private theorem c14 : B 5246 5 = true := by decide +kernel
private theorem c15 : B 5278 5 = true := by decide +kernel
private theorem c16 : B 5310 5 = true := by decide +kernel
private theorem c17 : B 5342 5 = true := by decide +kernel
private theorem c18 : B 5374 5 = true := by decide +kernel
private theorem c19 : B 5406 5 = true := by decide +kernel
private theorem c20 : B 5438 5 = true := by decide +kernel
private theorem c21 : B 5470 5 = true := by decide +kernel
private theorem c22 : B 5502 5 = true := by decide +kernel
private theorem c23 : B 5534 5 = true := by decide +kernel
private theorem c24 : B 5566 5 = true := by decide +kernel
private theorem c25 : B 5598 5 = true := by decide +kernel
private theorem c26 : B 5630 5 = true := by decide +kernel
private theorem c27 : B 5662 5 = true := by decide +kernel
private theorem c28 : B 5694 5 = true := by decide +kernel
private theorem c29 : B 5726 5 = true := by decide +kernel
private theorem c30 : B 5758 5 = true := by decide +kernel
private theorem c31 : B 5790 5 = true := by decide +kernel
private theorem c32 : B 5822 5 = true := by decide +kernel
private theorem c33 : B 5854 5 = true := by decide +kernel
private theorem c34 : B 5886 5 = true := by decide +kernel
private theorem c35 : B 5918 2 = true := by decide +kernel
private theorem c36 : B 5922 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H1_R1_H3_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (joinSeg (seg c7) (seg c8))))) (joinSeg (joinSeg (joinSeg (seg c9) (seg c10)) (joinSeg (seg c11) (seg c12))) (joinSeg (joinSeg (seg c13) (seg c14)) (joinSeg (seg c15) (joinSeg (seg c16) (seg c17)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c18) (seg c19)) (joinSeg (seg c20) (seg c21))) (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26))))) (joinSeg (joinSeg (joinSeg (seg c27) (seg c28)) (joinSeg (seg c29) (joinSeg (seg c30) (seg c31)))) (joinSeg (joinSeg (seg c32) (seg c33)) (joinSeg (seg c34) (joinSeg (seg c35) (seg c36)))))))
