import OMAReductions.R_mo_191889_R3_H3_R1_H1_R1_H4_R1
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

private theorem c0 : B 49744 9 = true := by decide +kernel
private theorem c1 : B 50256 9 = true := by decide +kernel
private theorem c2 : B 50768 9 = true := by decide +kernel
private theorem c3 : B 51280 9 = true := by decide +kernel
private theorem c4 : B 51792 9 = true := by decide +kernel
private theorem c5 : B 52304 9 = true := by decide +kernel
private theorem c6 : B 52816 9 = true := by decide +kernel
private theorem c7 : B 53328 9 = true := by decide +kernel
private theorem c8 : B 53840 9 = true := by decide +kernel
private theorem c9 : B 54352 9 = true := by decide +kernel
private theorem c10 : B 54864 9 = true := by decide +kernel
private theorem c11 : B 55376 9 = true := by decide +kernel
private theorem c12 : B 55888 9 = true := by decide +kernel
private theorem c13 : B 56400 9 = true := by decide +kernel
private theorem c14 : B 56912 9 = true := by decide +kernel
private theorem c15 : B 57424 9 = true := by decide +kernel
private theorem c16 : B 57936 9 = true := by decide +kernel
private theorem c17 : B 58448 9 = true := by decide +kernel
private theorem c18 : B 58960 9 = true := by decide +kernel
private theorem c19 : B 59472 9 = true := by decide +kernel
private theorem c20 : B 59984 9 = true := by decide +kernel
private theorem c21 : B 60496 9 = true := by decide +kernel
private theorem c22 : B 61008 9 = true := by decide +kernel
private theorem c23 : B 61520 9 = true := by decide +kernel
private theorem c24 : B 62032 9 = true := by decide +kernel
private theorem c25 : B 62544 9 = true := by decide +kernel
private theorem c26 : B 63056 9 = true := by decide +kernel
private theorem c27 : B 63568 9 = true := by decide +kernel
private theorem c28 : B 64080 9 = true := by decide +kernel
private theorem c29 : B 64592 9 = true := by decide +kernel
private theorem c30 : B 65104 9 = true := by decide +kernel
private theorem c31 : B 65616 9 = true := by decide +kernel
private theorem c32 : B 66128 9 = true := by decide +kernel
private theorem c33 : B 66640 9 = true := by decide +kernel
private theorem c34 : B 67152 9 = true := by decide +kernel
private theorem c35 : B 67664 8 = true := by decide +kernel
private theorem c36 : B 67920 7 = true := by decide +kernel
private theorem c37 : B 68048 6 = true := by decide +kernel
private theorem c38 : B 68112 5 = true := by decide +kernel
private theorem c39 : B 68144 3 = true := by decide +kernel
private theorem c40 : B 68152 2 = true := by decide +kernel
private theorem c41 : B 68156 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H1_R1_H4_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (seg c6)) (joinSeg (seg c7) (joinSeg (seg c8) (seg c9))))) (joinSeg (joinSeg (joinSeg (seg c10) (seg c11)) (joinSeg (seg c12) (joinSeg (seg c13) (seg c14)))) (joinSeg (joinSeg (seg c15) (joinSeg (seg c16) (seg c17))) (joinSeg (seg c18) (joinSeg (seg c19) (seg c20)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c21) (seg c22)) (joinSeg (seg c23) (joinSeg (seg c24) (seg c25)))) (joinSeg (joinSeg (seg c26) (seg c27)) (joinSeg (seg c28) (joinSeg (seg c29) (seg c30))))) (joinSeg (joinSeg (joinSeg (seg c31) (seg c32)) (joinSeg (seg c33) (joinSeg (seg c34) (seg c35)))) (joinSeg (joinSeg (seg c36) (joinSeg (seg c37) (seg c38))) (joinSeg (seg c39) (joinSeg (seg c40) (seg c41)))))))
