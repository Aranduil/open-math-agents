import OMAReductions.R_mo_191889_R3_H4_R1_H3_R1_H4_R1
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

private theorem c0 : B 30393 6 = true := by decide +kernel
private theorem c1 : B 30457 6 = true := by decide +kernel
private theorem c2 : B 30521 6 = true := by decide +kernel
private theorem c3 : B 30585 6 = true := by decide +kernel
private theorem c4 : B 30649 6 = true := by decide +kernel
private theorem c5 : B 30713 6 = true := by decide +kernel
private theorem c6 : B 30777 6 = true := by decide +kernel
private theorem c7 : B 30841 6 = true := by decide +kernel
private theorem c8 : B 30905 6 = true := by decide +kernel
private theorem c9 : B 30969 6 = true := by decide +kernel
private theorem c10 : B 31033 6 = true := by decide +kernel
private theorem c11 : B 31097 6 = true := by decide +kernel
private theorem c12 : B 31161 6 = true := by decide +kernel
private theorem c13 : B 31225 6 = true := by decide +kernel
private theorem c14 : B 31289 6 = true := by decide +kernel
private theorem c15 : B 31353 6 = true := by decide +kernel
private theorem c16 : B 31417 6 = true := by decide +kernel
private theorem c17 : B 31481 6 = true := by decide +kernel
private theorem c18 : B 31545 6 = true := by decide +kernel
private theorem c19 : B 31609 6 = true := by decide +kernel
private theorem c20 : B 31673 6 = true := by decide +kernel
private theorem c21 : B 31737 6 = true := by decide +kernel
private theorem c22 : B 31801 6 = true := by decide +kernel
private theorem c23 : B 31865 6 = true := by decide +kernel
private theorem c24 : B 31929 6 = true := by decide +kernel
private theorem c25 : B 31993 6 = true := by decide +kernel
private theorem c26 : B 32057 6 = true := by decide +kernel
private theorem c27 : B 32121 6 = true := by decide +kernel
private theorem c28 : B 32185 6 = true := by decide +kernel
private theorem c29 : B 32249 6 = true := by decide +kernel
private theorem c30 : B 32313 6 = true := by decide +kernel
private theorem c31 : B 32377 6 = true := by decide +kernel
private theorem c32 : B 32441 6 = true := by decide +kernel
private theorem c33 : B 32505 6 = true := by decide +kernel
private theorem c34 : B 32569 6 = true := by decide +kernel
private theorem c35 : B 32633 6 = true := by decide +kernel
private theorem c36 : B 32697 6 = true := by decide +kernel
private theorem c37 : B 32761 6 = true := by decide +kernel
private theorem c38 : B 32825 6 = true := by decide +kernel
private theorem c39 : B 32889 5 = true := by decide +kernel
private theorem c40 : B 32921 2 = true := by decide +kernel
private theorem c41 : B 32925 1 = true := by decide +kernel
private theorem c42 : B 32927 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H3_R1_H4_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (seg c6)) (joinSeg (seg c7) (joinSeg (seg c8) (seg c9))))) (joinSeg (joinSeg (joinSeg (seg c10) (seg c11)) (joinSeg (seg c12) (joinSeg (seg c13) (seg c14)))) (joinSeg (joinSeg (seg c15) (joinSeg (seg c16) (seg c17))) (joinSeg (seg c18) (joinSeg (seg c19) (seg c20)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c21) (seg c22)) (joinSeg (seg c23) (joinSeg (seg c24) (seg c25)))) (joinSeg (joinSeg (seg c26) (joinSeg (seg c27) (seg c28))) (joinSeg (seg c29) (joinSeg (seg c30) (seg c31))))) (joinSeg (joinSeg (joinSeg (seg c32) (seg c33)) (joinSeg (seg c34) (joinSeg (seg c35) (seg c36)))) (joinSeg (joinSeg (seg c37) (joinSeg (seg c38) (seg c39))) (joinSeg (seg c40) (joinSeg (seg c41) (seg c42)))))))
