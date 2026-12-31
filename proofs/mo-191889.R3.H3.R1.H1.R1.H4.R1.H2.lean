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

private theorem c0 : B 37736 9 = true := by decide +kernel
private theorem c1 : B 38248 9 = true := by decide +kernel
private theorem c2 : B 38760 9 = true := by decide +kernel
private theorem c3 : B 39272 9 = true := by decide +kernel
private theorem c4 : B 39784 9 = true := by decide +kernel
private theorem c5 : B 40296 9 = true := by decide +kernel
private theorem c6 : B 40808 9 = true := by decide +kernel
private theorem c7 : B 41320 9 = true := by decide +kernel
private theorem c8 : B 41832 9 = true := by decide +kernel
private theorem c9 : B 42344 9 = true := by decide +kernel
private theorem c10 : B 42856 9 = true := by decide +kernel
private theorem c11 : B 43368 9 = true := by decide +kernel
private theorem c12 : B 43880 9 = true := by decide +kernel
private theorem c13 : B 44392 9 = true := by decide +kernel
private theorem c14 : B 44904 9 = true := by decide +kernel
private theorem c15 : B 45416 9 = true := by decide +kernel
private theorem c16 : B 45928 9 = true := by decide +kernel
private theorem c17 : B 46440 9 = true := by decide +kernel
private theorem c18 : B 46952 9 = true := by decide +kernel
private theorem c19 : B 47464 9 = true := by decide +kernel
private theorem c20 : B 47976 9 = true := by decide +kernel
private theorem c21 : B 48488 9 = true := by decide +kernel
private theorem c22 : B 49000 9 = true := by decide +kernel
private theorem c23 : B 49512 7 = true := by decide +kernel
private theorem c24 : B 49640 6 = true := by decide +kernel
private theorem c25 : B 49704 5 = true := by decide +kernel
private theorem c26 : B 49736 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H1_R1_H4_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (joinSeg (seg c1) (seg c2))) (joinSeg (seg c3) (joinSeg (seg c4) (seg c5)))) (joinSeg (joinSeg (seg c6) (joinSeg (seg c7) (seg c8))) (joinSeg (joinSeg (seg c9) (seg c10)) (joinSeg (seg c11) (seg c12))))) (joinSeg (joinSeg (joinSeg (seg c13) (joinSeg (seg c14) (seg c15))) (joinSeg (joinSeg (seg c16) (seg c17)) (joinSeg (seg c18) (seg c19)))) (joinSeg (joinSeg (seg c20) (joinSeg (seg c21) (seg c22))) (joinSeg (joinSeg (seg c23) (seg c24)) (joinSeg (seg c25) (seg c26))))))
