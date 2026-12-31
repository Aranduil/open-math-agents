import OMAReductions.R_mo_191889_R3_H4_R1_H3_R1_H2_R1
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

private theorem c0 : B 23201 6 = true := by decide +kernel
private theorem c1 : B 23265 6 = true := by decide +kernel
private theorem c2 : B 23329 6 = true := by decide +kernel
private theorem c3 : B 23393 6 = true := by decide +kernel
private theorem c4 : B 23457 6 = true := by decide +kernel
private theorem c5 : B 23521 6 = true := by decide +kernel
private theorem c6 : B 23585 6 = true := by decide +kernel
private theorem c7 : B 23649 6 = true := by decide +kernel
private theorem c8 : B 23713 6 = true := by decide +kernel
private theorem c9 : B 23777 6 = true := by decide +kernel
private theorem c10 : B 23841 6 = true := by decide +kernel
private theorem c11 : B 23905 6 = true := by decide +kernel
private theorem c12 : B 23969 6 = true := by decide +kernel
private theorem c13 : B 24033 6 = true := by decide +kernel
private theorem c14 : B 24097 6 = true := by decide +kernel
private theorem c15 : B 24161 6 = true := by decide +kernel
private theorem c16 : B 24225 6 = true := by decide +kernel
private theorem c17 : B 24289 6 = true := by decide +kernel
private theorem c18 : B 24353 6 = true := by decide +kernel
private theorem c19 : B 24417 6 = true := by decide +kernel
private theorem c20 : B 24481 6 = true := by decide +kernel
private theorem c21 : B 24545 6 = true := by decide +kernel
private theorem c22 : B 24609 6 = true := by decide +kernel
private theorem c23 : B 24673 6 = true := by decide +kernel
private theorem c24 : B 24737 6 = true := by decide +kernel
private theorem c25 : B 24801 6 = true := by decide +kernel
private theorem c26 : B 24865 6 = true := by decide +kernel
private theorem c27 : B 24929 6 = true := by decide +kernel
private theorem c28 : B 24993 6 = true := by decide +kernel
private theorem c29 : B 25057 6 = true := by decide +kernel
private theorem c30 : B 25121 6 = true := by decide +kernel
private theorem c31 : B 25185 6 = true := by decide +kernel
private theorem c32 : B 25249 6 = true := by decide +kernel
private theorem c33 : B 25313 6 = true := by decide +kernel
private theorem c34 : B 25377 6 = true := by decide +kernel
private theorem c35 : B 25441 6 = true := by decide +kernel
private theorem c36 : B 25505 6 = true := by decide +kernel
private theorem c37 : B 25569 5 = true := by decide +kernel
private theorem c38 : B 25601 4 = true := by decide +kernel
private theorem c39 : B 25617 2 = true := by decide +kernel
private theorem c40 : B 25621 1 = true := by decide +kernel
private theorem c41 : B 25623 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H3_R1_H2_R1.H4 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (seg c6)) (joinSeg (seg c7) (joinSeg (seg c8) (seg c9))))) (joinSeg (joinSeg (joinSeg (seg c10) (seg c11)) (joinSeg (seg c12) (joinSeg (seg c13) (seg c14)))) (joinSeg (joinSeg (seg c15) (joinSeg (seg c16) (seg c17))) (joinSeg (seg c18) (joinSeg (seg c19) (seg c20)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c21) (seg c22)) (joinSeg (seg c23) (joinSeg (seg c24) (seg c25)))) (joinSeg (joinSeg (seg c26) (seg c27)) (joinSeg (seg c28) (joinSeg (seg c29) (seg c30))))) (joinSeg (joinSeg (joinSeg (seg c31) (seg c32)) (joinSeg (seg c33) (joinSeg (seg c34) (seg c35)))) (joinSeg (joinSeg (seg c36) (joinSeg (seg c37) (seg c38))) (joinSeg (seg c39) (joinSeg (seg c40) (seg c41)))))))
