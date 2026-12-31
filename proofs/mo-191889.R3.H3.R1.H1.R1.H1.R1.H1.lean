import OMAReductions.R_mo_191889_R3_H3_R1_H1_R1_H1_R1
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

private theorem c0 : B 625 3 = true := by decide +kernel
private theorem c1 : B 633 3 = true := by decide +kernel
private theorem c2 : B 641 3 = true := by decide +kernel
private theorem c3 : B 649 3 = true := by decide +kernel
private theorem c4 : B 657 3 = true := by decide +kernel
private theorem c5 : B 665 3 = true := by decide +kernel
private theorem c6 : B 673 3 = true := by decide +kernel
private theorem c7 : B 681 3 = true := by decide +kernel
private theorem c8 : B 689 3 = true := by decide +kernel
private theorem c9 : B 697 3 = true := by decide +kernel
private theorem c10 : B 705 3 = true := by decide +kernel
private theorem c11 : B 713 3 = true := by decide +kernel
private theorem c12 : B 721 3 = true := by decide +kernel
private theorem c13 : B 729 3 = true := by decide +kernel
private theorem c14 : B 737 3 = true := by decide +kernel
private theorem c15 : B 745 3 = true := by decide +kernel
private theorem c16 : B 753 3 = true := by decide +kernel
private theorem c17 : B 761 2 = true := by decide +kernel
private theorem c18 : B 765 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H1_R1_H1_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (joinSeg (seg c7) (seg c8))))) (joinSeg (joinSeg (joinSeg (seg c9) (seg c10)) (joinSeg (seg c11) (joinSeg (seg c12) (seg c13)))) (joinSeg (joinSeg (seg c14) (seg c15)) (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))))))
