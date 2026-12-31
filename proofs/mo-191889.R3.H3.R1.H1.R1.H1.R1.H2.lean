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

private theorem c0 : B 766 3 = true := by decide +kernel
private theorem c1 : B 774 3 = true := by decide +kernel
private theorem c2 : B 782 3 = true := by decide +kernel
private theorem c3 : B 790 3 = true := by decide +kernel
private theorem c4 : B 798 3 = true := by decide +kernel
private theorem c5 : B 806 3 = true := by decide +kernel
private theorem c6 : B 814 3 = true := by decide +kernel
private theorem c7 : B 822 3 = true := by decide +kernel
private theorem c8 : B 830 3 = true := by decide +kernel
private theorem c9 : B 838 3 = true := by decide +kernel
private theorem c10 : B 846 3 = true := by decide +kernel
private theorem c11 : B 854 3 = true := by decide +kernel
private theorem c12 : B 862 3 = true := by decide +kernel
private theorem c13 : B 870 3 = true := by decide +kernel
private theorem c14 : B 878 3 = true := by decide +kernel
private theorem c15 : B 886 3 = true := by decide +kernel
private theorem c16 : B 894 3 = true := by decide +kernel
private theorem c17 : B 902 3 = true := by decide +kernel
private theorem c18 : B 910 3 = true := by decide +kernel
private theorem c19 : B 918 3 = true := by decide +kernel
private theorem c20 : B 926 3 = true := by decide +kernel
private theorem c21 : B 934 3 = true := by decide +kernel
private theorem c22 : B 942 3 = true := by decide +kernel
private theorem c23 : B 950 3 = true := by decide +kernel
private theorem c24 : B 958 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H1_R1_H1_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (joinSeg (seg c1) (seg c2))) (joinSeg (seg c3) (joinSeg (seg c4) (seg c5)))) (joinSeg (joinSeg (seg c6) (joinSeg (seg c7) (seg c8))) (joinSeg (seg c9) (joinSeg (seg c10) (seg c11))))) (joinSeg (joinSeg (joinSeg (seg c12) (joinSeg (seg c13) (seg c14))) (joinSeg (seg c15) (joinSeg (seg c16) (seg c17)))) (joinSeg (joinSeg (seg c18) (joinSeg (seg c19) (seg c20))) (joinSeg (joinSeg (seg c21) (seg c22)) (joinSeg (seg c23) (seg c24))))))
