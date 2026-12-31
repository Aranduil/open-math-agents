import OMAReductions.R_mo_191889_R3_H3_R1_H1_R1_H1_R1_H4_R1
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

private theorem c0 : B 1624 4 = true := by decide +kernel
private theorem c1 : B 1640 4 = true := by decide +kernel
private theorem c2 : B 1656 4 = true := by decide +kernel
private theorem c3 : B 1672 4 = true := by decide +kernel
private theorem c4 : B 1688 4 = true := by decide +kernel
private theorem c5 : B 1704 4 = true := by decide +kernel
private theorem c6 : B 1720 4 = true := by decide +kernel
private theorem c7 : B 1736 4 = true := by decide +kernel
private theorem c8 : B 1752 4 = true := by decide +kernel
private theorem c9 : B 1768 4 = true := by decide +kernel
private theorem c10 : B 1784 4 = true := by decide +kernel
private theorem c11 : B 1800 4 = true := by decide +kernel
private theorem c12 : B 1816 4 = true := by decide +kernel
private theorem c13 : B 1832 4 = true := by decide +kernel
private theorem c14 : B 1848 4 = true := by decide +kernel
private theorem c15 : B 1864 4 = true := by decide +kernel
private theorem c16 : B 1880 4 = true := by decide +kernel
private theorem c17 : B 1896 4 = true := by decide +kernel
private theorem c18 : B 1912 4 = true := by decide +kernel
private theorem c19 : B 1928 4 = true := by decide +kernel
private theorem c20 : B 1944 4 = true := by decide +kernel
private theorem c21 : B 1960 4 = true := by decide +kernel
private theorem c22 : B 1976 3 = true := by decide +kernel
private theorem c23 : B 1984 2 = true := by decide +kernel
private theorem c24 : B 1988 1 = true := by decide +kernel
private theorem c25 : B 1990 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H1_R1_H1_R1_H4_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (joinSeg (seg c1) (seg c2))) (joinSeg (seg c3) (joinSeg (seg c4) (seg c5)))) (joinSeg (joinSeg (seg c6) (joinSeg (seg c7) (seg c8))) (joinSeg (joinSeg (seg c9) (seg c10)) (joinSeg (seg c11) (seg c12))))) (joinSeg (joinSeg (joinSeg (seg c13) (joinSeg (seg c14) (seg c15))) (joinSeg (seg c16) (joinSeg (seg c17) (seg c18)))) (joinSeg (joinSeg (seg c19) (joinSeg (seg c20) (seg c21))) (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (seg c25))))))
