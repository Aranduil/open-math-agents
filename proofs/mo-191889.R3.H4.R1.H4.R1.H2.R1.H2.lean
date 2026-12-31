import OMAReductions.R_mo_191889_R3_H4_R1_H4_R1_H2_R1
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

private theorem c0 : B 43803 6 = true := by decide +kernel
private theorem c1 : B 43867 6 = true := by decide +kernel
private theorem c2 : B 43931 6 = true := by decide +kernel
private theorem c3 : B 43995 6 = true := by decide +kernel
private theorem c4 : B 44059 6 = true := by decide +kernel
private theorem c5 : B 44123 6 = true := by decide +kernel
private theorem c6 : B 44187 6 = true := by decide +kernel
private theorem c7 : B 44251 6 = true := by decide +kernel
private theorem c8 : B 44315 6 = true := by decide +kernel
private theorem c9 : B 44379 6 = true := by decide +kernel
private theorem c10 : B 44443 6 = true := by decide +kernel
private theorem c11 : B 44507 6 = true := by decide +kernel
private theorem c12 : B 44571 6 = true := by decide +kernel
private theorem c13 : B 44635 6 = true := by decide +kernel
private theorem c14 : B 44699 6 = true := by decide +kernel
private theorem c15 : B 44763 6 = true := by decide +kernel
private theorem c16 : B 44827 6 = true := by decide +kernel
private theorem c17 : B 44891 6 = true := by decide +kernel
private theorem c18 : B 44955 6 = true := by decide +kernel
private theorem c19 : B 45019 6 = true := by decide +kernel
private theorem c20 : B 45083 6 = true := by decide +kernel
private theorem c21 : B 45147 6 = true := by decide +kernel
private theorem c22 : B 45211 6 = true := by decide +kernel
private theorem c23 : B 45275 6 = true := by decide +kernel
private theorem c24 : B 45339 6 = true := by decide +kernel
private theorem c25 : B 45403 6 = true := by decide +kernel
private theorem c26 : B 45467 6 = true := by decide +kernel
private theorem c27 : B 45531 6 = true := by decide +kernel
private theorem c28 : B 45595 6 = true := by decide +kernel
private theorem c29 : B 45659 6 = true := by decide +kernel
private theorem c30 : B 45723 6 = true := by decide +kernel
private theorem c31 : B 45787 6 = true := by decide +kernel
private theorem c32 : B 45851 6 = true := by decide +kernel
private theorem c33 : B 45915 6 = true := by decide +kernel
private theorem c34 : B 45979 6 = true := by decide +kernel
private theorem c35 : B 46043 6 = true := by decide +kernel
private theorem c36 : B 46107 6 = true := by decide +kernel
private theorem c37 : B 46171 6 = true := by decide +kernel
private theorem c38 : B 46235 6 = true := by decide +kernel
private theorem c39 : B 46299 6 = true := by decide +kernel
private theorem c40 : B 46363 6 = true := by decide +kernel
private theorem c41 : B 46427 6 = true := by decide +kernel
private theorem c42 : B 46491 6 = true := by decide +kernel
private theorem c43 : B 46555 6 = true := by decide +kernel
private theorem c44 : B 46619 6 = true := by decide +kernel
private theorem c45 : B 46683 6 = true := by decide +kernel
private theorem c46 : B 46747 5 = true := by decide +kernel
private theorem c47 : B 46779 4 = true := by decide +kernel
private theorem c48 : B 46795 2 = true := by decide +kernel
private theorem c49 : B 46799 1 = true := by decide +kernel
private theorem c50 : B 46801 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H4_R1_H2_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (joinSeg (seg c1) (seg c2))) (joinSeg (seg c3) (joinSeg (seg c4) (seg c5)))) (joinSeg (joinSeg (seg c6) (joinSeg (seg c7) (seg c8))) (joinSeg (seg c9) (joinSeg (seg c10) (seg c11))))) (joinSeg (joinSeg (joinSeg (seg c12) (joinSeg (seg c13) (seg c14))) (joinSeg (seg c15) (joinSeg (seg c16) (seg c17)))) (joinSeg (joinSeg (seg c18) (joinSeg (seg c19) (seg c20))) (joinSeg (joinSeg (seg c21) (seg c22)) (joinSeg (seg c23) (seg c24)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c25) (joinSeg (seg c26) (seg c27))) (joinSeg (seg c28) (joinSeg (seg c29) (seg c30)))) (joinSeg (joinSeg (seg c31) (joinSeg (seg c32) (seg c33))) (joinSeg (joinSeg (seg c34) (seg c35)) (joinSeg (seg c36) (seg c37))))) (joinSeg (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43)))) (joinSeg (joinSeg (seg c44) (joinSeg (seg c45) (seg c46))) (joinSeg (joinSeg (seg c47) (seg c48)) (joinSeg (seg c49) (seg c50)))))))
