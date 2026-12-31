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

private theorem c0 : B 3929 4 = true := by decide +kernel
private theorem c1 : B 3945 4 = true := by decide +kernel
private theorem c2 : B 3961 4 = true := by decide +kernel
private theorem c3 : B 3977 4 = true := by decide +kernel
private theorem c4 : B 3993 4 = true := by decide +kernel
private theorem c5 : B 4009 5 = true := by decide +kernel
private theorem c6 : B 4041 5 = true := by decide +kernel
private theorem c7 : B 4073 5 = true := by decide +kernel
private theorem c8 : B 4105 5 = true := by decide +kernel
private theorem c9 : B 4137 5 = true := by decide +kernel
private theorem c10 : B 4169 5 = true := by decide +kernel
private theorem c11 : B 4201 5 = true := by decide +kernel
private theorem c12 : B 4233 5 = true := by decide +kernel
private theorem c13 : B 4265 5 = true := by decide +kernel
private theorem c14 : B 4297 5 = true := by decide +kernel
private theorem c15 : B 4329 5 = true := by decide +kernel
private theorem c16 : B 4361 5 = true := by decide +kernel
private theorem c17 : B 4393 5 = true := by decide +kernel
private theorem c18 : B 4425 5 = true := by decide +kernel
private theorem c19 : B 4457 5 = true := by decide +kernel
private theorem c20 : B 4489 5 = true := by decide +kernel
private theorem c21 : B 4521 5 = true := by decide +kernel
private theorem c22 : B 4553 5 = true := by decide +kernel
private theorem c23 : B 4585 5 = true := by decide +kernel
private theorem c24 : B 4617 5 = true := by decide +kernel
private theorem c25 : B 4649 5 = true := by decide +kernel
private theorem c26 : B 4681 5 = true := by decide +kernel
private theorem c27 : B 4713 5 = true := by decide +kernel
private theorem c28 : B 4745 5 = true := by decide +kernel
private theorem c29 : B 4777 4 = true := by decide +kernel
private theorem c30 : B 4793 2 = true := by decide +kernel
private theorem c31 : B 4797 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H1_R1_H2_R1.H4 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (seg c7)))) (joinSeg (joinSeg (joinSeg (seg c8) (seg c9)) (joinSeg (seg c10) (seg c11))) (joinSeg (joinSeg (seg c12) (seg c13)) (joinSeg (seg c14) (seg c15))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c16) (seg c17)) (joinSeg (seg c18) (seg c19))) (joinSeg (joinSeg (seg c20) (seg c21)) (joinSeg (seg c22) (seg c23)))) (joinSeg (joinSeg (joinSeg (seg c24) (seg c25)) (joinSeg (seg c26) (seg c27))) (joinSeg (joinSeg (seg c28) (seg c29)) (joinSeg (seg c30) (seg c31))))))
