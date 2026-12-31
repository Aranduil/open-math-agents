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

private theorem c0 : B 21069 6 = true := by decide +kernel
private theorem c1 : B 21133 6 = true := by decide +kernel
private theorem c2 : B 21197 6 = true := by decide +kernel
private theorem c3 : B 21261 6 = true := by decide +kernel
private theorem c4 : B 21325 6 = true := by decide +kernel
private theorem c5 : B 21389 6 = true := by decide +kernel
private theorem c6 : B 21453 6 = true := by decide +kernel
private theorem c7 : B 21517 6 = true := by decide +kernel
private theorem c8 : B 21581 6 = true := by decide +kernel
private theorem c9 : B 21645 6 = true := by decide +kernel
private theorem c10 : B 21709 6 = true := by decide +kernel
private theorem c11 : B 21773 6 = true := by decide +kernel
private theorem c12 : B 21837 6 = true := by decide +kernel
private theorem c13 : B 21901 6 = true := by decide +kernel
private theorem c14 : B 21965 6 = true := by decide +kernel
private theorem c15 : B 22029 6 = true := by decide +kernel
private theorem c16 : B 22093 6 = true := by decide +kernel
private theorem c17 : B 22157 6 = true := by decide +kernel
private theorem c18 : B 22221 6 = true := by decide +kernel
private theorem c19 : B 22285 6 = true := by decide +kernel
private theorem c20 : B 22349 6 = true := by decide +kernel
private theorem c21 : B 22413 6 = true := by decide +kernel
private theorem c22 : B 22477 6 = true := by decide +kernel
private theorem c23 : B 22541 6 = true := by decide +kernel
private theorem c24 : B 22605 6 = true := by decide +kernel
private theorem c25 : B 22669 6 = true := by decide +kernel
private theorem c26 : B 22733 6 = true := by decide +kernel
private theorem c27 : B 22797 6 = true := by decide +kernel
private theorem c28 : B 22861 6 = true := by decide +kernel
private theorem c29 : B 22925 6 = true := by decide +kernel
private theorem c30 : B 22989 6 = true := by decide +kernel
private theorem c31 : B 23053 6 = true := by decide +kernel
private theorem c32 : B 23117 6 = true := by decide +kernel
private theorem c33 : B 23181 4 = true := by decide +kernel
private theorem c34 : B 23197 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H3_R1_H2_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (seg c7)))) (joinSeg (joinSeg (joinSeg (seg c8) (seg c9)) (joinSeg (seg c10) (seg c11))) (joinSeg (joinSeg (seg c12) (seg c13)) (joinSeg (seg c14) (joinSeg (seg c15) (seg c16)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c17) (seg c18)) (joinSeg (seg c19) (seg c20))) (joinSeg (joinSeg (seg c21) (seg c22)) (joinSeg (seg c23) (joinSeg (seg c24) (seg c25))))) (joinSeg (joinSeg (joinSeg (seg c26) (seg c27)) (joinSeg (seg c28) (seg c29))) (joinSeg (joinSeg (seg c30) (seg c31)) (joinSeg (seg c32) (joinSeg (seg c33) (seg c34)))))))
