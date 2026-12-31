import OMAReductions.R_mo_191889_R3_H4_R1_H2_R1_H4_R1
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

private theorem c0 : B 12569 5 = true := by decide +kernel
private theorem c1 : B 12601 5 = true := by decide +kernel
private theorem c2 : B 12633 5 = true := by decide +kernel
private theorem c3 : B 12665 5 = true := by decide +kernel
private theorem c4 : B 12697 5 = true := by decide +kernel
private theorem c5 : B 12729 5 = true := by decide +kernel
private theorem c6 : B 12761 5 = true := by decide +kernel
private theorem c7 : B 12793 5 = true := by decide +kernel
private theorem c8 : B 12825 5 = true := by decide +kernel
private theorem c9 : B 12857 5 = true := by decide +kernel
private theorem c10 : B 12889 5 = true := by decide +kernel
private theorem c11 : B 12921 5 = true := by decide +kernel
private theorem c12 : B 12953 5 = true := by decide +kernel
private theorem c13 : B 12985 5 = true := by decide +kernel
private theorem c14 : B 13017 5 = true := by decide +kernel
private theorem c15 : B 13049 5 = true := by decide +kernel
private theorem c16 : B 13081 5 = true := by decide +kernel
private theorem c17 : B 13113 5 = true := by decide +kernel
private theorem c18 : B 13145 5 = true := by decide +kernel
private theorem c19 : B 13177 5 = true := by decide +kernel
private theorem c20 : B 13209 5 = true := by decide +kernel
private theorem c21 : B 13241 5 = true := by decide +kernel
private theorem c22 : B 13273 5 = true := by decide +kernel
private theorem c23 : B 13305 5 = true := by decide +kernel
private theorem c24 : B 13337 5 = true := by decide +kernel
private theorem c25 : B 13369 5 = true := by decide +kernel
private theorem c26 : B 13401 5 = true := by decide +kernel
private theorem c27 : B 13433 5 = true := by decide +kernel
private theorem c28 : B 13465 5 = true := by decide +kernel
private theorem c29 : B 13497 5 = true := by decide +kernel
private theorem c30 : B 13529 5 = true := by decide +kernel
private theorem c31 : B 13561 5 = true := by decide +kernel
private theorem c32 : B 13593 5 = true := by decide +kernel
private theorem c33 : B 13625 5 = true := by decide +kernel
private theorem c34 : B 13657 5 = true := by decide +kernel
private theorem c35 : B 13689 5 = true := by decide +kernel
private theorem c36 : B 13721 5 = true := by decide +kernel
private theorem c37 : B 13753 5 = true := by decide +kernel
private theorem c38 : B 13785 5 = true := by decide +kernel
private theorem c39 : B 13817 5 = true := by decide +kernel
private theorem c40 : B 13849 5 = true := by decide +kernel
private theorem c41 : B 13881 5 = true := by decide +kernel
private theorem c42 : B 13913 5 = true := by decide +kernel
private theorem c43 : B 13945 5 = true := by decide +kernel
private theorem c44 : B 13977 5 = true := by decide +kernel
private theorem c45 : B 14009 6 = true := by decide +kernel
private theorem c46 : B 14073 6 = true := by decide +kernel
private theorem c47 : B 14137 6 = true := by decide +kernel
private theorem c48 : B 14201 6 = true := by decide +kernel
private theorem c49 : B 14265 6 = true := by decide +kernel
private theorem c50 : B 14329 6 = true := by decide +kernel
private theorem c51 : B 14393 6 = true := by decide +kernel
private theorem c52 : B 14457 6 = true := by decide +kernel
private theorem c53 : B 14521 5 = true := by decide +kernel
private theorem c54 : B 14553 4 = true := by decide +kernel
private theorem c55 : B 14569 3 = true := by decide +kernel
private theorem c56 : B 14577 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H2_R1_H4_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (joinSeg (seg c1) (seg c2))) (joinSeg (joinSeg (seg c3) (seg c4)) (joinSeg (seg c5) (seg c6)))) (joinSeg (joinSeg (seg c7) (joinSeg (seg c8) (seg c9))) (joinSeg (joinSeg (seg c10) (seg c11)) (joinSeg (seg c12) (seg c13))))) (joinSeg (joinSeg (joinSeg (seg c14) (joinSeg (seg c15) (seg c16))) (joinSeg (joinSeg (seg c17) (seg c18)) (joinSeg (seg c19) (seg c20)))) (joinSeg (joinSeg (seg c21) (joinSeg (seg c22) (seg c23))) (joinSeg (joinSeg (seg c24) (seg c25)) (joinSeg (seg c26) (seg c27)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c28) (joinSeg (seg c29) (seg c30))) (joinSeg (joinSeg (seg c31) (seg c32)) (joinSeg (seg c33) (seg c34)))) (joinSeg (joinSeg (seg c35) (joinSeg (seg c36) (seg c37))) (joinSeg (joinSeg (seg c38) (seg c39)) (joinSeg (seg c40) (seg c41))))) (joinSeg (joinSeg (joinSeg (seg c42) (joinSeg (seg c43) (seg c44))) (joinSeg (joinSeg (seg c45) (seg c46)) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (joinSeg (seg c49) (seg c50)) (joinSeg (seg c51) (seg c52))) (joinSeg (joinSeg (seg c53) (seg c54)) (joinSeg (seg c55) (seg c56)))))))
