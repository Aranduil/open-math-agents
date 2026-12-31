import OMAReductions.R_mo_191889_R3_H3_R1_H1_R1_H3_R1_H4_R1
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

private theorem c0 : B 19886 7 = true := by decide +kernel
private theorem c1 : B 20014 7 = true := by decide +kernel
private theorem c2 : B 20142 7 = true := by decide +kernel
private theorem c3 : B 20270 7 = true := by decide +kernel
private theorem c4 : B 20398 7 = true := by decide +kernel
private theorem c5 : B 20526 7 = true := by decide +kernel
private theorem c6 : B 20654 7 = true := by decide +kernel
private theorem c7 : B 20782 7 = true := by decide +kernel
private theorem c8 : B 20910 7 = true := by decide +kernel
private theorem c9 : B 21038 7 = true := by decide +kernel
private theorem c10 : B 21166 7 = true := by decide +kernel
private theorem c11 : B 21294 7 = true := by decide +kernel
private theorem c12 : B 21422 7 = true := by decide +kernel
private theorem c13 : B 21550 7 = true := by decide +kernel
private theorem c14 : B 21678 7 = true := by decide +kernel
private theorem c15 : B 21806 7 = true := by decide +kernel
private theorem c16 : B 21934 7 = true := by decide +kernel
private theorem c17 : B 22062 7 = true := by decide +kernel
private theorem c18 : B 22190 7 = true := by decide +kernel
private theorem c19 : B 22318 7 = true := by decide +kernel
private theorem c20 : B 22446 7 = true := by decide +kernel
private theorem c21 : B 22574 7 = true := by decide +kernel
private theorem c22 : B 22702 7 = true := by decide +kernel
private theorem c23 : B 22830 7 = true := by decide +kernel
private theorem c24 : B 22958 7 = true := by decide +kernel
private theorem c25 : B 23086 7 = true := by decide +kernel
private theorem c26 : B 23214 7 = true := by decide +kernel
private theorem c27 : B 23342 7 = true := by decide +kernel
private theorem c28 : B 23470 7 = true := by decide +kernel
private theorem c29 : B 23598 7 = true := by decide +kernel
private theorem c30 : B 23726 7 = true := by decide +kernel
private theorem c31 : B 23854 7 = true := by decide +kernel
private theorem c32 : B 23982 7 = true := by decide +kernel
private theorem c33 : B 24110 7 = true := by decide +kernel
private theorem c34 : B 24238 7 = true := by decide +kernel
private theorem c35 : B 24366 7 = true := by decide +kernel
private theorem c36 : B 24494 7 = true := by decide +kernel
private theorem c37 : B 24622 7 = true := by decide +kernel
private theorem c38 : B 24750 7 = true := by decide +kernel
private theorem c39 : B 24878 7 = true := by decide +kernel
private theorem c40 : B 25006 7 = true := by decide +kernel
private theorem c41 : B 25134 7 = true := by decide +kernel
private theorem c42 : B 25262 7 = true := by decide +kernel
private theorem c43 : B 25390 7 = true := by decide +kernel
private theorem c44 : B 25518 7 = true := by decide +kernel
private theorem c45 : B 25646 7 = true := by decide +kernel
private theorem c46 : B 25774 7 = true := by decide +kernel
private theorem c47 : B 25902 7 = true := by decide +kernel
private theorem c48 : B 26030 9 = true := by decide +kernel
private theorem c49 : B 26542 9 = true := by decide +kernel
private theorem c50 : B 27054 7 = true := by decide +kernel
private theorem c51 : B 27182 6 = true := by decide +kernel
private theorem c52 : B 27246 5 = true := by decide +kernel
private theorem c53 : B 27278 4 = true := by decide +kernel
private theorem c54 : B 27294 3 = true := by decide +kernel
private theorem c55 : B 27302 2 = true := by decide +kernel
private theorem c56 : B 27306 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H1_R1_H3_R1_H4_R1.H4 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (joinSeg (seg c1) (seg c2))) (joinSeg (joinSeg (seg c3) (seg c4)) (joinSeg (seg c5) (seg c6)))) (joinSeg (joinSeg (seg c7) (joinSeg (seg c8) (seg c9))) (joinSeg (joinSeg (seg c10) (seg c11)) (joinSeg (seg c12) (seg c13))))) (joinSeg (joinSeg (joinSeg (seg c14) (joinSeg (seg c15) (seg c16))) (joinSeg (joinSeg (seg c17) (seg c18)) (joinSeg (seg c19) (seg c20)))) (joinSeg (joinSeg (seg c21) (joinSeg (seg c22) (seg c23))) (joinSeg (joinSeg (seg c24) (seg c25)) (joinSeg (seg c26) (seg c27)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c28) (joinSeg (seg c29) (seg c30))) (joinSeg (joinSeg (seg c31) (seg c32)) (joinSeg (seg c33) (seg c34)))) (joinSeg (joinSeg (seg c35) (joinSeg (seg c36) (seg c37))) (joinSeg (joinSeg (seg c38) (seg c39)) (joinSeg (seg c40) (seg c41))))) (joinSeg (joinSeg (joinSeg (seg c42) (joinSeg (seg c43) (seg c44))) (joinSeg (joinSeg (seg c45) (seg c46)) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (joinSeg (seg c49) (seg c50)) (joinSeg (seg c51) (seg c52))) (joinSeg (joinSeg (seg c53) (seg c54)) (joinSeg (seg c55) (seg c56)))))))
