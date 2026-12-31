import OMAReductions.R_mo_191889_R3_H4_R1_H2_R1_H2_R1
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

private theorem c0 : B 868 5 = true := by decide +kernel
private theorem c1 : B 900 5 = true := by decide +kernel
private theorem c2 : B 932 5 = true := by decide +kernel
private theorem c3 : B 964 5 = true := by decide +kernel
private theorem c4 : B 996 5 = true := by decide +kernel
private theorem c5 : B 1028 5 = true := by decide +kernel
private theorem c6 : B 1060 5 = true := by decide +kernel
private theorem c7 : B 1092 5 = true := by decide +kernel
private theorem c8 : B 1124 5 = true := by decide +kernel
private theorem c9 : B 1156 5 = true := by decide +kernel
private theorem c10 : B 1188 5 = true := by decide +kernel
private theorem c11 : B 1220 5 = true := by decide +kernel
private theorem c12 : B 1252 5 = true := by decide +kernel
private theorem c13 : B 1284 5 = true := by decide +kernel
private theorem c14 : B 1316 5 = true := by decide +kernel
private theorem c15 : B 1348 5 = true := by decide +kernel
private theorem c16 : B 1380 5 = true := by decide +kernel
private theorem c17 : B 1412 5 = true := by decide +kernel
private theorem c18 : B 1444 5 = true := by decide +kernel
private theorem c19 : B 1476 5 = true := by decide +kernel
private theorem c20 : B 1508 5 = true := by decide +kernel
private theorem c21 : B 1540 5 = true := by decide +kernel
private theorem c22 : B 1572 5 = true := by decide +kernel
private theorem c23 : B 1604 5 = true := by decide +kernel
private theorem c24 : B 1636 5 = true := by decide +kernel
private theorem c25 : B 1668 5 = true := by decide +kernel
private theorem c26 : B 1700 5 = true := by decide +kernel
private theorem c27 : B 1732 5 = true := by decide +kernel
private theorem c28 : B 1764 5 = true := by decide +kernel
private theorem c29 : B 1796 5 = true := by decide +kernel
private theorem c30 : B 1828 5 = true := by decide +kernel
private theorem c31 : B 1860 5 = true := by decide +kernel
private theorem c32 : B 1892 5 = true := by decide +kernel
private theorem c33 : B 1924 5 = true := by decide +kernel
private theorem c34 : B 1956 5 = true := by decide +kernel
private theorem c35 : B 1988 5 = true := by decide +kernel
private theorem c36 : B 2020 5 = true := by decide +kernel
private theorem c37 : B 2052 5 = true := by decide +kernel
private theorem c38 : B 2084 5 = true := by decide +kernel
private theorem c39 : B 2116 5 = true := by decide +kernel
private theorem c40 : B 2148 5 = true := by decide +kernel
private theorem c41 : B 2180 5 = true := by decide +kernel
private theorem c42 : B 2212 5 = true := by decide +kernel
private theorem c43 : B 2244 5 = true := by decide +kernel
private theorem c44 : B 2276 5 = true := by decide +kernel
private theorem c45 : B 2308 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H2_R1_H2_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (joinSeg (seg c12) (seg c13))) (joinSeg (seg c14) (joinSeg (seg c15) (seg c16)))) (joinSeg (joinSeg (seg c17) (joinSeg (seg c18) (seg c19))) (joinSeg (seg c20) (joinSeg (seg c21) (seg c22)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c23) (seg c24)) (joinSeg (seg c25) (joinSeg (seg c26) (seg c27)))) (joinSeg (joinSeg (seg c28) (joinSeg (seg c29) (seg c30))) (joinSeg (seg c31) (joinSeg (seg c32) (seg c33))))) (joinSeg (joinSeg (joinSeg (seg c34) (joinSeg (seg c35) (seg c36))) (joinSeg (seg c37) (joinSeg (seg c38) (seg c39)))) (joinSeg (joinSeg (seg c40) (joinSeg (seg c41) (seg c42))) (joinSeg (seg c43) (joinSeg (seg c44) (seg c45)))))))
