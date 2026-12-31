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

private theorem c0 : B 1379 3 = true := by decide +kernel
private theorem c1 : B 1387 3 = true := by decide +kernel
private theorem c2 : B 1395 3 = true := by decide +kernel
private theorem c3 : B 1403 3 = true := by decide +kernel
private theorem c4 : B 1411 3 = true := by decide +kernel
private theorem c5 : B 1419 3 = true := by decide +kernel
private theorem c6 : B 1427 3 = true := by decide +kernel
private theorem c7 : B 1435 3 = true := by decide +kernel
private theorem c8 : B 1443 3 = true := by decide +kernel
private theorem c9 : B 1451 3 = true := by decide +kernel
private theorem c10 : B 1459 3 = true := by decide +kernel
private theorem c11 : B 1467 3 = true := by decide +kernel
private theorem c12 : B 1475 3 = true := by decide +kernel
private theorem c13 : B 1483 3 = true := by decide +kernel
private theorem c14 : B 1491 3 = true := by decide +kernel
private theorem c15 : B 1499 3 = true := by decide +kernel
private theorem c16 : B 1507 3 = true := by decide +kernel
private theorem c17 : B 1515 3 = true := by decide +kernel
private theorem c18 : B 1523 3 = true := by decide +kernel
private theorem c19 : B 1531 3 = true := by decide +kernel
private theorem c20 : B 1539 3 = true := by decide +kernel
private theorem c21 : B 1547 3 = true := by decide +kernel
private theorem c22 : B 1555 3 = true := by decide +kernel
private theorem c23 : B 1563 3 = true := by decide +kernel
private theorem c24 : B 1571 3 = true := by decide +kernel
private theorem c25 : B 1579 3 = true := by decide +kernel
private theorem c26 : B 1587 3 = true := by decide +kernel
private theorem c27 : B 1595 3 = true := by decide +kernel
private theorem c28 : B 1603 4 = true := by decide +kernel
private theorem c29 : B 1619 2 = true := by decide +kernel
private theorem c30 : B 1623 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H1_R1_H1_R1_H4_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (joinSeg (seg c1) (seg c2))) (joinSeg (joinSeg (seg c3) (seg c4)) (joinSeg (seg c5) (seg c6)))) (joinSeg (joinSeg (joinSeg (seg c7) (seg c8)) (joinSeg (seg c9) (seg c10))) (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (seg c14))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c15) (seg c16)) (joinSeg (seg c17) (seg c18))) (joinSeg (joinSeg (seg c19) (seg c20)) (joinSeg (seg c21) (seg c22)))) (joinSeg (joinSeg (joinSeg (seg c23) (seg c24)) (joinSeg (seg c25) (seg c26))) (joinSeg (joinSeg (seg c27) (seg c28)) (joinSeg (seg c29) (seg c30))))))
