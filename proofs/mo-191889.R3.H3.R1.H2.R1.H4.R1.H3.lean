import OMAReductions.R_mo_191889_R3_H3_R1_H2_R1_H4_R1
import Mathlib

open private OMA.R_mo_191889_R3_H3_R1.onIndex
  OMA.R_mo_191889_R3_H3_R1.block
  OMA.R_mo_191889_R3_H3_R1.block_sound
  from OMAReductions.R_mo_191889_R3_H3_R1

private abbrev B := OMA.R_mo_191889_R3_H3_R1.block OMA.R_mo_191889_R3_H3_R1.onIndex
private abbrev R (l h : ℕ) := ∀ i : ℕ, l ≤ i → i < h → OMA.R_mo_191889_R3_H3_R1.onIndex i = true
private theorem seg {l n : ℕ} (h : B l n = true) : R l (l+2^n) :=
  fun _ lo hi => OMA.R_mo_191889_R3_H3_R1.block_sound h lo hi
private theorem joinSeg {l m h : ℕ} (a : R l m) (b : R m h) : R l h := by
  intro i il ih
  rcases lt_or_ge i m with e|e
  · exact a i il e
  · exact b i e ih

private theorem c0 : B 10596154 14 = true := by decide +kernel
private theorem c1 : B 10612538 14 = true := by decide +kernel
private theorem c2 : B 10628922 14 = true := by decide +kernel
private theorem c3 : B 10645306 14 = true := by decide +kernel
private theorem c4 : B 10661690 14 = true := by decide +kernel
private theorem c5 : B 10678074 14 = true := by decide +kernel
private theorem c6 : B 10694458 14 = true := by decide +kernel
private theorem c7 : B 10710842 14 = true := by decide +kernel
private theorem c8 : B 10727226 14 = true := by decide +kernel
private theorem c9 : B 10743610 14 = true := by decide +kernel
private theorem c10 : B 10759994 14 = true := by decide +kernel
private theorem c11 : B 10776378 14 = true := by decide +kernel
private theorem c12 : B 10792762 14 = true := by decide +kernel
private theorem c13 : B 10809146 14 = true := by decide +kernel
private theorem c14 : B 10825530 14 = true := by decide +kernel
private theorem c15 : B 10841914 14 = true := by decide +kernel
private theorem c16 : B 10858298 14 = true := by decide +kernel
private theorem c17 : B 10874682 14 = true := by decide +kernel
private theorem c18 : B 10891066 14 = true := by decide +kernel
private theorem c19 : B 10907450 14 = true := by decide +kernel
private theorem c20 : B 10923834 14 = true := by decide +kernel
private theorem c21 : B 10940218 14 = true := by decide +kernel
private theorem c22 : B 10956602 14 = true := by decide +kernel
private theorem c23 : B 10972986 14 = true := by decide +kernel
private theorem c24 : B 10989370 14 = true := by decide +kernel
private theorem c25 : B 11005754 14 = true := by decide +kernel
private theorem c26 : B 11022138 14 = true := by decide +kernel
private theorem c27 : B 11038522 14 = true := by decide +kernel
private theorem c28 : B 11054906 14 = true := by decide +kernel
private theorem c29 : B 11071290 14 = true := by decide +kernel
private theorem c30 : B 11087674 14 = true := by decide +kernel
private theorem c31 : B 11104058 14 = true := by decide +kernel
private theorem c32 : B 11120442 14 = true := by decide +kernel
private theorem c33 : B 11136826 14 = true := by decide +kernel
private theorem c34 : B 11153210 14 = true := by decide +kernel
private theorem c35 : B 11169594 14 = true := by decide +kernel
private theorem c36 : B 11185978 14 = true := by decide +kernel
private theorem c37 : B 11202362 14 = true := by decide +kernel
private theorem c38 : B 11218746 14 = true := by decide +kernel
private theorem c39 : B 11235130 14 = true := by decide +kernel
private theorem c40 : B 11251514 14 = true := by decide +kernel
private theorem c41 : B 11267898 14 = true := by decide +kernel
private theorem c42 : B 11284282 14 = true := by decide +kernel
private theorem c43 : B 11300666 14 = true := by decide +kernel
private theorem c44 : B 11317050 14 = true := by decide +kernel
private theorem c45 : B 11333434 14 = true := by decide +kernel
private theorem c46 : B 11349818 14 = true := by decide +kernel
private theorem c47 : B 11366202 14 = true := by decide +kernel
private theorem c48 : B 11382586 14 = true := by decide +kernel
private theorem c49 : B 11398970 14 = true := by decide +kernel
private theorem c50 : B 11415354 14 = true := by decide +kernel
private theorem c51 : B 11431738 14 = true := by decide +kernel
private theorem c52 : B 11448122 14 = true := by decide +kernel
private theorem c53 : B 11464506 14 = true := by decide +kernel
private theorem c54 : B 11480890 14 = true := by decide +kernel
private theorem c55 : B 11497274 14 = true := by decide +kernel
private theorem c56 : B 11513658 14 = true := by decide +kernel
private theorem c57 : B 11530042 14 = true := by decide +kernel
private theorem c58 : B 11546426 10 = true := by decide +kernel
private theorem c59 : B 11547450 9 = true := by decide +kernel
private theorem c60 : B 11547962 6 = true := by decide +kernel
private theorem c61 : B 11548026 5 = true := by decide +kernel
private theorem c62 : B 11548058 4 = true := by decide +kernel
private theorem c63 : B 11548074 1 = true := by decide +kernel
private theorem c64 : B 11548076 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H2_R1_H4_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (seg c7)))) (joinSeg (joinSeg (joinSeg (seg c8) (seg c9)) (joinSeg (seg c10) (seg c11))) (joinSeg (joinSeg (seg c12) (seg c13)) (joinSeg (seg c14) (seg c15))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c16) (seg c17)) (joinSeg (seg c18) (seg c19))) (joinSeg (joinSeg (seg c20) (seg c21)) (joinSeg (seg c22) (seg c23)))) (joinSeg (joinSeg (joinSeg (seg c24) (seg c25)) (joinSeg (seg c26) (seg c27))) (joinSeg (joinSeg (seg c28) (seg c29)) (joinSeg (seg c30) (seg c31)))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c32) (seg c33)) (joinSeg (seg c34) (seg c35))) (joinSeg (joinSeg (seg c36) (seg c37)) (joinSeg (seg c38) (seg c39)))) (joinSeg (joinSeg (joinSeg (seg c40) (seg c41)) (joinSeg (seg c42) (seg c43))) (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (seg c47))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c48) (seg c49)) (joinSeg (seg c50) (seg c51))) (joinSeg (joinSeg (seg c52) (seg c53)) (joinSeg (seg c54) (seg c55)))) (joinSeg (joinSeg (joinSeg (seg c56) (seg c57)) (joinSeg (seg c58) (seg c59))) (joinSeg (joinSeg (seg c60) (seg c61)) (joinSeg (seg c62) (joinSeg (seg c63) (seg c64))))))))
