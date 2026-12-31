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

private theorem c0 : B 9644231 14 = true := by decide +kernel
private theorem c1 : B 9660615 14 = true := by decide +kernel
private theorem c2 : B 9676999 14 = true := by decide +kernel
private theorem c3 : B 9693383 14 = true := by decide +kernel
private theorem c4 : B 9709767 14 = true := by decide +kernel
private theorem c5 : B 9726151 14 = true := by decide +kernel
private theorem c6 : B 9742535 14 = true := by decide +kernel
private theorem c7 : B 9758919 14 = true := by decide +kernel
private theorem c8 : B 9775303 14 = true := by decide +kernel
private theorem c9 : B 9791687 14 = true := by decide +kernel
private theorem c10 : B 9808071 14 = true := by decide +kernel
private theorem c11 : B 9824455 14 = true := by decide +kernel
private theorem c12 : B 9840839 14 = true := by decide +kernel
private theorem c13 : B 9857223 14 = true := by decide +kernel
private theorem c14 : B 9873607 14 = true := by decide +kernel
private theorem c15 : B 9889991 14 = true := by decide +kernel
private theorem c16 : B 9906375 14 = true := by decide +kernel
private theorem c17 : B 9922759 14 = true := by decide +kernel
private theorem c18 : B 9939143 14 = true := by decide +kernel
private theorem c19 : B 9955527 14 = true := by decide +kernel
private theorem c20 : B 9971911 14 = true := by decide +kernel
private theorem c21 : B 9988295 14 = true := by decide +kernel
private theorem c22 : B 10004679 14 = true := by decide +kernel
private theorem c23 : B 10021063 14 = true := by decide +kernel
private theorem c24 : B 10037447 14 = true := by decide +kernel
private theorem c25 : B 10053831 14 = true := by decide +kernel
private theorem c26 : B 10070215 14 = true := by decide +kernel
private theorem c27 : B 10086599 14 = true := by decide +kernel
private theorem c28 : B 10102983 14 = true := by decide +kernel
private theorem c29 : B 10119367 14 = true := by decide +kernel
private theorem c30 : B 10135751 14 = true := by decide +kernel
private theorem c31 : B 10152135 14 = true := by decide +kernel
private theorem c32 : B 10168519 14 = true := by decide +kernel
private theorem c33 : B 10184903 14 = true := by decide +kernel
private theorem c34 : B 10201287 14 = true := by decide +kernel
private theorem c35 : B 10217671 14 = true := by decide +kernel
private theorem c36 : B 10234055 14 = true := by decide +kernel
private theorem c37 : B 10250439 14 = true := by decide +kernel
private theorem c38 : B 10266823 14 = true := by decide +kernel
private theorem c39 : B 10283207 14 = true := by decide +kernel
private theorem c40 : B 10299591 14 = true := by decide +kernel
private theorem c41 : B 10315975 14 = true := by decide +kernel
private theorem c42 : B 10332359 14 = true := by decide +kernel
private theorem c43 : B 10348743 14 = true := by decide +kernel
private theorem c44 : B 10365127 14 = true := by decide +kernel
private theorem c45 : B 10381511 14 = true := by decide +kernel
private theorem c46 : B 10397895 14 = true := by decide +kernel
private theorem c47 : B 10414279 14 = true := by decide +kernel
private theorem c48 : B 10430663 14 = true := by decide +kernel
private theorem c49 : B 10447047 14 = true := by decide +kernel
private theorem c50 : B 10463431 14 = true := by decide +kernel
private theorem c51 : B 10479815 14 = true := by decide +kernel
private theorem c52 : B 10496199 14 = true := by decide +kernel
private theorem c53 : B 10512583 14 = true := by decide +kernel
private theorem c54 : B 10528967 14 = true := by decide +kernel
private theorem c55 : B 10545351 14 = true := by decide +kernel
private theorem c56 : B 10561735 14 = true := by decide +kernel
private theorem c57 : B 10578119 14 = true := by decide +kernel
private theorem c58 : B 10594503 10 = true := by decide +kernel
private theorem c59 : B 10595527 9 = true := by decide +kernel
private theorem c60 : B 10596039 6 = true := by decide +kernel
private theorem c61 : B 10596103 5 = true := by decide +kernel
private theorem c62 : B 10596135 4 = true := by decide +kernel
private theorem c63 : B 10596151 1 = true := by decide +kernel
private theorem c64 : B 10596153 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H2_R1_H4_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (seg c7)))) (joinSeg (joinSeg (joinSeg (seg c8) (seg c9)) (joinSeg (seg c10) (seg c11))) (joinSeg (joinSeg (seg c12) (seg c13)) (joinSeg (seg c14) (seg c15))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c16) (seg c17)) (joinSeg (seg c18) (seg c19))) (joinSeg (joinSeg (seg c20) (seg c21)) (joinSeg (seg c22) (seg c23)))) (joinSeg (joinSeg (joinSeg (seg c24) (seg c25)) (joinSeg (seg c26) (seg c27))) (joinSeg (joinSeg (seg c28) (seg c29)) (joinSeg (seg c30) (seg c31)))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c32) (seg c33)) (joinSeg (seg c34) (seg c35))) (joinSeg (joinSeg (seg c36) (seg c37)) (joinSeg (seg c38) (seg c39)))) (joinSeg (joinSeg (joinSeg (seg c40) (seg c41)) (joinSeg (seg c42) (seg c43))) (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (seg c47))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c48) (seg c49)) (joinSeg (seg c50) (seg c51))) (joinSeg (joinSeg (seg c52) (seg c53)) (joinSeg (seg c54) (seg c55)))) (joinSeg (joinSeg (joinSeg (seg c56) (seg c57)) (joinSeg (seg c58) (seg c59))) (joinSeg (joinSeg (seg c60) (seg c61)) (joinSeg (seg c62) (joinSeg (seg c63) (seg c64))))))))
