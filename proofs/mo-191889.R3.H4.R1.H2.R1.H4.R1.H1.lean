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

private theorem c0 : B 8847 5 = true := by decide +kernel
private theorem c1 : B 8879 5 = true := by decide +kernel
private theorem c2 : B 8911 5 = true := by decide +kernel
private theorem c3 : B 8943 5 = true := by decide +kernel
private theorem c4 : B 8975 5 = true := by decide +kernel
private theorem c5 : B 9007 5 = true := by decide +kernel
private theorem c6 : B 9039 5 = true := by decide +kernel
private theorem c7 : B 9071 5 = true := by decide +kernel
private theorem c8 : B 9103 5 = true := by decide +kernel
private theorem c9 : B 9135 5 = true := by decide +kernel
private theorem c10 : B 9167 5 = true := by decide +kernel
private theorem c11 : B 9199 5 = true := by decide +kernel
private theorem c12 : B 9231 5 = true := by decide +kernel
private theorem c13 : B 9263 5 = true := by decide +kernel
private theorem c14 : B 9295 5 = true := by decide +kernel
private theorem c15 : B 9327 5 = true := by decide +kernel
private theorem c16 : B 9359 5 = true := by decide +kernel
private theorem c17 : B 9391 5 = true := by decide +kernel
private theorem c18 : B 9423 5 = true := by decide +kernel
private theorem c19 : B 9455 5 = true := by decide +kernel
private theorem c20 : B 9487 5 = true := by decide +kernel
private theorem c21 : B 9519 5 = true := by decide +kernel
private theorem c22 : B 9551 5 = true := by decide +kernel
private theorem c23 : B 9583 5 = true := by decide +kernel
private theorem c24 : B 9615 5 = true := by decide +kernel
private theorem c25 : B 9647 5 = true := by decide +kernel
private theorem c26 : B 9679 5 = true := by decide +kernel
private theorem c27 : B 9711 5 = true := by decide +kernel
private theorem c28 : B 9743 5 = true := by decide +kernel
private theorem c29 : B 9775 5 = true := by decide +kernel
private theorem c30 : B 9807 5 = true := by decide +kernel
private theorem c31 : B 9839 5 = true := by decide +kernel
private theorem c32 : B 9871 5 = true := by decide +kernel
private theorem c33 : B 9903 5 = true := by decide +kernel
private theorem c34 : B 9935 5 = true := by decide +kernel
private theorem c35 : B 9967 5 = true := by decide +kernel
private theorem c36 : B 9999 5 = true := by decide +kernel
private theorem c37 : B 10031 5 = true := by decide +kernel
private theorem c38 : B 10063 5 = true := by decide +kernel
private theorem c39 : B 10095 5 = true := by decide +kernel
private theorem c40 : B 10127 5 = true := by decide +kernel
private theorem c41 : B 10159 5 = true := by decide +kernel
private theorem c42 : B 10191 5 = true := by decide +kernel
private theorem c43 : B 10223 5 = true := by decide +kernel
private theorem c44 : B 10255 5 = true := by decide +kernel
private theorem c45 : B 10287 5 = true := by decide +kernel
private theorem c46 : B 10319 5 = true := by decide +kernel
private theorem c47 : B 10351 5 = true := by decide +kernel
private theorem c48 : B 10383 5 = true := by decide +kernel
private theorem c49 : B 10415 5 = true := by decide +kernel
private theorem c50 : B 10447 5 = true := by decide +kernel
private theorem c51 : B 10479 5 = true := by decide +kernel
private theorem c52 : B 10511 5 = true := by decide +kernel
private theorem c53 : B 10543 5 = true := by decide +kernel
private theorem c54 : B 10575 5 = true := by decide +kernel
private theorem c55 : B 10607 5 = true := by decide +kernel
private theorem c56 : B 10639 5 = true := by decide +kernel
private theorem c57 : B 10671 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H2_R1_H4_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (joinSeg (seg c1) (seg c2))) (joinSeg (joinSeg (seg c3) (seg c4)) (joinSeg (seg c5) (seg c6)))) (joinSeg (joinSeg (seg c7) (joinSeg (seg c8) (seg c9))) (joinSeg (joinSeg (seg c10) (seg c11)) (joinSeg (seg c12) (seg c13))))) (joinSeg (joinSeg (joinSeg (seg c14) (joinSeg (seg c15) (seg c16))) (joinSeg (joinSeg (seg c17) (seg c18)) (joinSeg (seg c19) (seg c20)))) (joinSeg (joinSeg (joinSeg (seg c21) (seg c22)) (joinSeg (seg c23) (seg c24))) (joinSeg (joinSeg (seg c25) (seg c26)) (joinSeg (seg c27) (seg c28)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c29) (joinSeg (seg c30) (seg c31))) (joinSeg (joinSeg (seg c32) (seg c33)) (joinSeg (seg c34) (seg c35)))) (joinSeg (joinSeg (seg c36) (joinSeg (seg c37) (seg c38))) (joinSeg (joinSeg (seg c39) (seg c40)) (joinSeg (seg c41) (seg c42))))) (joinSeg (joinSeg (joinSeg (seg c43) (joinSeg (seg c44) (seg c45))) (joinSeg (joinSeg (seg c46) (seg c47)) (joinSeg (seg c48) (seg c49)))) (joinSeg (joinSeg (joinSeg (seg c50) (seg c51)) (joinSeg (seg c52) (seg c53))) (joinSeg (joinSeg (seg c54) (seg c55)) (joinSeg (seg c56) (seg c57)))))))
