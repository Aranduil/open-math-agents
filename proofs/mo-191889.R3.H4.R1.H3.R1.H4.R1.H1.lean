import OMAReductions.R_mo_191889_R3_H4_R1_H3_R1_H4_R1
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

private theorem c0 : B 27902 6 = true := by decide +kernel
private theorem c1 : B 27966 6 = true := by decide +kernel
private theorem c2 : B 28030 6 = true := by decide +kernel
private theorem c3 : B 28094 6 = true := by decide +kernel
private theorem c4 : B 28158 6 = true := by decide +kernel
private theorem c5 : B 28222 6 = true := by decide +kernel
private theorem c6 : B 28286 6 = true := by decide +kernel
private theorem c7 : B 28350 6 = true := by decide +kernel
private theorem c8 : B 28414 6 = true := by decide +kernel
private theorem c9 : B 28478 6 = true := by decide +kernel
private theorem c10 : B 28542 6 = true := by decide +kernel
private theorem c11 : B 28606 6 = true := by decide +kernel
private theorem c12 : B 28670 6 = true := by decide +kernel
private theorem c13 : B 28734 6 = true := by decide +kernel
private theorem c14 : B 28798 6 = true := by decide +kernel
private theorem c15 : B 28862 6 = true := by decide +kernel
private theorem c16 : B 28926 6 = true := by decide +kernel
private theorem c17 : B 28990 6 = true := by decide +kernel
private theorem c18 : B 29054 6 = true := by decide +kernel
private theorem c19 : B 29118 6 = true := by decide +kernel
private theorem c20 : B 29182 6 = true := by decide +kernel
private theorem c21 : B 29246 6 = true := by decide +kernel
private theorem c22 : B 29310 6 = true := by decide +kernel
private theorem c23 : B 29374 6 = true := by decide +kernel
private theorem c24 : B 29438 6 = true := by decide +kernel
private theorem c25 : B 29502 6 = true := by decide +kernel
private theorem c26 : B 29566 6 = true := by decide +kernel
private theorem c27 : B 29630 6 = true := by decide +kernel
private theorem c28 : B 29694 6 = true := by decide +kernel
private theorem c29 : B 29758 6 = true := by decide +kernel
private theorem c30 : B 29822 6 = true := by decide +kernel
private theorem c31 : B 29886 6 = true := by decide +kernel
private theorem c32 : B 29950 6 = true := by decide +kernel
private theorem c33 : B 30014 6 = true := by decide +kernel
private theorem c34 : B 30078 6 = true := by decide +kernel
private theorem c35 : B 30142 6 = true := by decide +kernel
private theorem c36 : B 30206 6 = true := by decide +kernel
private theorem c37 : B 30270 6 = true := by decide +kernel
private theorem c38 : B 30334 5 = true := by decide +kernel
private theorem c39 : B 30366 4 = true := by decide +kernel
private theorem c40 : B 30382 3 = true := by decide +kernel
private theorem c41 : B 30390 1 = true := by decide +kernel
private theorem c42 : B 30392 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H3_R1_H4_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (seg c6)) (joinSeg (seg c7) (joinSeg (seg c8) (seg c9))))) (joinSeg (joinSeg (joinSeg (seg c10) (seg c11)) (joinSeg (seg c12) (joinSeg (seg c13) (seg c14)))) (joinSeg (joinSeg (seg c15) (joinSeg (seg c16) (seg c17))) (joinSeg (seg c18) (joinSeg (seg c19) (seg c20)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c21) (seg c22)) (joinSeg (seg c23) (joinSeg (seg c24) (seg c25)))) (joinSeg (joinSeg (seg c26) (joinSeg (seg c27) (seg c28))) (joinSeg (seg c29) (joinSeg (seg c30) (seg c31))))) (joinSeg (joinSeg (joinSeg (seg c32) (seg c33)) (joinSeg (seg c34) (joinSeg (seg c35) (seg c36)))) (joinSeg (joinSeg (seg c37) (joinSeg (seg c38) (seg c39))) (joinSeg (seg c40) (joinSeg (seg c41) (seg c42)))))))
