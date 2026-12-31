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

private theorem c0 : B 11548077 14 = true := by decide +kernel
private theorem c1 : B 11564461 14 = true := by decide +kernel
private theorem c2 : B 11580845 14 = true := by decide +kernel
private theorem c3 : B 11597229 14 = true := by decide +kernel
private theorem c4 : B 11613613 14 = true := by decide +kernel
private theorem c5 : B 11629997 14 = true := by decide +kernel
private theorem c6 : B 11646381 14 = true := by decide +kernel
private theorem c7 : B 11662765 14 = true := by decide +kernel
private theorem c8 : B 11679149 14 = true := by decide +kernel
private theorem c9 : B 11695533 14 = true := by decide +kernel
private theorem c10 : B 11711917 14 = true := by decide +kernel
private theorem c11 : B 11728301 14 = true := by decide +kernel
private theorem c12 : B 11744685 14 = true := by decide +kernel
private theorem c13 : B 11761069 14 = true := by decide +kernel
private theorem c14 : B 11777453 14 = true := by decide +kernel
private theorem c15 : B 11793837 14 = true := by decide +kernel
private theorem c16 : B 11810221 14 = true := by decide +kernel
private theorem c17 : B 11826605 14 = true := by decide +kernel
private theorem c18 : B 11842989 14 = true := by decide +kernel
private theorem c19 : B 11859373 14 = true := by decide +kernel
private theorem c20 : B 11875757 14 = true := by decide +kernel
private theorem c21 : B 11892141 14 = true := by decide +kernel
private theorem c22 : B 11908525 14 = true := by decide +kernel
private theorem c23 : B 11924909 14 = true := by decide +kernel
private theorem c24 : B 11941293 14 = true := by decide +kernel
private theorem c25 : B 11957677 14 = true := by decide +kernel
private theorem c26 : B 11974061 14 = true := by decide +kernel
private theorem c27 : B 11990445 14 = true := by decide +kernel
private theorem c28 : B 12006829 14 = true := by decide +kernel
private theorem c29 : B 12023213 14 = true := by decide +kernel
private theorem c30 : B 12039597 14 = true := by decide +kernel
private theorem c31 : B 12055981 14 = true := by decide +kernel
private theorem c32 : B 12072365 14 = true := by decide +kernel
private theorem c33 : B 12088749 14 = true := by decide +kernel
private theorem c34 : B 12105133 14 = true := by decide +kernel
private theorem c35 : B 12121517 14 = true := by decide +kernel
private theorem c36 : B 12137901 14 = true := by decide +kernel
private theorem c37 : B 12154285 14 = true := by decide +kernel
private theorem c38 : B 12170669 14 = true := by decide +kernel
private theorem c39 : B 12187053 14 = true := by decide +kernel
private theorem c40 : B 12203437 14 = true := by decide +kernel
private theorem c41 : B 12219821 14 = true := by decide +kernel
private theorem c42 : B 12236205 14 = true := by decide +kernel
private theorem c43 : B 12252589 14 = true := by decide +kernel
private theorem c44 : B 12268973 14 = true := by decide +kernel
private theorem c45 : B 12285357 14 = true := by decide +kernel
private theorem c46 : B 12301741 14 = true := by decide +kernel
private theorem c47 : B 12318125 14 = true := by decide +kernel
private theorem c48 : B 12334509 14 = true := by decide +kernel
private theorem c49 : B 12350893 14 = true := by decide +kernel
private theorem c50 : B 12367277 14 = true := by decide +kernel
private theorem c51 : B 12383661 14 = true := by decide +kernel
private theorem c52 : B 12400045 14 = true := by decide +kernel
private theorem c53 : B 12416429 14 = true := by decide +kernel
private theorem c54 : B 12432813 14 = true := by decide +kernel
private theorem c55 : B 12449197 14 = true := by decide +kernel
private theorem c56 : B 12465581 14 = true := by decide +kernel
private theorem c57 : B 12481965 14 = true := by decide +kernel
private theorem c58 : B 12498349 10 = true := by decide +kernel
private theorem c59 : B 12499373 9 = true := by decide +kernel
private theorem c60 : B 12499885 6 = true := by decide +kernel
private theorem c61 : B 12499949 5 = true := by decide +kernel
private theorem c62 : B 12499981 4 = true := by decide +kernel
private theorem c63 : B 12499997 1 = true := by decide +kernel
private theorem c64 : B 12499999 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H2_R1_H4_R1.H4 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (seg c7)))) (joinSeg (joinSeg (joinSeg (seg c8) (seg c9)) (joinSeg (seg c10) (seg c11))) (joinSeg (joinSeg (seg c12) (seg c13)) (joinSeg (seg c14) (seg c15))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c16) (seg c17)) (joinSeg (seg c18) (seg c19))) (joinSeg (joinSeg (seg c20) (seg c21)) (joinSeg (seg c22) (seg c23)))) (joinSeg (joinSeg (joinSeg (seg c24) (seg c25)) (joinSeg (seg c26) (seg c27))) (joinSeg (joinSeg (seg c28) (seg c29)) (joinSeg (seg c30) (seg c31)))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c32) (seg c33)) (joinSeg (seg c34) (seg c35))) (joinSeg (joinSeg (seg c36) (seg c37)) (joinSeg (seg c38) (seg c39)))) (joinSeg (joinSeg (joinSeg (seg c40) (seg c41)) (joinSeg (seg c42) (seg c43))) (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (seg c47))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c48) (seg c49)) (joinSeg (seg c50) (seg c51))) (joinSeg (joinSeg (seg c52) (seg c53)) (joinSeg (seg c54) (seg c55)))) (joinSeg (joinSeg (joinSeg (seg c56) (seg c57)) (joinSeg (seg c58) (seg c59))) (joinSeg (joinSeg (seg c60) (seg c61)) (joinSeg (seg c62) (joinSeg (seg c63) (seg c64))))))))
