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

private theorem c0 : B 35496 6 = true := by decide +kernel
private theorem c1 : B 35560 6 = true := by decide +kernel
private theorem c2 : B 35624 6 = true := by decide +kernel
private theorem c3 : B 35688 6 = true := by decide +kernel
private theorem c4 : B 35752 6 = true := by decide +kernel
private theorem c5 : B 35816 6 = true := by decide +kernel
private theorem c6 : B 35880 6 = true := by decide +kernel
private theorem c7 : B 35944 6 = true := by decide +kernel
private theorem c8 : B 36008 6 = true := by decide +kernel
private theorem c9 : B 36072 6 = true := by decide +kernel
private theorem c10 : B 36136 6 = true := by decide +kernel
private theorem c11 : B 36200 6 = true := by decide +kernel
private theorem c12 : B 36264 6 = true := by decide +kernel
private theorem c13 : B 36328 6 = true := by decide +kernel
private theorem c14 : B 36392 6 = true := by decide +kernel
private theorem c15 : B 36456 6 = true := by decide +kernel
private theorem c16 : B 36520 6 = true := by decide +kernel
private theorem c17 : B 36584 6 = true := by decide +kernel
private theorem c18 : B 36648 6 = true := by decide +kernel
private theorem c19 : B 36712 6 = true := by decide +kernel
private theorem c20 : B 36776 6 = true := by decide +kernel
private theorem c21 : B 36840 6 = true := by decide +kernel
private theorem c22 : B 36904 6 = true := by decide +kernel
private theorem c23 : B 36968 6 = true := by decide +kernel
private theorem c24 : B 37032 6 = true := by decide +kernel
private theorem c25 : B 37096 6 = true := by decide +kernel
private theorem c26 : B 37160 6 = true := by decide +kernel
private theorem c27 : B 37224 6 = true := by decide +kernel
private theorem c28 : B 37288 6 = true := by decide +kernel
private theorem c29 : B 37352 6 = true := by decide +kernel
private theorem c30 : B 37416 6 = true := by decide +kernel
private theorem c31 : B 37480 6 = true := by decide +kernel
private theorem c32 : B 37544 6 = true := by decide +kernel
private theorem c33 : B 37608 6 = true := by decide +kernel
private theorem c34 : B 37672 6 = true := by decide +kernel
private theorem c35 : B 37736 6 = true := by decide +kernel
private theorem c36 : B 37800 6 = true := by decide +kernel
private theorem c37 : B 37864 6 = true := by decide +kernel
private theorem c38 : B 37928 6 = true := by decide +kernel
private theorem c39 : B 37992 6 = true := by decide +kernel
private theorem c40 : B 38056 6 = true := by decide +kernel
private theorem c41 : B 38120 6 = true := by decide +kernel
private theorem c42 : B 38184 5 = true := by decide +kernel
private theorem c43 : B 38216 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H3_R1_H4_R1.H4 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43)))))))
