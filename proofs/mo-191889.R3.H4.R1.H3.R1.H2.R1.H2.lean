import OMAReductions.R_mo_191889_R3_H4_R1_H3_R1_H2_R1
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

private theorem c0 : B 18805 6 = true := by decide +kernel
private theorem c1 : B 18869 6 = true := by decide +kernel
private theorem c2 : B 18933 6 = true := by decide +kernel
private theorem c3 : B 18997 6 = true := by decide +kernel
private theorem c4 : B 19061 6 = true := by decide +kernel
private theorem c5 : B 19125 6 = true := by decide +kernel
private theorem c6 : B 19189 6 = true := by decide +kernel
private theorem c7 : B 19253 6 = true := by decide +kernel
private theorem c8 : B 19317 6 = true := by decide +kernel
private theorem c9 : B 19381 6 = true := by decide +kernel
private theorem c10 : B 19445 6 = true := by decide +kernel
private theorem c11 : B 19509 6 = true := by decide +kernel
private theorem c12 : B 19573 6 = true := by decide +kernel
private theorem c13 : B 19637 6 = true := by decide +kernel
private theorem c14 : B 19701 6 = true := by decide +kernel
private theorem c15 : B 19765 6 = true := by decide +kernel
private theorem c16 : B 19829 6 = true := by decide +kernel
private theorem c17 : B 19893 6 = true := by decide +kernel
private theorem c18 : B 19957 6 = true := by decide +kernel
private theorem c19 : B 20021 6 = true := by decide +kernel
private theorem c20 : B 20085 6 = true := by decide +kernel
private theorem c21 : B 20149 6 = true := by decide +kernel
private theorem c22 : B 20213 6 = true := by decide +kernel
private theorem c23 : B 20277 6 = true := by decide +kernel
private theorem c24 : B 20341 6 = true := by decide +kernel
private theorem c25 : B 20405 6 = true := by decide +kernel
private theorem c26 : B 20469 6 = true := by decide +kernel
private theorem c27 : B 20533 6 = true := by decide +kernel
private theorem c28 : B 20597 6 = true := by decide +kernel
private theorem c29 : B 20661 6 = true := by decide +kernel
private theorem c30 : B 20725 6 = true := by decide +kernel
private theorem c31 : B 20789 6 = true := by decide +kernel
private theorem c32 : B 20853 6 = true := by decide +kernel
private theorem c33 : B 20917 6 = true := by decide +kernel
private theorem c34 : B 20981 6 = true := by decide +kernel
private theorem c35 : B 21045 4 = true := by decide +kernel
private theorem c36 : B 21061 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H3_R1_H2_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (joinSeg (seg c7) (seg c8))))) (joinSeg (joinSeg (joinSeg (seg c9) (seg c10)) (joinSeg (seg c11) (seg c12))) (joinSeg (joinSeg (seg c13) (seg c14)) (joinSeg (seg c15) (joinSeg (seg c16) (seg c17)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c18) (seg c19)) (joinSeg (seg c20) (seg c21))) (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26))))) (joinSeg (joinSeg (joinSeg (seg c27) (seg c28)) (joinSeg (seg c29) (joinSeg (seg c30) (seg c31)))) (joinSeg (joinSeg (seg c32) (seg c33)) (joinSeg (seg c34) (joinSeg (seg c35) (seg c36)))))))
