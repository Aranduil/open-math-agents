import OMAReductions.R_mo_191889_R3_H3_R1_H2_R1_H2_R1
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

private theorem c0 : B 4884615 14 = true := by decide +kernel
private theorem c1 : B 4900999 14 = true := by decide +kernel
private theorem c2 : B 4917383 14 = true := by decide +kernel
private theorem c3 : B 4933767 14 = true := by decide +kernel
private theorem c4 : B 4950151 14 = true := by decide +kernel
private theorem c5 : B 4966535 14 = true := by decide +kernel
private theorem c6 : B 4982919 14 = true := by decide +kernel
private theorem c7 : B 4999303 14 = true := by decide +kernel
private theorem c8 : B 5015687 14 = true := by decide +kernel
private theorem c9 : B 5032071 14 = true := by decide +kernel
private theorem c10 : B 5048455 14 = true := by decide +kernel
private theorem c11 : B 5064839 14 = true := by decide +kernel
private theorem c12 : B 5081223 14 = true := by decide +kernel
private theorem c13 : B 5097607 14 = true := by decide +kernel
private theorem c14 : B 5113991 14 = true := by decide +kernel
private theorem c15 : B 5130375 14 = true := by decide +kernel
private theorem c16 : B 5146759 14 = true := by decide +kernel
private theorem c17 : B 5163143 14 = true := by decide +kernel
private theorem c18 : B 5179527 14 = true := by decide +kernel
private theorem c19 : B 5195911 14 = true := by decide +kernel
private theorem c20 : B 5212295 14 = true := by decide +kernel
private theorem c21 : B 5228679 14 = true := by decide +kernel
private theorem c22 : B 5245063 14 = true := by decide +kernel
private theorem c23 : B 5261447 14 = true := by decide +kernel
private theorem c24 : B 5277831 14 = true := by decide +kernel
private theorem c25 : B 5294215 14 = true := by decide +kernel
private theorem c26 : B 5310599 14 = true := by decide +kernel
private theorem c27 : B 5326983 14 = true := by decide +kernel
private theorem c28 : B 5343367 14 = true := by decide +kernel
private theorem c29 : B 5359751 14 = true := by decide +kernel
private theorem c30 : B 5376135 14 = true := by decide +kernel
private theorem c31 : B 5392519 14 = true := by decide +kernel
private theorem c32 : B 5408903 14 = true := by decide +kernel
private theorem c33 : B 5425287 14 = true := by decide +kernel
private theorem c34 : B 5441671 14 = true := by decide +kernel
private theorem c35 : B 5458055 14 = true := by decide +kernel
private theorem c36 : B 5474439 14 = true := by decide +kernel
private theorem c37 : B 5490823 14 = true := by decide +kernel
private theorem c38 : B 5507207 14 = true := by decide +kernel
private theorem c39 : B 5523591 14 = true := by decide +kernel
private theorem c40 : B 5539975 14 = true := by decide +kernel
private theorem c41 : B 5556359 14 = true := by decide +kernel
private theorem c42 : B 5572743 14 = true := by decide +kernel
private theorem c43 : B 5589127 14 = true := by decide +kernel
private theorem c44 : B 5605511 14 = true := by decide +kernel
private theorem c45 : B 5621895 14 = true := by decide +kernel
private theorem c46 : B 5638279 14 = true := by decide +kernel
private theorem c47 : B 5654663 14 = true := by decide +kernel
private theorem c48 : B 5671047 14 = true := by decide +kernel
private theorem c49 : B 5687431 14 = true := by decide +kernel
private theorem c50 : B 5703815 14 = true := by decide +kernel
private theorem c51 : B 5720199 14 = true := by decide +kernel
private theorem c52 : B 5736583 14 = true := by decide +kernel
private theorem c53 : B 5752967 14 = true := by decide +kernel
private theorem c54 : B 5769351 14 = true := by decide +kernel
private theorem c55 : B 5785735 14 = true := by decide +kernel
private theorem c56 : B 5802119 14 = true := by decide +kernel
private theorem c57 : B 5818503 14 = true := by decide +kernel
private theorem c58 : B 5834887 10 = true := by decide +kernel
private theorem c59 : B 5835911 9 = true := by decide +kernel
private theorem c60 : B 5836423 6 = true := by decide +kernel
private theorem c61 : B 5836487 5 = true := by decide +kernel
private theorem c62 : B 5836519 4 = true := by decide +kernel
private theorem c63 : B 5836535 1 = true := by decide +kernel
private theorem c64 : B 5836537 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H2_R1_H2_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (seg c7)))) (joinSeg (joinSeg (joinSeg (seg c8) (seg c9)) (joinSeg (seg c10) (seg c11))) (joinSeg (joinSeg (seg c12) (seg c13)) (joinSeg (seg c14) (seg c15))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c16) (seg c17)) (joinSeg (seg c18) (seg c19))) (joinSeg (joinSeg (seg c20) (seg c21)) (joinSeg (seg c22) (seg c23)))) (joinSeg (joinSeg (joinSeg (seg c24) (seg c25)) (joinSeg (seg c26) (seg c27))) (joinSeg (joinSeg (seg c28) (seg c29)) (joinSeg (seg c30) (seg c31)))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c32) (seg c33)) (joinSeg (seg c34) (seg c35))) (joinSeg (joinSeg (seg c36) (seg c37)) (joinSeg (seg c38) (seg c39)))) (joinSeg (joinSeg (joinSeg (seg c40) (seg c41)) (joinSeg (seg c42) (seg c43))) (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (seg c47))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c48) (seg c49)) (joinSeg (seg c50) (seg c51))) (joinSeg (joinSeg (seg c52) (seg c53)) (joinSeg (seg c54) (seg c55)))) (joinSeg (joinSeg (joinSeg (seg c56) (seg c57)) (joinSeg (seg c58) (seg c59))) (joinSeg (joinSeg (seg c60) (seg c61)) (joinSeg (seg c62) (joinSeg (seg c63) (seg c64))))))))
