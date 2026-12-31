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

private theorem c0 : B 5836538 14 = true := by decide +kernel
private theorem c1 : B 5852922 14 = true := by decide +kernel
private theorem c2 : B 5869306 14 = true := by decide +kernel
private theorem c3 : B 5885690 14 = true := by decide +kernel
private theorem c4 : B 5902074 14 = true := by decide +kernel
private theorem c5 : B 5918458 14 = true := by decide +kernel
private theorem c6 : B 5934842 14 = true := by decide +kernel
private theorem c7 : B 5951226 14 = true := by decide +kernel
private theorem c8 : B 5967610 14 = true := by decide +kernel
private theorem c9 : B 5983994 14 = true := by decide +kernel
private theorem c10 : B 6000378 14 = true := by decide +kernel
private theorem c11 : B 6016762 14 = true := by decide +kernel
private theorem c12 : B 6033146 14 = true := by decide +kernel
private theorem c13 : B 6049530 14 = true := by decide +kernel
private theorem c14 : B 6065914 14 = true := by decide +kernel
private theorem c15 : B 6082298 14 = true := by decide +kernel
private theorem c16 : B 6098682 14 = true := by decide +kernel
private theorem c17 : B 6115066 14 = true := by decide +kernel
private theorem c18 : B 6131450 14 = true := by decide +kernel
private theorem c19 : B 6147834 14 = true := by decide +kernel
private theorem c20 : B 6164218 14 = true := by decide +kernel
private theorem c21 : B 6180602 14 = true := by decide +kernel
private theorem c22 : B 6196986 14 = true := by decide +kernel
private theorem c23 : B 6213370 14 = true := by decide +kernel
private theorem c24 : B 6229754 14 = true := by decide +kernel
private theorem c25 : B 6246138 14 = true := by decide +kernel
private theorem c26 : B 6262522 14 = true := by decide +kernel
private theorem c27 : B 6278906 14 = true := by decide +kernel
private theorem c28 : B 6295290 14 = true := by decide +kernel
private theorem c29 : B 6311674 14 = true := by decide +kernel
private theorem c30 : B 6328058 14 = true := by decide +kernel
private theorem c31 : B 6344442 14 = true := by decide +kernel
private theorem c32 : B 6360826 14 = true := by decide +kernel
private theorem c33 : B 6377210 14 = true := by decide +kernel
private theorem c34 : B 6393594 14 = true := by decide +kernel
private theorem c35 : B 6409978 14 = true := by decide +kernel
private theorem c36 : B 6426362 14 = true := by decide +kernel
private theorem c37 : B 6442746 14 = true := by decide +kernel
private theorem c38 : B 6459130 14 = true := by decide +kernel
private theorem c39 : B 6475514 14 = true := by decide +kernel
private theorem c40 : B 6491898 14 = true := by decide +kernel
private theorem c41 : B 6508282 14 = true := by decide +kernel
private theorem c42 : B 6524666 14 = true := by decide +kernel
private theorem c43 : B 6541050 14 = true := by decide +kernel
private theorem c44 : B 6557434 14 = true := by decide +kernel
private theorem c45 : B 6573818 14 = true := by decide +kernel
private theorem c46 : B 6590202 14 = true := by decide +kernel
private theorem c47 : B 6606586 14 = true := by decide +kernel
private theorem c48 : B 6622970 14 = true := by decide +kernel
private theorem c49 : B 6639354 14 = true := by decide +kernel
private theorem c50 : B 6655738 14 = true := by decide +kernel
private theorem c51 : B 6672122 14 = true := by decide +kernel
private theorem c52 : B 6688506 14 = true := by decide +kernel
private theorem c53 : B 6704890 14 = true := by decide +kernel
private theorem c54 : B 6721274 14 = true := by decide +kernel
private theorem c55 : B 6737658 14 = true := by decide +kernel
private theorem c56 : B 6754042 14 = true := by decide +kernel
private theorem c57 : B 6770426 14 = true := by decide +kernel
private theorem c58 : B 6786810 10 = true := by decide +kernel
private theorem c59 : B 6787834 9 = true := by decide +kernel
private theorem c60 : B 6788346 6 = true := by decide +kernel
private theorem c61 : B 6788410 5 = true := by decide +kernel
private theorem c62 : B 6788442 4 = true := by decide +kernel
private theorem c63 : B 6788458 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H2_R1_H2_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (seg c7)))) (joinSeg (joinSeg (joinSeg (seg c8) (seg c9)) (joinSeg (seg c10) (seg c11))) (joinSeg (joinSeg (seg c12) (seg c13)) (joinSeg (seg c14) (seg c15))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c16) (seg c17)) (joinSeg (seg c18) (seg c19))) (joinSeg (joinSeg (seg c20) (seg c21)) (joinSeg (seg c22) (seg c23)))) (joinSeg (joinSeg (joinSeg (seg c24) (seg c25)) (joinSeg (seg c26) (seg c27))) (joinSeg (joinSeg (seg c28) (seg c29)) (joinSeg (seg c30) (seg c31)))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c32) (seg c33)) (joinSeg (seg c34) (seg c35))) (joinSeg (joinSeg (seg c36) (seg c37)) (joinSeg (seg c38) (seg c39)))) (joinSeg (joinSeg (joinSeg (seg c40) (seg c41)) (joinSeg (seg c42) (seg c43))) (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (seg c47))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c48) (seg c49)) (joinSeg (seg c50) (seg c51))) (joinSeg (joinSeg (seg c52) (seg c53)) (joinSeg (seg c54) (seg c55)))) (joinSeg (joinSeg (joinSeg (seg c56) (seg c57)) (joinSeg (seg c58) (seg c59))) (joinSeg (joinSeg (seg c60) (seg c61)) (joinSeg (seg c62) (seg c63)))))))
