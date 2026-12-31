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

private theorem c0 : B 8692308 14 = true := by decide +kernel
private theorem c1 : B 8708692 14 = true := by decide +kernel
private theorem c2 : B 8725076 14 = true := by decide +kernel
private theorem c3 : B 8741460 14 = true := by decide +kernel
private theorem c4 : B 8757844 14 = true := by decide +kernel
private theorem c5 : B 8774228 14 = true := by decide +kernel
private theorem c6 : B 8790612 14 = true := by decide +kernel
private theorem c7 : B 8806996 14 = true := by decide +kernel
private theorem c8 : B 8823380 14 = true := by decide +kernel
private theorem c9 : B 8839764 14 = true := by decide +kernel
private theorem c10 : B 8856148 14 = true := by decide +kernel
private theorem c11 : B 8872532 14 = true := by decide +kernel
private theorem c12 : B 8888916 14 = true := by decide +kernel
private theorem c13 : B 8905300 14 = true := by decide +kernel
private theorem c14 : B 8921684 14 = true := by decide +kernel
private theorem c15 : B 8938068 14 = true := by decide +kernel
private theorem c16 : B 8954452 14 = true := by decide +kernel
private theorem c17 : B 8970836 14 = true := by decide +kernel
private theorem c18 : B 8987220 14 = true := by decide +kernel
private theorem c19 : B 9003604 14 = true := by decide +kernel
private theorem c20 : B 9019988 14 = true := by decide +kernel
private theorem c21 : B 9036372 14 = true := by decide +kernel
private theorem c22 : B 9052756 14 = true := by decide +kernel
private theorem c23 : B 9069140 14 = true := by decide +kernel
private theorem c24 : B 9085524 14 = true := by decide +kernel
private theorem c25 : B 9101908 14 = true := by decide +kernel
private theorem c26 : B 9118292 14 = true := by decide +kernel
private theorem c27 : B 9134676 14 = true := by decide +kernel
private theorem c28 : B 9151060 14 = true := by decide +kernel
private theorem c29 : B 9167444 14 = true := by decide +kernel
private theorem c30 : B 9183828 14 = true := by decide +kernel
private theorem c31 : B 9200212 14 = true := by decide +kernel
private theorem c32 : B 9216596 14 = true := by decide +kernel
private theorem c33 : B 9232980 14 = true := by decide +kernel
private theorem c34 : B 9249364 14 = true := by decide +kernel
private theorem c35 : B 9265748 14 = true := by decide +kernel
private theorem c36 : B 9282132 14 = true := by decide +kernel
private theorem c37 : B 9298516 14 = true := by decide +kernel
private theorem c38 : B 9314900 14 = true := by decide +kernel
private theorem c39 : B 9331284 14 = true := by decide +kernel
private theorem c40 : B 9347668 14 = true := by decide +kernel
private theorem c41 : B 9364052 14 = true := by decide +kernel
private theorem c42 : B 9380436 14 = true := by decide +kernel
private theorem c43 : B 9396820 14 = true := by decide +kernel
private theorem c44 : B 9413204 14 = true := by decide +kernel
private theorem c45 : B 9429588 14 = true := by decide +kernel
private theorem c46 : B 9445972 14 = true := by decide +kernel
private theorem c47 : B 9462356 14 = true := by decide +kernel
private theorem c48 : B 9478740 14 = true := by decide +kernel
private theorem c49 : B 9495124 14 = true := by decide +kernel
private theorem c50 : B 9511508 14 = true := by decide +kernel
private theorem c51 : B 9527892 14 = true := by decide +kernel
private theorem c52 : B 9544276 14 = true := by decide +kernel
private theorem c53 : B 9560660 14 = true := by decide +kernel
private theorem c54 : B 9577044 14 = true := by decide +kernel
private theorem c55 : B 9593428 14 = true := by decide +kernel
private theorem c56 : B 9609812 14 = true := by decide +kernel
private theorem c57 : B 9626196 14 = true := by decide +kernel
private theorem c58 : B 9642580 10 = true := by decide +kernel
private theorem c59 : B 9643604 9 = true := by decide +kernel
private theorem c60 : B 9644116 6 = true := by decide +kernel
private theorem c61 : B 9644180 5 = true := by decide +kernel
private theorem c62 : B 9644212 4 = true := by decide +kernel
private theorem c63 : B 9644228 1 = true := by decide +kernel
private theorem c64 : B 9644230 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H2_R1_H4_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (seg c7)))) (joinSeg (joinSeg (joinSeg (seg c8) (seg c9)) (joinSeg (seg c10) (seg c11))) (joinSeg (joinSeg (seg c12) (seg c13)) (joinSeg (seg c14) (seg c15))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c16) (seg c17)) (joinSeg (seg c18) (seg c19))) (joinSeg (joinSeg (seg c20) (seg c21)) (joinSeg (seg c22) (seg c23)))) (joinSeg (joinSeg (joinSeg (seg c24) (seg c25)) (joinSeg (seg c26) (seg c27))) (joinSeg (joinSeg (seg c28) (seg c29)) (joinSeg (seg c30) (seg c31)))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c32) (seg c33)) (joinSeg (seg c34) (seg c35))) (joinSeg (joinSeg (seg c36) (seg c37)) (joinSeg (seg c38) (seg c39)))) (joinSeg (joinSeg (joinSeg (seg c40) (seg c41)) (joinSeg (seg c42) (seg c43))) (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (seg c47))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c48) (seg c49)) (joinSeg (seg c50) (seg c51))) (joinSeg (joinSeg (seg c52) (seg c53)) (joinSeg (seg c54) (seg c55)))) (joinSeg (joinSeg (joinSeg (seg c56) (seg c57)) (joinSeg (seg c58) (seg c59))) (joinSeg (joinSeg (seg c60) (seg c61)) (joinSeg (seg c62) (joinSeg (seg c63) (seg c64))))))))
