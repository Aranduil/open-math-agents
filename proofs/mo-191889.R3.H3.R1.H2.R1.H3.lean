import OMAReductions.R_mo_191889_R3_H3_R1_H2_R1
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

private theorem c0 : B 7740385 14 = true := by decide +kernel
private theorem c1 : B 7756769 14 = true := by decide +kernel
private theorem c2 : B 7773153 14 = true := by decide +kernel
private theorem c3 : B 7789537 14 = true := by decide +kernel
private theorem c4 : B 7805921 14 = true := by decide +kernel
private theorem c5 : B 7822305 14 = true := by decide +kernel
private theorem c6 : B 7838689 14 = true := by decide +kernel
private theorem c7 : B 7855073 14 = true := by decide +kernel
private theorem c8 : B 7871457 14 = true := by decide +kernel
private theorem c9 : B 7887841 14 = true := by decide +kernel
private theorem c10 : B 7904225 14 = true := by decide +kernel
private theorem c11 : B 7920609 14 = true := by decide +kernel
private theorem c12 : B 7936993 14 = true := by decide +kernel
private theorem c13 : B 7953377 14 = true := by decide +kernel
private theorem c14 : B 7969761 14 = true := by decide +kernel
private theorem c15 : B 7986145 14 = true := by decide +kernel
private theorem c16 : B 8002529 14 = true := by decide +kernel
private theorem c17 : B 8018913 14 = true := by decide +kernel
private theorem c18 : B 8035297 14 = true := by decide +kernel
private theorem c19 : B 8051681 14 = true := by decide +kernel
private theorem c20 : B 8068065 14 = true := by decide +kernel
private theorem c21 : B 8084449 14 = true := by decide +kernel
private theorem c22 : B 8100833 14 = true := by decide +kernel
private theorem c23 : B 8117217 14 = true := by decide +kernel
private theorem c24 : B 8133601 14 = true := by decide +kernel
private theorem c25 : B 8149985 14 = true := by decide +kernel
private theorem c26 : B 8166369 14 = true := by decide +kernel
private theorem c27 : B 8182753 14 = true := by decide +kernel
private theorem c28 : B 8199137 14 = true := by decide +kernel
private theorem c29 : B 8215521 14 = true := by decide +kernel
private theorem c30 : B 8231905 14 = true := by decide +kernel
private theorem c31 : B 8248289 14 = true := by decide +kernel
private theorem c32 : B 8264673 14 = true := by decide +kernel
private theorem c33 : B 8281057 14 = true := by decide +kernel
private theorem c34 : B 8297441 14 = true := by decide +kernel
private theorem c35 : B 8313825 14 = true := by decide +kernel
private theorem c36 : B 8330209 14 = true := by decide +kernel
private theorem c37 : B 8346593 14 = true := by decide +kernel
private theorem c38 : B 8362977 14 = true := by decide +kernel
private theorem c39 : B 8379361 14 = true := by decide +kernel
private theorem c40 : B 8395745 14 = true := by decide +kernel
private theorem c41 : B 8412129 14 = true := by decide +kernel
private theorem c42 : B 8428513 14 = true := by decide +kernel
private theorem c43 : B 8444897 14 = true := by decide +kernel
private theorem c44 : B 8461281 14 = true := by decide +kernel
private theorem c45 : B 8477665 14 = true := by decide +kernel
private theorem c46 : B 8494049 14 = true := by decide +kernel
private theorem c47 : B 8510433 14 = true := by decide +kernel
private theorem c48 : B 8526817 14 = true := by decide +kernel
private theorem c49 : B 8543201 14 = true := by decide +kernel
private theorem c50 : B 8559585 14 = true := by decide +kernel
private theorem c51 : B 8575969 14 = true := by decide +kernel
private theorem c52 : B 8592353 14 = true := by decide +kernel
private theorem c53 : B 8608737 14 = true := by decide +kernel
private theorem c54 : B 8625121 14 = true := by decide +kernel
private theorem c55 : B 8641505 14 = true := by decide +kernel
private theorem c56 : B 8657889 14 = true := by decide +kernel
private theorem c57 : B 8674273 14 = true := by decide +kernel
private theorem c58 : B 8690657 10 = true := by decide +kernel
private theorem c59 : B 8691681 9 = true := by decide +kernel
private theorem c60 : B 8692193 6 = true := by decide +kernel
private theorem c61 : B 8692257 5 = true := by decide +kernel
private theorem c62 : B 8692289 4 = true := by decide +kernel
private theorem c63 : B 8692305 1 = true := by decide +kernel
private theorem c64 : B 8692307 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H2_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (seg c7)))) (joinSeg (joinSeg (joinSeg (seg c8) (seg c9)) (joinSeg (seg c10) (seg c11))) (joinSeg (joinSeg (seg c12) (seg c13)) (joinSeg (seg c14) (seg c15))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c16) (seg c17)) (joinSeg (seg c18) (seg c19))) (joinSeg (joinSeg (seg c20) (seg c21)) (joinSeg (seg c22) (seg c23)))) (joinSeg (joinSeg (joinSeg (seg c24) (seg c25)) (joinSeg (seg c26) (seg c27))) (joinSeg (joinSeg (seg c28) (seg c29)) (joinSeg (seg c30) (seg c31)))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c32) (seg c33)) (joinSeg (seg c34) (seg c35))) (joinSeg (joinSeg (seg c36) (seg c37)) (joinSeg (seg c38) (seg c39)))) (joinSeg (joinSeg (joinSeg (seg c40) (seg c41)) (joinSeg (seg c42) (seg c43))) (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (seg c47))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c48) (seg c49)) (joinSeg (seg c50) (seg c51))) (joinSeg (joinSeg (seg c52) (seg c53)) (joinSeg (seg c54) (seg c55)))) (joinSeg (joinSeg (joinSeg (seg c56) (seg c57)) (joinSeg (seg c58) (seg c59))) (joinSeg (joinSeg (seg c60) (seg c61)) (joinSeg (seg c62) (joinSeg (seg c63) (seg c64))))))))
