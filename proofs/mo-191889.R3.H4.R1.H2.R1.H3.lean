import OMAReductions.R_mo_191889_R3_H4_R1_H2_R1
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

private theorem c0 : B 7004 5 = true := by decide +kernel
private theorem c1 : B 7036 5 = true := by decide +kernel
private theorem c2 : B 7068 5 = true := by decide +kernel
private theorem c3 : B 7100 5 = true := by decide +kernel
private theorem c4 : B 7132 5 = true := by decide +kernel
private theorem c5 : B 7164 5 = true := by decide +kernel
private theorem c6 : B 7196 5 = true := by decide +kernel
private theorem c7 : B 7228 5 = true := by decide +kernel
private theorem c8 : B 7260 5 = true := by decide +kernel
private theorem c9 : B 7292 5 = true := by decide +kernel
private theorem c10 : B 7324 5 = true := by decide +kernel
private theorem c11 : B 7356 5 = true := by decide +kernel
private theorem c12 : B 7388 5 = true := by decide +kernel
private theorem c13 : B 7420 5 = true := by decide +kernel
private theorem c14 : B 7452 5 = true := by decide +kernel
private theorem c15 : B 7484 5 = true := by decide +kernel
private theorem c16 : B 7516 5 = true := by decide +kernel
private theorem c17 : B 7548 5 = true := by decide +kernel
private theorem c18 : B 7580 5 = true := by decide +kernel
private theorem c19 : B 7612 5 = true := by decide +kernel
private theorem c20 : B 7644 5 = true := by decide +kernel
private theorem c21 : B 7676 5 = true := by decide +kernel
private theorem c22 : B 7708 5 = true := by decide +kernel
private theorem c23 : B 7740 5 = true := by decide +kernel
private theorem c24 : B 7772 5 = true := by decide +kernel
private theorem c25 : B 7804 5 = true := by decide +kernel
private theorem c26 : B 7836 5 = true := by decide +kernel
private theorem c27 : B 7868 5 = true := by decide +kernel
private theorem c28 : B 7900 5 = true := by decide +kernel
private theorem c29 : B 7932 5 = true := by decide +kernel
private theorem c30 : B 7964 5 = true := by decide +kernel
private theorem c31 : B 7996 5 = true := by decide +kernel
private theorem c32 : B 8028 5 = true := by decide +kernel
private theorem c33 : B 8060 5 = true := by decide +kernel
private theorem c34 : B 8092 5 = true := by decide +kernel
private theorem c35 : B 8124 5 = true := by decide +kernel
private theorem c36 : B 8156 5 = true := by decide +kernel
private theorem c37 : B 8188 5 = true := by decide +kernel
private theorem c38 : B 8220 5 = true := by decide +kernel
private theorem c39 : B 8252 5 = true := by decide +kernel
private theorem c40 : B 8284 5 = true := by decide +kernel
private theorem c41 : B 8316 5 = true := by decide +kernel
private theorem c42 : B 8348 5 = true := by decide +kernel
private theorem c43 : B 8380 5 = true := by decide +kernel
private theorem c44 : B 8412 5 = true := by decide +kernel
private theorem c45 : B 8444 5 = true := by decide +kernel
private theorem c46 : B 8476 5 = true := by decide +kernel
private theorem c47 : B 8508 5 = true := by decide +kernel
private theorem c48 : B 8540 5 = true := by decide +kernel
private theorem c49 : B 8572 5 = true := by decide +kernel
private theorem c50 : B 8604 5 = true := by decide +kernel
private theorem c51 : B 8636 5 = true := by decide +kernel
private theorem c52 : B 8668 5 = true := by decide +kernel
private theorem c53 : B 8700 5 = true := by decide +kernel
private theorem c54 : B 8732 5 = true := by decide +kernel
private theorem c55 : B 8764 5 = true := by decide +kernel
private theorem c56 : B 8796 5 = true := by decide +kernel
private theorem c57 : B 8828 4 = true := by decide +kernel
private theorem c58 : B 8844 1 = true := by decide +kernel
private theorem c59 : B 8846 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H2_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (joinSeg (seg c1) (seg c2))) (joinSeg (joinSeg (seg c3) (seg c4)) (joinSeg (seg c5) (seg c6)))) (joinSeg (joinSeg (joinSeg (seg c7) (seg c8)) (joinSeg (seg c9) (seg c10))) (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (seg c14))))) (joinSeg (joinSeg (joinSeg (seg c15) (joinSeg (seg c16) (seg c17))) (joinSeg (joinSeg (seg c18) (seg c19)) (joinSeg (seg c20) (seg c21)))) (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (seg c25))) (joinSeg (joinSeg (seg c26) (seg c27)) (joinSeg (seg c28) (seg c29)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))) (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (seg c36)))) (joinSeg (joinSeg (joinSeg (seg c37) (seg c38)) (joinSeg (seg c39) (seg c40))) (joinSeg (joinSeg (seg c41) (seg c42)) (joinSeg (seg c43) (seg c44))))) (joinSeg (joinSeg (joinSeg (seg c45) (joinSeg (seg c46) (seg c47))) (joinSeg (joinSeg (seg c48) (seg c49)) (joinSeg (seg c50) (seg c51)))) (joinSeg (joinSeg (joinSeg (seg c52) (seg c53)) (joinSeg (seg c54) (seg c55))) (joinSeg (joinSeg (seg c56) (seg c57)) (joinSeg (seg c58) (seg c59)))))))
