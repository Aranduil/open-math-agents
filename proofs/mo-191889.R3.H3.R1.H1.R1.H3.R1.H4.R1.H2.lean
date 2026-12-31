import OMAReductions.R_mo_191889_R3_H3_R1_H1_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @vavo

-- Adapted from proofs/mo-191889.R3.H3.R1.H1.R1.H1.R1.H1.lean.

open private OMA.R_mo_191889_R3_H3_R1.boxIndex
  OMA.R_mo_191889_R3_H3_R1.block
  OMA.R_mo_191889_R3_H3_R1.block_sound
  from OMAReductions.R_mo_191889_R3_H3_R1

private abbrev B := OMA.R_mo_191889_R3_H3_R1.block OMA.R_mo_191889_R3_H3_R1.boxIndex
private abbrev R (l h : ℕ) := ∀ i : ℕ, l ≤ i → i < h → OMA.R_mo_191889_R3_H3_R1.boxIndex i = true
private theorem seg {l n : ℕ} (h : B l n = true) : R l (l+2^n) :=
  fun _ lo hi => OMA.R_mo_191889_R3_H3_R1.block_sound h lo hi
private theorem joinSeg {l m h : ℕ} (a : R l m) (b : R m h) : R l h := by
  intro i il ih
  rcases lt_or_ge i m with e|e
  · exact a i il e
  · exact b i e ih

private theorem c0 : B 11647 6 = true := by decide +kernel
private theorem c1 : B 11711 6 = true := by decide +kernel
private theorem c2 : B 11775 6 = true := by decide +kernel
private theorem c3 : B 11839 6 = true := by decide +kernel
private theorem c4 : B 11903 6 = true := by decide +kernel
private theorem c5 : B 11967 6 = true := by decide +kernel
private theorem c6 : B 12031 6 = true := by decide +kernel
private theorem c7 : B 12095 6 = true := by decide +kernel
private theorem c8 : B 12159 6 = true := by decide +kernel
private theorem c9 : B 12223 6 = true := by decide +kernel
private theorem c10 : B 12287 6 = true := by decide +kernel
private theorem c11 : B 12351 6 = true := by decide +kernel
private theorem c12 : B 12415 6 = true := by decide +kernel
private theorem c13 : B 12479 6 = true := by decide +kernel
private theorem c14 : B 12543 6 = true := by decide +kernel
private theorem c15 : B 12607 6 = true := by decide +kernel
private theorem c16 : B 12671 6 = true := by decide +kernel
private theorem c17 : B 12735 6 = true := by decide +kernel
private theorem c18 : B 12799 6 = true := by decide +kernel
private theorem c19 : B 12863 6 = true := by decide +kernel
private theorem c20 : B 12927 6 = true := by decide +kernel
private theorem c21 : B 12991 6 = true := by decide +kernel
private theorem c22 : B 13055 6 = true := by decide +kernel
private theorem c23 : B 13119 6 = true := by decide +kernel
private theorem c24 : B 13183 6 = true := by decide +kernel
private theorem c25 : B 13247 6 = true := by decide +kernel
private theorem c26 : B 13311 6 = true := by decide +kernel
private theorem c27 : B 13375 6 = true := by decide +kernel
private theorem c28 : B 13439 6 = true := by decide +kernel
private theorem c29 : B 13503 6 = true := by decide +kernel
private theorem c30 : B 13567 6 = true := by decide +kernel
private theorem c31 : B 13631 6 = true := by decide +kernel
private theorem c32 : B 13695 6 = true := by decide +kernel
private theorem c33 : B 13759 6 = true := by decide +kernel
private theorem c34 : B 13823 6 = true := by decide +kernel
private theorem c35 : B 13887 6 = true := by decide +kernel
private theorem c36 : B 13951 6 = true := by decide +kernel
private theorem c37 : B 14015 6 = true := by decide +kernel
private theorem c38 : B 14079 6 = true := by decide +kernel
private theorem c39 : B 14143 6 = true := by decide +kernel
private theorem c40 : B 14207 6 = true := by decide +kernel
private theorem c41 : B 14271 6 = true := by decide +kernel
private theorem c42 : B 14335 6 = true := by decide +kernel
private theorem c43 : B 14399 6 = true := by decide +kernel
private theorem c44 : B 14463 6 = true := by decide +kernel
private theorem c45 : B 14527 6 = true := by decide +kernel
private theorem c46 : B 14591 6 = true := by decide +kernel
private theorem c47 : B 14655 6 = true := by decide +kernel
private theorem c48 : B 14719 6 = true := by decide +kernel
private theorem c49 : B 14783 6 = true := by decide +kernel
private theorem c50 : B 14847 6 = true := by decide +kernel
private theorem c51 : B 14911 5 = true := by decide +kernel
private theorem c52 : B 14943 4 = true := by decide +kernel
private theorem c53 : B 14959 3 = true := by decide +kernel
private theorem c54 : B 14967 2 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H1_R1_H3_R1_H4_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (joinSeg (seg c1) (seg c2))) (joinSeg (seg c3) (joinSeg (seg c4) (seg c5)))) (joinSeg (joinSeg (seg c6) (joinSeg (seg c7) (seg c8))) (joinSeg (joinSeg (seg c9) (seg c10)) (joinSeg (seg c11) (seg c12))))) (joinSeg (joinSeg (joinSeg (seg c13) (joinSeg (seg c14) (seg c15))) (joinSeg (joinSeg (seg c16) (seg c17)) (joinSeg (seg c18) (seg c19)))) (joinSeg (joinSeg (seg c20) (joinSeg (seg c21) (seg c22))) (joinSeg (joinSeg (seg c23) (seg c24)) (joinSeg (seg c25) (seg c26)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (joinSeg (seg c30) (seg c31)) (joinSeg (seg c32) (seg c33)))) (joinSeg (joinSeg (seg c34) (joinSeg (seg c35) (seg c36))) (joinSeg (joinSeg (seg c37) (seg c38)) (joinSeg (seg c39) (seg c40))))) (joinSeg (joinSeg (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))) (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (seg c47)))) (joinSeg (joinSeg (seg c48) (joinSeg (seg c49) (seg c50))) (joinSeg (joinSeg (seg c51) (seg c52)) (joinSeg (seg c53) (seg c54)))))))
