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

private theorem c0 : B 14971 6 = true := by decide +kernel
private theorem c1 : B 15035 6 = true := by decide +kernel
private theorem c2 : B 15099 6 = true := by decide +kernel
private theorem c3 : B 15163 6 = true := by decide +kernel
private theorem c4 : B 15227 6 = true := by decide +kernel
private theorem c5 : B 15291 6 = true := by decide +kernel
private theorem c6 : B 15355 6 = true := by decide +kernel
private theorem c7 : B 15419 6 = true := by decide +kernel
private theorem c8 : B 15483 6 = true := by decide +kernel
private theorem c9 : B 15547 6 = true := by decide +kernel
private theorem c10 : B 15611 6 = true := by decide +kernel
private theorem c11 : B 15675 6 = true := by decide +kernel
private theorem c12 : B 15739 6 = true := by decide +kernel
private theorem c13 : B 15803 6 = true := by decide +kernel
private theorem c14 : B 15867 6 = true := by decide +kernel
private theorem c15 : B 15931 6 = true := by decide +kernel
private theorem c16 : B 15995 6 = true := by decide +kernel
private theorem c17 : B 16059 6 = true := by decide +kernel
private theorem c18 : B 16123 6 = true := by decide +kernel
private theorem c19 : B 16187 6 = true := by decide +kernel
private theorem c20 : B 16251 6 = true := by decide +kernel
private theorem c21 : B 16315 6 = true := by decide +kernel
private theorem c22 : B 16379 6 = true := by decide +kernel
private theorem c23 : B 16443 6 = true := by decide +kernel
private theorem c24 : B 16507 6 = true := by decide +kernel
private theorem c25 : B 16571 6 = true := by decide +kernel
private theorem c26 : B 16635 6 = true := by decide +kernel
private theorem c27 : B 16699 6 = true := by decide +kernel
private theorem c28 : B 16763 6 = true := by decide +kernel
private theorem c29 : B 16827 6 = true := by decide +kernel
private theorem c30 : B 16891 6 = true := by decide +kernel
private theorem c31 : B 16955 6 = true := by decide +kernel
private theorem c32 : B 17019 6 = true := by decide +kernel
private theorem c33 : B 17083 6 = true := by decide +kernel
private theorem c34 : B 17147 6 = true := by decide +kernel
private theorem c35 : B 17211 6 = true := by decide +kernel
private theorem c36 : B 17275 6 = true := by decide +kernel
private theorem c37 : B 17339 6 = true := by decide +kernel
private theorem c38 : B 17403 6 = true := by decide +kernel
private theorem c39 : B 17467 6 = true := by decide +kernel
private theorem c40 : B 17531 6 = true := by decide +kernel
private theorem c41 : B 17595 6 = true := by decide +kernel
private theorem c42 : B 17659 6 = true := by decide +kernel
private theorem c43 : B 17723 6 = true := by decide +kernel
private theorem c44 : B 17787 6 = true := by decide +kernel
private theorem c45 : B 17851 6 = true := by decide +kernel
private theorem c46 : B 17915 6 = true := by decide +kernel
private theorem c47 : B 17979 6 = true := by decide +kernel
private theorem c48 : B 18043 6 = true := by decide +kernel
private theorem c49 : B 18107 6 = true := by decide +kernel
private theorem c50 : B 18171 6 = true := by decide +kernel
private theorem c51 : B 18235 6 = true := by decide +kernel
private theorem c52 : B 18299 6 = true := by decide +kernel
private theorem c53 : B 18363 6 = true := by decide +kernel
private theorem c54 : B 18427 6 = true := by decide +kernel
private theorem c55 : B 18491 6 = true := by decide +kernel
private theorem c56 : B 18555 6 = true := by decide +kernel
private theorem c57 : B 18619 6 = true := by decide +kernel
private theorem c58 : B 18683 6 = true := by decide +kernel
private theorem c59 : B 18747 6 = true := by decide +kernel
private theorem c60 : B 18811 6 = true := by decide +kernel
private theorem c61 : B 18875 6 = true := by decide +kernel
private theorem c62 : B 18939 6 = true := by decide +kernel
private theorem c63 : B 19003 6 = true := by decide +kernel
private theorem c64 : B 19067 6 = true := by decide +kernel
private theorem c65 : B 19131 6 = true := by decide +kernel
private theorem c66 : B 19195 6 = true := by decide +kernel
private theorem c67 : B 19259 6 = true := by decide +kernel
private theorem c68 : B 19323 6 = true := by decide +kernel
private theorem c69 : B 19387 6 = true := by decide +kernel
private theorem c70 : B 19451 6 = true := by decide +kernel
private theorem c71 : B 19515 6 = true := by decide +kernel
private theorem c72 : B 19579 6 = true := by decide +kernel
private theorem c73 : B 19643 6 = true := by decide +kernel
private theorem c74 : B 19707 6 = true := by decide +kernel
private theorem c75 : B 19771 6 = true := by decide +kernel
private theorem c76 : B 19835 5 = true := by decide +kernel
private theorem c77 : B 19867 4 = true := by decide +kernel
private theorem c78 : B 19883 1 = true := by decide +kernel
private theorem c79 : B 19885 0 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H1_R1_H3_R1_H4_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (seg c6)) (joinSeg (seg c7) (joinSeg (seg c8) (seg c9))))) (joinSeg (joinSeg (joinSeg (seg c10) (seg c11)) (joinSeg (seg c12) (joinSeg (seg c13) (seg c14)))) (joinSeg (joinSeg (seg c15) (seg c16)) (joinSeg (seg c17) (joinSeg (seg c18) (seg c19)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c20) (seg c21)) (joinSeg (seg c22) (joinSeg (seg c23) (seg c24)))) (joinSeg (joinSeg (seg c25) (seg c26)) (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))))) (joinSeg (joinSeg (joinSeg (seg c30) (seg c31)) (joinSeg (seg c32) (joinSeg (seg c33) (seg c34)))) (joinSeg (joinSeg (seg c35) (seg c36)) (joinSeg (seg c37) (joinSeg (seg c38) (seg c39))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c40) (seg c41)) (joinSeg (seg c42) (joinSeg (seg c43) (seg c44)))) (joinSeg (joinSeg (seg c45) (seg c46)) (joinSeg (seg c47) (joinSeg (seg c48) (seg c49))))) (joinSeg (joinSeg (joinSeg (seg c50) (seg c51)) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54)))) (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c60) (seg c61)) (joinSeg (seg c62) (joinSeg (seg c63) (seg c64)))) (joinSeg (joinSeg (seg c65) (seg c66)) (joinSeg (seg c67) (joinSeg (seg c68) (seg c69))))) (joinSeg (joinSeg (joinSeg (seg c70) (seg c71)) (joinSeg (seg c72) (joinSeg (seg c73) (seg c74)))) (joinSeg (joinSeg (seg c75) (seg c76)) (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))))))))
