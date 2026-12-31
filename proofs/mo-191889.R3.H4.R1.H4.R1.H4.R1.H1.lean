import OMAReductions.R_mo_191889_R3_H4_R1_H4_R1_H4_R1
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

private theorem c0 : B 56587 6 = true := by decide +kernel
private theorem c1 : B 56651 6 = true := by decide +kernel
private theorem c2 : B 56715 6 = true := by decide +kernel
private theorem c3 : B 56779 6 = true := by decide +kernel
private theorem c4 : B 56843 6 = true := by decide +kernel
private theorem c5 : B 56907 6 = true := by decide +kernel
private theorem c6 : B 56971 6 = true := by decide +kernel
private theorem c7 : B 57035 6 = true := by decide +kernel
private theorem c8 : B 57099 6 = true := by decide +kernel
private theorem c9 : B 57163 6 = true := by decide +kernel
private theorem c10 : B 57227 6 = true := by decide +kernel
private theorem c11 : B 57291 6 = true := by decide +kernel
private theorem c12 : B 57355 6 = true := by decide +kernel
private theorem c13 : B 57419 6 = true := by decide +kernel
private theorem c14 : B 57483 6 = true := by decide +kernel
private theorem c15 : B 57547 6 = true := by decide +kernel
private theorem c16 : B 57611 6 = true := by decide +kernel
private theorem c17 : B 57675 6 = true := by decide +kernel
private theorem c18 : B 57739 6 = true := by decide +kernel
private theorem c19 : B 57803 6 = true := by decide +kernel
private theorem c20 : B 57867 6 = true := by decide +kernel
private theorem c21 : B 57931 6 = true := by decide +kernel
private theorem c22 : B 57995 6 = true := by decide +kernel
private theorem c23 : B 58059 6 = true := by decide +kernel
private theorem c24 : B 58123 6 = true := by decide +kernel
private theorem c25 : B 58187 6 = true := by decide +kernel
private theorem c26 : B 58251 6 = true := by decide +kernel
private theorem c27 : B 58315 6 = true := by decide +kernel
private theorem c28 : B 58379 6 = true := by decide +kernel
private theorem c29 : B 58443 6 = true := by decide +kernel
private theorem c30 : B 58507 6 = true := by decide +kernel
private theorem c31 : B 58571 6 = true := by decide +kernel
private theorem c32 : B 58635 6 = true := by decide +kernel
private theorem c33 : B 58699 6 = true := by decide +kernel
private theorem c34 : B 58763 6 = true := by decide +kernel
private theorem c35 : B 58827 6 = true := by decide +kernel
private theorem c36 : B 58891 6 = true := by decide +kernel
private theorem c37 : B 58955 6 = true := by decide +kernel
private theorem c38 : B 59019 6 = true := by decide +kernel
private theorem c39 : B 59083 6 = true := by decide +kernel
private theorem c40 : B 59147 6 = true := by decide +kernel
private theorem c41 : B 59211 6 = true := by decide +kernel
private theorem c42 : B 59275 6 = true := by decide +kernel
private theorem c43 : B 59339 6 = true := by decide +kernel
private theorem c44 : B 59403 6 = true := by decide +kernel
private theorem c45 : B 59467 6 = true := by decide +kernel
private theorem c46 : B 59531 6 = true := by decide +kernel
private theorem c47 : B 59595 6 = true := by decide +kernel
private theorem c48 : B 59659 6 = true := by decide +kernel
private theorem c49 : B 59723 6 = true := by decide +kernel
private theorem c50 : B 59787 6 = true := by decide +kernel
private theorem c51 : B 59851 6 = true := by decide +kernel
private theorem c52 : B 59915 6 = true := by decide +kernel
private theorem c53 : B 59979 6 = true := by decide +kernel
private theorem c54 : B 60043 6 = true := by decide +kernel
private theorem c55 : B 60107 6 = true := by decide +kernel
private theorem c56 : B 60171 6 = true := by decide +kernel
private theorem c57 : B 60235 6 = true := by decide +kernel
private theorem c58 : B 60299 4 = true := by decide +kernel
private theorem c59 : B 60315 3 = true := by decide +kernel
private theorem c60 : B 60323 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H4_R1_H4_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (joinSeg (seg c1) (seg c2))) (joinSeg (joinSeg (seg c3) (seg c4)) (joinSeg (seg c5) (seg c6)))) (joinSeg (joinSeg (joinSeg (seg c7) (seg c8)) (joinSeg (seg c9) (seg c10))) (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (seg c14))))) (joinSeg (joinSeg (joinSeg (seg c15) (joinSeg (seg c16) (seg c17))) (joinSeg (joinSeg (seg c18) (seg c19)) (joinSeg (seg c20) (seg c21)))) (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (seg c25))) (joinSeg (joinSeg (seg c26) (seg c27)) (joinSeg (seg c28) (seg c29)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))) (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (seg c36)))) (joinSeg (joinSeg (joinSeg (seg c37) (seg c38)) (joinSeg (seg c39) (seg c40))) (joinSeg (joinSeg (seg c41) (seg c42)) (joinSeg (seg c43) (seg c44))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c45) (seg c46)) (joinSeg (seg c47) (seg c48))) (joinSeg (joinSeg (seg c49) (seg c50)) (joinSeg (seg c51) (seg c52)))) (joinSeg (joinSeg (joinSeg (seg c53) (seg c54)) (joinSeg (seg c55) (seg c56))) (joinSeg (joinSeg (seg c57) (seg c58)) (joinSeg (seg c59) (seg c60)))))))
