import OMAReductions.R_mo_191889_R3_H3_R1_H1_R1_H2_R1
import Mathlib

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

private theorem c0 : B 3283 4 = true := by decide +kernel
private theorem c1 : B 3299 4 = true := by decide +kernel
private theorem c2 : B 3315 4 = true := by decide +kernel
private theorem c3 : B 3331 4 = true := by decide +kernel
private theorem c4 : B 3347 4 = true := by decide +kernel
private theorem c5 : B 3363 4 = true := by decide +kernel
private theorem c6 : B 3379 4 = true := by decide +kernel
private theorem c7 : B 3395 4 = true := by decide +kernel
private theorem c8 : B 3411 4 = true := by decide +kernel
private theorem c9 : B 3427 4 = true := by decide +kernel
private theorem c10 : B 3443 4 = true := by decide +kernel
private theorem c11 : B 3459 4 = true := by decide +kernel
private theorem c12 : B 3475 4 = true := by decide +kernel
private theorem c13 : B 3491 4 = true := by decide +kernel
private theorem c14 : B 3507 4 = true := by decide +kernel
private theorem c15 : B 3523 4 = true := by decide +kernel
private theorem c16 : B 3539 4 = true := by decide +kernel
private theorem c17 : B 3555 4 = true := by decide +kernel
private theorem c18 : B 3571 4 = true := by decide +kernel
private theorem c19 : B 3587 4 = true := by decide +kernel
private theorem c20 : B 3603 4 = true := by decide +kernel
private theorem c21 : B 3619 4 = true := by decide +kernel
private theorem c22 : B 3635 4 = true := by decide +kernel
private theorem c23 : B 3651 4 = true := by decide +kernel
private theorem c24 : B 3667 4 = true := by decide +kernel
private theorem c25 : B 3683 4 = true := by decide +kernel
private theorem c26 : B 3699 4 = true := by decide +kernel
private theorem c27 : B 3715 4 = true := by decide +kernel
private theorem c28 : B 3731 4 = true := by decide +kernel
private theorem c29 : B 3747 4 = true := by decide +kernel
private theorem c30 : B 3763 4 = true := by decide +kernel
private theorem c31 : B 3779 4 = true := by decide +kernel
private theorem c32 : B 3795 4 = true := by decide +kernel
private theorem c33 : B 3811 4 = true := by decide +kernel
private theorem c34 : B 3827 4 = true := by decide +kernel
private theorem c35 : B 3843 4 = true := by decide +kernel
private theorem c36 : B 3859 4 = true := by decide +kernel
private theorem c37 : B 3875 4 = true := by decide +kernel
private theorem c38 : B 3891 4 = true := by decide +kernel
private theorem c39 : B 3907 4 = true := by decide +kernel
private theorem c40 : B 3923 2 = true := by decide +kernel
private theorem c41 : B 3927 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H1_R1_H2_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (seg c6)) (joinSeg (seg c7) (joinSeg (seg c8) (seg c9))))) (joinSeg (joinSeg (joinSeg (seg c10) (seg c11)) (joinSeg (seg c12) (joinSeg (seg c13) (seg c14)))) (joinSeg (joinSeg (seg c15) (joinSeg (seg c16) (seg c17))) (joinSeg (seg c18) (joinSeg (seg c19) (seg c20)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c21) (seg c22)) (joinSeg (seg c23) (joinSeg (seg c24) (seg c25)))) (joinSeg (joinSeg (seg c26) (seg c27)) (joinSeg (seg c28) (joinSeg (seg c29) (seg c30))))) (joinSeg (joinSeg (joinSeg (seg c31) (seg c32)) (joinSeg (seg c33) (joinSeg (seg c34) (seg c35)))) (joinSeg (joinSeg (seg c36) (joinSeg (seg c37) (seg c38))) (joinSeg (seg c39) (joinSeg (seg c40) (seg c41)))))))
