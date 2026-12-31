import OMAReductions.R_mo_191889_R3_H4_R1_H2_R1_H2_R1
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

private theorem c0 : B 3723 5 = true := by decide +kernel
private theorem c1 : B 3755 5 = true := by decide +kernel
private theorem c2 : B 3787 5 = true := by decide +kernel
private theorem c3 : B 3819 5 = true := by decide +kernel
private theorem c4 : B 3851 5 = true := by decide +kernel
private theorem c5 : B 3883 5 = true := by decide +kernel
private theorem c6 : B 3915 5 = true := by decide +kernel
private theorem c7 : B 3947 5 = true := by decide +kernel
private theorem c8 : B 3979 5 = true := by decide +kernel
private theorem c9 : B 4011 5 = true := by decide +kernel
private theorem c10 : B 4043 5 = true := by decide +kernel
private theorem c11 : B 4075 5 = true := by decide +kernel
private theorem c12 : B 4107 5 = true := by decide +kernel
private theorem c13 : B 4139 5 = true := by decide +kernel
private theorem c14 : B 4171 5 = true := by decide +kernel
private theorem c15 : B 4203 5 = true := by decide +kernel
private theorem c16 : B 4235 5 = true := by decide +kernel
private theorem c17 : B 4267 5 = true := by decide +kernel
private theorem c18 : B 4299 5 = true := by decide +kernel
private theorem c19 : B 4331 5 = true := by decide +kernel
private theorem c20 : B 4363 5 = true := by decide +kernel
private theorem c21 : B 4395 5 = true := by decide +kernel
private theorem c22 : B 4427 5 = true := by decide +kernel
private theorem c23 : B 4459 5 = true := by decide +kernel
private theorem c24 : B 4491 5 = true := by decide +kernel
private theorem c25 : B 4523 5 = true := by decide +kernel
private theorem c26 : B 4555 5 = true := by decide +kernel
private theorem c27 : B 4587 5 = true := by decide +kernel
private theorem c28 : B 4619 5 = true := by decide +kernel
private theorem c29 : B 4651 5 = true := by decide +kernel
private theorem c30 : B 4683 5 = true := by decide +kernel
private theorem c31 : B 4715 5 = true := by decide +kernel
private theorem c32 : B 4747 5 = true := by decide +kernel
private theorem c33 : B 4779 5 = true := by decide +kernel
private theorem c34 : B 4811 5 = true := by decide +kernel
private theorem c35 : B 4843 5 = true := by decide +kernel
private theorem c36 : B 4875 5 = true := by decide +kernel
private theorem c37 : B 4907 5 = true := by decide +kernel
private theorem c38 : B 4939 5 = true := by decide +kernel
private theorem c39 : B 4971 5 = true := by decide +kernel
private theorem c40 : B 5003 5 = true := by decide +kernel
private theorem c41 : B 5035 5 = true := by decide +kernel
private theorem c42 : B 5067 5 = true := by decide +kernel
private theorem c43 : B 5099 5 = true := by decide +kernel
private theorem c44 : B 5131 5 = true := by decide +kernel
private theorem c45 : B 5163 5 = true := by decide +kernel
private theorem c46 : B 5195 5 = true := by decide +kernel
private theorem c47 : B 5227 5 = true := by decide +kernel
private theorem c48 : B 5259 5 = true := by decide +kernel
private theorem c49 : B 5291 5 = true := by decide +kernel
private theorem c50 : B 5323 3 = true := by decide +kernel
private theorem c51 : B 5331 2 = true := by decide +kernel
private theorem c52 : B 5335 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H2_R1_H2_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (joinSeg (seg c1) (seg c2))) (joinSeg (seg c3) (joinSeg (seg c4) (seg c5)))) (joinSeg (joinSeg (seg c6) (joinSeg (seg c7) (seg c8))) (joinSeg (joinSeg (seg c9) (seg c10)) (joinSeg (seg c11) (seg c12))))) (joinSeg (joinSeg (joinSeg (seg c13) (joinSeg (seg c14) (seg c15))) (joinSeg (seg c16) (joinSeg (seg c17) (seg c18)))) (joinSeg (joinSeg (seg c19) (joinSeg (seg c20) (seg c21))) (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (seg c25)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c26) (joinSeg (seg c27) (seg c28))) (joinSeg (seg c29) (joinSeg (seg c30) (seg c31)))) (joinSeg (joinSeg (seg c32) (joinSeg (seg c33) (seg c34))) (joinSeg (joinSeg (seg c35) (seg c36)) (joinSeg (seg c37) (seg c38))))) (joinSeg (joinSeg (joinSeg (seg c39) (joinSeg (seg c40) (seg c41))) (joinSeg (joinSeg (seg c42) (seg c43)) (joinSeg (seg c44) (seg c45)))) (joinSeg (joinSeg (seg c46) (joinSeg (seg c47) (seg c48))) (joinSeg (joinSeg (seg c49) (seg c50)) (joinSeg (seg c51) (seg c52)))))))
