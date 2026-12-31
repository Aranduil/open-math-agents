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

private theorem c0 : B 6788462 14 = true := by decide +kernel
private theorem c1 : B 6804846 14 = true := by decide +kernel
private theorem c2 : B 6821230 14 = true := by decide +kernel
private theorem c3 : B 6837614 14 = true := by decide +kernel
private theorem c4 : B 6853998 14 = true := by decide +kernel
private theorem c5 : B 6870382 14 = true := by decide +kernel
private theorem c6 : B 6886766 14 = true := by decide +kernel
private theorem c7 : B 6903150 14 = true := by decide +kernel
private theorem c8 : B 6919534 14 = true := by decide +kernel
private theorem c9 : B 6935918 14 = true := by decide +kernel
private theorem c10 : B 6952302 14 = true := by decide +kernel
private theorem c11 : B 6968686 14 = true := by decide +kernel
private theorem c12 : B 6985070 14 = true := by decide +kernel
private theorem c13 : B 7001454 14 = true := by decide +kernel
private theorem c14 : B 7017838 14 = true := by decide +kernel
private theorem c15 : B 7034222 14 = true := by decide +kernel
private theorem c16 : B 7050606 14 = true := by decide +kernel
private theorem c17 : B 7066990 14 = true := by decide +kernel
private theorem c18 : B 7083374 14 = true := by decide +kernel
private theorem c19 : B 7099758 14 = true := by decide +kernel
private theorem c20 : B 7116142 14 = true := by decide +kernel
private theorem c21 : B 7132526 14 = true := by decide +kernel
private theorem c22 : B 7148910 14 = true := by decide +kernel
private theorem c23 : B 7165294 14 = true := by decide +kernel
private theorem c24 : B 7181678 14 = true := by decide +kernel
private theorem c25 : B 7198062 14 = true := by decide +kernel
private theorem c26 : B 7214446 14 = true := by decide +kernel
private theorem c27 : B 7230830 14 = true := by decide +kernel
private theorem c28 : B 7247214 14 = true := by decide +kernel
private theorem c29 : B 7263598 14 = true := by decide +kernel
private theorem c30 : B 7279982 14 = true := by decide +kernel
private theorem c31 : B 7296366 14 = true := by decide +kernel
private theorem c32 : B 7312750 14 = true := by decide +kernel
private theorem c33 : B 7329134 14 = true := by decide +kernel
private theorem c34 : B 7345518 14 = true := by decide +kernel
private theorem c35 : B 7361902 14 = true := by decide +kernel
private theorem c36 : B 7378286 14 = true := by decide +kernel
private theorem c37 : B 7394670 14 = true := by decide +kernel
private theorem c38 : B 7411054 14 = true := by decide +kernel
private theorem c39 : B 7427438 14 = true := by decide +kernel
private theorem c40 : B 7443822 14 = true := by decide +kernel
private theorem c41 : B 7460206 14 = true := by decide +kernel
private theorem c42 : B 7476590 14 = true := by decide +kernel
private theorem c43 : B 7492974 14 = true := by decide +kernel
private theorem c44 : B 7509358 14 = true := by decide +kernel
private theorem c45 : B 7525742 14 = true := by decide +kernel
private theorem c46 : B 7542126 14 = true := by decide +kernel
private theorem c47 : B 7558510 14 = true := by decide +kernel
private theorem c48 : B 7574894 14 = true := by decide +kernel
private theorem c49 : B 7591278 14 = true := by decide +kernel
private theorem c50 : B 7607662 14 = true := by decide +kernel
private theorem c51 : B 7624046 14 = true := by decide +kernel
private theorem c52 : B 7640430 14 = true := by decide +kernel
private theorem c53 : B 7656814 14 = true := by decide +kernel
private theorem c54 : B 7673198 14 = true := by decide +kernel
private theorem c55 : B 7689582 14 = true := by decide +kernel
private theorem c56 : B 7705966 14 = true := by decide +kernel
private theorem c57 : B 7722350 14 = true := by decide +kernel
private theorem c58 : B 7738734 10 = true := by decide +kernel
private theorem c59 : B 7739758 9 = true := by decide +kernel
private theorem c60 : B 7740270 6 = true := by decide +kernel
private theorem c61 : B 7740334 5 = true := by decide +kernel
private theorem c62 : B 7740366 4 = true := by decide +kernel
private theorem c63 : B 7740382 1 = true := by decide +kernel
private theorem c64 : B 7740384 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H2_R1_H2_R1.H4 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (seg c7)))) (joinSeg (joinSeg (joinSeg (seg c8) (seg c9)) (joinSeg (seg c10) (seg c11))) (joinSeg (joinSeg (seg c12) (seg c13)) (joinSeg (seg c14) (seg c15))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c16) (seg c17)) (joinSeg (seg c18) (seg c19))) (joinSeg (joinSeg (seg c20) (seg c21)) (joinSeg (seg c22) (seg c23)))) (joinSeg (joinSeg (joinSeg (seg c24) (seg c25)) (joinSeg (seg c26) (seg c27))) (joinSeg (joinSeg (seg c28) (seg c29)) (joinSeg (seg c30) (seg c31)))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c32) (seg c33)) (joinSeg (seg c34) (seg c35))) (joinSeg (joinSeg (seg c36) (seg c37)) (joinSeg (seg c38) (seg c39)))) (joinSeg (joinSeg (joinSeg (seg c40) (seg c41)) (joinSeg (seg c42) (seg c43))) (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (seg c47))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c48) (seg c49)) (joinSeg (seg c50) (seg c51))) (joinSeg (joinSeg (seg c52) (seg c53)) (joinSeg (seg c54) (seg c55)))) (joinSeg (joinSeg (joinSeg (seg c56) (seg c57)) (joinSeg (seg c58) (seg c59))) (joinSeg (joinSeg (seg c60) (seg c61)) (joinSeg (seg c62) (joinSeg (seg c63) (seg c64))))))))
