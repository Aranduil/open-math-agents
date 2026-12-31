import OMAReductions.R_mo_191889_R3_H3_R1_H2_R1_H1_R1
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

private theorem c0 : B 125000 14 = true := by decide +kernel
private theorem c1 : B 141384 14 = true := by decide +kernel
private theorem c2 : B 157768 14 = true := by decide +kernel
private theorem c3 : B 174152 14 = true := by decide +kernel
private theorem c4 : B 190536 14 = true := by decide +kernel
private theorem c5 : B 206920 14 = true := by decide +kernel
private theorem c6 : B 223304 14 = true := by decide +kernel
private theorem c7 : B 239688 14 = true := by decide +kernel
private theorem c8 : B 256072 14 = true := by decide +kernel
private theorem c9 : B 272456 14 = true := by decide +kernel
private theorem c10 : B 288840 14 = true := by decide +kernel
private theorem c11 : B 305224 14 = true := by decide +kernel
private theorem c12 : B 321608 14 = true := by decide +kernel
private theorem c13 : B 337992 14 = true := by decide +kernel
private theorem c14 : B 354376 14 = true := by decide +kernel
private theorem c15 : B 370760 14 = true := by decide +kernel
private theorem c16 : B 387144 14 = true := by decide +kernel
private theorem c17 : B 403528 14 = true := by decide +kernel
private theorem c18 : B 419912 14 = true := by decide +kernel
private theorem c19 : B 436296 14 = true := by decide +kernel
private theorem c20 : B 452680 14 = true := by decide +kernel
private theorem c21 : B 469064 14 = true := by decide +kernel
private theorem c22 : B 485448 14 = true := by decide +kernel
private theorem c23 : B 501832 14 = true := by decide +kernel
private theorem c24 : B 518216 14 = true := by decide +kernel
private theorem c25 : B 534600 14 = true := by decide +kernel
private theorem c26 : B 550984 14 = true := by decide +kernel
private theorem c27 : B 567368 14 = true := by decide +kernel
private theorem c28 : B 583752 14 = true := by decide +kernel
private theorem c29 : B 600136 14 = true := by decide +kernel
private theorem c30 : B 616520 14 = true := by decide +kernel
private theorem c31 : B 632904 14 = true := by decide +kernel
private theorem c32 : B 649288 14 = true := by decide +kernel
private theorem c33 : B 665672 14 = true := by decide +kernel
private theorem c34 : B 682056 14 = true := by decide +kernel
private theorem c35 : B 698440 14 = true := by decide +kernel
private theorem c36 : B 714824 14 = true := by decide +kernel
private theorem c37 : B 731208 14 = true := by decide +kernel
private theorem c38 : B 747592 14 = true := by decide +kernel
private theorem c39 : B 763976 14 = true := by decide +kernel
private theorem c40 : B 780360 14 = true := by decide +kernel
private theorem c41 : B 796744 14 = true := by decide +kernel
private theorem c42 : B 813128 14 = true := by decide +kernel
private theorem c43 : B 829512 14 = true := by decide +kernel
private theorem c44 : B 845896 14 = true := by decide +kernel
private theorem c45 : B 862280 14 = true := by decide +kernel
private theorem c46 : B 878664 14 = true := by decide +kernel
private theorem c47 : B 895048 14 = true := by decide +kernel
private theorem c48 : B 911432 14 = true := by decide +kernel
private theorem c49 : B 927816 14 = true := by decide +kernel
private theorem c50 : B 944200 14 = true := by decide +kernel
private theorem c51 : B 960584 14 = true := by decide +kernel
private theorem c52 : B 976968 14 = true := by decide +kernel
private theorem c53 : B 993352 14 = true := by decide +kernel
private theorem c54 : B 1009736 14 = true := by decide +kernel
private theorem c55 : B 1026120 14 = true := by decide +kernel
private theorem c56 : B 1042504 14 = true := by decide +kernel
private theorem c57 : B 1058888 14 = true := by decide +kernel
private theorem c58 : B 1075272 10 = true := by decide +kernel
private theorem c59 : B 1076296 9 = true := by decide +kernel
private theorem c60 : B 1076808 6 = true := by decide +kernel
private theorem c61 : B 1076872 5 = true := by decide +kernel
private theorem c62 : B 1076904 4 = true := by decide +kernel
private theorem c63 : B 1076920 1 = true := by decide +kernel
private theorem c64 : B 1076922 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H2_R1_H1_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (seg c7)))) (joinSeg (joinSeg (joinSeg (seg c8) (seg c9)) (joinSeg (seg c10) (seg c11))) (joinSeg (joinSeg (seg c12) (seg c13)) (joinSeg (seg c14) (seg c15))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c16) (seg c17)) (joinSeg (seg c18) (seg c19))) (joinSeg (joinSeg (seg c20) (seg c21)) (joinSeg (seg c22) (seg c23)))) (joinSeg (joinSeg (joinSeg (seg c24) (seg c25)) (joinSeg (seg c26) (seg c27))) (joinSeg (joinSeg (seg c28) (seg c29)) (joinSeg (seg c30) (seg c31)))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c32) (seg c33)) (joinSeg (seg c34) (seg c35))) (joinSeg (joinSeg (seg c36) (seg c37)) (joinSeg (seg c38) (seg c39)))) (joinSeg (joinSeg (joinSeg (seg c40) (seg c41)) (joinSeg (seg c42) (seg c43))) (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (seg c47))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c48) (seg c49)) (joinSeg (seg c50) (seg c51))) (joinSeg (joinSeg (seg c52) (seg c53)) (joinSeg (seg c54) (seg c55)))) (joinSeg (joinSeg (joinSeg (seg c56) (seg c57)) (joinSeg (seg c58) (seg c59))) (joinSeg (joinSeg (seg c60) (seg c61)) (joinSeg (seg c62) (joinSeg (seg c63) (seg c64))))))))
