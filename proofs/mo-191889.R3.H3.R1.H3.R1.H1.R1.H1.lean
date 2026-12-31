import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H1_R1
import Mathlib

open private OMA.R_mo_191889_R3_H3_R1.compositeIndex
  OMA.R_mo_191889_R3_H3_R1.block
  OMA.R_mo_191889_R3_H3_R1.block_sound
  from OMAReductions.R_mo_191889_R3_H3_R1

private abbrev B := OMA.R_mo_191889_R3_H3_R1.block OMA.R_mo_191889_R3_H3_R1.compositeIndex
private abbrev R (l h : ℕ) := ∀ i : ℕ, l ≤ i → i < h → OMA.R_mo_191889_R3_H3_R1.compositeIndex i = true
private theorem seg {l n : ℕ} (h : B l n = true) : R l (l+2^n) :=
  fun _ lo hi => OMA.R_mo_191889_R3_H3_R1.block_sound h lo hi
private theorem joinSeg {l m h : ℕ} (a : R l m) (b : R m h) : R l h := by
  intro i il ih
  rcases lt_or_ge i m with e|e
  · exact a i il e
  · exact b i e ih

private theorem c0 : B 125000 12 = true := by decide +kernel
private theorem c1 : B 129096 12 = true := by decide +kernel
private theorem c2 : B 133192 12 = true := by decide +kernel
private theorem c3 : B 137288 12 = true := by decide +kernel
private theorem c4 : B 141384 12 = true := by decide +kernel
private theorem c5 : B 145480 12 = true := by decide +kernel
private theorem c6 : B 149576 12 = true := by decide +kernel
private theorem c7 : B 153672 12 = true := by decide +kernel
private theorem c8 : B 157768 12 = true := by decide +kernel
private theorem c9 : B 161864 12 = true := by decide +kernel
private theorem c10 : B 165960 12 = true := by decide +kernel
private theorem c11 : B 170056 12 = true := by decide +kernel
private theorem c12 : B 174152 12 = true := by decide +kernel
private theorem c13 : B 178248 12 = true := by decide +kernel
private theorem c14 : B 182344 12 = true := by decide +kernel
private theorem c15 : B 186440 12 = true := by decide +kernel
private theorem c16 : B 190536 12 = true := by decide +kernel
private theorem c17 : B 194632 12 = true := by decide +kernel
private theorem c18 : B 198728 12 = true := by decide +kernel
private theorem c19 : B 202824 12 = true := by decide +kernel
private theorem c20 : B 206920 12 = true := by decide +kernel
private theorem c21 : B 211016 12 = true := by decide +kernel
private theorem c22 : B 215112 12 = true := by decide +kernel
private theorem c23 : B 219208 12 = true := by decide +kernel
private theorem c24 : B 223304 12 = true := by decide +kernel
private theorem c25 : B 227400 12 = true := by decide +kernel
private theorem c26 : B 231496 12 = true := by decide +kernel
private theorem c27 : B 235592 12 = true := by decide +kernel
private theorem c28 : B 239688 12 = true := by decide +kernel
private theorem c29 : B 243784 12 = true := by decide +kernel
private theorem c30 : B 247880 12 = true := by decide +kernel
private theorem c31 : B 251976 12 = true := by decide +kernel
private theorem c32 : B 256072 12 = true := by decide +kernel
private theorem c33 : B 260168 12 = true := by decide +kernel
private theorem c34 : B 264264 12 = true := by decide +kernel
private theorem c35 : B 268360 12 = true := by decide +kernel
private theorem c36 : B 272456 12 = true := by decide +kernel
private theorem c37 : B 276552 12 = true := by decide +kernel
private theorem c38 : B 280648 12 = true := by decide +kernel
private theorem c39 : B 284744 12 = true := by decide +kernel
private theorem c40 : B 288840 12 = true := by decide +kernel
private theorem c41 : B 292936 12 = true := by decide +kernel
private theorem c42 : B 297032 12 = true := by decide +kernel
private theorem c43 : B 301128 12 = true := by decide +kernel
private theorem c44 : B 305224 12 = true := by decide +kernel
private theorem c45 : B 309320 12 = true := by decide +kernel
private theorem c46 : B 313416 12 = true := by decide +kernel
private theorem c47 : B 317512 12 = true := by decide +kernel
private theorem c48 : B 321608 12 = true := by decide +kernel
private theorem c49 : B 325704 12 = true := by decide +kernel
private theorem c50 : B 329800 12 = true := by decide +kernel
private theorem c51 : B 333896 12 = true := by decide +kernel
private theorem c52 : B 337992 12 = true := by decide +kernel
private theorem c53 : B 342088 12 = true := by decide +kernel
private theorem c54 : B 346184 12 = true := by decide +kernel
private theorem c55 : B 350280 12 = true := by decide +kernel
private theorem c56 : B 354376 12 = true := by decide +kernel
private theorem c57 : B 358472 12 = true := by decide +kernel
private theorem c58 : B 362568 12 = true := by decide +kernel
private theorem c59 : B 366664 12 = true := by decide +kernel
private theorem c60 : B 370760 12 = true := by decide +kernel
private theorem c61 : B 374856 12 = true := by decide +kernel
private theorem c62 : B 378952 12 = true := by decide +kernel
private theorem c63 : B 383048 12 = true := by decide +kernel
private theorem c64 : B 387144 12 = true := by decide +kernel
private theorem c65 : B 391240 12 = true := by decide +kernel
private theorem c66 : B 395336 12 = true := by decide +kernel
private theorem c67 : B 399432 12 = true := by decide +kernel
private theorem c68 : B 403528 12 = true := by decide +kernel
private theorem c69 : B 407624 12 = true := by decide +kernel
private theorem c70 : B 411720 12 = true := by decide +kernel
private theorem c71 : B 415816 12 = true := by decide +kernel
private theorem c72 : B 419912 12 = true := by decide +kernel
private theorem c73 : B 424008 12 = true := by decide +kernel
private theorem c74 : B 428104 12 = true := by decide +kernel
private theorem c75 : B 432200 12 = true := by decide +kernel
private theorem c76 : B 436296 12 = true := by decide +kernel
private theorem c77 : B 440392 12 = true := by decide +kernel
private theorem c78 : B 444488 12 = true := by decide +kernel
private theorem c79 : B 448584 12 = true := by decide +kernel
private theorem c80 : B 452680 12 = true := by decide +kernel
private theorem c81 : B 456776 11 = true := by decide +kernel
private theorem c82 : B 458824 9 = true := by decide +kernel
private theorem c83 : B 459336 6 = true := by decide +kernel
private theorem c84 : B 459400 5 = true := by decide +kernel
private theorem c85 : B 459432 4 = true := by decide +kernel
private theorem c86 : B 459448 3 = true := by decide +kernel
private theorem c87 : B 459456 1 = true := by decide +kernel
private theorem c88 : B 459458 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H1_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))) (joinSeg (seg c80) (joinSeg (seg c81) (seg c82)))) (joinSeg (joinSeg (seg c83) (joinSeg (seg c84) (seg c85))) (joinSeg (seg c86) (joinSeg (seg c87) (seg c88))))))))
