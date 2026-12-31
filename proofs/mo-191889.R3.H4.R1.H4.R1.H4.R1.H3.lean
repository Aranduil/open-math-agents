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

private theorem c0 : B 64488 6 = true := by decide +kernel
private theorem c1 : B 64552 6 = true := by decide +kernel
private theorem c2 : B 64616 6 = true := by decide +kernel
private theorem c3 : B 64680 6 = true := by decide +kernel
private theorem c4 : B 64744 6 = true := by decide +kernel
private theorem c5 : B 64808 6 = true := by decide +kernel
private theorem c6 : B 64872 6 = true := by decide +kernel
private theorem c7 : B 64936 6 = true := by decide +kernel
private theorem c8 : B 65000 6 = true := by decide +kernel
private theorem c9 : B 65064 6 = true := by decide +kernel
private theorem c10 : B 65128 6 = true := by decide +kernel
private theorem c11 : B 65192 6 = true := by decide +kernel
private theorem c12 : B 65256 6 = true := by decide +kernel
private theorem c13 : B 65320 6 = true := by decide +kernel
private theorem c14 : B 65384 6 = true := by decide +kernel
private theorem c15 : B 65448 6 = true := by decide +kernel
private theorem c16 : B 65512 6 = true := by decide +kernel
private theorem c17 : B 65576 6 = true := by decide +kernel
private theorem c18 : B 65640 6 = true := by decide +kernel
private theorem c19 : B 65704 6 = true := by decide +kernel
private theorem c20 : B 65768 6 = true := by decide +kernel
private theorem c21 : B 65832 6 = true := by decide +kernel
private theorem c22 : B 65896 6 = true := by decide +kernel
private theorem c23 : B 65960 6 = true := by decide +kernel
private theorem c24 : B 66024 6 = true := by decide +kernel
private theorem c25 : B 66088 6 = true := by decide +kernel
private theorem c26 : B 66152 6 = true := by decide +kernel
private theorem c27 : B 66216 6 = true := by decide +kernel
private theorem c28 : B 66280 6 = true := by decide +kernel
private theorem c29 : B 66344 6 = true := by decide +kernel
private theorem c30 : B 66408 6 = true := by decide +kernel
private theorem c31 : B 66472 6 = true := by decide +kernel
private theorem c32 : B 66536 6 = true := by decide +kernel
private theorem c33 : B 66600 6 = true := by decide +kernel
private theorem c34 : B 66664 6 = true := by decide +kernel
private theorem c35 : B 66728 6 = true := by decide +kernel
private theorem c36 : B 66792 6 = true := by decide +kernel
private theorem c37 : B 66856 6 = true := by decide +kernel
private theorem c38 : B 66920 6 = true := by decide +kernel
private theorem c39 : B 66984 6 = true := by decide +kernel
private theorem c40 : B 67048 6 = true := by decide +kernel
private theorem c41 : B 67112 6 = true := by decide +kernel
private theorem c42 : B 67176 6 = true := by decide +kernel
private theorem c43 : B 67240 6 = true := by decide +kernel
private theorem c44 : B 67304 6 = true := by decide +kernel
private theorem c45 : B 67368 6 = true := by decide +kernel
private theorem c46 : B 67432 6 = true := by decide +kernel
private theorem c47 : B 67496 6 = true := by decide +kernel
private theorem c48 : B 67560 6 = true := by decide +kernel
private theorem c49 : B 67624 6 = true := by decide +kernel
private theorem c50 : B 67688 6 = true := by decide +kernel
private theorem c51 : B 67752 6 = true := by decide +kernel
private theorem c52 : B 67816 6 = true := by decide +kernel
private theorem c53 : B 67880 6 = true := by decide +kernel
private theorem c54 : B 67944 6 = true := by decide +kernel
private theorem c55 : B 68008 6 = true := by decide +kernel
private theorem c56 : B 68072 6 = true := by decide +kernel
private theorem c57 : B 68136 6 = true := by decide +kernel
private theorem c58 : B 68200 6 = true := by decide +kernel
private theorem c59 : B 68264 6 = true := by decide +kernel
private theorem c60 : B 68328 6 = true := by decide +kernel
private theorem c61 : B 68392 6 = true := by decide +kernel
private theorem c62 : B 68456 6 = true := by decide +kernel
private theorem c63 : B 68520 6 = true := by decide +kernel
private theorem c64 : B 68584 6 = true := by decide +kernel
private theorem c65 : B 68648 6 = true := by decide +kernel
private theorem c66 : B 68712 6 = true := by decide +kernel
private theorem c67 : B 68776 6 = true := by decide +kernel
private theorem c68 : B 68840 6 = true := by decide +kernel
private theorem c69 : B 68904 6 = true := by decide +kernel
private theorem c70 : B 68968 6 = true := by decide +kernel
private theorem c71 : B 69032 6 = true := by decide +kernel
private theorem c72 : B 69096 6 = true := by decide +kernel
private theorem c73 : B 69160 6 = true := by decide +kernel
private theorem c74 : B 69224 6 = true := by decide +kernel
private theorem c75 : B 69288 6 = true := by decide +kernel
private theorem c76 : B 69352 3 = true := by decide +kernel
private theorem c77 : B 69360 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H4_R1_H4_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (joinSeg (seg c7) (seg c8))))) (joinSeg (joinSeg (joinSeg (seg c9) (seg c10)) (joinSeg (seg c11) (joinSeg (seg c12) (seg c13)))) (joinSeg (joinSeg (seg c14) (seg c15)) (joinSeg (seg c16) (joinSeg (seg c17) (seg c18)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c19) (seg c20)) (joinSeg (seg c21) (joinSeg (seg c22) (seg c23)))) (joinSeg (joinSeg (seg c24) (seg c25)) (joinSeg (seg c26) (joinSeg (seg c27) (seg c28))))) (joinSeg (joinSeg (joinSeg (seg c29) (seg c30)) (joinSeg (seg c31) (joinSeg (seg c32) (seg c33)))) (joinSeg (joinSeg (seg c34) (seg c35)) (joinSeg (seg c36) (joinSeg (seg c37) (seg c38))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c39) (seg c40)) (joinSeg (seg c41) (seg c42))) (joinSeg (joinSeg (seg c43) (seg c44)) (joinSeg (seg c45) (joinSeg (seg c46) (seg c47))))) (joinSeg (joinSeg (joinSeg (seg c48) (seg c49)) (joinSeg (seg c50) (joinSeg (seg c51) (seg c52)))) (joinSeg (joinSeg (seg c53) (seg c54)) (joinSeg (seg c55) (joinSeg (seg c56) (seg c57)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c58) (seg c59)) (joinSeg (seg c60) (joinSeg (seg c61) (seg c62)))) (joinSeg (joinSeg (seg c63) (seg c64)) (joinSeg (seg c65) (joinSeg (seg c66) (seg c67))))) (joinSeg (joinSeg (joinSeg (seg c68) (seg c69)) (joinSeg (seg c70) (joinSeg (seg c71) (seg c72)))) (joinSeg (joinSeg (seg c73) (seg c74)) (joinSeg (seg c75) (joinSeg (seg c76) (seg c77))))))))
