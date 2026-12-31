import OMAReductions.R_mo_191889_R3_H4_R1_H3_R1_H4_R1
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

private theorem c0 : B 32928 6 = true := by decide +kernel
private theorem c1 : B 32992 6 = true := by decide +kernel
private theorem c2 : B 33056 6 = true := by decide +kernel
private theorem c3 : B 33120 6 = true := by decide +kernel
private theorem c4 : B 33184 6 = true := by decide +kernel
private theorem c5 : B 33248 6 = true := by decide +kernel
private theorem c6 : B 33312 6 = true := by decide +kernel
private theorem c7 : B 33376 6 = true := by decide +kernel
private theorem c8 : B 33440 6 = true := by decide +kernel
private theorem c9 : B 33504 6 = true := by decide +kernel
private theorem c10 : B 33568 6 = true := by decide +kernel
private theorem c11 : B 33632 6 = true := by decide +kernel
private theorem c12 : B 33696 6 = true := by decide +kernel
private theorem c13 : B 33760 6 = true := by decide +kernel
private theorem c14 : B 33824 6 = true := by decide +kernel
private theorem c15 : B 33888 6 = true := by decide +kernel
private theorem c16 : B 33952 6 = true := by decide +kernel
private theorem c17 : B 34016 6 = true := by decide +kernel
private theorem c18 : B 34080 6 = true := by decide +kernel
private theorem c19 : B 34144 6 = true := by decide +kernel
private theorem c20 : B 34208 6 = true := by decide +kernel
private theorem c21 : B 34272 6 = true := by decide +kernel
private theorem c22 : B 34336 6 = true := by decide +kernel
private theorem c23 : B 34400 6 = true := by decide +kernel
private theorem c24 : B 34464 6 = true := by decide +kernel
private theorem c25 : B 34528 6 = true := by decide +kernel
private theorem c26 : B 34592 6 = true := by decide +kernel
private theorem c27 : B 34656 6 = true := by decide +kernel
private theorem c28 : B 34720 6 = true := by decide +kernel
private theorem c29 : B 34784 6 = true := by decide +kernel
private theorem c30 : B 34848 6 = true := by decide +kernel
private theorem c31 : B 34912 6 = true := by decide +kernel
private theorem c32 : B 34976 6 = true := by decide +kernel
private theorem c33 : B 35040 6 = true := by decide +kernel
private theorem c34 : B 35104 6 = true := by decide +kernel
private theorem c35 : B 35168 6 = true := by decide +kernel
private theorem c36 : B 35232 6 = true := by decide +kernel
private theorem c37 : B 35296 6 = true := by decide +kernel
private theorem c38 : B 35360 6 = true := by decide +kernel
private theorem c39 : B 35424 6 = true := by decide +kernel
private theorem c40 : B 35488 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H3_R1_H4_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (seg c6)) (joinSeg (seg c7) (joinSeg (seg c8) (seg c9))))) (joinSeg (joinSeg (joinSeg (seg c10) (seg c11)) (joinSeg (seg c12) (joinSeg (seg c13) (seg c14)))) (joinSeg (joinSeg (seg c15) (seg c16)) (joinSeg (seg c17) (joinSeg (seg c18) (seg c19)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c20) (seg c21)) (joinSeg (seg c22) (joinSeg (seg c23) (seg c24)))) (joinSeg (joinSeg (seg c25) (seg c26)) (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))))) (joinSeg (joinSeg (joinSeg (seg c30) (seg c31)) (joinSeg (seg c32) (joinSeg (seg c33) (seg c34)))) (joinSeg (joinSeg (seg c35) (joinSeg (seg c36) (seg c37))) (joinSeg (seg c38) (joinSeg (seg c39) (seg c40)))))))
