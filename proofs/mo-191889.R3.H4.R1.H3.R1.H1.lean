import OMAReductions.R_mo_191889_R3_H4_R1_H3_R1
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

private theorem c0 : B 14578 6 = true := by decide +kernel
private theorem c1 : B 14642 6 = true := by decide +kernel
private theorem c2 : B 14706 6 = true := by decide +kernel
private theorem c3 : B 14770 6 = true := by decide +kernel
private theorem c4 : B 14834 6 = true := by decide +kernel
private theorem c5 : B 14898 6 = true := by decide +kernel
private theorem c6 : B 14962 6 = true := by decide +kernel
private theorem c7 : B 15026 6 = true := by decide +kernel
private theorem c8 : B 15090 6 = true := by decide +kernel
private theorem c9 : B 15154 6 = true := by decide +kernel
private theorem c10 : B 15218 6 = true := by decide +kernel
private theorem c11 : B 15282 6 = true := by decide +kernel
private theorem c12 : B 15346 6 = true := by decide +kernel
private theorem c13 : B 15410 6 = true := by decide +kernel
private theorem c14 : B 15474 6 = true := by decide +kernel
private theorem c15 : B 15538 6 = true := by decide +kernel
private theorem c16 : B 15602 6 = true := by decide +kernel
private theorem c17 : B 15666 6 = true := by decide +kernel
private theorem c18 : B 15730 6 = true := by decide +kernel
private theorem c19 : B 15794 6 = true := by decide +kernel
private theorem c20 : B 15858 6 = true := by decide +kernel
private theorem c21 : B 15922 6 = true := by decide +kernel
private theorem c22 : B 15986 6 = true := by decide +kernel
private theorem c23 : B 16050 6 = true := by decide +kernel
private theorem c24 : B 16114 6 = true := by decide +kernel
private theorem c25 : B 16178 6 = true := by decide +kernel
private theorem c26 : B 16242 6 = true := by decide +kernel
private theorem c27 : B 16306 6 = true := by decide +kernel
private theorem c28 : B 16370 6 = true := by decide +kernel
private theorem c29 : B 16434 6 = true := by decide +kernel
private theorem c30 : B 16498 6 = true := by decide +kernel
private theorem c31 : B 16562 6 = true := by decide +kernel
private theorem c32 : B 16626 4 = true := by decide +kernel
private theorem c33 : B 16642 3 = true := by decide +kernel
private theorem c34 : B 16650 1 = true := by decide +kernel
private theorem c35 : B 16652 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H3_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (joinSeg (seg c7) (seg c8))))) (joinSeg (joinSeg (joinSeg (seg c9) (seg c10)) (joinSeg (seg c11) (seg c12))) (joinSeg (joinSeg (seg c13) (seg c14)) (joinSeg (seg c15) (joinSeg (seg c16) (seg c17)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c18) (seg c19)) (joinSeg (seg c20) (seg c21))) (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26))))) (joinSeg (joinSeg (joinSeg (seg c27) (seg c28)) (joinSeg (seg c29) (seg c30))) (joinSeg (joinSeg (seg c31) (seg c32)) (joinSeg (seg c33) (joinSeg (seg c34) (seg c35)))))))
