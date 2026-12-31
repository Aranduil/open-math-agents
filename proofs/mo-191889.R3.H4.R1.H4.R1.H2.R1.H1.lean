import OMAReductions.R_mo_191889_R3_H4_R1_H4_R1_H2_R1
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

private theorem c0 : B 40912 6 = true := by decide +kernel
private theorem c1 : B 40976 6 = true := by decide +kernel
private theorem c2 : B 41040 6 = true := by decide +kernel
private theorem c3 : B 41104 6 = true := by decide +kernel
private theorem c4 : B 41168 6 = true := by decide +kernel
private theorem c5 : B 41232 6 = true := by decide +kernel
private theorem c6 : B 41296 6 = true := by decide +kernel
private theorem c7 : B 41360 6 = true := by decide +kernel
private theorem c8 : B 41424 6 = true := by decide +kernel
private theorem c9 : B 41488 6 = true := by decide +kernel
private theorem c10 : B 41552 6 = true := by decide +kernel
private theorem c11 : B 41616 6 = true := by decide +kernel
private theorem c12 : B 41680 6 = true := by decide +kernel
private theorem c13 : B 41744 6 = true := by decide +kernel
private theorem c14 : B 41808 6 = true := by decide +kernel
private theorem c15 : B 41872 6 = true := by decide +kernel
private theorem c16 : B 41936 6 = true := by decide +kernel
private theorem c17 : B 42000 6 = true := by decide +kernel
private theorem c18 : B 42064 6 = true := by decide +kernel
private theorem c19 : B 42128 6 = true := by decide +kernel
private theorem c20 : B 42192 6 = true := by decide +kernel
private theorem c21 : B 42256 6 = true := by decide +kernel
private theorem c22 : B 42320 6 = true := by decide +kernel
private theorem c23 : B 42384 6 = true := by decide +kernel
private theorem c24 : B 42448 6 = true := by decide +kernel
private theorem c25 : B 42512 6 = true := by decide +kernel
private theorem c26 : B 42576 6 = true := by decide +kernel
private theorem c27 : B 42640 6 = true := by decide +kernel
private theorem c28 : B 42704 6 = true := by decide +kernel
private theorem c29 : B 42768 6 = true := by decide +kernel
private theorem c30 : B 42832 6 = true := by decide +kernel
private theorem c31 : B 42896 6 = true := by decide +kernel
private theorem c32 : B 42960 6 = true := by decide +kernel
private theorem c33 : B 43024 6 = true := by decide +kernel
private theorem c34 : B 43088 6 = true := by decide +kernel
private theorem c35 : B 43152 6 = true := by decide +kernel
private theorem c36 : B 43216 6 = true := by decide +kernel
private theorem c37 : B 43280 6 = true := by decide +kernel
private theorem c38 : B 43344 6 = true := by decide +kernel
private theorem c39 : B 43408 6 = true := by decide +kernel
private theorem c40 : B 43472 6 = true := by decide +kernel
private theorem c41 : B 43536 6 = true := by decide +kernel
private theorem c42 : B 43600 6 = true := by decide +kernel
private theorem c43 : B 43664 6 = true := by decide +kernel
private theorem c44 : B 43728 6 = true := by decide +kernel
private theorem c45 : B 43792 3 = true := by decide +kernel
private theorem c46 : B 43800 1 = true := by decide +kernel
private theorem c47 : B 43802 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H4_R1_H2_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (joinSeg (seg c1) (seg c2))) (joinSeg (seg c3) (joinSeg (seg c4) (seg c5)))) (joinSeg (joinSeg (seg c6) (joinSeg (seg c7) (seg c8))) (joinSeg (seg c9) (joinSeg (seg c10) (seg c11))))) (joinSeg (joinSeg (joinSeg (seg c12) (joinSeg (seg c13) (seg c14))) (joinSeg (seg c15) (joinSeg (seg c16) (seg c17)))) (joinSeg (joinSeg (seg c18) (joinSeg (seg c19) (seg c20))) (joinSeg (seg c21) (joinSeg (seg c22) (seg c23)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c24) (joinSeg (seg c25) (seg c26))) (joinSeg (seg c27) (joinSeg (seg c28) (seg c29)))) (joinSeg (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))) (joinSeg (seg c33) (joinSeg (seg c34) (seg c35))))) (joinSeg (joinSeg (joinSeg (seg c36) (joinSeg (seg c37) (seg c38))) (joinSeg (seg c39) (joinSeg (seg c40) (seg c41)))) (joinSeg (joinSeg (seg c42) (joinSeg (seg c43) (seg c44))) (joinSeg (seg c45) (joinSeg (seg c46) (seg c47)))))))
