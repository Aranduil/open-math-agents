import OMAReductions.R_mo_191889_R3_H4_R1_H2_R1_H4_R1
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

private theorem c0 : B 10679 5 = true := by decide +kernel
private theorem c1 : B 10711 5 = true := by decide +kernel
private theorem c2 : B 10743 5 = true := by decide +kernel
private theorem c3 : B 10775 5 = true := by decide +kernel
private theorem c4 : B 10807 5 = true := by decide +kernel
private theorem c5 : B 10839 5 = true := by decide +kernel
private theorem c6 : B 10871 5 = true := by decide +kernel
private theorem c7 : B 10903 5 = true := by decide +kernel
private theorem c8 : B 10935 5 = true := by decide +kernel
private theorem c9 : B 10967 5 = true := by decide +kernel
private theorem c10 : B 10999 5 = true := by decide +kernel
private theorem c11 : B 11031 5 = true := by decide +kernel
private theorem c12 : B 11063 5 = true := by decide +kernel
private theorem c13 : B 11095 5 = true := by decide +kernel
private theorem c14 : B 11127 5 = true := by decide +kernel
private theorem c15 : B 11159 5 = true := by decide +kernel
private theorem c16 : B 11191 5 = true := by decide +kernel
private theorem c17 : B 11223 5 = true := by decide +kernel
private theorem c18 : B 11255 5 = true := by decide +kernel
private theorem c19 : B 11287 5 = true := by decide +kernel
private theorem c20 : B 11319 5 = true := by decide +kernel
private theorem c21 : B 11351 5 = true := by decide +kernel
private theorem c22 : B 11383 5 = true := by decide +kernel
private theorem c23 : B 11415 5 = true := by decide +kernel
private theorem c24 : B 11447 5 = true := by decide +kernel
private theorem c25 : B 11479 5 = true := by decide +kernel
private theorem c26 : B 11511 5 = true := by decide +kernel
private theorem c27 : B 11543 5 = true := by decide +kernel
private theorem c28 : B 11575 5 = true := by decide +kernel
private theorem c29 : B 11607 5 = true := by decide +kernel
private theorem c30 : B 11639 5 = true := by decide +kernel
private theorem c31 : B 11671 5 = true := by decide +kernel
private theorem c32 : B 11703 5 = true := by decide +kernel
private theorem c33 : B 11735 5 = true := by decide +kernel
private theorem c34 : B 11767 5 = true := by decide +kernel
private theorem c35 : B 11799 5 = true := by decide +kernel
private theorem c36 : B 11831 5 = true := by decide +kernel
private theorem c37 : B 11863 5 = true := by decide +kernel
private theorem c38 : B 11895 5 = true := by decide +kernel
private theorem c39 : B 11927 5 = true := by decide +kernel
private theorem c40 : B 11959 5 = true := by decide +kernel
private theorem c41 : B 11991 5 = true := by decide +kernel
private theorem c42 : B 12023 5 = true := by decide +kernel
private theorem c43 : B 12055 5 = true := by decide +kernel
private theorem c44 : B 12087 5 = true := by decide +kernel
private theorem c45 : B 12119 5 = true := by decide +kernel
private theorem c46 : B 12151 5 = true := by decide +kernel
private theorem c47 : B 12183 5 = true := by decide +kernel
private theorem c48 : B 12215 5 = true := by decide +kernel
private theorem c49 : B 12247 5 = true := by decide +kernel
private theorem c50 : B 12279 5 = true := by decide +kernel
private theorem c51 : B 12311 5 = true := by decide +kernel
private theorem c52 : B 12343 5 = true := by decide +kernel
private theorem c53 : B 12375 5 = true := by decide +kernel
private theorem c54 : B 12407 5 = true := by decide +kernel
private theorem c55 : B 12439 5 = true := by decide +kernel
private theorem c56 : B 12471 5 = true := by decide +kernel
private theorem c57 : B 12503 5 = true := by decide +kernel
private theorem c58 : B 12535 5 = true := by decide +kernel
private theorem c59 : B 12567 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H2_R1_H4_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (joinSeg (seg c1) (seg c2))) (joinSeg (joinSeg (seg c3) (seg c4)) (joinSeg (seg c5) (seg c6)))) (joinSeg (joinSeg (joinSeg (seg c7) (seg c8)) (joinSeg (seg c9) (seg c10))) (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (seg c14))))) (joinSeg (joinSeg (joinSeg (seg c15) (joinSeg (seg c16) (seg c17))) (joinSeg (joinSeg (seg c18) (seg c19)) (joinSeg (seg c20) (seg c21)))) (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (seg c25))) (joinSeg (joinSeg (seg c26) (seg c27)) (joinSeg (seg c28) (seg c29)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))) (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (seg c36)))) (joinSeg (joinSeg (joinSeg (seg c37) (seg c38)) (joinSeg (seg c39) (seg c40))) (joinSeg (joinSeg (seg c41) (seg c42)) (joinSeg (seg c43) (seg c44))))) (joinSeg (joinSeg (joinSeg (seg c45) (joinSeg (seg c46) (seg c47))) (joinSeg (joinSeg (seg c48) (seg c49)) (joinSeg (seg c50) (seg c51)))) (joinSeg (joinSeg (joinSeg (seg c52) (seg c53)) (joinSeg (seg c54) (seg c55))) (joinSeg (joinSeg (seg c56) (seg c57)) (joinSeg (seg c58) (seg c59)))))))
