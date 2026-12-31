import OMAReductions.R_mo_191889_R3_H3_R1_H1_R1_H1_R1_H4_R1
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

private theorem c0 : B 1172 3 = true := by decide +kernel
private theorem c1 : B 1180 3 = true := by decide +kernel
private theorem c2 : B 1188 3 = true := by decide +kernel
private theorem c3 : B 1196 3 = true := by decide +kernel
private theorem c4 : B 1204 3 = true := by decide +kernel
private theorem c5 : B 1212 3 = true := by decide +kernel
private theorem c6 : B 1220 3 = true := by decide +kernel
private theorem c7 : B 1228 3 = true := by decide +kernel
private theorem c8 : B 1236 3 = true := by decide +kernel
private theorem c9 : B 1244 3 = true := by decide +kernel
private theorem c10 : B 1252 3 = true := by decide +kernel
private theorem c11 : B 1260 3 = true := by decide +kernel
private theorem c12 : B 1268 3 = true := by decide +kernel
private theorem c13 : B 1276 3 = true := by decide +kernel
private theorem c14 : B 1284 3 = true := by decide +kernel
private theorem c15 : B 1292 3 = true := by decide +kernel
private theorem c16 : B 1300 3 = true := by decide +kernel
private theorem c17 : B 1308 3 = true := by decide +kernel
private theorem c18 : B 1316 3 = true := by decide +kernel
private theorem c19 : B 1324 3 = true := by decide +kernel
private theorem c20 : B 1332 3 = true := by decide +kernel
private theorem c21 : B 1340 3 = true := by decide +kernel
private theorem c22 : B 1348 3 = true := by decide +kernel
private theorem c23 : B 1356 3 = true := by decide +kernel
private theorem c24 : B 1364 3 = true := by decide +kernel
private theorem c25 : B 1372 2 = true := by decide +kernel
private theorem c26 : B 1376 1 = true := by decide +kernel
private theorem c27 : B 1378 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H1_R1_H1_R1_H4_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (joinSeg (seg c1) (seg c2))) (joinSeg (joinSeg (seg c3) (seg c4)) (joinSeg (seg c5) (seg c6)))) (joinSeg (joinSeg (seg c7) (joinSeg (seg c8) (seg c9))) (joinSeg (joinSeg (seg c10) (seg c11)) (joinSeg (seg c12) (seg c13))))) (joinSeg (joinSeg (joinSeg (seg c14) (joinSeg (seg c15) (seg c16))) (joinSeg (joinSeg (seg c17) (seg c18)) (joinSeg (seg c19) (seg c20)))) (joinSeg (joinSeg (seg c21) (joinSeg (seg c22) (seg c23))) (joinSeg (joinSeg (seg c24) (seg c25)) (joinSeg (seg c26) (seg c27))))))
