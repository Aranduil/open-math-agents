import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @vavo

-- Adapted from proofs/mo-191889.R3.H3.R1.H1.R1.H1.R1.H1.lean.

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

private theorem c0 : B 9489865 12 = true := by decide +kernel
private theorem c1 : B 9493961 12 = true := by decide +kernel
private theorem c2 : B 9498057 12 = true := by decide +kernel
private theorem c3 : B 9502153 12 = true := by decide +kernel
private theorem c4 : B 9506249 12 = true := by decide +kernel
private theorem c5 : B 9510345 12 = true := by decide +kernel
private theorem c6 : B 9514441 12 = true := by decide +kernel
private theorem c7 : B 9518537 12 = true := by decide +kernel
private theorem c8 : B 9522633 12 = true := by decide +kernel
private theorem c9 : B 9526729 12 = true := by decide +kernel
private theorem c10 : B 9530825 12 = true := by decide +kernel
private theorem c11 : B 9534921 12 = true := by decide +kernel
private theorem c12 : B 9539017 12 = true := by decide +kernel
private theorem c13 : B 9543113 12 = true := by decide +kernel
private theorem c14 : B 9547209 12 = true := by decide +kernel
private theorem c15 : B 9551305 12 = true := by decide +kernel
private theorem c16 : B 9555401 12 = true := by decide +kernel
private theorem c17 : B 9559497 12 = true := by decide +kernel
private theorem c18 : B 9563593 12 = true := by decide +kernel
private theorem c19 : B 9567689 12 = true := by decide +kernel
private theorem c20 : B 9571785 12 = true := by decide +kernel
private theorem c21 : B 9575881 12 = true := by decide +kernel
private theorem c22 : B 9579977 12 = true := by decide +kernel
private theorem c23 : B 9584073 12 = true := by decide +kernel
private theorem c24 : B 9588169 12 = true := by decide +kernel
private theorem c25 : B 9592265 12 = true := by decide +kernel
private theorem c26 : B 9596361 12 = true := by decide +kernel
private theorem c27 : B 9600457 12 = true := by decide +kernel
private theorem c28 : B 9604553 12 = true := by decide +kernel
private theorem c29 : B 9608649 12 = true := by decide +kernel
private theorem c30 : B 9612745 12 = true := by decide +kernel
private theorem c31 : B 9616841 12 = true := by decide +kernel
private theorem c32 : B 9620937 12 = true := by decide +kernel
private theorem c33 : B 9625033 12 = true := by decide +kernel
private theorem c34 : B 9629129 12 = true := by decide +kernel
private theorem c35 : B 9633225 12 = true := by decide +kernel
private theorem c36 : B 9637321 12 = true := by decide +kernel
private theorem c37 : B 9641417 12 = true := by decide +kernel
private theorem c38 : B 9645513 12 = true := by decide +kernel
private theorem c39 : B 9649609 12 = true := by decide +kernel
private theorem c40 : B 9653705 12 = true := by decide +kernel
private theorem c41 : B 9657801 12 = true := by decide +kernel
private theorem c42 : B 9661897 12 = true := by decide +kernel
private theorem c43 : B 9665993 12 = true := by decide +kernel
private theorem c44 : B 9670089 12 = true := by decide +kernel
private theorem c45 : B 9674185 12 = true := by decide +kernel
private theorem c46 : B 9678281 12 = true := by decide +kernel
private theorem c47 : B 9682377 12 = true := by decide +kernel
private theorem c48 : B 9686473 12 = true := by decide +kernel
private theorem c49 : B 9690569 12 = true := by decide +kernel
private theorem c50 : B 9694665 12 = true := by decide +kernel
private theorem c51 : B 9698761 12 = true := by decide +kernel
private theorem c52 : B 9702857 12 = true := by decide +kernel
private theorem c53 : B 9706953 12 = true := by decide +kernel
private theorem c54 : B 9711049 12 = true := by decide +kernel
private theorem c55 : B 9715145 12 = true := by decide +kernel
private theorem c56 : B 9719241 12 = true := by decide +kernel
private theorem c57 : B 9723337 12 = true := by decide +kernel
private theorem c58 : B 9727433 12 = true := by decide +kernel
private theorem c59 : B 9731529 12 = true := by decide +kernel
private theorem c60 : B 9735625 12 = true := by decide +kernel
private theorem c61 : B 9739721 12 = true := by decide +kernel
private theorem c62 : B 9743817 12 = true := by decide +kernel
private theorem c63 : B 9747913 12 = true := by decide +kernel
private theorem c64 : B 9752009 12 = true := by decide +kernel
private theorem c65 : B 9756105 12 = true := by decide +kernel
private theorem c66 : B 9760201 12 = true := by decide +kernel
private theorem c67 : B 9764297 12 = true := by decide +kernel
private theorem c68 : B 9768393 12 = true := by decide +kernel
private theorem c69 : B 9772489 12 = true := by decide +kernel
private theorem c70 : B 9776585 12 = true := by decide +kernel
private theorem c71 : B 9780681 12 = true := by decide +kernel
private theorem c72 : B 9784777 12 = true := by decide +kernel
private theorem c73 : B 9788873 12 = true := by decide +kernel
private theorem c74 : B 9792969 12 = true := by decide +kernel
private theorem c75 : B 9797065 12 = true := by decide +kernel
private theorem c76 : B 9801161 12 = true := by decide +kernel
private theorem c77 : B 9805257 12 = true := by decide +kernel
private theorem c78 : B 9809353 12 = true := by decide +kernel
private theorem c79 : B 9813449 12 = true := by decide +kernel
private theorem c80 : B 9817545 12 = true := by decide +kernel
private theorem c81 : B 9821641 11 = true := by decide +kernel
private theorem c82 : B 9823689 9 = true := by decide +kernel
private theorem c83 : B 9824201 6 = true := by decide +kernel
private theorem c84 : B 9824265 5 = true := by decide +kernel
private theorem c85 : B 9824297 4 = true := by decide +kernel
private theorem c86 : B 9824313 3 = true := by decide +kernel
private theorem c87 : B 9824321 1 = true := by decide +kernel
private theorem c88 : B 9824323 0 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H4_R1_H2_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))) (joinSeg (seg c80) (joinSeg (seg c81) (seg c82)))) (joinSeg (joinSeg (seg c83) (joinSeg (seg c84) (seg c85))) (joinSeg (seg c86) (joinSeg (seg c87) (seg c88))))))))
