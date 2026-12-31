import OMAReductions.R_mo_191889_R3_H3_R1_H1_R1_H3_R1_H4_R1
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

private theorem c0 : B 9161 5 = true := by decide +kernel
private theorem c1 : B 9193 5 = true := by decide +kernel
private theorem c2 : B 9225 5 = true := by decide +kernel
private theorem c3 : B 9257 5 = true := by decide +kernel
private theorem c4 : B 9289 5 = true := by decide +kernel
private theorem c5 : B 9321 5 = true := by decide +kernel
private theorem c6 : B 9353 5 = true := by decide +kernel
private theorem c7 : B 9385 5 = true := by decide +kernel
private theorem c8 : B 9417 5 = true := by decide +kernel
private theorem c9 : B 9449 5 = true := by decide +kernel
private theorem c10 : B 9481 5 = true := by decide +kernel
private theorem c11 : B 9513 5 = true := by decide +kernel
private theorem c12 : B 9545 5 = true := by decide +kernel
private theorem c13 : B 9577 5 = true := by decide +kernel
private theorem c14 : B 9609 5 = true := by decide +kernel
private theorem c15 : B 9641 5 = true := by decide +kernel
private theorem c16 : B 9673 5 = true := by decide +kernel
private theorem c17 : B 9705 5 = true := by decide +kernel
private theorem c18 : B 9737 5 = true := by decide +kernel
private theorem c19 : B 9769 5 = true := by decide +kernel
private theorem c20 : B 9801 5 = true := by decide +kernel
private theorem c21 : B 9833 5 = true := by decide +kernel
private theorem c22 : B 9865 5 = true := by decide +kernel
private theorem c23 : B 9897 5 = true := by decide +kernel
private theorem c24 : B 9929 5 = true := by decide +kernel
private theorem c25 : B 9961 5 = true := by decide +kernel
private theorem c26 : B 9993 5 = true := by decide +kernel
private theorem c27 : B 10025 5 = true := by decide +kernel
private theorem c28 : B 10057 5 = true := by decide +kernel
private theorem c29 : B 10089 5 = true := by decide +kernel
private theorem c30 : B 10121 5 = true := by decide +kernel
private theorem c31 : B 10153 5 = true := by decide +kernel
private theorem c32 : B 10185 5 = true := by decide +kernel
private theorem c33 : B 10217 5 = true := by decide +kernel
private theorem c34 : B 10249 5 = true := by decide +kernel
private theorem c35 : B 10281 5 = true := by decide +kernel
private theorem c36 : B 10313 5 = true := by decide +kernel
private theorem c37 : B 10345 5 = true := by decide +kernel
private theorem c38 : B 10377 5 = true := by decide +kernel
private theorem c39 : B 10409 5 = true := by decide +kernel
private theorem c40 : B 10441 5 = true := by decide +kernel
private theorem c41 : B 10473 5 = true := by decide +kernel
private theorem c42 : B 10505 5 = true := by decide +kernel
private theorem c43 : B 10537 5 = true := by decide +kernel
private theorem c44 : B 10569 5 = true := by decide +kernel
private theorem c45 : B 10601 5 = true := by decide +kernel
private theorem c46 : B 10633 5 = true := by decide +kernel
private theorem c47 : B 10665 5 = true := by decide +kernel
private theorem c48 : B 10697 5 = true := by decide +kernel
private theorem c49 : B 10729 5 = true := by decide +kernel
private theorem c50 : B 10761 5 = true := by decide +kernel
private theorem c51 : B 10793 5 = true := by decide +kernel
private theorem c52 : B 10825 5 = true := by decide +kernel
private theorem c53 : B 10857 5 = true := by decide +kernel
private theorem c54 : B 10889 5 = true := by decide +kernel
private theorem c55 : B 10921 5 = true := by decide +kernel
private theorem c56 : B 10953 5 = true := by decide +kernel
private theorem c57 : B 10985 5 = true := by decide +kernel
private theorem c58 : B 11017 5 = true := by decide +kernel
private theorem c59 : B 11049 5 = true := by decide +kernel
private theorem c60 : B 11081 5 = true := by decide +kernel
private theorem c61 : B 11113 5 = true := by decide +kernel
private theorem c62 : B 11145 5 = true := by decide +kernel
private theorem c63 : B 11177 5 = true := by decide +kernel
private theorem c64 : B 11209 5 = true := by decide +kernel
private theorem c65 : B 11241 5 = true := by decide +kernel
private theorem c66 : B 11273 5 = true := by decide +kernel
private theorem c67 : B 11305 5 = true := by decide +kernel
private theorem c68 : B 11337 5 = true := by decide +kernel
private theorem c69 : B 11369 5 = true := by decide +kernel
private theorem c70 : B 11401 5 = true := by decide +kernel
private theorem c71 : B 11433 5 = true := by decide +kernel
private theorem c72 : B 11465 5 = true := by decide +kernel
private theorem c73 : B 11497 5 = true := by decide +kernel
private theorem c74 : B 11529 5 = true := by decide +kernel
private theorem c75 : B 11561 5 = true := by decide +kernel
private theorem c76 : B 11593 5 = true := by decide +kernel
private theorem c77 : B 11625 4 = true := by decide +kernel
private theorem c78 : B 11641 2 = true := by decide +kernel
private theorem c79 : B 11645 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H1_R1_H3_R1_H4_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (seg c6)) (joinSeg (seg c7) (joinSeg (seg c8) (seg c9))))) (joinSeg (joinSeg (joinSeg (seg c10) (seg c11)) (joinSeg (seg c12) (joinSeg (seg c13) (seg c14)))) (joinSeg (joinSeg (seg c15) (seg c16)) (joinSeg (seg c17) (joinSeg (seg c18) (seg c19)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c20) (seg c21)) (joinSeg (seg c22) (joinSeg (seg c23) (seg c24)))) (joinSeg (joinSeg (seg c25) (seg c26)) (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))))) (joinSeg (joinSeg (joinSeg (seg c30) (seg c31)) (joinSeg (seg c32) (joinSeg (seg c33) (seg c34)))) (joinSeg (joinSeg (seg c35) (seg c36)) (joinSeg (seg c37) (joinSeg (seg c38) (seg c39))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c40) (seg c41)) (joinSeg (seg c42) (joinSeg (seg c43) (seg c44)))) (joinSeg (joinSeg (seg c45) (seg c46)) (joinSeg (seg c47) (joinSeg (seg c48) (seg c49))))) (joinSeg (joinSeg (joinSeg (seg c50) (seg c51)) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54)))) (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c60) (seg c61)) (joinSeg (seg c62) (joinSeg (seg c63) (seg c64)))) (joinSeg (joinSeg (seg c65) (seg c66)) (joinSeg (seg c67) (joinSeg (seg c68) (seg c69))))) (joinSeg (joinSeg (joinSeg (seg c70) (seg c71)) (joinSeg (seg c72) (joinSeg (seg c73) (seg c74)))) (joinSeg (joinSeg (seg c75) (seg c76)) (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))))))))
