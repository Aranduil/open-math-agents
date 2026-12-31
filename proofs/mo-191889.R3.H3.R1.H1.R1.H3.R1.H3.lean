import OMAReductions.R_mo_191889_R3_H3_R1_H1_R1_H3_R1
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

private theorem c0 : B 7322 5 = true := by decide +kernel
private theorem c1 : B 7354 5 = true := by decide +kernel
private theorem c2 : B 7386 5 = true := by decide +kernel
private theorem c3 : B 7418 5 = true := by decide +kernel
private theorem c4 : B 7450 5 = true := by decide +kernel
private theorem c5 : B 7482 5 = true := by decide +kernel
private theorem c6 : B 7514 5 = true := by decide +kernel
private theorem c7 : B 7546 5 = true := by decide +kernel
private theorem c8 : B 7578 5 = true := by decide +kernel
private theorem c9 : B 7610 5 = true := by decide +kernel
private theorem c10 : B 7642 5 = true := by decide +kernel
private theorem c11 : B 7674 5 = true := by decide +kernel
private theorem c12 : B 7706 5 = true := by decide +kernel
private theorem c13 : B 7738 5 = true := by decide +kernel
private theorem c14 : B 7770 5 = true := by decide +kernel
private theorem c15 : B 7802 5 = true := by decide +kernel
private theorem c16 : B 7834 5 = true := by decide +kernel
private theorem c17 : B 7866 5 = true := by decide +kernel
private theorem c18 : B 7898 5 = true := by decide +kernel
private theorem c19 : B 7930 5 = true := by decide +kernel
private theorem c20 : B 7962 5 = true := by decide +kernel
private theorem c21 : B 7994 5 = true := by decide +kernel
private theorem c22 : B 8026 5 = true := by decide +kernel
private theorem c23 : B 8058 5 = true := by decide +kernel
private theorem c24 : B 8090 5 = true := by decide +kernel
private theorem c25 : B 8122 5 = true := by decide +kernel
private theorem c26 : B 8154 5 = true := by decide +kernel
private theorem c27 : B 8186 5 = true := by decide +kernel
private theorem c28 : B 8218 5 = true := by decide +kernel
private theorem c29 : B 8250 5 = true := by decide +kernel
private theorem c30 : B 8282 5 = true := by decide +kernel
private theorem c31 : B 8314 5 = true := by decide +kernel
private theorem c32 : B 8346 5 = true := by decide +kernel
private theorem c33 : B 8378 5 = true := by decide +kernel
private theorem c34 : B 8410 5 = true := by decide +kernel
private theorem c35 : B 8442 5 = true := by decide +kernel
private theorem c36 : B 8474 5 = true := by decide +kernel
private theorem c37 : B 8506 5 = true := by decide +kernel
private theorem c38 : B 8538 5 = true := by decide +kernel
private theorem c39 : B 8570 5 = true := by decide +kernel
private theorem c40 : B 8602 5 = true := by decide +kernel
private theorem c41 : B 8634 5 = true := by decide +kernel
private theorem c42 : B 8666 5 = true := by decide +kernel
private theorem c43 : B 8698 5 = true := by decide +kernel
private theorem c44 : B 8730 5 = true := by decide +kernel
private theorem c45 : B 8762 5 = true := by decide +kernel
private theorem c46 : B 8794 5 = true := by decide +kernel
private theorem c47 : B 8826 5 = true := by decide +kernel
private theorem c48 : B 8858 5 = true := by decide +kernel
private theorem c49 : B 8890 5 = true := by decide +kernel
private theorem c50 : B 8922 5 = true := by decide +kernel
private theorem c51 : B 8954 5 = true := by decide +kernel
private theorem c52 : B 8986 5 = true := by decide +kernel
private theorem c53 : B 9018 5 = true := by decide +kernel
private theorem c54 : B 9050 5 = true := by decide +kernel
private theorem c55 : B 9082 5 = true := by decide +kernel
private theorem c56 : B 9114 5 = true := by decide +kernel
private theorem c57 : B 9146 3 = true := by decide +kernel
private theorem c58 : B 9154 2 = true := by decide +kernel
private theorem c59 : B 9158 1 = true := by decide +kernel
private theorem c60 : B 9160 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H1_R1_H3_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (joinSeg (seg c1) (seg c2))) (joinSeg (joinSeg (seg c3) (seg c4)) (joinSeg (seg c5) (seg c6)))) (joinSeg (joinSeg (joinSeg (seg c7) (seg c8)) (joinSeg (seg c9) (seg c10))) (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (seg c14))))) (joinSeg (joinSeg (joinSeg (seg c15) (joinSeg (seg c16) (seg c17))) (joinSeg (joinSeg (seg c18) (seg c19)) (joinSeg (seg c20) (seg c21)))) (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (seg c25))) (joinSeg (joinSeg (seg c26) (seg c27)) (joinSeg (seg c28) (seg c29)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))) (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (seg c36)))) (joinSeg (joinSeg (joinSeg (seg c37) (seg c38)) (joinSeg (seg c39) (seg c40))) (joinSeg (joinSeg (seg c41) (seg c42)) (joinSeg (seg c43) (seg c44))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c45) (seg c46)) (joinSeg (seg c47) (seg c48))) (joinSeg (joinSeg (seg c49) (seg c50)) (joinSeg (seg c51) (seg c52)))) (joinSeg (joinSeg (joinSeg (seg c53) (seg c54)) (joinSeg (seg c55) (seg c56))) (joinSeg (joinSeg (seg c57) (seg c58)) (joinSeg (seg c59) (seg c60)))))))
