import OMAReductions.R_mo_191889_R3_H3_R1_H1_R1_H4_R1_H4_R1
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

private theorem c0 : B 93791 9 = true := by decide +kernel
private theorem c1 : B 94303 9 = true := by decide +kernel
private theorem c2 : B 94815 9 = true := by decide +kernel
private theorem c3 : B 95327 9 = true := by decide +kernel
private theorem c4 : B 95839 9 = true := by decide +kernel
private theorem c5 : B 96351 9 = true := by decide +kernel
private theorem c6 : B 96863 9 = true := by decide +kernel
private theorem c7 : B 97375 9 = true := by decide +kernel
private theorem c8 : B 97887 9 = true := by decide +kernel
private theorem c9 : B 98399 9 = true := by decide +kernel
private theorem c10 : B 98911 9 = true := by decide +kernel
private theorem c11 : B 99423 9 = true := by decide +kernel
private theorem c12 : B 99935 9 = true := by decide +kernel
private theorem c13 : B 100447 9 = true := by decide +kernel
private theorem c14 : B 100959 9 = true := by decide +kernel
private theorem c15 : B 101471 9 = true := by decide +kernel
private theorem c16 : B 101983 9 = true := by decide +kernel
private theorem c17 : B 102495 9 = true := by decide +kernel
private theorem c18 : B 103007 9 = true := by decide +kernel
private theorem c19 : B 103519 9 = true := by decide +kernel
private theorem c20 : B 104031 9 = true := by decide +kernel
private theorem c21 : B 104543 9 = true := by decide +kernel
private theorem c22 : B 105055 9 = true := by decide +kernel
private theorem c23 : B 105567 9 = true := by decide +kernel
private theorem c24 : B 106079 9 = true := by decide +kernel
private theorem c25 : B 106591 9 = true := by decide +kernel
private theorem c26 : B 107103 9 = true := by decide +kernel
private theorem c27 : B 107615 9 = true := by decide +kernel
private theorem c28 : B 108127 9 = true := by decide +kernel
private theorem c29 : B 108639 9 = true := by decide +kernel
private theorem c30 : B 109151 9 = true := by decide +kernel
private theorem c31 : B 109663 9 = true := by decide +kernel
private theorem c32 : B 110175 9 = true := by decide +kernel
private theorem c33 : B 110687 9 = true := by decide +kernel
private theorem c34 : B 111199 9 = true := by decide +kernel
private theorem c35 : B 111711 9 = true := by decide +kernel
private theorem c36 : B 112223 9 = true := by decide +kernel
private theorem c37 : B 112735 9 = true := by decide +kernel
private theorem c38 : B 113247 9 = true := by decide +kernel
private theorem c39 : B 113759 9 = true := by decide +kernel
private theorem c40 : B 114271 9 = true := by decide +kernel
private theorem c41 : B 114783 9 = true := by decide +kernel
private theorem c42 : B 115295 9 = true := by decide +kernel
private theorem c43 : B 115807 9 = true := by decide +kernel
private theorem c44 : B 116319 9 = true := by decide +kernel
private theorem c45 : B 116831 9 = true := by decide +kernel
private theorem c46 : B 117343 9 = true := by decide +kernel
private theorem c47 : B 117855 9 = true := by decide +kernel
private theorem c48 : B 118367 9 = true := by decide +kernel
private theorem c49 : B 118879 9 = true := by decide +kernel
private theorem c50 : B 119391 9 = true := by decide +kernel
private theorem c51 : B 119903 9 = true := by decide +kernel
private theorem c52 : B 120415 9 = true := by decide +kernel
private theorem c53 : B 120927 9 = true := by decide +kernel
private theorem c54 : B 121439 9 = true := by decide +kernel
private theorem c55 : B 121951 9 = true := by decide +kernel
private theorem c56 : B 122463 9 = true := by decide +kernel
private theorem c57 : B 122975 9 = true := by decide +kernel
private theorem c58 : B 123487 9 = true := by decide +kernel
private theorem c59 : B 123999 9 = true := by decide +kernel
private theorem c60 : B 124511 8 = true := by decide +kernel
private theorem c61 : B 124767 7 = true := by decide +kernel
private theorem c62 : B 124895 6 = true := by decide +kernel
private theorem c63 : B 124959 5 = true := by decide +kernel
private theorem c64 : B 124991 3 = true := by decide +kernel
private theorem c65 : B 124999 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H1_R1_H4_R1_H4_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (seg c7)))) (joinSeg (joinSeg (joinSeg (seg c8) (seg c9)) (joinSeg (seg c10) (seg c11))) (joinSeg (joinSeg (seg c12) (seg c13)) (joinSeg (seg c14) (seg c15))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c16) (seg c17)) (joinSeg (seg c18) (seg c19))) (joinSeg (joinSeg (seg c20) (seg c21)) (joinSeg (seg c22) (seg c23)))) (joinSeg (joinSeg (joinSeg (seg c24) (seg c25)) (joinSeg (seg c26) (seg c27))) (joinSeg (joinSeg (seg c28) (seg c29)) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (seg c36))) (joinSeg (joinSeg (seg c37) (seg c38)) (joinSeg (seg c39) (seg c40)))) (joinSeg (joinSeg (joinSeg (seg c41) (seg c42)) (joinSeg (seg c43) (seg c44))) (joinSeg (joinSeg (seg c45) (seg c46)) (joinSeg (seg c47) (seg c48))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c49) (seg c50)) (joinSeg (seg c51) (seg c52))) (joinSeg (joinSeg (seg c53) (seg c54)) (joinSeg (seg c55) (seg c56)))) (joinSeg (joinSeg (joinSeg (seg c57) (seg c58)) (joinSeg (seg c59) (seg c60))) (joinSeg (joinSeg (seg c61) (seg c62)) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65))))))))
