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

private theorem c0 : B 10493243 12 = true := by decide +kernel
private theorem c1 : B 10497339 12 = true := by decide +kernel
private theorem c2 : B 10501435 12 = true := by decide +kernel
private theorem c3 : B 10505531 12 = true := by decide +kernel
private theorem c4 : B 10509627 12 = true := by decide +kernel
private theorem c5 : B 10513723 12 = true := by decide +kernel
private theorem c6 : B 10517819 12 = true := by decide +kernel
private theorem c7 : B 10521915 12 = true := by decide +kernel
private theorem c8 : B 10526011 12 = true := by decide +kernel
private theorem c9 : B 10530107 12 = true := by decide +kernel
private theorem c10 : B 10534203 12 = true := by decide +kernel
private theorem c11 : B 10538299 12 = true := by decide +kernel
private theorem c12 : B 10542395 12 = true := by decide +kernel
private theorem c13 : B 10546491 12 = true := by decide +kernel
private theorem c14 : B 10550587 12 = true := by decide +kernel
private theorem c15 : B 10554683 12 = true := by decide +kernel
private theorem c16 : B 10558779 12 = true := by decide +kernel
private theorem c17 : B 10562875 12 = true := by decide +kernel
private theorem c18 : B 10566971 12 = true := by decide +kernel
private theorem c19 : B 10571067 12 = true := by decide +kernel
private theorem c20 : B 10575163 12 = true := by decide +kernel
private theorem c21 : B 10579259 12 = true := by decide +kernel
private theorem c22 : B 10583355 12 = true := by decide +kernel
private theorem c23 : B 10587451 12 = true := by decide +kernel
private theorem c24 : B 10591547 12 = true := by decide +kernel
private theorem c25 : B 10595643 12 = true := by decide +kernel
private theorem c26 : B 10599739 12 = true := by decide +kernel
private theorem c27 : B 10603835 12 = true := by decide +kernel
private theorem c28 : B 10607931 12 = true := by decide +kernel
private theorem c29 : B 10612027 12 = true := by decide +kernel
private theorem c30 : B 10616123 12 = true := by decide +kernel
private theorem c31 : B 10620219 12 = true := by decide +kernel
private theorem c32 : B 10624315 12 = true := by decide +kernel
private theorem c33 : B 10628411 12 = true := by decide +kernel
private theorem c34 : B 10632507 12 = true := by decide +kernel
private theorem c35 : B 10636603 12 = true := by decide +kernel
private theorem c36 : B 10640699 12 = true := by decide +kernel
private theorem c37 : B 10644795 12 = true := by decide +kernel
private theorem c38 : B 10648891 12 = true := by decide +kernel
private theorem c39 : B 10652987 12 = true := by decide +kernel
private theorem c40 : B 10657083 12 = true := by decide +kernel
private theorem c41 : B 10661179 12 = true := by decide +kernel
private theorem c42 : B 10665275 12 = true := by decide +kernel
private theorem c43 : B 10669371 12 = true := by decide +kernel
private theorem c44 : B 10673467 12 = true := by decide +kernel
private theorem c45 : B 10677563 12 = true := by decide +kernel
private theorem c46 : B 10681659 12 = true := by decide +kernel
private theorem c47 : B 10685755 12 = true := by decide +kernel
private theorem c48 : B 10689851 12 = true := by decide +kernel
private theorem c49 : B 10693947 12 = true := by decide +kernel
private theorem c50 : B 10698043 12 = true := by decide +kernel
private theorem c51 : B 10702139 12 = true := by decide +kernel
private theorem c52 : B 10706235 12 = true := by decide +kernel
private theorem c53 : B 10710331 12 = true := by decide +kernel
private theorem c54 : B 10714427 12 = true := by decide +kernel
private theorem c55 : B 10718523 12 = true := by decide +kernel
private theorem c56 : B 10722619 12 = true := by decide +kernel
private theorem c57 : B 10726715 12 = true := by decide +kernel
private theorem c58 : B 10730811 12 = true := by decide +kernel
private theorem c59 : B 10734907 12 = true := by decide +kernel
private theorem c60 : B 10739003 12 = true := by decide +kernel
private theorem c61 : B 10743099 12 = true := by decide +kernel
private theorem c62 : B 10747195 12 = true := by decide +kernel
private theorem c63 : B 10751291 12 = true := by decide +kernel
private theorem c64 : B 10755387 12 = true := by decide +kernel
private theorem c65 : B 10759483 12 = true := by decide +kernel
private theorem c66 : B 10763579 12 = true := by decide +kernel
private theorem c67 : B 10767675 12 = true := by decide +kernel
private theorem c68 : B 10771771 12 = true := by decide +kernel
private theorem c69 : B 10775867 12 = true := by decide +kernel
private theorem c70 : B 10779963 12 = true := by decide +kernel
private theorem c71 : B 10784059 12 = true := by decide +kernel
private theorem c72 : B 10788155 12 = true := by decide +kernel
private theorem c73 : B 10792251 12 = true := by decide +kernel
private theorem c74 : B 10796347 12 = true := by decide +kernel
private theorem c75 : B 10800443 12 = true := by decide +kernel
private theorem c76 : B 10804539 12 = true := by decide +kernel
private theorem c77 : B 10808635 12 = true := by decide +kernel
private theorem c78 : B 10812731 12 = true := by decide +kernel
private theorem c79 : B 10816827 12 = true := by decide +kernel
private theorem c80 : B 10820923 12 = true := by decide +kernel
private theorem c81 : B 10825019 11 = true := by decide +kernel
private theorem c82 : B 10827067 9 = true := by decide +kernel
private theorem c83 : B 10827579 6 = true := by decide +kernel
private theorem c84 : B 10827643 5 = true := by decide +kernel
private theorem c85 : B 10827675 4 = true := by decide +kernel
private theorem c86 : B 10827691 3 = true := by decide +kernel
private theorem c87 : B 10827699 2 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H4_R1_H2_R1.H4 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (seg c78)) (joinSeg (seg c79) (joinSeg (seg c80) (seg c81)))) (joinSeg (joinSeg (seg c82) (joinSeg (seg c83) (seg c84))) (joinSeg (seg c85) (joinSeg (seg c86) (seg c87))))))))
