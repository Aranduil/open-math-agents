import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib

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

private theorem c0 : B 6145270 12 = true := by decide +kernel
private theorem c1 : B 6149366 12 = true := by decide +kernel
private theorem c2 : B 6153462 12 = true := by decide +kernel
private theorem c3 : B 6157558 12 = true := by decide +kernel
private theorem c4 : B 6161654 12 = true := by decide +kernel
private theorem c5 : B 6165750 12 = true := by decide +kernel
private theorem c6 : B 6169846 12 = true := by decide +kernel
private theorem c7 : B 6173942 12 = true := by decide +kernel
private theorem c8 : B 6178038 12 = true := by decide +kernel
private theorem c9 : B 6182134 12 = true := by decide +kernel
private theorem c10 : B 6186230 12 = true := by decide +kernel
private theorem c11 : B 6190326 12 = true := by decide +kernel
private theorem c12 : B 6194422 12 = true := by decide +kernel
private theorem c13 : B 6198518 12 = true := by decide +kernel
private theorem c14 : B 6202614 12 = true := by decide +kernel
private theorem c15 : B 6206710 12 = true := by decide +kernel
private theorem c16 : B 6210806 12 = true := by decide +kernel
private theorem c17 : B 6214902 12 = true := by decide +kernel
private theorem c18 : B 6218998 12 = true := by decide +kernel
private theorem c19 : B 6223094 12 = true := by decide +kernel
private theorem c20 : B 6227190 12 = true := by decide +kernel
private theorem c21 : B 6231286 12 = true := by decide +kernel
private theorem c22 : B 6235382 12 = true := by decide +kernel
private theorem c23 : B 6239478 12 = true := by decide +kernel
private theorem c24 : B 6243574 12 = true := by decide +kernel
private theorem c25 : B 6247670 12 = true := by decide +kernel
private theorem c26 : B 6251766 12 = true := by decide +kernel
private theorem c27 : B 6255862 12 = true := by decide +kernel
private theorem c28 : B 6259958 12 = true := by decide +kernel
private theorem c29 : B 6264054 12 = true := by decide +kernel
private theorem c30 : B 6268150 12 = true := by decide +kernel
private theorem c31 : B 6272246 12 = true := by decide +kernel
private theorem c32 : B 6276342 12 = true := by decide +kernel
private theorem c33 : B 6280438 12 = true := by decide +kernel
private theorem c34 : B 6284534 12 = true := by decide +kernel
private theorem c35 : B 6288630 12 = true := by decide +kernel
private theorem c36 : B 6292726 12 = true := by decide +kernel
private theorem c37 : B 6296822 12 = true := by decide +kernel
private theorem c38 : B 6300918 12 = true := by decide +kernel
private theorem c39 : B 6305014 12 = true := by decide +kernel
private theorem c40 : B 6309110 12 = true := by decide +kernel
private theorem c41 : B 6313206 12 = true := by decide +kernel
private theorem c42 : B 6317302 12 = true := by decide +kernel
private theorem c43 : B 6321398 12 = true := by decide +kernel
private theorem c44 : B 6325494 12 = true := by decide +kernel
private theorem c45 : B 6329590 12 = true := by decide +kernel
private theorem c46 : B 6333686 12 = true := by decide +kernel
private theorem c47 : B 6337782 12 = true := by decide +kernel
private theorem c48 : B 6341878 12 = true := by decide +kernel
private theorem c49 : B 6345974 12 = true := by decide +kernel
private theorem c50 : B 6350070 12 = true := by decide +kernel
private theorem c51 : B 6354166 12 = true := by decide +kernel
private theorem c52 : B 6358262 12 = true := by decide +kernel
private theorem c53 : B 6362358 12 = true := by decide +kernel
private theorem c54 : B 6366454 12 = true := by decide +kernel
private theorem c55 : B 6370550 12 = true := by decide +kernel
private theorem c56 : B 6374646 12 = true := by decide +kernel
private theorem c57 : B 6378742 12 = true := by decide +kernel
private theorem c58 : B 6382838 12 = true := by decide +kernel
private theorem c59 : B 6386934 12 = true := by decide +kernel
private theorem c60 : B 6391030 12 = true := by decide +kernel
private theorem c61 : B 6395126 12 = true := by decide +kernel
private theorem c62 : B 6399222 12 = true := by decide +kernel
private theorem c63 : B 6403318 12 = true := by decide +kernel
private theorem c64 : B 6407414 12 = true := by decide +kernel
private theorem c65 : B 6411510 12 = true := by decide +kernel
private theorem c66 : B 6415606 12 = true := by decide +kernel
private theorem c67 : B 6419702 12 = true := by decide +kernel
private theorem c68 : B 6423798 12 = true := by decide +kernel
private theorem c69 : B 6427894 12 = true := by decide +kernel
private theorem c70 : B 6431990 12 = true := by decide +kernel
private theorem c71 : B 6436086 12 = true := by decide +kernel
private theorem c72 : B 6440182 12 = true := by decide +kernel
private theorem c73 : B 6444278 12 = true := by decide +kernel
private theorem c74 : B 6448374 12 = true := by decide +kernel
private theorem c75 : B 6452470 12 = true := by decide +kernel
private theorem c76 : B 6456566 12 = true := by decide +kernel
private theorem c77 : B 6460662 12 = true := by decide +kernel
private theorem c78 : B 6464758 12 = true := by decide +kernel
private theorem c79 : B 6468854 12 = true := by decide +kernel
private theorem c80 : B 6472950 12 = true := by decide +kernel
private theorem c81 : B 6477046 11 = true := by decide +kernel
private theorem c82 : B 6479094 9 = true := by decide +kernel
private theorem c83 : B 6479606 6 = true := by decide +kernel
private theorem c84 : B 6479670 5 = true := by decide +kernel
private theorem c85 : B 6479702 4 = true := by decide +kernel
private theorem c86 : B 6479718 3 = true := by decide +kernel
private theorem c87 : B 6479726 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H2_R1_H4_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (seg c78)) (joinSeg (seg c79) (joinSeg (seg c80) (seg c81)))) (joinSeg (joinSeg (seg c82) (joinSeg (seg c83) (seg c84))) (joinSeg (seg c85) (joinSeg (seg c86) (seg c87))))))))
