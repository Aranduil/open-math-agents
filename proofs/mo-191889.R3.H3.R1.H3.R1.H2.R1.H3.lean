import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H2_R1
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

private theorem c0 : B 5141892 12 = true := by decide +kernel
private theorem c1 : B 5145988 12 = true := by decide +kernel
private theorem c2 : B 5150084 12 = true := by decide +kernel
private theorem c3 : B 5154180 12 = true := by decide +kernel
private theorem c4 : B 5158276 12 = true := by decide +kernel
private theorem c5 : B 5162372 12 = true := by decide +kernel
private theorem c6 : B 5166468 12 = true := by decide +kernel
private theorem c7 : B 5170564 12 = true := by decide +kernel
private theorem c8 : B 5174660 12 = true := by decide +kernel
private theorem c9 : B 5178756 12 = true := by decide +kernel
private theorem c10 : B 5182852 12 = true := by decide +kernel
private theorem c11 : B 5186948 12 = true := by decide +kernel
private theorem c12 : B 5191044 12 = true := by decide +kernel
private theorem c13 : B 5195140 12 = true := by decide +kernel
private theorem c14 : B 5199236 12 = true := by decide +kernel
private theorem c15 : B 5203332 12 = true := by decide +kernel
private theorem c16 : B 5207428 12 = true := by decide +kernel
private theorem c17 : B 5211524 12 = true := by decide +kernel
private theorem c18 : B 5215620 12 = true := by decide +kernel
private theorem c19 : B 5219716 12 = true := by decide +kernel
private theorem c20 : B 5223812 12 = true := by decide +kernel
private theorem c21 : B 5227908 12 = true := by decide +kernel
private theorem c22 : B 5232004 12 = true := by decide +kernel
private theorem c23 : B 5236100 12 = true := by decide +kernel
private theorem c24 : B 5240196 12 = true := by decide +kernel
private theorem c25 : B 5244292 12 = true := by decide +kernel
private theorem c26 : B 5248388 12 = true := by decide +kernel
private theorem c27 : B 5252484 12 = true := by decide +kernel
private theorem c28 : B 5256580 12 = true := by decide +kernel
private theorem c29 : B 5260676 12 = true := by decide +kernel
private theorem c30 : B 5264772 12 = true := by decide +kernel
private theorem c31 : B 5268868 12 = true := by decide +kernel
private theorem c32 : B 5272964 12 = true := by decide +kernel
private theorem c33 : B 5277060 12 = true := by decide +kernel
private theorem c34 : B 5281156 12 = true := by decide +kernel
private theorem c35 : B 5285252 12 = true := by decide +kernel
private theorem c36 : B 5289348 12 = true := by decide +kernel
private theorem c37 : B 5293444 12 = true := by decide +kernel
private theorem c38 : B 5297540 12 = true := by decide +kernel
private theorem c39 : B 5301636 12 = true := by decide +kernel
private theorem c40 : B 5305732 12 = true := by decide +kernel
private theorem c41 : B 5309828 12 = true := by decide +kernel
private theorem c42 : B 5313924 12 = true := by decide +kernel
private theorem c43 : B 5318020 12 = true := by decide +kernel
private theorem c44 : B 5322116 12 = true := by decide +kernel
private theorem c45 : B 5326212 12 = true := by decide +kernel
private theorem c46 : B 5330308 12 = true := by decide +kernel
private theorem c47 : B 5334404 12 = true := by decide +kernel
private theorem c48 : B 5338500 12 = true := by decide +kernel
private theorem c49 : B 5342596 12 = true := by decide +kernel
private theorem c50 : B 5346692 12 = true := by decide +kernel
private theorem c51 : B 5350788 12 = true := by decide +kernel
private theorem c52 : B 5354884 12 = true := by decide +kernel
private theorem c53 : B 5358980 12 = true := by decide +kernel
private theorem c54 : B 5363076 12 = true := by decide +kernel
private theorem c55 : B 5367172 12 = true := by decide +kernel
private theorem c56 : B 5371268 12 = true := by decide +kernel
private theorem c57 : B 5375364 12 = true := by decide +kernel
private theorem c58 : B 5379460 12 = true := by decide +kernel
private theorem c59 : B 5383556 12 = true := by decide +kernel
private theorem c60 : B 5387652 12 = true := by decide +kernel
private theorem c61 : B 5391748 12 = true := by decide +kernel
private theorem c62 : B 5395844 12 = true := by decide +kernel
private theorem c63 : B 5399940 12 = true := by decide +kernel
private theorem c64 : B 5404036 12 = true := by decide +kernel
private theorem c65 : B 5408132 12 = true := by decide +kernel
private theorem c66 : B 5412228 12 = true := by decide +kernel
private theorem c67 : B 5416324 12 = true := by decide +kernel
private theorem c68 : B 5420420 12 = true := by decide +kernel
private theorem c69 : B 5424516 12 = true := by decide +kernel
private theorem c70 : B 5428612 12 = true := by decide +kernel
private theorem c71 : B 5432708 12 = true := by decide +kernel
private theorem c72 : B 5436804 12 = true := by decide +kernel
private theorem c73 : B 5440900 12 = true := by decide +kernel
private theorem c74 : B 5444996 12 = true := by decide +kernel
private theorem c75 : B 5449092 12 = true := by decide +kernel
private theorem c76 : B 5453188 12 = true := by decide +kernel
private theorem c77 : B 5457284 12 = true := by decide +kernel
private theorem c78 : B 5461380 12 = true := by decide +kernel
private theorem c79 : B 5465476 12 = true := by decide +kernel
private theorem c80 : B 5469572 12 = true := by decide +kernel
private theorem c81 : B 5473668 11 = true := by decide +kernel
private theorem c82 : B 5475716 9 = true := by decide +kernel
private theorem c83 : B 5476228 6 = true := by decide +kernel
private theorem c84 : B 5476292 5 = true := by decide +kernel
private theorem c85 : B 5476324 4 = true := by decide +kernel
private theorem c86 : B 5476340 3 = true := by decide +kernel
private theorem c87 : B 5476348 1 = true := by decide +kernel
private theorem c88 : B 5476350 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H2_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))) (joinSeg (seg c80) (joinSeg (seg c81) (seg c82)))) (joinSeg (joinSeg (seg c83) (joinSeg (seg c84) (seg c85))) (joinSeg (seg c86) (joinSeg (seg c87) (seg c88))))))))
