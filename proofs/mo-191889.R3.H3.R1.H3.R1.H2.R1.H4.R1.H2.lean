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

private theorem c0 : B 5810811 12 = true := by decide +kernel
private theorem c1 : B 5814907 12 = true := by decide +kernel
private theorem c2 : B 5819003 12 = true := by decide +kernel
private theorem c3 : B 5823099 12 = true := by decide +kernel
private theorem c4 : B 5827195 12 = true := by decide +kernel
private theorem c5 : B 5831291 12 = true := by decide +kernel
private theorem c6 : B 5835387 12 = true := by decide +kernel
private theorem c7 : B 5839483 12 = true := by decide +kernel
private theorem c8 : B 5843579 12 = true := by decide +kernel
private theorem c9 : B 5847675 12 = true := by decide +kernel
private theorem c10 : B 5851771 12 = true := by decide +kernel
private theorem c11 : B 5855867 12 = true := by decide +kernel
private theorem c12 : B 5859963 12 = true := by decide +kernel
private theorem c13 : B 5864059 12 = true := by decide +kernel
private theorem c14 : B 5868155 12 = true := by decide +kernel
private theorem c15 : B 5872251 12 = true := by decide +kernel
private theorem c16 : B 5876347 12 = true := by decide +kernel
private theorem c17 : B 5880443 12 = true := by decide +kernel
private theorem c18 : B 5884539 12 = true := by decide +kernel
private theorem c19 : B 5888635 12 = true := by decide +kernel
private theorem c20 : B 5892731 12 = true := by decide +kernel
private theorem c21 : B 5896827 12 = true := by decide +kernel
private theorem c22 : B 5900923 12 = true := by decide +kernel
private theorem c23 : B 5905019 12 = true := by decide +kernel
private theorem c24 : B 5909115 12 = true := by decide +kernel
private theorem c25 : B 5913211 12 = true := by decide +kernel
private theorem c26 : B 5917307 12 = true := by decide +kernel
private theorem c27 : B 5921403 12 = true := by decide +kernel
private theorem c28 : B 5925499 12 = true := by decide +kernel
private theorem c29 : B 5929595 12 = true := by decide +kernel
private theorem c30 : B 5933691 12 = true := by decide +kernel
private theorem c31 : B 5937787 12 = true := by decide +kernel
private theorem c32 : B 5941883 12 = true := by decide +kernel
private theorem c33 : B 5945979 12 = true := by decide +kernel
private theorem c34 : B 5950075 12 = true := by decide +kernel
private theorem c35 : B 5954171 12 = true := by decide +kernel
private theorem c36 : B 5958267 12 = true := by decide +kernel
private theorem c37 : B 5962363 12 = true := by decide +kernel
private theorem c38 : B 5966459 12 = true := by decide +kernel
private theorem c39 : B 5970555 12 = true := by decide +kernel
private theorem c40 : B 5974651 12 = true := by decide +kernel
private theorem c41 : B 5978747 12 = true := by decide +kernel
private theorem c42 : B 5982843 12 = true := by decide +kernel
private theorem c43 : B 5986939 12 = true := by decide +kernel
private theorem c44 : B 5991035 12 = true := by decide +kernel
private theorem c45 : B 5995131 12 = true := by decide +kernel
private theorem c46 : B 5999227 12 = true := by decide +kernel
private theorem c47 : B 6003323 12 = true := by decide +kernel
private theorem c48 : B 6007419 12 = true := by decide +kernel
private theorem c49 : B 6011515 12 = true := by decide +kernel
private theorem c50 : B 6015611 12 = true := by decide +kernel
private theorem c51 : B 6019707 12 = true := by decide +kernel
private theorem c52 : B 6023803 12 = true := by decide +kernel
private theorem c53 : B 6027899 12 = true := by decide +kernel
private theorem c54 : B 6031995 12 = true := by decide +kernel
private theorem c55 : B 6036091 12 = true := by decide +kernel
private theorem c56 : B 6040187 12 = true := by decide +kernel
private theorem c57 : B 6044283 12 = true := by decide +kernel
private theorem c58 : B 6048379 12 = true := by decide +kernel
private theorem c59 : B 6052475 12 = true := by decide +kernel
private theorem c60 : B 6056571 12 = true := by decide +kernel
private theorem c61 : B 6060667 12 = true := by decide +kernel
private theorem c62 : B 6064763 12 = true := by decide +kernel
private theorem c63 : B 6068859 12 = true := by decide +kernel
private theorem c64 : B 6072955 12 = true := by decide +kernel
private theorem c65 : B 6077051 12 = true := by decide +kernel
private theorem c66 : B 6081147 12 = true := by decide +kernel
private theorem c67 : B 6085243 12 = true := by decide +kernel
private theorem c68 : B 6089339 12 = true := by decide +kernel
private theorem c69 : B 6093435 12 = true := by decide +kernel
private theorem c70 : B 6097531 12 = true := by decide +kernel
private theorem c71 : B 6101627 12 = true := by decide +kernel
private theorem c72 : B 6105723 12 = true := by decide +kernel
private theorem c73 : B 6109819 12 = true := by decide +kernel
private theorem c74 : B 6113915 12 = true := by decide +kernel
private theorem c75 : B 6118011 12 = true := by decide +kernel
private theorem c76 : B 6122107 12 = true := by decide +kernel
private theorem c77 : B 6126203 12 = true := by decide +kernel
private theorem c78 : B 6130299 12 = true := by decide +kernel
private theorem c79 : B 6134395 12 = true := by decide +kernel
private theorem c80 : B 6138491 12 = true := by decide +kernel
private theorem c81 : B 6142587 11 = true := by decide +kernel
private theorem c82 : B 6144635 9 = true := by decide +kernel
private theorem c83 : B 6145147 6 = true := by decide +kernel
private theorem c84 : B 6145211 5 = true := by decide +kernel
private theorem c85 : B 6145243 4 = true := by decide +kernel
private theorem c86 : B 6145259 3 = true := by decide +kernel
private theorem c87 : B 6145267 1 = true := by decide +kernel
private theorem c88 : B 6145269 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H2_R1_H4_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))) (joinSeg (seg c80) (joinSeg (seg c81) (seg c82)))) (joinSeg (joinSeg (seg c83) (joinSeg (seg c84) (seg c85))) (joinSeg (seg c86) (joinSeg (seg c87) (seg c88))))))))
