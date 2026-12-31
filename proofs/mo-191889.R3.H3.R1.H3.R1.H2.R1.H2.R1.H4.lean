import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H2_R1_H2_R1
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

private theorem c0 : B 4807432 12 = true := by decide +kernel
private theorem c1 : B 4811528 12 = true := by decide +kernel
private theorem c2 : B 4815624 12 = true := by decide +kernel
private theorem c3 : B 4819720 12 = true := by decide +kernel
private theorem c4 : B 4823816 12 = true := by decide +kernel
private theorem c5 : B 4827912 12 = true := by decide +kernel
private theorem c6 : B 4832008 12 = true := by decide +kernel
private theorem c7 : B 4836104 12 = true := by decide +kernel
private theorem c8 : B 4840200 12 = true := by decide +kernel
private theorem c9 : B 4844296 12 = true := by decide +kernel
private theorem c10 : B 4848392 12 = true := by decide +kernel
private theorem c11 : B 4852488 12 = true := by decide +kernel
private theorem c12 : B 4856584 12 = true := by decide +kernel
private theorem c13 : B 4860680 12 = true := by decide +kernel
private theorem c14 : B 4864776 12 = true := by decide +kernel
private theorem c15 : B 4868872 12 = true := by decide +kernel
private theorem c16 : B 4872968 12 = true := by decide +kernel
private theorem c17 : B 4877064 12 = true := by decide +kernel
private theorem c18 : B 4881160 12 = true := by decide +kernel
private theorem c19 : B 4885256 12 = true := by decide +kernel
private theorem c20 : B 4889352 12 = true := by decide +kernel
private theorem c21 : B 4893448 12 = true := by decide +kernel
private theorem c22 : B 4897544 12 = true := by decide +kernel
private theorem c23 : B 4901640 12 = true := by decide +kernel
private theorem c24 : B 4905736 12 = true := by decide +kernel
private theorem c25 : B 4909832 12 = true := by decide +kernel
private theorem c26 : B 4913928 12 = true := by decide +kernel
private theorem c27 : B 4918024 12 = true := by decide +kernel
private theorem c28 : B 4922120 12 = true := by decide +kernel
private theorem c29 : B 4926216 12 = true := by decide +kernel
private theorem c30 : B 4930312 12 = true := by decide +kernel
private theorem c31 : B 4934408 12 = true := by decide +kernel
private theorem c32 : B 4938504 12 = true := by decide +kernel
private theorem c33 : B 4942600 12 = true := by decide +kernel
private theorem c34 : B 4946696 12 = true := by decide +kernel
private theorem c35 : B 4950792 12 = true := by decide +kernel
private theorem c36 : B 4954888 12 = true := by decide +kernel
private theorem c37 : B 4958984 12 = true := by decide +kernel
private theorem c38 : B 4963080 12 = true := by decide +kernel
private theorem c39 : B 4967176 12 = true := by decide +kernel
private theorem c40 : B 4971272 12 = true := by decide +kernel
private theorem c41 : B 4975368 12 = true := by decide +kernel
private theorem c42 : B 4979464 12 = true := by decide +kernel
private theorem c43 : B 4983560 12 = true := by decide +kernel
private theorem c44 : B 4987656 12 = true := by decide +kernel
private theorem c45 : B 4991752 12 = true := by decide +kernel
private theorem c46 : B 4995848 12 = true := by decide +kernel
private theorem c47 : B 4999944 12 = true := by decide +kernel
private theorem c48 : B 5004040 12 = true := by decide +kernel
private theorem c49 : B 5008136 12 = true := by decide +kernel
private theorem c50 : B 5012232 12 = true := by decide +kernel
private theorem c51 : B 5016328 12 = true := by decide +kernel
private theorem c52 : B 5020424 12 = true := by decide +kernel
private theorem c53 : B 5024520 12 = true := by decide +kernel
private theorem c54 : B 5028616 12 = true := by decide +kernel
private theorem c55 : B 5032712 12 = true := by decide +kernel
private theorem c56 : B 5036808 12 = true := by decide +kernel
private theorem c57 : B 5040904 12 = true := by decide +kernel
private theorem c58 : B 5045000 12 = true := by decide +kernel
private theorem c59 : B 5049096 12 = true := by decide +kernel
private theorem c60 : B 5053192 12 = true := by decide +kernel
private theorem c61 : B 5057288 12 = true := by decide +kernel
private theorem c62 : B 5061384 12 = true := by decide +kernel
private theorem c63 : B 5065480 12 = true := by decide +kernel
private theorem c64 : B 5069576 12 = true := by decide +kernel
private theorem c65 : B 5073672 12 = true := by decide +kernel
private theorem c66 : B 5077768 12 = true := by decide +kernel
private theorem c67 : B 5081864 12 = true := by decide +kernel
private theorem c68 : B 5085960 12 = true := by decide +kernel
private theorem c69 : B 5090056 12 = true := by decide +kernel
private theorem c70 : B 5094152 12 = true := by decide +kernel
private theorem c71 : B 5098248 12 = true := by decide +kernel
private theorem c72 : B 5102344 12 = true := by decide +kernel
private theorem c73 : B 5106440 12 = true := by decide +kernel
private theorem c74 : B 5110536 12 = true := by decide +kernel
private theorem c75 : B 5114632 12 = true := by decide +kernel
private theorem c76 : B 5118728 12 = true := by decide +kernel
private theorem c77 : B 5122824 12 = true := by decide +kernel
private theorem c78 : B 5126920 12 = true := by decide +kernel
private theorem c79 : B 5131016 12 = true := by decide +kernel
private theorem c80 : B 5135112 12 = true := by decide +kernel
private theorem c81 : B 5139208 11 = true := by decide +kernel
private theorem c82 : B 5141256 9 = true := by decide +kernel
private theorem c83 : B 5141768 6 = true := by decide +kernel
private theorem c84 : B 5141832 5 = true := by decide +kernel
private theorem c85 : B 5141864 4 = true := by decide +kernel
private theorem c86 : B 5141880 3 = true := by decide +kernel
private theorem c87 : B 5141888 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H2_R1_H2_R1.H4 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (seg c78)) (joinSeg (seg c79) (joinSeg (seg c80) (seg c81)))) (joinSeg (joinSeg (seg c82) (joinSeg (seg c83) (seg c84))) (joinSeg (seg c85) (joinSeg (seg c86) (seg c87))))))))
