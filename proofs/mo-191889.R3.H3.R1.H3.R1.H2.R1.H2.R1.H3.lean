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

private theorem c0 : B 4472973 12 = true := by decide +kernel
private theorem c1 : B 4477069 12 = true := by decide +kernel
private theorem c2 : B 4481165 12 = true := by decide +kernel
private theorem c3 : B 4485261 12 = true := by decide +kernel
private theorem c4 : B 4489357 12 = true := by decide +kernel
private theorem c5 : B 4493453 12 = true := by decide +kernel
private theorem c6 : B 4497549 12 = true := by decide +kernel
private theorem c7 : B 4501645 12 = true := by decide +kernel
private theorem c8 : B 4505741 12 = true := by decide +kernel
private theorem c9 : B 4509837 12 = true := by decide +kernel
private theorem c10 : B 4513933 12 = true := by decide +kernel
private theorem c11 : B 4518029 12 = true := by decide +kernel
private theorem c12 : B 4522125 12 = true := by decide +kernel
private theorem c13 : B 4526221 12 = true := by decide +kernel
private theorem c14 : B 4530317 12 = true := by decide +kernel
private theorem c15 : B 4534413 12 = true := by decide +kernel
private theorem c16 : B 4538509 12 = true := by decide +kernel
private theorem c17 : B 4542605 12 = true := by decide +kernel
private theorem c18 : B 4546701 12 = true := by decide +kernel
private theorem c19 : B 4550797 12 = true := by decide +kernel
private theorem c20 : B 4554893 12 = true := by decide +kernel
private theorem c21 : B 4558989 12 = true := by decide +kernel
private theorem c22 : B 4563085 12 = true := by decide +kernel
private theorem c23 : B 4567181 12 = true := by decide +kernel
private theorem c24 : B 4571277 12 = true := by decide +kernel
private theorem c25 : B 4575373 12 = true := by decide +kernel
private theorem c26 : B 4579469 12 = true := by decide +kernel
private theorem c27 : B 4583565 12 = true := by decide +kernel
private theorem c28 : B 4587661 12 = true := by decide +kernel
private theorem c29 : B 4591757 12 = true := by decide +kernel
private theorem c30 : B 4595853 12 = true := by decide +kernel
private theorem c31 : B 4599949 12 = true := by decide +kernel
private theorem c32 : B 4604045 12 = true := by decide +kernel
private theorem c33 : B 4608141 12 = true := by decide +kernel
private theorem c34 : B 4612237 12 = true := by decide +kernel
private theorem c35 : B 4616333 12 = true := by decide +kernel
private theorem c36 : B 4620429 12 = true := by decide +kernel
private theorem c37 : B 4624525 12 = true := by decide +kernel
private theorem c38 : B 4628621 12 = true := by decide +kernel
private theorem c39 : B 4632717 12 = true := by decide +kernel
private theorem c40 : B 4636813 12 = true := by decide +kernel
private theorem c41 : B 4640909 12 = true := by decide +kernel
private theorem c42 : B 4645005 12 = true := by decide +kernel
private theorem c43 : B 4649101 12 = true := by decide +kernel
private theorem c44 : B 4653197 12 = true := by decide +kernel
private theorem c45 : B 4657293 12 = true := by decide +kernel
private theorem c46 : B 4661389 12 = true := by decide +kernel
private theorem c47 : B 4665485 12 = true := by decide +kernel
private theorem c48 : B 4669581 12 = true := by decide +kernel
private theorem c49 : B 4673677 12 = true := by decide +kernel
private theorem c50 : B 4677773 12 = true := by decide +kernel
private theorem c51 : B 4681869 12 = true := by decide +kernel
private theorem c52 : B 4685965 12 = true := by decide +kernel
private theorem c53 : B 4690061 12 = true := by decide +kernel
private theorem c54 : B 4694157 12 = true := by decide +kernel
private theorem c55 : B 4698253 12 = true := by decide +kernel
private theorem c56 : B 4702349 12 = true := by decide +kernel
private theorem c57 : B 4706445 12 = true := by decide +kernel
private theorem c58 : B 4710541 12 = true := by decide +kernel
private theorem c59 : B 4714637 12 = true := by decide +kernel
private theorem c60 : B 4718733 12 = true := by decide +kernel
private theorem c61 : B 4722829 12 = true := by decide +kernel
private theorem c62 : B 4726925 12 = true := by decide +kernel
private theorem c63 : B 4731021 12 = true := by decide +kernel
private theorem c64 : B 4735117 12 = true := by decide +kernel
private theorem c65 : B 4739213 12 = true := by decide +kernel
private theorem c66 : B 4743309 12 = true := by decide +kernel
private theorem c67 : B 4747405 12 = true := by decide +kernel
private theorem c68 : B 4751501 12 = true := by decide +kernel
private theorem c69 : B 4755597 12 = true := by decide +kernel
private theorem c70 : B 4759693 12 = true := by decide +kernel
private theorem c71 : B 4763789 12 = true := by decide +kernel
private theorem c72 : B 4767885 12 = true := by decide +kernel
private theorem c73 : B 4771981 12 = true := by decide +kernel
private theorem c74 : B 4776077 12 = true := by decide +kernel
private theorem c75 : B 4780173 12 = true := by decide +kernel
private theorem c76 : B 4784269 12 = true := by decide +kernel
private theorem c77 : B 4788365 12 = true := by decide +kernel
private theorem c78 : B 4792461 12 = true := by decide +kernel
private theorem c79 : B 4796557 12 = true := by decide +kernel
private theorem c80 : B 4800653 12 = true := by decide +kernel
private theorem c81 : B 4804749 11 = true := by decide +kernel
private theorem c82 : B 4806797 9 = true := by decide +kernel
private theorem c83 : B 4807309 6 = true := by decide +kernel
private theorem c84 : B 4807373 5 = true := by decide +kernel
private theorem c85 : B 4807405 4 = true := by decide +kernel
private theorem c86 : B 4807421 3 = true := by decide +kernel
private theorem c87 : B 4807429 1 = true := by decide +kernel
private theorem c88 : B 4807431 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H2_R1_H2_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))) (joinSeg (seg c80) (joinSeg (seg c81) (seg c82)))) (joinSeg (joinSeg (seg c83) (joinSeg (seg c84) (seg c85))) (joinSeg (seg c86) (joinSeg (seg c87) (seg c88))))))))
