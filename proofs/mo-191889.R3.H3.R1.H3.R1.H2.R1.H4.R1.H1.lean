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

private theorem c0 : B 5476351 12 = true := by decide +kernel
private theorem c1 : B 5480447 12 = true := by decide +kernel
private theorem c2 : B 5484543 12 = true := by decide +kernel
private theorem c3 : B 5488639 12 = true := by decide +kernel
private theorem c4 : B 5492735 12 = true := by decide +kernel
private theorem c5 : B 5496831 12 = true := by decide +kernel
private theorem c6 : B 5500927 12 = true := by decide +kernel
private theorem c7 : B 5505023 12 = true := by decide +kernel
private theorem c8 : B 5509119 12 = true := by decide +kernel
private theorem c9 : B 5513215 12 = true := by decide +kernel
private theorem c10 : B 5517311 12 = true := by decide +kernel
private theorem c11 : B 5521407 12 = true := by decide +kernel
private theorem c12 : B 5525503 12 = true := by decide +kernel
private theorem c13 : B 5529599 12 = true := by decide +kernel
private theorem c14 : B 5533695 12 = true := by decide +kernel
private theorem c15 : B 5537791 12 = true := by decide +kernel
private theorem c16 : B 5541887 12 = true := by decide +kernel
private theorem c17 : B 5545983 12 = true := by decide +kernel
private theorem c18 : B 5550079 12 = true := by decide +kernel
private theorem c19 : B 5554175 12 = true := by decide +kernel
private theorem c20 : B 5558271 12 = true := by decide +kernel
private theorem c21 : B 5562367 12 = true := by decide +kernel
private theorem c22 : B 5566463 12 = true := by decide +kernel
private theorem c23 : B 5570559 12 = true := by decide +kernel
private theorem c24 : B 5574655 12 = true := by decide +kernel
private theorem c25 : B 5578751 12 = true := by decide +kernel
private theorem c26 : B 5582847 12 = true := by decide +kernel
private theorem c27 : B 5586943 12 = true := by decide +kernel
private theorem c28 : B 5591039 12 = true := by decide +kernel
private theorem c29 : B 5595135 12 = true := by decide +kernel
private theorem c30 : B 5599231 12 = true := by decide +kernel
private theorem c31 : B 5603327 12 = true := by decide +kernel
private theorem c32 : B 5607423 12 = true := by decide +kernel
private theorem c33 : B 5611519 12 = true := by decide +kernel
private theorem c34 : B 5615615 12 = true := by decide +kernel
private theorem c35 : B 5619711 12 = true := by decide +kernel
private theorem c36 : B 5623807 12 = true := by decide +kernel
private theorem c37 : B 5627903 12 = true := by decide +kernel
private theorem c38 : B 5631999 12 = true := by decide +kernel
private theorem c39 : B 5636095 12 = true := by decide +kernel
private theorem c40 : B 5640191 12 = true := by decide +kernel
private theorem c41 : B 5644287 12 = true := by decide +kernel
private theorem c42 : B 5648383 12 = true := by decide +kernel
private theorem c43 : B 5652479 12 = true := by decide +kernel
private theorem c44 : B 5656575 12 = true := by decide +kernel
private theorem c45 : B 5660671 12 = true := by decide +kernel
private theorem c46 : B 5664767 12 = true := by decide +kernel
private theorem c47 : B 5668863 12 = true := by decide +kernel
private theorem c48 : B 5672959 12 = true := by decide +kernel
private theorem c49 : B 5677055 12 = true := by decide +kernel
private theorem c50 : B 5681151 12 = true := by decide +kernel
private theorem c51 : B 5685247 12 = true := by decide +kernel
private theorem c52 : B 5689343 12 = true := by decide +kernel
private theorem c53 : B 5693439 12 = true := by decide +kernel
private theorem c54 : B 5697535 12 = true := by decide +kernel
private theorem c55 : B 5701631 12 = true := by decide +kernel
private theorem c56 : B 5705727 12 = true := by decide +kernel
private theorem c57 : B 5709823 12 = true := by decide +kernel
private theorem c58 : B 5713919 12 = true := by decide +kernel
private theorem c59 : B 5718015 12 = true := by decide +kernel
private theorem c60 : B 5722111 12 = true := by decide +kernel
private theorem c61 : B 5726207 12 = true := by decide +kernel
private theorem c62 : B 5730303 12 = true := by decide +kernel
private theorem c63 : B 5734399 12 = true := by decide +kernel
private theorem c64 : B 5738495 12 = true := by decide +kernel
private theorem c65 : B 5742591 12 = true := by decide +kernel
private theorem c66 : B 5746687 12 = true := by decide +kernel
private theorem c67 : B 5750783 12 = true := by decide +kernel
private theorem c68 : B 5754879 12 = true := by decide +kernel
private theorem c69 : B 5758975 12 = true := by decide +kernel
private theorem c70 : B 5763071 12 = true := by decide +kernel
private theorem c71 : B 5767167 12 = true := by decide +kernel
private theorem c72 : B 5771263 12 = true := by decide +kernel
private theorem c73 : B 5775359 12 = true := by decide +kernel
private theorem c74 : B 5779455 12 = true := by decide +kernel
private theorem c75 : B 5783551 12 = true := by decide +kernel
private theorem c76 : B 5787647 12 = true := by decide +kernel
private theorem c77 : B 5791743 12 = true := by decide +kernel
private theorem c78 : B 5795839 12 = true := by decide +kernel
private theorem c79 : B 5799935 12 = true := by decide +kernel
private theorem c80 : B 5804031 12 = true := by decide +kernel
private theorem c81 : B 5808127 11 = true := by decide +kernel
private theorem c82 : B 5810175 9 = true := by decide +kernel
private theorem c83 : B 5810687 6 = true := by decide +kernel
private theorem c84 : B 5810751 5 = true := by decide +kernel
private theorem c85 : B 5810783 4 = true := by decide +kernel
private theorem c86 : B 5810799 3 = true := by decide +kernel
private theorem c87 : B 5810807 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H2_R1_H4_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (seg c78)) (joinSeg (seg c79) (joinSeg (seg c80) (seg c81)))) (joinSeg (joinSeg (seg c82) (joinSeg (seg c83) (seg c84))) (joinSeg (seg c85) (joinSeg (seg c86) (seg c87))))))))
