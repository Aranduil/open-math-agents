import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H2_R1_H4_R1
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

private theorem c0 : B 6479730 12 = true := by decide +kernel
private theorem c1 : B 6483826 12 = true := by decide +kernel
private theorem c2 : B 6487922 12 = true := by decide +kernel
private theorem c3 : B 6492018 12 = true := by decide +kernel
private theorem c4 : B 6496114 12 = true := by decide +kernel
private theorem c5 : B 6500210 12 = true := by decide +kernel
private theorem c6 : B 6504306 12 = true := by decide +kernel
private theorem c7 : B 6508402 12 = true := by decide +kernel
private theorem c8 : B 6512498 12 = true := by decide +kernel
private theorem c9 : B 6516594 12 = true := by decide +kernel
private theorem c10 : B 6520690 12 = true := by decide +kernel
private theorem c11 : B 6524786 12 = true := by decide +kernel
private theorem c12 : B 6528882 12 = true := by decide +kernel
private theorem c13 : B 6532978 12 = true := by decide +kernel
private theorem c14 : B 6537074 12 = true := by decide +kernel
private theorem c15 : B 6541170 12 = true := by decide +kernel
private theorem c16 : B 6545266 12 = true := by decide +kernel
private theorem c17 : B 6549362 12 = true := by decide +kernel
private theorem c18 : B 6553458 12 = true := by decide +kernel
private theorem c19 : B 6557554 12 = true := by decide +kernel
private theorem c20 : B 6561650 12 = true := by decide +kernel
private theorem c21 : B 6565746 12 = true := by decide +kernel
private theorem c22 : B 6569842 12 = true := by decide +kernel
private theorem c23 : B 6573938 12 = true := by decide +kernel
private theorem c24 : B 6578034 12 = true := by decide +kernel
private theorem c25 : B 6582130 12 = true := by decide +kernel
private theorem c26 : B 6586226 12 = true := by decide +kernel
private theorem c27 : B 6590322 12 = true := by decide +kernel
private theorem c28 : B 6594418 12 = true := by decide +kernel
private theorem c29 : B 6598514 12 = true := by decide +kernel
private theorem c30 : B 6602610 12 = true := by decide +kernel
private theorem c31 : B 6606706 12 = true := by decide +kernel
private theorem c32 : B 6610802 12 = true := by decide +kernel
private theorem c33 : B 6614898 12 = true := by decide +kernel
private theorem c34 : B 6618994 12 = true := by decide +kernel
private theorem c35 : B 6623090 12 = true := by decide +kernel
private theorem c36 : B 6627186 12 = true := by decide +kernel
private theorem c37 : B 6631282 12 = true := by decide +kernel
private theorem c38 : B 6635378 12 = true := by decide +kernel
private theorem c39 : B 6639474 12 = true := by decide +kernel
private theorem c40 : B 6643570 12 = true := by decide +kernel
private theorem c41 : B 6647666 12 = true := by decide +kernel
private theorem c42 : B 6651762 12 = true := by decide +kernel
private theorem c43 : B 6655858 12 = true := by decide +kernel
private theorem c44 : B 6659954 12 = true := by decide +kernel
private theorem c45 : B 6664050 12 = true := by decide +kernel
private theorem c46 : B 6668146 12 = true := by decide +kernel
private theorem c47 : B 6672242 12 = true := by decide +kernel
private theorem c48 : B 6676338 12 = true := by decide +kernel
private theorem c49 : B 6680434 12 = true := by decide +kernel
private theorem c50 : B 6684530 12 = true := by decide +kernel
private theorem c51 : B 6688626 12 = true := by decide +kernel
private theorem c52 : B 6692722 12 = true := by decide +kernel
private theorem c53 : B 6696818 12 = true := by decide +kernel
private theorem c54 : B 6700914 12 = true := by decide +kernel
private theorem c55 : B 6705010 12 = true := by decide +kernel
private theorem c56 : B 6709106 12 = true := by decide +kernel
private theorem c57 : B 6713202 12 = true := by decide +kernel
private theorem c58 : B 6717298 12 = true := by decide +kernel
private theorem c59 : B 6721394 12 = true := by decide +kernel
private theorem c60 : B 6725490 12 = true := by decide +kernel
private theorem c61 : B 6729586 12 = true := by decide +kernel
private theorem c62 : B 6733682 12 = true := by decide +kernel
private theorem c63 : B 6737778 12 = true := by decide +kernel
private theorem c64 : B 6741874 12 = true := by decide +kernel
private theorem c65 : B 6745970 12 = true := by decide +kernel
private theorem c66 : B 6750066 12 = true := by decide +kernel
private theorem c67 : B 6754162 12 = true := by decide +kernel
private theorem c68 : B 6758258 12 = true := by decide +kernel
private theorem c69 : B 6762354 12 = true := by decide +kernel
private theorem c70 : B 6766450 12 = true := by decide +kernel
private theorem c71 : B 6770546 12 = true := by decide +kernel
private theorem c72 : B 6774642 12 = true := by decide +kernel
private theorem c73 : B 6778738 12 = true := by decide +kernel
private theorem c74 : B 6782834 12 = true := by decide +kernel
private theorem c75 : B 6786930 12 = true := by decide +kernel
private theorem c76 : B 6791026 12 = true := by decide +kernel
private theorem c77 : B 6795122 12 = true := by decide +kernel
private theorem c78 : B 6799218 12 = true := by decide +kernel
private theorem c79 : B 6803314 12 = true := by decide +kernel
private theorem c80 : B 6807410 12 = true := by decide +kernel
private theorem c81 : B 6811506 11 = true := by decide +kernel
private theorem c82 : B 6813554 9 = true := by decide +kernel
private theorem c83 : B 6814066 6 = true := by decide +kernel
private theorem c84 : B 6814130 5 = true := by decide +kernel
private theorem c85 : B 6814162 4 = true := by decide +kernel
private theorem c86 : B 6814178 3 = true := by decide +kernel
private theorem c87 : B 6814186 1 = true := by decide +kernel
private theorem c88 : B 6814188 0 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H2_R1_H4_R1.H4 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))) (joinSeg (seg c80) (joinSeg (seg c81) (seg c82)))) (joinSeg (joinSeg (seg c83) (joinSeg (seg c84) (seg c85))) (joinSeg (seg c86) (joinSeg (seg c87) (seg c88))))))))
