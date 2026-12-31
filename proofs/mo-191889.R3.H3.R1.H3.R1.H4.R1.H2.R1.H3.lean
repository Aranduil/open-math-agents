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

private theorem c0 : B 10158784 12 = true := by decide +kernel
private theorem c1 : B 10162880 12 = true := by decide +kernel
private theorem c2 : B 10166976 12 = true := by decide +kernel
private theorem c3 : B 10171072 12 = true := by decide +kernel
private theorem c4 : B 10175168 12 = true := by decide +kernel
private theorem c5 : B 10179264 12 = true := by decide +kernel
private theorem c6 : B 10183360 12 = true := by decide +kernel
private theorem c7 : B 10187456 12 = true := by decide +kernel
private theorem c8 : B 10191552 12 = true := by decide +kernel
private theorem c9 : B 10195648 12 = true := by decide +kernel
private theorem c10 : B 10199744 12 = true := by decide +kernel
private theorem c11 : B 10203840 12 = true := by decide +kernel
private theorem c12 : B 10207936 12 = true := by decide +kernel
private theorem c13 : B 10212032 12 = true := by decide +kernel
private theorem c14 : B 10216128 12 = true := by decide +kernel
private theorem c15 : B 10220224 12 = true := by decide +kernel
private theorem c16 : B 10224320 12 = true := by decide +kernel
private theorem c17 : B 10228416 12 = true := by decide +kernel
private theorem c18 : B 10232512 12 = true := by decide +kernel
private theorem c19 : B 10236608 12 = true := by decide +kernel
private theorem c20 : B 10240704 12 = true := by decide +kernel
private theorem c21 : B 10244800 12 = true := by decide +kernel
private theorem c22 : B 10248896 12 = true := by decide +kernel
private theorem c23 : B 10252992 12 = true := by decide +kernel
private theorem c24 : B 10257088 12 = true := by decide +kernel
private theorem c25 : B 10261184 12 = true := by decide +kernel
private theorem c26 : B 10265280 12 = true := by decide +kernel
private theorem c27 : B 10269376 12 = true := by decide +kernel
private theorem c28 : B 10273472 12 = true := by decide +kernel
private theorem c29 : B 10277568 12 = true := by decide +kernel
private theorem c30 : B 10281664 12 = true := by decide +kernel
private theorem c31 : B 10285760 12 = true := by decide +kernel
private theorem c32 : B 10289856 12 = true := by decide +kernel
private theorem c33 : B 10293952 12 = true := by decide +kernel
private theorem c34 : B 10298048 12 = true := by decide +kernel
private theorem c35 : B 10302144 12 = true := by decide +kernel
private theorem c36 : B 10306240 12 = true := by decide +kernel
private theorem c37 : B 10310336 12 = true := by decide +kernel
private theorem c38 : B 10314432 12 = true := by decide +kernel
private theorem c39 : B 10318528 12 = true := by decide +kernel
private theorem c40 : B 10322624 12 = true := by decide +kernel
private theorem c41 : B 10326720 12 = true := by decide +kernel
private theorem c42 : B 10330816 12 = true := by decide +kernel
private theorem c43 : B 10334912 12 = true := by decide +kernel
private theorem c44 : B 10339008 12 = true := by decide +kernel
private theorem c45 : B 10343104 12 = true := by decide +kernel
private theorem c46 : B 10347200 12 = true := by decide +kernel
private theorem c47 : B 10351296 12 = true := by decide +kernel
private theorem c48 : B 10355392 12 = true := by decide +kernel
private theorem c49 : B 10359488 12 = true := by decide +kernel
private theorem c50 : B 10363584 12 = true := by decide +kernel
private theorem c51 : B 10367680 12 = true := by decide +kernel
private theorem c52 : B 10371776 12 = true := by decide +kernel
private theorem c53 : B 10375872 12 = true := by decide +kernel
private theorem c54 : B 10379968 12 = true := by decide +kernel
private theorem c55 : B 10384064 12 = true := by decide +kernel
private theorem c56 : B 10388160 12 = true := by decide +kernel
private theorem c57 : B 10392256 12 = true := by decide +kernel
private theorem c58 : B 10396352 12 = true := by decide +kernel
private theorem c59 : B 10400448 12 = true := by decide +kernel
private theorem c60 : B 10404544 12 = true := by decide +kernel
private theorem c61 : B 10408640 12 = true := by decide +kernel
private theorem c62 : B 10412736 12 = true := by decide +kernel
private theorem c63 : B 10416832 12 = true := by decide +kernel
private theorem c64 : B 10420928 12 = true := by decide +kernel
private theorem c65 : B 10425024 12 = true := by decide +kernel
private theorem c66 : B 10429120 12 = true := by decide +kernel
private theorem c67 : B 10433216 12 = true := by decide +kernel
private theorem c68 : B 10437312 12 = true := by decide +kernel
private theorem c69 : B 10441408 12 = true := by decide +kernel
private theorem c70 : B 10445504 12 = true := by decide +kernel
private theorem c71 : B 10449600 12 = true := by decide +kernel
private theorem c72 : B 10453696 12 = true := by decide +kernel
private theorem c73 : B 10457792 12 = true := by decide +kernel
private theorem c74 : B 10461888 12 = true := by decide +kernel
private theorem c75 : B 10465984 12 = true := by decide +kernel
private theorem c76 : B 10470080 12 = true := by decide +kernel
private theorem c77 : B 10474176 12 = true := by decide +kernel
private theorem c78 : B 10478272 12 = true := by decide +kernel
private theorem c79 : B 10482368 12 = true := by decide +kernel
private theorem c80 : B 10486464 12 = true := by decide +kernel
private theorem c81 : B 10490560 11 = true := by decide +kernel
private theorem c82 : B 10492608 9 = true := by decide +kernel
private theorem c83 : B 10493120 6 = true := by decide +kernel
private theorem c84 : B 10493184 5 = true := by decide +kernel
private theorem c85 : B 10493216 4 = true := by decide +kernel
private theorem c86 : B 10493232 3 = true := by decide +kernel
private theorem c87 : B 10493240 1 = true := by decide +kernel
private theorem c88 : B 10493242 0 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H4_R1_H2_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))) (joinSeg (seg c80) (joinSeg (seg c81) (seg c82)))) (joinSeg (joinSeg (seg c83) (joinSeg (seg c84) (seg c85))) (joinSeg (seg c86) (joinSeg (seg c87) (seg c88))))))))
