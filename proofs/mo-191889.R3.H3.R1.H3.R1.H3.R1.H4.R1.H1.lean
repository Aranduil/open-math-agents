import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H3_R1_H4_R1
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

private theorem c0 : B 7817568 12 = true := by decide +kernel
private theorem c1 : B 7821664 12 = true := by decide +kernel
private theorem c2 : B 7825760 12 = true := by decide +kernel
private theorem c3 : B 7829856 12 = true := by decide +kernel
private theorem c4 : B 7833952 12 = true := by decide +kernel
private theorem c5 : B 7838048 12 = true := by decide +kernel
private theorem c6 : B 7842144 12 = true := by decide +kernel
private theorem c7 : B 7846240 12 = true := by decide +kernel
private theorem c8 : B 7850336 12 = true := by decide +kernel
private theorem c9 : B 7854432 12 = true := by decide +kernel
private theorem c10 : B 7858528 12 = true := by decide +kernel
private theorem c11 : B 7862624 12 = true := by decide +kernel
private theorem c12 : B 7866720 12 = true := by decide +kernel
private theorem c13 : B 7870816 12 = true := by decide +kernel
private theorem c14 : B 7874912 12 = true := by decide +kernel
private theorem c15 : B 7879008 12 = true := by decide +kernel
private theorem c16 : B 7883104 12 = true := by decide +kernel
private theorem c17 : B 7887200 12 = true := by decide +kernel
private theorem c18 : B 7891296 12 = true := by decide +kernel
private theorem c19 : B 7895392 12 = true := by decide +kernel
private theorem c20 : B 7899488 12 = true := by decide +kernel
private theorem c21 : B 7903584 12 = true := by decide +kernel
private theorem c22 : B 7907680 12 = true := by decide +kernel
private theorem c23 : B 7911776 12 = true := by decide +kernel
private theorem c24 : B 7915872 12 = true := by decide +kernel
private theorem c25 : B 7919968 12 = true := by decide +kernel
private theorem c26 : B 7924064 12 = true := by decide +kernel
private theorem c27 : B 7928160 12 = true := by decide +kernel
private theorem c28 : B 7932256 12 = true := by decide +kernel
private theorem c29 : B 7936352 12 = true := by decide +kernel
private theorem c30 : B 7940448 12 = true := by decide +kernel
private theorem c31 : B 7944544 12 = true := by decide +kernel
private theorem c32 : B 7948640 12 = true := by decide +kernel
private theorem c33 : B 7952736 12 = true := by decide +kernel
private theorem c34 : B 7956832 12 = true := by decide +kernel
private theorem c35 : B 7960928 12 = true := by decide +kernel
private theorem c36 : B 7965024 12 = true := by decide +kernel
private theorem c37 : B 7969120 12 = true := by decide +kernel
private theorem c38 : B 7973216 12 = true := by decide +kernel
private theorem c39 : B 7977312 12 = true := by decide +kernel
private theorem c40 : B 7981408 12 = true := by decide +kernel
private theorem c41 : B 7985504 12 = true := by decide +kernel
private theorem c42 : B 7989600 12 = true := by decide +kernel
private theorem c43 : B 7993696 12 = true := by decide +kernel
private theorem c44 : B 7997792 12 = true := by decide +kernel
private theorem c45 : B 8001888 12 = true := by decide +kernel
private theorem c46 : B 8005984 12 = true := by decide +kernel
private theorem c47 : B 8010080 12 = true := by decide +kernel
private theorem c48 : B 8014176 12 = true := by decide +kernel
private theorem c49 : B 8018272 12 = true := by decide +kernel
private theorem c50 : B 8022368 12 = true := by decide +kernel
private theorem c51 : B 8026464 12 = true := by decide +kernel
private theorem c52 : B 8030560 12 = true := by decide +kernel
private theorem c53 : B 8034656 12 = true := by decide +kernel
private theorem c54 : B 8038752 12 = true := by decide +kernel
private theorem c55 : B 8042848 12 = true := by decide +kernel
private theorem c56 : B 8046944 12 = true := by decide +kernel
private theorem c57 : B 8051040 12 = true := by decide +kernel
private theorem c58 : B 8055136 12 = true := by decide +kernel
private theorem c59 : B 8059232 12 = true := by decide +kernel
private theorem c60 : B 8063328 12 = true := by decide +kernel
private theorem c61 : B 8067424 12 = true := by decide +kernel
private theorem c62 : B 8071520 12 = true := by decide +kernel
private theorem c63 : B 8075616 12 = true := by decide +kernel
private theorem c64 : B 8079712 12 = true := by decide +kernel
private theorem c65 : B 8083808 12 = true := by decide +kernel
private theorem c66 : B 8087904 12 = true := by decide +kernel
private theorem c67 : B 8092000 12 = true := by decide +kernel
private theorem c68 : B 8096096 12 = true := by decide +kernel
private theorem c69 : B 8100192 12 = true := by decide +kernel
private theorem c70 : B 8104288 12 = true := by decide +kernel
private theorem c71 : B 8108384 12 = true := by decide +kernel
private theorem c72 : B 8112480 12 = true := by decide +kernel
private theorem c73 : B 8116576 12 = true := by decide +kernel
private theorem c74 : B 8120672 12 = true := by decide +kernel
private theorem c75 : B 8124768 12 = true := by decide +kernel
private theorem c76 : B 8128864 12 = true := by decide +kernel
private theorem c77 : B 8132960 12 = true := by decide +kernel
private theorem c78 : B 8137056 12 = true := by decide +kernel
private theorem c79 : B 8141152 12 = true := by decide +kernel
private theorem c80 : B 8145248 12 = true := by decide +kernel
private theorem c81 : B 8149344 11 = true := by decide +kernel
private theorem c82 : B 8151392 9 = true := by decide +kernel
private theorem c83 : B 8151904 6 = true := by decide +kernel
private theorem c84 : B 8151968 5 = true := by decide +kernel
private theorem c85 : B 8152000 4 = true := by decide +kernel
private theorem c86 : B 8152016 3 = true := by decide +kernel
private theorem c87 : B 8152024 1 = true := by decide +kernel
private theorem c88 : B 8152026 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H3_R1_H4_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))) (joinSeg (seg c80) (joinSeg (seg c81) (seg c82)))) (joinSeg (joinSeg (seg c83) (joinSeg (seg c84) (seg c85))) (joinSeg (seg c86) (joinSeg (seg c87) (seg c88))))))))
