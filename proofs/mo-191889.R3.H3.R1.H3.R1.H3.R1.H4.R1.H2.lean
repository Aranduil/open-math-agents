import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H3_R1_H4_R1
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

private theorem c0 : B 8152027 12 = true := by decide +kernel
private theorem c1 : B 8156123 12 = true := by decide +kernel
private theorem c2 : B 8160219 12 = true := by decide +kernel
private theorem c3 : B 8164315 12 = true := by decide +kernel
private theorem c4 : B 8168411 12 = true := by decide +kernel
private theorem c5 : B 8172507 12 = true := by decide +kernel
private theorem c6 : B 8176603 12 = true := by decide +kernel
private theorem c7 : B 8180699 12 = true := by decide +kernel
private theorem c8 : B 8184795 12 = true := by decide +kernel
private theorem c9 : B 8188891 12 = true := by decide +kernel
private theorem c10 : B 8192987 12 = true := by decide +kernel
private theorem c11 : B 8197083 12 = true := by decide +kernel
private theorem c12 : B 8201179 12 = true := by decide +kernel
private theorem c13 : B 8205275 12 = true := by decide +kernel
private theorem c14 : B 8209371 12 = true := by decide +kernel
private theorem c15 : B 8213467 12 = true := by decide +kernel
private theorem c16 : B 8217563 12 = true := by decide +kernel
private theorem c17 : B 8221659 12 = true := by decide +kernel
private theorem c18 : B 8225755 12 = true := by decide +kernel
private theorem c19 : B 8229851 12 = true := by decide +kernel
private theorem c20 : B 8233947 12 = true := by decide +kernel
private theorem c21 : B 8238043 12 = true := by decide +kernel
private theorem c22 : B 8242139 12 = true := by decide +kernel
private theorem c23 : B 8246235 12 = true := by decide +kernel
private theorem c24 : B 8250331 12 = true := by decide +kernel
private theorem c25 : B 8254427 12 = true := by decide +kernel
private theorem c26 : B 8258523 12 = true := by decide +kernel
private theorem c27 : B 8262619 12 = true := by decide +kernel
private theorem c28 : B 8266715 12 = true := by decide +kernel
private theorem c29 : B 8270811 12 = true := by decide +kernel
private theorem c30 : B 8274907 12 = true := by decide +kernel
private theorem c31 : B 8279003 12 = true := by decide +kernel
private theorem c32 : B 8283099 12 = true := by decide +kernel
private theorem c33 : B 8287195 12 = true := by decide +kernel
private theorem c34 : B 8291291 12 = true := by decide +kernel
private theorem c35 : B 8295387 12 = true := by decide +kernel
private theorem c36 : B 8299483 12 = true := by decide +kernel
private theorem c37 : B 8303579 12 = true := by decide +kernel
private theorem c38 : B 8307675 12 = true := by decide +kernel
private theorem c39 : B 8311771 12 = true := by decide +kernel
private theorem c40 : B 8315867 12 = true := by decide +kernel
private theorem c41 : B 8319963 12 = true := by decide +kernel
private theorem c42 : B 8324059 12 = true := by decide +kernel
private theorem c43 : B 8328155 12 = true := by decide +kernel
private theorem c44 : B 8332251 12 = true := by decide +kernel
private theorem c45 : B 8336347 12 = true := by decide +kernel
private theorem c46 : B 8340443 12 = true := by decide +kernel
private theorem c47 : B 8344539 12 = true := by decide +kernel
private theorem c48 : B 8348635 12 = true := by decide +kernel
private theorem c49 : B 8352731 12 = true := by decide +kernel
private theorem c50 : B 8356827 12 = true := by decide +kernel
private theorem c51 : B 8360923 12 = true := by decide +kernel
private theorem c52 : B 8365019 12 = true := by decide +kernel
private theorem c53 : B 8369115 12 = true := by decide +kernel
private theorem c54 : B 8373211 12 = true := by decide +kernel
private theorem c55 : B 8377307 12 = true := by decide +kernel
private theorem c56 : B 8381403 12 = true := by decide +kernel
private theorem c57 : B 8385499 12 = true := by decide +kernel
private theorem c58 : B 8389595 12 = true := by decide +kernel
private theorem c59 : B 8393691 12 = true := by decide +kernel
private theorem c60 : B 8397787 12 = true := by decide +kernel
private theorem c61 : B 8401883 12 = true := by decide +kernel
private theorem c62 : B 8405979 12 = true := by decide +kernel
private theorem c63 : B 8410075 12 = true := by decide +kernel
private theorem c64 : B 8414171 12 = true := by decide +kernel
private theorem c65 : B 8418267 12 = true := by decide +kernel
private theorem c66 : B 8422363 12 = true := by decide +kernel
private theorem c67 : B 8426459 12 = true := by decide +kernel
private theorem c68 : B 8430555 12 = true := by decide +kernel
private theorem c69 : B 8434651 12 = true := by decide +kernel
private theorem c70 : B 8438747 12 = true := by decide +kernel
private theorem c71 : B 8442843 12 = true := by decide +kernel
private theorem c72 : B 8446939 12 = true := by decide +kernel
private theorem c73 : B 8451035 12 = true := by decide +kernel
private theorem c74 : B 8455131 12 = true := by decide +kernel
private theorem c75 : B 8459227 12 = true := by decide +kernel
private theorem c76 : B 8463323 12 = true := by decide +kernel
private theorem c77 : B 8467419 12 = true := by decide +kernel
private theorem c78 : B 8471515 12 = true := by decide +kernel
private theorem c79 : B 8475611 12 = true := by decide +kernel
private theorem c80 : B 8479707 12 = true := by decide +kernel
private theorem c81 : B 8483803 11 = true := by decide +kernel
private theorem c82 : B 8485851 9 = true := by decide +kernel
private theorem c83 : B 8486363 6 = true := by decide +kernel
private theorem c84 : B 8486427 5 = true := by decide +kernel
private theorem c85 : B 8486459 4 = true := by decide +kernel
private theorem c86 : B 8486475 3 = true := by decide +kernel
private theorem c87 : B 8486483 1 = true := by decide +kernel
private theorem c88 : B 8486485 0 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H3_R1_H4_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))) (joinSeg (seg c80) (joinSeg (seg c81) (seg c82)))) (joinSeg (joinSeg (seg c83) (joinSeg (seg c84) (seg c85))) (joinSeg (seg c86) (joinSeg (seg c87) (seg c88))))))))
