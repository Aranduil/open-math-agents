import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H3_R1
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

private theorem c0 : B 7148649 12 = true := by decide +kernel
private theorem c1 : B 7152745 12 = true := by decide +kernel
private theorem c2 : B 7156841 12 = true := by decide +kernel
private theorem c3 : B 7160937 12 = true := by decide +kernel
private theorem c4 : B 7165033 12 = true := by decide +kernel
private theorem c5 : B 7169129 12 = true := by decide +kernel
private theorem c6 : B 7173225 12 = true := by decide +kernel
private theorem c7 : B 7177321 12 = true := by decide +kernel
private theorem c8 : B 7181417 12 = true := by decide +kernel
private theorem c9 : B 7185513 12 = true := by decide +kernel
private theorem c10 : B 7189609 12 = true := by decide +kernel
private theorem c11 : B 7193705 12 = true := by decide +kernel
private theorem c12 : B 7197801 12 = true := by decide +kernel
private theorem c13 : B 7201897 12 = true := by decide +kernel
private theorem c14 : B 7205993 12 = true := by decide +kernel
private theorem c15 : B 7210089 12 = true := by decide +kernel
private theorem c16 : B 7214185 12 = true := by decide +kernel
private theorem c17 : B 7218281 12 = true := by decide +kernel
private theorem c18 : B 7222377 12 = true := by decide +kernel
private theorem c19 : B 7226473 12 = true := by decide +kernel
private theorem c20 : B 7230569 12 = true := by decide +kernel
private theorem c21 : B 7234665 12 = true := by decide +kernel
private theorem c22 : B 7238761 12 = true := by decide +kernel
private theorem c23 : B 7242857 12 = true := by decide +kernel
private theorem c24 : B 7246953 12 = true := by decide +kernel
private theorem c25 : B 7251049 12 = true := by decide +kernel
private theorem c26 : B 7255145 12 = true := by decide +kernel
private theorem c27 : B 7259241 12 = true := by decide +kernel
private theorem c28 : B 7263337 12 = true := by decide +kernel
private theorem c29 : B 7267433 12 = true := by decide +kernel
private theorem c30 : B 7271529 12 = true := by decide +kernel
private theorem c31 : B 7275625 12 = true := by decide +kernel
private theorem c32 : B 7279721 12 = true := by decide +kernel
private theorem c33 : B 7283817 12 = true := by decide +kernel
private theorem c34 : B 7287913 12 = true := by decide +kernel
private theorem c35 : B 7292009 12 = true := by decide +kernel
private theorem c36 : B 7296105 12 = true := by decide +kernel
private theorem c37 : B 7300201 12 = true := by decide +kernel
private theorem c38 : B 7304297 12 = true := by decide +kernel
private theorem c39 : B 7308393 12 = true := by decide +kernel
private theorem c40 : B 7312489 12 = true := by decide +kernel
private theorem c41 : B 7316585 12 = true := by decide +kernel
private theorem c42 : B 7320681 12 = true := by decide +kernel
private theorem c43 : B 7324777 12 = true := by decide +kernel
private theorem c44 : B 7328873 12 = true := by decide +kernel
private theorem c45 : B 7332969 12 = true := by decide +kernel
private theorem c46 : B 7337065 12 = true := by decide +kernel
private theorem c47 : B 7341161 12 = true := by decide +kernel
private theorem c48 : B 7345257 12 = true := by decide +kernel
private theorem c49 : B 7349353 12 = true := by decide +kernel
private theorem c50 : B 7353449 12 = true := by decide +kernel
private theorem c51 : B 7357545 12 = true := by decide +kernel
private theorem c52 : B 7361641 12 = true := by decide +kernel
private theorem c53 : B 7365737 12 = true := by decide +kernel
private theorem c54 : B 7369833 12 = true := by decide +kernel
private theorem c55 : B 7373929 12 = true := by decide +kernel
private theorem c56 : B 7378025 12 = true := by decide +kernel
private theorem c57 : B 7382121 12 = true := by decide +kernel
private theorem c58 : B 7386217 12 = true := by decide +kernel
private theorem c59 : B 7390313 12 = true := by decide +kernel
private theorem c60 : B 7394409 12 = true := by decide +kernel
private theorem c61 : B 7398505 12 = true := by decide +kernel
private theorem c62 : B 7402601 12 = true := by decide +kernel
private theorem c63 : B 7406697 12 = true := by decide +kernel
private theorem c64 : B 7410793 12 = true := by decide +kernel
private theorem c65 : B 7414889 12 = true := by decide +kernel
private theorem c66 : B 7418985 12 = true := by decide +kernel
private theorem c67 : B 7423081 12 = true := by decide +kernel
private theorem c68 : B 7427177 12 = true := by decide +kernel
private theorem c69 : B 7431273 12 = true := by decide +kernel
private theorem c70 : B 7435369 12 = true := by decide +kernel
private theorem c71 : B 7439465 12 = true := by decide +kernel
private theorem c72 : B 7443561 12 = true := by decide +kernel
private theorem c73 : B 7447657 12 = true := by decide +kernel
private theorem c74 : B 7451753 12 = true := by decide +kernel
private theorem c75 : B 7455849 12 = true := by decide +kernel
private theorem c76 : B 7459945 12 = true := by decide +kernel
private theorem c77 : B 7464041 12 = true := by decide +kernel
private theorem c78 : B 7468137 12 = true := by decide +kernel
private theorem c79 : B 7472233 12 = true := by decide +kernel
private theorem c80 : B 7476329 12 = true := by decide +kernel
private theorem c81 : B 7480425 11 = true := by decide +kernel
private theorem c82 : B 7482473 9 = true := by decide +kernel
private theorem c83 : B 7482985 6 = true := by decide +kernel
private theorem c84 : B 7483049 5 = true := by decide +kernel
private theorem c85 : B 7483081 4 = true := by decide +kernel
private theorem c86 : B 7483097 3 = true := by decide +kernel
private theorem c87 : B 7483105 1 = true := by decide +kernel
private theorem c88 : B 7483107 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H3_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))) (joinSeg (seg c80) (joinSeg (seg c81) (seg c82)))) (joinSeg (joinSeg (seg c83) (joinSeg (seg c84) (seg c85))) (joinSeg (seg c86) (joinSeg (seg c87) (seg c88))))))))
