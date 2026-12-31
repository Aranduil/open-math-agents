import OMAReductions.R_mo_191889_R3_H3_R1_H2_R1_H1_R1
import Mathlib

open private OMA.R_mo_191889_R3_H3_R1.onIndex
  OMA.R_mo_191889_R3_H3_R1.block
  OMA.R_mo_191889_R3_H3_R1.block_sound
  from OMAReductions.R_mo_191889_R3_H3_R1

private abbrev B := OMA.R_mo_191889_R3_H3_R1.block OMA.R_mo_191889_R3_H3_R1.onIndex
private abbrev R (l h : ℕ) := ∀ i : ℕ, l ≤ i → i < h → OMA.R_mo_191889_R3_H3_R1.onIndex i = true
private theorem seg {l n : ℕ} (h : B l n = true) : R l (l+2^n) :=
  fun _ lo hi => OMA.R_mo_191889_R3_H3_R1.block_sound h lo hi
private theorem joinSeg {l m h : ℕ} (a : R l m) (b : R m h) : R l h := by
  intro i il ih
  rcases lt_or_ge i m with e|e
  · exact a i il e
  · exact b i e ih

private theorem c0 : B 2980769 14 = true := by decide +kernel
private theorem c1 : B 2997153 14 = true := by decide +kernel
private theorem c2 : B 3013537 14 = true := by decide +kernel
private theorem c3 : B 3029921 14 = true := by decide +kernel
private theorem c4 : B 3046305 14 = true := by decide +kernel
private theorem c5 : B 3062689 14 = true := by decide +kernel
private theorem c6 : B 3079073 14 = true := by decide +kernel
private theorem c7 : B 3095457 14 = true := by decide +kernel
private theorem c8 : B 3111841 14 = true := by decide +kernel
private theorem c9 : B 3128225 14 = true := by decide +kernel
private theorem c10 : B 3144609 14 = true := by decide +kernel
private theorem c11 : B 3160993 14 = true := by decide +kernel
private theorem c12 : B 3177377 14 = true := by decide +kernel
private theorem c13 : B 3193761 14 = true := by decide +kernel
private theorem c14 : B 3210145 14 = true := by decide +kernel
private theorem c15 : B 3226529 14 = true := by decide +kernel
private theorem c16 : B 3242913 14 = true := by decide +kernel
private theorem c17 : B 3259297 14 = true := by decide +kernel
private theorem c18 : B 3275681 14 = true := by decide +kernel
private theorem c19 : B 3292065 14 = true := by decide +kernel
private theorem c20 : B 3308449 14 = true := by decide +kernel
private theorem c21 : B 3324833 14 = true := by decide +kernel
private theorem c22 : B 3341217 14 = true := by decide +kernel
private theorem c23 : B 3357601 14 = true := by decide +kernel
private theorem c24 : B 3373985 14 = true := by decide +kernel
private theorem c25 : B 3390369 14 = true := by decide +kernel
private theorem c26 : B 3406753 14 = true := by decide +kernel
private theorem c27 : B 3423137 14 = true := by decide +kernel
private theorem c28 : B 3439521 14 = true := by decide +kernel
private theorem c29 : B 3455905 14 = true := by decide +kernel
private theorem c30 : B 3472289 14 = true := by decide +kernel
private theorem c31 : B 3488673 14 = true := by decide +kernel
private theorem c32 : B 3505057 14 = true := by decide +kernel
private theorem c33 : B 3521441 14 = true := by decide +kernel
private theorem c34 : B 3537825 14 = true := by decide +kernel
private theorem c35 : B 3554209 14 = true := by decide +kernel
private theorem c36 : B 3570593 14 = true := by decide +kernel
private theorem c37 : B 3586977 14 = true := by decide +kernel
private theorem c38 : B 3603361 14 = true := by decide +kernel
private theorem c39 : B 3619745 14 = true := by decide +kernel
private theorem c40 : B 3636129 14 = true := by decide +kernel
private theorem c41 : B 3652513 14 = true := by decide +kernel
private theorem c42 : B 3668897 14 = true := by decide +kernel
private theorem c43 : B 3685281 14 = true := by decide +kernel
private theorem c44 : B 3701665 14 = true := by decide +kernel
private theorem c45 : B 3718049 14 = true := by decide +kernel
private theorem c46 : B 3734433 14 = true := by decide +kernel
private theorem c47 : B 3750817 14 = true := by decide +kernel
private theorem c48 : B 3767201 14 = true := by decide +kernel
private theorem c49 : B 3783585 14 = true := by decide +kernel
private theorem c50 : B 3799969 14 = true := by decide +kernel
private theorem c51 : B 3816353 14 = true := by decide +kernel
private theorem c52 : B 3832737 14 = true := by decide +kernel
private theorem c53 : B 3849121 14 = true := by decide +kernel
private theorem c54 : B 3865505 14 = true := by decide +kernel
private theorem c55 : B 3881889 14 = true := by decide +kernel
private theorem c56 : B 3898273 14 = true := by decide +kernel
private theorem c57 : B 3914657 14 = true := by decide +kernel
private theorem c58 : B 3931041 10 = true := by decide +kernel
private theorem c59 : B 3932065 9 = true := by decide +kernel
private theorem c60 : B 3932577 6 = true := by decide +kernel
private theorem c61 : B 3932641 5 = true := by decide +kernel
private theorem c62 : B 3932673 4 = true := by decide +kernel
private theorem c63 : B 3932689 1 = true := by decide +kernel
private theorem c64 : B 3932691 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H2_R1_H1_R1.H4 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (seg c7)))) (joinSeg (joinSeg (joinSeg (seg c8) (seg c9)) (joinSeg (seg c10) (seg c11))) (joinSeg (joinSeg (seg c12) (seg c13)) (joinSeg (seg c14) (seg c15))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c16) (seg c17)) (joinSeg (seg c18) (seg c19))) (joinSeg (joinSeg (seg c20) (seg c21)) (joinSeg (seg c22) (seg c23)))) (joinSeg (joinSeg (joinSeg (seg c24) (seg c25)) (joinSeg (seg c26) (seg c27))) (joinSeg (joinSeg (seg c28) (seg c29)) (joinSeg (seg c30) (seg c31)))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c32) (seg c33)) (joinSeg (seg c34) (seg c35))) (joinSeg (joinSeg (seg c36) (seg c37)) (joinSeg (seg c38) (seg c39)))) (joinSeg (joinSeg (joinSeg (seg c40) (seg c41)) (joinSeg (seg c42) (seg c43))) (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (seg c47))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c48) (seg c49)) (joinSeg (seg c50) (seg c51))) (joinSeg (joinSeg (seg c52) (seg c53)) (joinSeg (seg c54) (seg c55)))) (joinSeg (joinSeg (joinSeg (seg c56) (seg c57)) (joinSeg (seg c58) (seg c59))) (joinSeg (joinSeg (seg c60) (seg c61)) (joinSeg (seg c62) (joinSeg (seg c63) (seg c64))))))))
