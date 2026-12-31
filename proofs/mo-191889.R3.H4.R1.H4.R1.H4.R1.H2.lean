import OMAReductions.R_mo_191889_R3_H4_R1_H4_R1_H4_R1
import Mathlib

open private OMA.R_mo_191889_R3_H4_R1.atShape
  OMA.R_mo_191889_R3_H4_R1.block
  OMA.R_mo_191889_R3_H4_R1.block_sound
  from OMAReductions.R_mo_191889_R3_H4_R1

private abbrev B := OMA.R_mo_191889_R3_H4_R1.block OMA.R_mo_191889_R3_H4_R1.atShape
private abbrev R (l h : ℕ) := ∀ i : ℕ, l ≤ i → i < h → OMA.R_mo_191889_R3_H4_R1.atShape i = true
private theorem seg {l n : ℕ} (h : B l n = true) : R l (l+2^n) :=
  fun _ lo hi => OMA.R_mo_191889_R3_H4_R1.block_sound h lo hi
private theorem joinSeg {l m h : ℕ} (a : R l m) (b : R m h) : R l h := by
  intro i il ih
  rcases lt_or_ge i m with e|e
  · exact a i il e
  · exact b i e ih

private theorem c0 : B 60327 6 = true := by decide +kernel
private theorem c1 : B 60391 6 = true := by decide +kernel
private theorem c2 : B 60455 6 = true := by decide +kernel
private theorem c3 : B 60519 6 = true := by decide +kernel
private theorem c4 : B 60583 6 = true := by decide +kernel
private theorem c5 : B 60647 6 = true := by decide +kernel
private theorem c6 : B 60711 6 = true := by decide +kernel
private theorem c7 : B 60775 6 = true := by decide +kernel
private theorem c8 : B 60839 6 = true := by decide +kernel
private theorem c9 : B 60903 6 = true := by decide +kernel
private theorem c10 : B 60967 6 = true := by decide +kernel
private theorem c11 : B 61031 6 = true := by decide +kernel
private theorem c12 : B 61095 6 = true := by decide +kernel
private theorem c13 : B 61159 6 = true := by decide +kernel
private theorem c14 : B 61223 6 = true := by decide +kernel
private theorem c15 : B 61287 6 = true := by decide +kernel
private theorem c16 : B 61351 6 = true := by decide +kernel
private theorem c17 : B 61415 6 = true := by decide +kernel
private theorem c18 : B 61479 6 = true := by decide +kernel
private theorem c19 : B 61543 6 = true := by decide +kernel
private theorem c20 : B 61607 6 = true := by decide +kernel
private theorem c21 : B 61671 6 = true := by decide +kernel
private theorem c22 : B 61735 6 = true := by decide +kernel
private theorem c23 : B 61799 6 = true := by decide +kernel
private theorem c24 : B 61863 6 = true := by decide +kernel
private theorem c25 : B 61927 6 = true := by decide +kernel
private theorem c26 : B 61991 6 = true := by decide +kernel
private theorem c27 : B 62055 6 = true := by decide +kernel
private theorem c28 : B 62119 6 = true := by decide +kernel
private theorem c29 : B 62183 6 = true := by decide +kernel
private theorem c30 : B 62247 6 = true := by decide +kernel
private theorem c31 : B 62311 6 = true := by decide +kernel
private theorem c32 : B 62375 6 = true := by decide +kernel
private theorem c33 : B 62439 6 = true := by decide +kernel
private theorem c34 : B 62503 6 = true := by decide +kernel
private theorem c35 : B 62567 6 = true := by decide +kernel
private theorem c36 : B 62631 6 = true := by decide +kernel
private theorem c37 : B 62695 6 = true := by decide +kernel
private theorem c38 : B 62759 6 = true := by decide +kernel
private theorem c39 : B 62823 6 = true := by decide +kernel
private theorem c40 : B 62887 6 = true := by decide +kernel
private theorem c41 : B 62951 6 = true := by decide +kernel
private theorem c42 : B 63015 6 = true := by decide +kernel
private theorem c43 : B 63079 6 = true := by decide +kernel
private theorem c44 : B 63143 6 = true := by decide +kernel
private theorem c45 : B 63207 6 = true := by decide +kernel
private theorem c46 : B 63271 6 = true := by decide +kernel
private theorem c47 : B 63335 6 = true := by decide +kernel
private theorem c48 : B 63399 6 = true := by decide +kernel
private theorem c49 : B 63463 6 = true := by decide +kernel
private theorem c50 : B 63527 6 = true := by decide +kernel
private theorem c51 : B 63591 6 = true := by decide +kernel
private theorem c52 : B 63655 6 = true := by decide +kernel
private theorem c53 : B 63719 6 = true := by decide +kernel
private theorem c54 : B 63783 6 = true := by decide +kernel
private theorem c55 : B 63847 6 = true := by decide +kernel
private theorem c56 : B 63911 6 = true := by decide +kernel
private theorem c57 : B 63975 6 = true := by decide +kernel
private theorem c58 : B 64039 6 = true := by decide +kernel
private theorem c59 : B 64103 6 = true := by decide +kernel
private theorem c60 : B 64167 6 = true := by decide +kernel
private theorem c61 : B 64231 6 = true := by decide +kernel
private theorem c62 : B 64295 6 = true := by decide +kernel
private theorem c63 : B 64359 6 = true := by decide +kernel
private theorem c64 : B 64423 6 = true := by decide +kernel
private theorem c65 : B 64487 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H4_R1_H4_R1_H4_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (seg c7)))) (joinSeg (joinSeg (joinSeg (seg c8) (seg c9)) (joinSeg (seg c10) (seg c11))) (joinSeg (joinSeg (seg c12) (seg c13)) (joinSeg (seg c14) (seg c15))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c16) (seg c17)) (joinSeg (seg c18) (seg c19))) (joinSeg (joinSeg (seg c20) (seg c21)) (joinSeg (seg c22) (seg c23)))) (joinSeg (joinSeg (joinSeg (seg c24) (seg c25)) (joinSeg (seg c26) (seg c27))) (joinSeg (joinSeg (seg c28) (seg c29)) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (seg c36))) (joinSeg (joinSeg (seg c37) (seg c38)) (joinSeg (seg c39) (seg c40)))) (joinSeg (joinSeg (joinSeg (seg c41) (seg c42)) (joinSeg (seg c43) (seg c44))) (joinSeg (joinSeg (seg c45) (seg c46)) (joinSeg (seg c47) (seg c48))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c49) (seg c50)) (joinSeg (seg c51) (seg c52))) (joinSeg (joinSeg (seg c53) (seg c54)) (joinSeg (seg c55) (seg c56)))) (joinSeg (joinSeg (joinSeg (seg c57) (seg c58)) (joinSeg (seg c59) (seg c60))) (joinSeg (joinSeg (seg c61) (seg c62)) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65))))))))
