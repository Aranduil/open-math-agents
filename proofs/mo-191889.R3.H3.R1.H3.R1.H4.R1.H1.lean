import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H4_R1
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

private theorem c0 : B 9155405 12 = true := by decide +kernel
private theorem c1 : B 9159501 12 = true := by decide +kernel
private theorem c2 : B 9163597 12 = true := by decide +kernel
private theorem c3 : B 9167693 12 = true := by decide +kernel
private theorem c4 : B 9171789 12 = true := by decide +kernel
private theorem c5 : B 9175885 12 = true := by decide +kernel
private theorem c6 : B 9179981 12 = true := by decide +kernel
private theorem c7 : B 9184077 12 = true := by decide +kernel
private theorem c8 : B 9188173 12 = true := by decide +kernel
private theorem c9 : B 9192269 12 = true := by decide +kernel
private theorem c10 : B 9196365 12 = true := by decide +kernel
private theorem c11 : B 9200461 12 = true := by decide +kernel
private theorem c12 : B 9204557 12 = true := by decide +kernel
private theorem c13 : B 9208653 12 = true := by decide +kernel
private theorem c14 : B 9212749 12 = true := by decide +kernel
private theorem c15 : B 9216845 12 = true := by decide +kernel
private theorem c16 : B 9220941 12 = true := by decide +kernel
private theorem c17 : B 9225037 12 = true := by decide +kernel
private theorem c18 : B 9229133 12 = true := by decide +kernel
private theorem c19 : B 9233229 12 = true := by decide +kernel
private theorem c20 : B 9237325 12 = true := by decide +kernel
private theorem c21 : B 9241421 12 = true := by decide +kernel
private theorem c22 : B 9245517 12 = true := by decide +kernel
private theorem c23 : B 9249613 12 = true := by decide +kernel
private theorem c24 : B 9253709 12 = true := by decide +kernel
private theorem c25 : B 9257805 12 = true := by decide +kernel
private theorem c26 : B 9261901 12 = true := by decide +kernel
private theorem c27 : B 9265997 12 = true := by decide +kernel
private theorem c28 : B 9270093 12 = true := by decide +kernel
private theorem c29 : B 9274189 12 = true := by decide +kernel
private theorem c30 : B 9278285 12 = true := by decide +kernel
private theorem c31 : B 9282381 12 = true := by decide +kernel
private theorem c32 : B 9286477 12 = true := by decide +kernel
private theorem c33 : B 9290573 12 = true := by decide +kernel
private theorem c34 : B 9294669 12 = true := by decide +kernel
private theorem c35 : B 9298765 12 = true := by decide +kernel
private theorem c36 : B 9302861 12 = true := by decide +kernel
private theorem c37 : B 9306957 12 = true := by decide +kernel
private theorem c38 : B 9311053 12 = true := by decide +kernel
private theorem c39 : B 9315149 12 = true := by decide +kernel
private theorem c40 : B 9319245 12 = true := by decide +kernel
private theorem c41 : B 9323341 12 = true := by decide +kernel
private theorem c42 : B 9327437 12 = true := by decide +kernel
private theorem c43 : B 9331533 12 = true := by decide +kernel
private theorem c44 : B 9335629 12 = true := by decide +kernel
private theorem c45 : B 9339725 12 = true := by decide +kernel
private theorem c46 : B 9343821 12 = true := by decide +kernel
private theorem c47 : B 9347917 12 = true := by decide +kernel
private theorem c48 : B 9352013 12 = true := by decide +kernel
private theorem c49 : B 9356109 12 = true := by decide +kernel
private theorem c50 : B 9360205 12 = true := by decide +kernel
private theorem c51 : B 9364301 12 = true := by decide +kernel
private theorem c52 : B 9368397 12 = true := by decide +kernel
private theorem c53 : B 9372493 12 = true := by decide +kernel
private theorem c54 : B 9376589 12 = true := by decide +kernel
private theorem c55 : B 9380685 12 = true := by decide +kernel
private theorem c56 : B 9384781 12 = true := by decide +kernel
private theorem c57 : B 9388877 12 = true := by decide +kernel
private theorem c58 : B 9392973 12 = true := by decide +kernel
private theorem c59 : B 9397069 12 = true := by decide +kernel
private theorem c60 : B 9401165 12 = true := by decide +kernel
private theorem c61 : B 9405261 12 = true := by decide +kernel
private theorem c62 : B 9409357 12 = true := by decide +kernel
private theorem c63 : B 9413453 12 = true := by decide +kernel
private theorem c64 : B 9417549 12 = true := by decide +kernel
private theorem c65 : B 9421645 12 = true := by decide +kernel
private theorem c66 : B 9425741 12 = true := by decide +kernel
private theorem c67 : B 9429837 12 = true := by decide +kernel
private theorem c68 : B 9433933 12 = true := by decide +kernel
private theorem c69 : B 9438029 12 = true := by decide +kernel
private theorem c70 : B 9442125 12 = true := by decide +kernel
private theorem c71 : B 9446221 12 = true := by decide +kernel
private theorem c72 : B 9450317 12 = true := by decide +kernel
private theorem c73 : B 9454413 12 = true := by decide +kernel
private theorem c74 : B 9458509 12 = true := by decide +kernel
private theorem c75 : B 9462605 12 = true := by decide +kernel
private theorem c76 : B 9466701 12 = true := by decide +kernel
private theorem c77 : B 9470797 12 = true := by decide +kernel
private theorem c78 : B 9474893 12 = true := by decide +kernel
private theorem c79 : B 9478989 12 = true := by decide +kernel
private theorem c80 : B 9483085 12 = true := by decide +kernel
private theorem c81 : B 9487181 11 = true := by decide +kernel
private theorem c82 : B 9489229 9 = true := by decide +kernel
private theorem c83 : B 9489741 6 = true := by decide +kernel
private theorem c84 : B 9489805 5 = true := by decide +kernel
private theorem c85 : B 9489837 4 = true := by decide +kernel
private theorem c86 : B 9489853 3 = true := by decide +kernel
private theorem c87 : B 9489861 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H4_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (seg c78)) (joinSeg (seg c79) (joinSeg (seg c80) (seg c81)))) (joinSeg (joinSeg (seg c82) (joinSeg (seg c83) (seg c84))) (joinSeg (seg c85) (joinSeg (seg c86) (seg c87))))))))
