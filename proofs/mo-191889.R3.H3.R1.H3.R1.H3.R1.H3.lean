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

private theorem c0 : B 7483108 12 = true := by decide +kernel
private theorem c1 : B 7487204 12 = true := by decide +kernel
private theorem c2 : B 7491300 12 = true := by decide +kernel
private theorem c3 : B 7495396 12 = true := by decide +kernel
private theorem c4 : B 7499492 12 = true := by decide +kernel
private theorem c5 : B 7503588 12 = true := by decide +kernel
private theorem c6 : B 7507684 12 = true := by decide +kernel
private theorem c7 : B 7511780 12 = true := by decide +kernel
private theorem c8 : B 7515876 12 = true := by decide +kernel
private theorem c9 : B 7519972 12 = true := by decide +kernel
private theorem c10 : B 7524068 12 = true := by decide +kernel
private theorem c11 : B 7528164 12 = true := by decide +kernel
private theorem c12 : B 7532260 12 = true := by decide +kernel
private theorem c13 : B 7536356 12 = true := by decide +kernel
private theorem c14 : B 7540452 12 = true := by decide +kernel
private theorem c15 : B 7544548 12 = true := by decide +kernel
private theorem c16 : B 7548644 12 = true := by decide +kernel
private theorem c17 : B 7552740 12 = true := by decide +kernel
private theorem c18 : B 7556836 12 = true := by decide +kernel
private theorem c19 : B 7560932 12 = true := by decide +kernel
private theorem c20 : B 7565028 12 = true := by decide +kernel
private theorem c21 : B 7569124 12 = true := by decide +kernel
private theorem c22 : B 7573220 12 = true := by decide +kernel
private theorem c23 : B 7577316 12 = true := by decide +kernel
private theorem c24 : B 7581412 12 = true := by decide +kernel
private theorem c25 : B 7585508 12 = true := by decide +kernel
private theorem c26 : B 7589604 12 = true := by decide +kernel
private theorem c27 : B 7593700 12 = true := by decide +kernel
private theorem c28 : B 7597796 12 = true := by decide +kernel
private theorem c29 : B 7601892 12 = true := by decide +kernel
private theorem c30 : B 7605988 12 = true := by decide +kernel
private theorem c31 : B 7610084 12 = true := by decide +kernel
private theorem c32 : B 7614180 12 = true := by decide +kernel
private theorem c33 : B 7618276 12 = true := by decide +kernel
private theorem c34 : B 7622372 12 = true := by decide +kernel
private theorem c35 : B 7626468 12 = true := by decide +kernel
private theorem c36 : B 7630564 12 = true := by decide +kernel
private theorem c37 : B 7634660 12 = true := by decide +kernel
private theorem c38 : B 7638756 12 = true := by decide +kernel
private theorem c39 : B 7642852 12 = true := by decide +kernel
private theorem c40 : B 7646948 12 = true := by decide +kernel
private theorem c41 : B 7651044 12 = true := by decide +kernel
private theorem c42 : B 7655140 12 = true := by decide +kernel
private theorem c43 : B 7659236 12 = true := by decide +kernel
private theorem c44 : B 7663332 12 = true := by decide +kernel
private theorem c45 : B 7667428 12 = true := by decide +kernel
private theorem c46 : B 7671524 12 = true := by decide +kernel
private theorem c47 : B 7675620 12 = true := by decide +kernel
private theorem c48 : B 7679716 12 = true := by decide +kernel
private theorem c49 : B 7683812 12 = true := by decide +kernel
private theorem c50 : B 7687908 12 = true := by decide +kernel
private theorem c51 : B 7692004 12 = true := by decide +kernel
private theorem c52 : B 7696100 12 = true := by decide +kernel
private theorem c53 : B 7700196 12 = true := by decide +kernel
private theorem c54 : B 7704292 12 = true := by decide +kernel
private theorem c55 : B 7708388 12 = true := by decide +kernel
private theorem c56 : B 7712484 12 = true := by decide +kernel
private theorem c57 : B 7716580 12 = true := by decide +kernel
private theorem c58 : B 7720676 12 = true := by decide +kernel
private theorem c59 : B 7724772 12 = true := by decide +kernel
private theorem c60 : B 7728868 12 = true := by decide +kernel
private theorem c61 : B 7732964 12 = true := by decide +kernel
private theorem c62 : B 7737060 12 = true := by decide +kernel
private theorem c63 : B 7741156 12 = true := by decide +kernel
private theorem c64 : B 7745252 12 = true := by decide +kernel
private theorem c65 : B 7749348 12 = true := by decide +kernel
private theorem c66 : B 7753444 12 = true := by decide +kernel
private theorem c67 : B 7757540 12 = true := by decide +kernel
private theorem c68 : B 7761636 12 = true := by decide +kernel
private theorem c69 : B 7765732 12 = true := by decide +kernel
private theorem c70 : B 7769828 12 = true := by decide +kernel
private theorem c71 : B 7773924 12 = true := by decide +kernel
private theorem c72 : B 7778020 12 = true := by decide +kernel
private theorem c73 : B 7782116 12 = true := by decide +kernel
private theorem c74 : B 7786212 12 = true := by decide +kernel
private theorem c75 : B 7790308 12 = true := by decide +kernel
private theorem c76 : B 7794404 12 = true := by decide +kernel
private theorem c77 : B 7798500 12 = true := by decide +kernel
private theorem c78 : B 7802596 12 = true := by decide +kernel
private theorem c79 : B 7806692 12 = true := by decide +kernel
private theorem c80 : B 7810788 12 = true := by decide +kernel
private theorem c81 : B 7814884 11 = true := by decide +kernel
private theorem c82 : B 7816932 9 = true := by decide +kernel
private theorem c83 : B 7817444 6 = true := by decide +kernel
private theorem c84 : B 7817508 5 = true := by decide +kernel
private theorem c85 : B 7817540 4 = true := by decide +kernel
private theorem c86 : B 7817556 3 = true := by decide +kernel
private theorem c87 : B 7817564 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H3_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (seg c78)) (joinSeg (seg c79) (joinSeg (seg c80) (seg c81)))) (joinSeg (joinSeg (seg c82) (joinSeg (seg c83) (seg c84))) (joinSeg (seg c85) (joinSeg (seg c86) (seg c87))))))))
