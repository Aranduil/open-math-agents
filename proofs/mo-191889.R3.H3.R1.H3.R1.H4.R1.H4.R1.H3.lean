import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H4_R1_H4_R1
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

private theorem c0 : B 11831081 12 = true := by decide +kernel
private theorem c1 : B 11835177 12 = true := by decide +kernel
private theorem c2 : B 11839273 12 = true := by decide +kernel
private theorem c3 : B 11843369 12 = true := by decide +kernel
private theorem c4 : B 11847465 12 = true := by decide +kernel
private theorem c5 : B 11851561 12 = true := by decide +kernel
private theorem c6 : B 11855657 12 = true := by decide +kernel
private theorem c7 : B 11859753 12 = true := by decide +kernel
private theorem c8 : B 11863849 12 = true := by decide +kernel
private theorem c9 : B 11867945 12 = true := by decide +kernel
private theorem c10 : B 11872041 12 = true := by decide +kernel
private theorem c11 : B 11876137 12 = true := by decide +kernel
private theorem c12 : B 11880233 12 = true := by decide +kernel
private theorem c13 : B 11884329 12 = true := by decide +kernel
private theorem c14 : B 11888425 12 = true := by decide +kernel
private theorem c15 : B 11892521 12 = true := by decide +kernel
private theorem c16 : B 11896617 12 = true := by decide +kernel
private theorem c17 : B 11900713 12 = true := by decide +kernel
private theorem c18 : B 11904809 12 = true := by decide +kernel
private theorem c19 : B 11908905 12 = true := by decide +kernel
private theorem c20 : B 11913001 12 = true := by decide +kernel
private theorem c21 : B 11917097 12 = true := by decide +kernel
private theorem c22 : B 11921193 12 = true := by decide +kernel
private theorem c23 : B 11925289 12 = true := by decide +kernel
private theorem c24 : B 11929385 12 = true := by decide +kernel
private theorem c25 : B 11933481 12 = true := by decide +kernel
private theorem c26 : B 11937577 12 = true := by decide +kernel
private theorem c27 : B 11941673 12 = true := by decide +kernel
private theorem c28 : B 11945769 12 = true := by decide +kernel
private theorem c29 : B 11949865 12 = true := by decide +kernel
private theorem c30 : B 11953961 12 = true := by decide +kernel
private theorem c31 : B 11958057 12 = true := by decide +kernel
private theorem c32 : B 11962153 12 = true := by decide +kernel
private theorem c33 : B 11966249 12 = true := by decide +kernel
private theorem c34 : B 11970345 12 = true := by decide +kernel
private theorem c35 : B 11974441 12 = true := by decide +kernel
private theorem c36 : B 11978537 12 = true := by decide +kernel
private theorem c37 : B 11982633 12 = true := by decide +kernel
private theorem c38 : B 11986729 12 = true := by decide +kernel
private theorem c39 : B 11990825 12 = true := by decide +kernel
private theorem c40 : B 11994921 12 = true := by decide +kernel
private theorem c41 : B 11999017 12 = true := by decide +kernel
private theorem c42 : B 12003113 12 = true := by decide +kernel
private theorem c43 : B 12007209 12 = true := by decide +kernel
private theorem c44 : B 12011305 12 = true := by decide +kernel
private theorem c45 : B 12015401 12 = true := by decide +kernel
private theorem c46 : B 12019497 12 = true := by decide +kernel
private theorem c47 : B 12023593 12 = true := by decide +kernel
private theorem c48 : B 12027689 12 = true := by decide +kernel
private theorem c49 : B 12031785 12 = true := by decide +kernel
private theorem c50 : B 12035881 12 = true := by decide +kernel
private theorem c51 : B 12039977 12 = true := by decide +kernel
private theorem c52 : B 12044073 12 = true := by decide +kernel
private theorem c53 : B 12048169 12 = true := by decide +kernel
private theorem c54 : B 12052265 12 = true := by decide +kernel
private theorem c55 : B 12056361 12 = true := by decide +kernel
private theorem c56 : B 12060457 12 = true := by decide +kernel
private theorem c57 : B 12064553 12 = true := by decide +kernel
private theorem c58 : B 12068649 12 = true := by decide +kernel
private theorem c59 : B 12072745 12 = true := by decide +kernel
private theorem c60 : B 12076841 12 = true := by decide +kernel
private theorem c61 : B 12080937 12 = true := by decide +kernel
private theorem c62 : B 12085033 12 = true := by decide +kernel
private theorem c63 : B 12089129 12 = true := by decide +kernel
private theorem c64 : B 12093225 12 = true := by decide +kernel
private theorem c65 : B 12097321 12 = true := by decide +kernel
private theorem c66 : B 12101417 12 = true := by decide +kernel
private theorem c67 : B 12105513 12 = true := by decide +kernel
private theorem c68 : B 12109609 12 = true := by decide +kernel
private theorem c69 : B 12113705 12 = true := by decide +kernel
private theorem c70 : B 12117801 12 = true := by decide +kernel
private theorem c71 : B 12121897 12 = true := by decide +kernel
private theorem c72 : B 12125993 12 = true := by decide +kernel
private theorem c73 : B 12130089 12 = true := by decide +kernel
private theorem c74 : B 12134185 12 = true := by decide +kernel
private theorem c75 : B 12138281 12 = true := by decide +kernel
private theorem c76 : B 12142377 12 = true := by decide +kernel
private theorem c77 : B 12146473 12 = true := by decide +kernel
private theorem c78 : B 12150569 12 = true := by decide +kernel
private theorem c79 : B 12154665 12 = true := by decide +kernel
private theorem c80 : B 12158761 12 = true := by decide +kernel
private theorem c81 : B 12162857 11 = true := by decide +kernel
private theorem c82 : B 12164905 9 = true := by decide +kernel
private theorem c83 : B 12165417 6 = true := by decide +kernel
private theorem c84 : B 12165481 5 = true := by decide +kernel
private theorem c85 : B 12165513 4 = true := by decide +kernel
private theorem c86 : B 12165529 3 = true := by decide +kernel
private theorem c87 : B 12165537 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H4_R1_H4_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (seg c78)) (joinSeg (seg c79) (joinSeg (seg c80) (seg c81)))) (joinSeg (joinSeg (seg c82) (joinSeg (seg c83) (seg c84))) (joinSeg (seg c85) (joinSeg (seg c86) (seg c87))))))))
