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

private theorem c0 : B 10827703 12 = true := by decide +kernel
private theorem c1 : B 10831799 12 = true := by decide +kernel
private theorem c2 : B 10835895 12 = true := by decide +kernel
private theorem c3 : B 10839991 12 = true := by decide +kernel
private theorem c4 : B 10844087 12 = true := by decide +kernel
private theorem c5 : B 10848183 12 = true := by decide +kernel
private theorem c6 : B 10852279 12 = true := by decide +kernel
private theorem c7 : B 10856375 12 = true := by decide +kernel
private theorem c8 : B 10860471 12 = true := by decide +kernel
private theorem c9 : B 10864567 12 = true := by decide +kernel
private theorem c10 : B 10868663 12 = true := by decide +kernel
private theorem c11 : B 10872759 12 = true := by decide +kernel
private theorem c12 : B 10876855 12 = true := by decide +kernel
private theorem c13 : B 10880951 12 = true := by decide +kernel
private theorem c14 : B 10885047 12 = true := by decide +kernel
private theorem c15 : B 10889143 12 = true := by decide +kernel
private theorem c16 : B 10893239 12 = true := by decide +kernel
private theorem c17 : B 10897335 12 = true := by decide +kernel
private theorem c18 : B 10901431 12 = true := by decide +kernel
private theorem c19 : B 10905527 12 = true := by decide +kernel
private theorem c20 : B 10909623 12 = true := by decide +kernel
private theorem c21 : B 10913719 12 = true := by decide +kernel
private theorem c22 : B 10917815 12 = true := by decide +kernel
private theorem c23 : B 10921911 12 = true := by decide +kernel
private theorem c24 : B 10926007 12 = true := by decide +kernel
private theorem c25 : B 10930103 12 = true := by decide +kernel
private theorem c26 : B 10934199 12 = true := by decide +kernel
private theorem c27 : B 10938295 12 = true := by decide +kernel
private theorem c28 : B 10942391 12 = true := by decide +kernel
private theorem c29 : B 10946487 12 = true := by decide +kernel
private theorem c30 : B 10950583 12 = true := by decide +kernel
private theorem c31 : B 10954679 12 = true := by decide +kernel
private theorem c32 : B 10958775 12 = true := by decide +kernel
private theorem c33 : B 10962871 12 = true := by decide +kernel
private theorem c34 : B 10966967 12 = true := by decide +kernel
private theorem c35 : B 10971063 12 = true := by decide +kernel
private theorem c36 : B 10975159 12 = true := by decide +kernel
private theorem c37 : B 10979255 12 = true := by decide +kernel
private theorem c38 : B 10983351 12 = true := by decide +kernel
private theorem c39 : B 10987447 12 = true := by decide +kernel
private theorem c40 : B 10991543 12 = true := by decide +kernel
private theorem c41 : B 10995639 12 = true := by decide +kernel
private theorem c42 : B 10999735 12 = true := by decide +kernel
private theorem c43 : B 11003831 12 = true := by decide +kernel
private theorem c44 : B 11007927 12 = true := by decide +kernel
private theorem c45 : B 11012023 12 = true := by decide +kernel
private theorem c46 : B 11016119 12 = true := by decide +kernel
private theorem c47 : B 11020215 12 = true := by decide +kernel
private theorem c48 : B 11024311 12 = true := by decide +kernel
private theorem c49 : B 11028407 12 = true := by decide +kernel
private theorem c50 : B 11032503 12 = true := by decide +kernel
private theorem c51 : B 11036599 12 = true := by decide +kernel
private theorem c52 : B 11040695 12 = true := by decide +kernel
private theorem c53 : B 11044791 12 = true := by decide +kernel
private theorem c54 : B 11048887 12 = true := by decide +kernel
private theorem c55 : B 11052983 12 = true := by decide +kernel
private theorem c56 : B 11057079 12 = true := by decide +kernel
private theorem c57 : B 11061175 12 = true := by decide +kernel
private theorem c58 : B 11065271 12 = true := by decide +kernel
private theorem c59 : B 11069367 12 = true := by decide +kernel
private theorem c60 : B 11073463 12 = true := by decide +kernel
private theorem c61 : B 11077559 12 = true := by decide +kernel
private theorem c62 : B 11081655 12 = true := by decide +kernel
private theorem c63 : B 11085751 12 = true := by decide +kernel
private theorem c64 : B 11089847 12 = true := by decide +kernel
private theorem c65 : B 11093943 12 = true := by decide +kernel
private theorem c66 : B 11098039 12 = true := by decide +kernel
private theorem c67 : B 11102135 12 = true := by decide +kernel
private theorem c68 : B 11106231 12 = true := by decide +kernel
private theorem c69 : B 11110327 12 = true := by decide +kernel
private theorem c70 : B 11114423 12 = true := by decide +kernel
private theorem c71 : B 11118519 12 = true := by decide +kernel
private theorem c72 : B 11122615 12 = true := by decide +kernel
private theorem c73 : B 11126711 12 = true := by decide +kernel
private theorem c74 : B 11130807 12 = true := by decide +kernel
private theorem c75 : B 11134903 12 = true := by decide +kernel
private theorem c76 : B 11138999 12 = true := by decide +kernel
private theorem c77 : B 11143095 12 = true := by decide +kernel
private theorem c78 : B 11147191 12 = true := by decide +kernel
private theorem c79 : B 11151287 12 = true := by decide +kernel
private theorem c80 : B 11155383 12 = true := by decide +kernel
private theorem c81 : B 11159479 11 = true := by decide +kernel
private theorem c82 : B 11161527 9 = true := by decide +kernel
private theorem c83 : B 11162039 6 = true := by decide +kernel
private theorem c84 : B 11162103 5 = true := by decide +kernel
private theorem c85 : B 11162135 4 = true := by decide +kernel
private theorem c86 : B 11162151 3 = true := by decide +kernel
private theorem c87 : B 11162159 1 = true := by decide +kernel
private theorem c88 : B 11162161 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H4_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))) (joinSeg (seg c80) (joinSeg (seg c81) (seg c82)))) (joinSeg (joinSeg (seg c83) (joinSeg (seg c84) (seg c85))) (joinSeg (seg c86) (joinSeg (seg c87) (seg c88))))))))
