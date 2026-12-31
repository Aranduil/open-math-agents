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

private theorem c0 : B 11162162 12 = true := by decide +kernel
private theorem c1 : B 11166258 12 = true := by decide +kernel
private theorem c2 : B 11170354 12 = true := by decide +kernel
private theorem c3 : B 11174450 12 = true := by decide +kernel
private theorem c4 : B 11178546 12 = true := by decide +kernel
private theorem c5 : B 11182642 12 = true := by decide +kernel
private theorem c6 : B 11186738 12 = true := by decide +kernel
private theorem c7 : B 11190834 12 = true := by decide +kernel
private theorem c8 : B 11194930 12 = true := by decide +kernel
private theorem c9 : B 11199026 12 = true := by decide +kernel
private theorem c10 : B 11203122 12 = true := by decide +kernel
private theorem c11 : B 11207218 12 = true := by decide +kernel
private theorem c12 : B 11211314 12 = true := by decide +kernel
private theorem c13 : B 11215410 12 = true := by decide +kernel
private theorem c14 : B 11219506 12 = true := by decide +kernel
private theorem c15 : B 11223602 12 = true := by decide +kernel
private theorem c16 : B 11227698 12 = true := by decide +kernel
private theorem c17 : B 11231794 12 = true := by decide +kernel
private theorem c18 : B 11235890 12 = true := by decide +kernel
private theorem c19 : B 11239986 12 = true := by decide +kernel
private theorem c20 : B 11244082 12 = true := by decide +kernel
private theorem c21 : B 11248178 12 = true := by decide +kernel
private theorem c22 : B 11252274 12 = true := by decide +kernel
private theorem c23 : B 11256370 12 = true := by decide +kernel
private theorem c24 : B 11260466 12 = true := by decide +kernel
private theorem c25 : B 11264562 12 = true := by decide +kernel
private theorem c26 : B 11268658 12 = true := by decide +kernel
private theorem c27 : B 11272754 12 = true := by decide +kernel
private theorem c28 : B 11276850 12 = true := by decide +kernel
private theorem c29 : B 11280946 12 = true := by decide +kernel
private theorem c30 : B 11285042 12 = true := by decide +kernel
private theorem c31 : B 11289138 12 = true := by decide +kernel
private theorem c32 : B 11293234 12 = true := by decide +kernel
private theorem c33 : B 11297330 12 = true := by decide +kernel
private theorem c34 : B 11301426 12 = true := by decide +kernel
private theorem c35 : B 11305522 12 = true := by decide +kernel
private theorem c36 : B 11309618 12 = true := by decide +kernel
private theorem c37 : B 11313714 12 = true := by decide +kernel
private theorem c38 : B 11317810 12 = true := by decide +kernel
private theorem c39 : B 11321906 12 = true := by decide +kernel
private theorem c40 : B 11326002 12 = true := by decide +kernel
private theorem c41 : B 11330098 12 = true := by decide +kernel
private theorem c42 : B 11334194 12 = true := by decide +kernel
private theorem c43 : B 11338290 12 = true := by decide +kernel
private theorem c44 : B 11342386 12 = true := by decide +kernel
private theorem c45 : B 11346482 12 = true := by decide +kernel
private theorem c46 : B 11350578 12 = true := by decide +kernel
private theorem c47 : B 11354674 12 = true := by decide +kernel
private theorem c48 : B 11358770 12 = true := by decide +kernel
private theorem c49 : B 11362866 12 = true := by decide +kernel
private theorem c50 : B 11366962 12 = true := by decide +kernel
private theorem c51 : B 11371058 12 = true := by decide +kernel
private theorem c52 : B 11375154 12 = true := by decide +kernel
private theorem c53 : B 11379250 12 = true := by decide +kernel
private theorem c54 : B 11383346 12 = true := by decide +kernel
private theorem c55 : B 11387442 12 = true := by decide +kernel
private theorem c56 : B 11391538 12 = true := by decide +kernel
private theorem c57 : B 11395634 12 = true := by decide +kernel
private theorem c58 : B 11399730 12 = true := by decide +kernel
private theorem c59 : B 11403826 12 = true := by decide +kernel
private theorem c60 : B 11407922 12 = true := by decide +kernel
private theorem c61 : B 11412018 12 = true := by decide +kernel
private theorem c62 : B 11416114 12 = true := by decide +kernel
private theorem c63 : B 11420210 12 = true := by decide +kernel
private theorem c64 : B 11424306 12 = true := by decide +kernel
private theorem c65 : B 11428402 12 = true := by decide +kernel
private theorem c66 : B 11432498 12 = true := by decide +kernel
private theorem c67 : B 11436594 12 = true := by decide +kernel
private theorem c68 : B 11440690 12 = true := by decide +kernel
private theorem c69 : B 11444786 12 = true := by decide +kernel
private theorem c70 : B 11448882 12 = true := by decide +kernel
private theorem c71 : B 11452978 12 = true := by decide +kernel
private theorem c72 : B 11457074 12 = true := by decide +kernel
private theorem c73 : B 11461170 12 = true := by decide +kernel
private theorem c74 : B 11465266 12 = true := by decide +kernel
private theorem c75 : B 11469362 12 = true := by decide +kernel
private theorem c76 : B 11473458 12 = true := by decide +kernel
private theorem c77 : B 11477554 12 = true := by decide +kernel
private theorem c78 : B 11481650 12 = true := by decide +kernel
private theorem c79 : B 11485746 12 = true := by decide +kernel
private theorem c80 : B 11489842 12 = true := by decide +kernel
private theorem c81 : B 11493938 11 = true := by decide +kernel
private theorem c82 : B 11495986 9 = true := by decide +kernel
private theorem c83 : B 11496498 6 = true := by decide +kernel
private theorem c84 : B 11496562 5 = true := by decide +kernel
private theorem c85 : B 11496594 4 = true := by decide +kernel
private theorem c86 : B 11496610 3 = true := by decide +kernel
private theorem c87 : B 11496618 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H4_R1_H4_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (seg c78)) (joinSeg (seg c79) (joinSeg (seg c80) (seg c81)))) (joinSeg (joinSeg (seg c82) (joinSeg (seg c83) (seg c84))) (joinSeg (seg c85) (joinSeg (seg c86) (seg c87))))))))
