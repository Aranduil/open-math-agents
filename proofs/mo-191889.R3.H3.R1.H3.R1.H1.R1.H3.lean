import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H1_R1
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

private theorem c0 : B 1797297 12 = true := by decide +kernel
private theorem c1 : B 1801393 12 = true := by decide +kernel
private theorem c2 : B 1805489 12 = true := by decide +kernel
private theorem c3 : B 1809585 12 = true := by decide +kernel
private theorem c4 : B 1813681 12 = true := by decide +kernel
private theorem c5 : B 1817777 12 = true := by decide +kernel
private theorem c6 : B 1821873 12 = true := by decide +kernel
private theorem c7 : B 1825969 12 = true := by decide +kernel
private theorem c8 : B 1830065 12 = true := by decide +kernel
private theorem c9 : B 1834161 12 = true := by decide +kernel
private theorem c10 : B 1838257 12 = true := by decide +kernel
private theorem c11 : B 1842353 12 = true := by decide +kernel
private theorem c12 : B 1846449 12 = true := by decide +kernel
private theorem c13 : B 1850545 12 = true := by decide +kernel
private theorem c14 : B 1854641 12 = true := by decide +kernel
private theorem c15 : B 1858737 12 = true := by decide +kernel
private theorem c16 : B 1862833 12 = true := by decide +kernel
private theorem c17 : B 1866929 12 = true := by decide +kernel
private theorem c18 : B 1871025 12 = true := by decide +kernel
private theorem c19 : B 1875121 12 = true := by decide +kernel
private theorem c20 : B 1879217 12 = true := by decide +kernel
private theorem c21 : B 1883313 12 = true := by decide +kernel
private theorem c22 : B 1887409 12 = true := by decide +kernel
private theorem c23 : B 1891505 12 = true := by decide +kernel
private theorem c24 : B 1895601 12 = true := by decide +kernel
private theorem c25 : B 1899697 12 = true := by decide +kernel
private theorem c26 : B 1903793 12 = true := by decide +kernel
private theorem c27 : B 1907889 12 = true := by decide +kernel
private theorem c28 : B 1911985 12 = true := by decide +kernel
private theorem c29 : B 1916081 12 = true := by decide +kernel
private theorem c30 : B 1920177 12 = true := by decide +kernel
private theorem c31 : B 1924273 12 = true := by decide +kernel
private theorem c32 : B 1928369 12 = true := by decide +kernel
private theorem c33 : B 1932465 12 = true := by decide +kernel
private theorem c34 : B 1936561 12 = true := by decide +kernel
private theorem c35 : B 1940657 12 = true := by decide +kernel
private theorem c36 : B 1944753 12 = true := by decide +kernel
private theorem c37 : B 1948849 12 = true := by decide +kernel
private theorem c38 : B 1952945 12 = true := by decide +kernel
private theorem c39 : B 1957041 12 = true := by decide +kernel
private theorem c40 : B 1961137 12 = true := by decide +kernel
private theorem c41 : B 1965233 12 = true := by decide +kernel
private theorem c42 : B 1969329 12 = true := by decide +kernel
private theorem c43 : B 1973425 12 = true := by decide +kernel
private theorem c44 : B 1977521 12 = true := by decide +kernel
private theorem c45 : B 1981617 12 = true := by decide +kernel
private theorem c46 : B 1985713 12 = true := by decide +kernel
private theorem c47 : B 1989809 12 = true := by decide +kernel
private theorem c48 : B 1993905 12 = true := by decide +kernel
private theorem c49 : B 1998001 12 = true := by decide +kernel
private theorem c50 : B 2002097 12 = true := by decide +kernel
private theorem c51 : B 2006193 12 = true := by decide +kernel
private theorem c52 : B 2010289 12 = true := by decide +kernel
private theorem c53 : B 2014385 12 = true := by decide +kernel
private theorem c54 : B 2018481 12 = true := by decide +kernel
private theorem c55 : B 2022577 12 = true := by decide +kernel
private theorem c56 : B 2026673 12 = true := by decide +kernel
private theorem c57 : B 2030769 12 = true := by decide +kernel
private theorem c58 : B 2034865 12 = true := by decide +kernel
private theorem c59 : B 2038961 12 = true := by decide +kernel
private theorem c60 : B 2043057 12 = true := by decide +kernel
private theorem c61 : B 2047153 12 = true := by decide +kernel
private theorem c62 : B 2051249 12 = true := by decide +kernel
private theorem c63 : B 2055345 12 = true := by decide +kernel
private theorem c64 : B 2059441 12 = true := by decide +kernel
private theorem c65 : B 2063537 12 = true := by decide +kernel
private theorem c66 : B 2067633 12 = true := by decide +kernel
private theorem c67 : B 2071729 12 = true := by decide +kernel
private theorem c68 : B 2075825 12 = true := by decide +kernel
private theorem c69 : B 2079921 12 = true := by decide +kernel
private theorem c70 : B 2084017 12 = true := by decide +kernel
private theorem c71 : B 2088113 12 = true := by decide +kernel
private theorem c72 : B 2092209 12 = true := by decide +kernel
private theorem c73 : B 2096305 12 = true := by decide +kernel
private theorem c74 : B 2100401 12 = true := by decide +kernel
private theorem c75 : B 2104497 12 = true := by decide +kernel
private theorem c76 : B 2108593 12 = true := by decide +kernel
private theorem c77 : B 2112689 12 = true := by decide +kernel
private theorem c78 : B 2116785 12 = true := by decide +kernel
private theorem c79 : B 2120881 12 = true := by decide +kernel
private theorem c80 : B 2124977 12 = true := by decide +kernel
private theorem c81 : B 2129073 11 = true := by decide +kernel
private theorem c82 : B 2131121 9 = true := by decide +kernel
private theorem c83 : B 2131633 6 = true := by decide +kernel
private theorem c84 : B 2131697 5 = true := by decide +kernel
private theorem c85 : B 2131729 4 = true := by decide +kernel
private theorem c86 : B 2131745 3 = true := by decide +kernel
private theorem c87 : B 2131753 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H1_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (seg c78)) (joinSeg (seg c79) (joinSeg (seg c80) (seg c81)))) (joinSeg (joinSeg (seg c82) (joinSeg (seg c83) (seg c84))) (joinSeg (seg c85) (joinSeg (seg c86) (seg c87))))))))
