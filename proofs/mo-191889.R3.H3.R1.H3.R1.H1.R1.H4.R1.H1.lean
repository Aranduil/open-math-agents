import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H1_R1_H4_R1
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

private theorem c0 : B 2131757 12 = true := by decide +kernel
private theorem c1 : B 2135853 12 = true := by decide +kernel
private theorem c2 : B 2139949 12 = true := by decide +kernel
private theorem c3 : B 2144045 12 = true := by decide +kernel
private theorem c4 : B 2148141 12 = true := by decide +kernel
private theorem c5 : B 2152237 12 = true := by decide +kernel
private theorem c6 : B 2156333 12 = true := by decide +kernel
private theorem c7 : B 2160429 12 = true := by decide +kernel
private theorem c8 : B 2164525 12 = true := by decide +kernel
private theorem c9 : B 2168621 12 = true := by decide +kernel
private theorem c10 : B 2172717 12 = true := by decide +kernel
private theorem c11 : B 2176813 12 = true := by decide +kernel
private theorem c12 : B 2180909 12 = true := by decide +kernel
private theorem c13 : B 2185005 12 = true := by decide +kernel
private theorem c14 : B 2189101 12 = true := by decide +kernel
private theorem c15 : B 2193197 12 = true := by decide +kernel
private theorem c16 : B 2197293 12 = true := by decide +kernel
private theorem c17 : B 2201389 12 = true := by decide +kernel
private theorem c18 : B 2205485 12 = true := by decide +kernel
private theorem c19 : B 2209581 12 = true := by decide +kernel
private theorem c20 : B 2213677 12 = true := by decide +kernel
private theorem c21 : B 2217773 12 = true := by decide +kernel
private theorem c22 : B 2221869 12 = true := by decide +kernel
private theorem c23 : B 2225965 12 = true := by decide +kernel
private theorem c24 : B 2230061 12 = true := by decide +kernel
private theorem c25 : B 2234157 12 = true := by decide +kernel
private theorem c26 : B 2238253 12 = true := by decide +kernel
private theorem c27 : B 2242349 12 = true := by decide +kernel
private theorem c28 : B 2246445 12 = true := by decide +kernel
private theorem c29 : B 2250541 12 = true := by decide +kernel
private theorem c30 : B 2254637 12 = true := by decide +kernel
private theorem c31 : B 2258733 12 = true := by decide +kernel
private theorem c32 : B 2262829 12 = true := by decide +kernel
private theorem c33 : B 2266925 12 = true := by decide +kernel
private theorem c34 : B 2271021 12 = true := by decide +kernel
private theorem c35 : B 2275117 12 = true := by decide +kernel
private theorem c36 : B 2279213 12 = true := by decide +kernel
private theorem c37 : B 2283309 12 = true := by decide +kernel
private theorem c38 : B 2287405 12 = true := by decide +kernel
private theorem c39 : B 2291501 12 = true := by decide +kernel
private theorem c40 : B 2295597 12 = true := by decide +kernel
private theorem c41 : B 2299693 12 = true := by decide +kernel
private theorem c42 : B 2303789 12 = true := by decide +kernel
private theorem c43 : B 2307885 12 = true := by decide +kernel
private theorem c44 : B 2311981 12 = true := by decide +kernel
private theorem c45 : B 2316077 12 = true := by decide +kernel
private theorem c46 : B 2320173 12 = true := by decide +kernel
private theorem c47 : B 2324269 12 = true := by decide +kernel
private theorem c48 : B 2328365 12 = true := by decide +kernel
private theorem c49 : B 2332461 12 = true := by decide +kernel
private theorem c50 : B 2336557 12 = true := by decide +kernel
private theorem c51 : B 2340653 12 = true := by decide +kernel
private theorem c52 : B 2344749 12 = true := by decide +kernel
private theorem c53 : B 2348845 12 = true := by decide +kernel
private theorem c54 : B 2352941 12 = true := by decide +kernel
private theorem c55 : B 2357037 12 = true := by decide +kernel
private theorem c56 : B 2361133 12 = true := by decide +kernel
private theorem c57 : B 2365229 12 = true := by decide +kernel
private theorem c58 : B 2369325 12 = true := by decide +kernel
private theorem c59 : B 2373421 12 = true := by decide +kernel
private theorem c60 : B 2377517 12 = true := by decide +kernel
private theorem c61 : B 2381613 12 = true := by decide +kernel
private theorem c62 : B 2385709 12 = true := by decide +kernel
private theorem c63 : B 2389805 12 = true := by decide +kernel
private theorem c64 : B 2393901 12 = true := by decide +kernel
private theorem c65 : B 2397997 12 = true := by decide +kernel
private theorem c66 : B 2402093 12 = true := by decide +kernel
private theorem c67 : B 2406189 12 = true := by decide +kernel
private theorem c68 : B 2410285 12 = true := by decide +kernel
private theorem c69 : B 2414381 12 = true := by decide +kernel
private theorem c70 : B 2418477 12 = true := by decide +kernel
private theorem c71 : B 2422573 12 = true := by decide +kernel
private theorem c72 : B 2426669 12 = true := by decide +kernel
private theorem c73 : B 2430765 12 = true := by decide +kernel
private theorem c74 : B 2434861 12 = true := by decide +kernel
private theorem c75 : B 2438957 12 = true := by decide +kernel
private theorem c76 : B 2443053 12 = true := by decide +kernel
private theorem c77 : B 2447149 12 = true := by decide +kernel
private theorem c78 : B 2451245 12 = true := by decide +kernel
private theorem c79 : B 2455341 12 = true := by decide +kernel
private theorem c80 : B 2459437 12 = true := by decide +kernel
private theorem c81 : B 2463533 11 = true := by decide +kernel
private theorem c82 : B 2465581 9 = true := by decide +kernel
private theorem c83 : B 2466093 6 = true := by decide +kernel
private theorem c84 : B 2466157 5 = true := by decide +kernel
private theorem c85 : B 2466189 4 = true := by decide +kernel
private theorem c86 : B 2466205 3 = true := by decide +kernel
private theorem c87 : B 2466213 1 = true := by decide +kernel
private theorem c88 : B 2466215 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H1_R1_H4_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))) (joinSeg (seg c80) (joinSeg (seg c81) (seg c82)))) (joinSeg (joinSeg (seg c83) (joinSeg (seg c84) (seg c85))) (joinSeg (seg c86) (joinSeg (seg c87) (seg c88))))))))
