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

private theorem c0 : B 2028846 14 = true := by decide +kernel
private theorem c1 : B 2045230 14 = true := by decide +kernel
private theorem c2 : B 2061614 14 = true := by decide +kernel
private theorem c3 : B 2077998 14 = true := by decide +kernel
private theorem c4 : B 2094382 14 = true := by decide +kernel
private theorem c5 : B 2110766 14 = true := by decide +kernel
private theorem c6 : B 2127150 14 = true := by decide +kernel
private theorem c7 : B 2143534 14 = true := by decide +kernel
private theorem c8 : B 2159918 14 = true := by decide +kernel
private theorem c9 : B 2176302 14 = true := by decide +kernel
private theorem c10 : B 2192686 14 = true := by decide +kernel
private theorem c11 : B 2209070 14 = true := by decide +kernel
private theorem c12 : B 2225454 14 = true := by decide +kernel
private theorem c13 : B 2241838 14 = true := by decide +kernel
private theorem c14 : B 2258222 14 = true := by decide +kernel
private theorem c15 : B 2274606 14 = true := by decide +kernel
private theorem c16 : B 2290990 14 = true := by decide +kernel
private theorem c17 : B 2307374 14 = true := by decide +kernel
private theorem c18 : B 2323758 14 = true := by decide +kernel
private theorem c19 : B 2340142 14 = true := by decide +kernel
private theorem c20 : B 2356526 14 = true := by decide +kernel
private theorem c21 : B 2372910 14 = true := by decide +kernel
private theorem c22 : B 2389294 14 = true := by decide +kernel
private theorem c23 : B 2405678 14 = true := by decide +kernel
private theorem c24 : B 2422062 14 = true := by decide +kernel
private theorem c25 : B 2438446 14 = true := by decide +kernel
private theorem c26 : B 2454830 14 = true := by decide +kernel
private theorem c27 : B 2471214 14 = true := by decide +kernel
private theorem c28 : B 2487598 14 = true := by decide +kernel
private theorem c29 : B 2503982 14 = true := by decide +kernel
private theorem c30 : B 2520366 14 = true := by decide +kernel
private theorem c31 : B 2536750 14 = true := by decide +kernel
private theorem c32 : B 2553134 14 = true := by decide +kernel
private theorem c33 : B 2569518 14 = true := by decide +kernel
private theorem c34 : B 2585902 14 = true := by decide +kernel
private theorem c35 : B 2602286 14 = true := by decide +kernel
private theorem c36 : B 2618670 14 = true := by decide +kernel
private theorem c37 : B 2635054 14 = true := by decide +kernel
private theorem c38 : B 2651438 14 = true := by decide +kernel
private theorem c39 : B 2667822 14 = true := by decide +kernel
private theorem c40 : B 2684206 14 = true := by decide +kernel
private theorem c41 : B 2700590 14 = true := by decide +kernel
private theorem c42 : B 2716974 14 = true := by decide +kernel
private theorem c43 : B 2733358 14 = true := by decide +kernel
private theorem c44 : B 2749742 14 = true := by decide +kernel
private theorem c45 : B 2766126 14 = true := by decide +kernel
private theorem c46 : B 2782510 14 = true := by decide +kernel
private theorem c47 : B 2798894 14 = true := by decide +kernel
private theorem c48 : B 2815278 14 = true := by decide +kernel
private theorem c49 : B 2831662 14 = true := by decide +kernel
private theorem c50 : B 2848046 14 = true := by decide +kernel
private theorem c51 : B 2864430 14 = true := by decide +kernel
private theorem c52 : B 2880814 14 = true := by decide +kernel
private theorem c53 : B 2897198 14 = true := by decide +kernel
private theorem c54 : B 2913582 14 = true := by decide +kernel
private theorem c55 : B 2929966 14 = true := by decide +kernel
private theorem c56 : B 2946350 14 = true := by decide +kernel
private theorem c57 : B 2962734 14 = true := by decide +kernel
private theorem c58 : B 2979118 10 = true := by decide +kernel
private theorem c59 : B 2980142 9 = true := by decide +kernel
private theorem c60 : B 2980654 6 = true := by decide +kernel
private theorem c61 : B 2980718 5 = true := by decide +kernel
private theorem c62 : B 2980750 4 = true := by decide +kernel
private theorem c63 : B 2980766 1 = true := by decide +kernel
private theorem c64 : B 2980768 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H2_R1_H1_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (seg c7)))) (joinSeg (joinSeg (joinSeg (seg c8) (seg c9)) (joinSeg (seg c10) (seg c11))) (joinSeg (joinSeg (seg c12) (seg c13)) (joinSeg (seg c14) (seg c15))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c16) (seg c17)) (joinSeg (seg c18) (seg c19))) (joinSeg (joinSeg (seg c20) (seg c21)) (joinSeg (seg c22) (seg c23)))) (joinSeg (joinSeg (joinSeg (seg c24) (seg c25)) (joinSeg (seg c26) (seg c27))) (joinSeg (joinSeg (seg c28) (seg c29)) (joinSeg (seg c30) (seg c31)))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c32) (seg c33)) (joinSeg (seg c34) (seg c35))) (joinSeg (joinSeg (seg c36) (seg c37)) (joinSeg (seg c38) (seg c39)))) (joinSeg (joinSeg (joinSeg (seg c40) (seg c41)) (joinSeg (seg c42) (seg c43))) (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (seg c47))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c48) (seg c49)) (joinSeg (seg c50) (seg c51))) (joinSeg (joinSeg (seg c52) (seg c53)) (joinSeg (seg c54) (seg c55)))) (joinSeg (joinSeg (joinSeg (seg c56) (seg c57)) (joinSeg (seg c58) (seg c59))) (joinSeg (joinSeg (seg c60) (seg c61)) (joinSeg (seg c62) (joinSeg (seg c63) (seg c64))))))))
