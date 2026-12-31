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

private theorem c0 : B 2800676 12 = true := by decide +kernel
private theorem c1 : B 2804772 12 = true := by decide +kernel
private theorem c2 : B 2808868 12 = true := by decide +kernel
private theorem c3 : B 2812964 12 = true := by decide +kernel
private theorem c4 : B 2817060 12 = true := by decide +kernel
private theorem c5 : B 2821156 12 = true := by decide +kernel
private theorem c6 : B 2825252 12 = true := by decide +kernel
private theorem c7 : B 2829348 12 = true := by decide +kernel
private theorem c8 : B 2833444 12 = true := by decide +kernel
private theorem c9 : B 2837540 12 = true := by decide +kernel
private theorem c10 : B 2841636 12 = true := by decide +kernel
private theorem c11 : B 2845732 12 = true := by decide +kernel
private theorem c12 : B 2849828 12 = true := by decide +kernel
private theorem c13 : B 2853924 12 = true := by decide +kernel
private theorem c14 : B 2858020 12 = true := by decide +kernel
private theorem c15 : B 2862116 12 = true := by decide +kernel
private theorem c16 : B 2866212 12 = true := by decide +kernel
private theorem c17 : B 2870308 12 = true := by decide +kernel
private theorem c18 : B 2874404 12 = true := by decide +kernel
private theorem c19 : B 2878500 12 = true := by decide +kernel
private theorem c20 : B 2882596 12 = true := by decide +kernel
private theorem c21 : B 2886692 12 = true := by decide +kernel
private theorem c22 : B 2890788 12 = true := by decide +kernel
private theorem c23 : B 2894884 12 = true := by decide +kernel
private theorem c24 : B 2898980 12 = true := by decide +kernel
private theorem c25 : B 2903076 12 = true := by decide +kernel
private theorem c26 : B 2907172 12 = true := by decide +kernel
private theorem c27 : B 2911268 12 = true := by decide +kernel
private theorem c28 : B 2915364 12 = true := by decide +kernel
private theorem c29 : B 2919460 12 = true := by decide +kernel
private theorem c30 : B 2923556 12 = true := by decide +kernel
private theorem c31 : B 2927652 12 = true := by decide +kernel
private theorem c32 : B 2931748 12 = true := by decide +kernel
private theorem c33 : B 2935844 12 = true := by decide +kernel
private theorem c34 : B 2939940 12 = true := by decide +kernel
private theorem c35 : B 2944036 12 = true := by decide +kernel
private theorem c36 : B 2948132 12 = true := by decide +kernel
private theorem c37 : B 2952228 12 = true := by decide +kernel
private theorem c38 : B 2956324 12 = true := by decide +kernel
private theorem c39 : B 2960420 12 = true := by decide +kernel
private theorem c40 : B 2964516 12 = true := by decide +kernel
private theorem c41 : B 2968612 12 = true := by decide +kernel
private theorem c42 : B 2972708 12 = true := by decide +kernel
private theorem c43 : B 2976804 12 = true := by decide +kernel
private theorem c44 : B 2980900 12 = true := by decide +kernel
private theorem c45 : B 2984996 12 = true := by decide +kernel
private theorem c46 : B 2989092 12 = true := by decide +kernel
private theorem c47 : B 2993188 12 = true := by decide +kernel
private theorem c48 : B 2997284 12 = true := by decide +kernel
private theorem c49 : B 3001380 12 = true := by decide +kernel
private theorem c50 : B 3005476 12 = true := by decide +kernel
private theorem c51 : B 3009572 12 = true := by decide +kernel
private theorem c52 : B 3013668 12 = true := by decide +kernel
private theorem c53 : B 3017764 12 = true := by decide +kernel
private theorem c54 : B 3021860 12 = true := by decide +kernel
private theorem c55 : B 3025956 12 = true := by decide +kernel
private theorem c56 : B 3030052 12 = true := by decide +kernel
private theorem c57 : B 3034148 12 = true := by decide +kernel
private theorem c58 : B 3038244 12 = true := by decide +kernel
private theorem c59 : B 3042340 12 = true := by decide +kernel
private theorem c60 : B 3046436 12 = true := by decide +kernel
private theorem c61 : B 3050532 12 = true := by decide +kernel
private theorem c62 : B 3054628 12 = true := by decide +kernel
private theorem c63 : B 3058724 12 = true := by decide +kernel
private theorem c64 : B 3062820 12 = true := by decide +kernel
private theorem c65 : B 3066916 12 = true := by decide +kernel
private theorem c66 : B 3071012 12 = true := by decide +kernel
private theorem c67 : B 3075108 12 = true := by decide +kernel
private theorem c68 : B 3079204 12 = true := by decide +kernel
private theorem c69 : B 3083300 12 = true := by decide +kernel
private theorem c70 : B 3087396 12 = true := by decide +kernel
private theorem c71 : B 3091492 12 = true := by decide +kernel
private theorem c72 : B 3095588 12 = true := by decide +kernel
private theorem c73 : B 3099684 12 = true := by decide +kernel
private theorem c74 : B 3103780 12 = true := by decide +kernel
private theorem c75 : B 3107876 12 = true := by decide +kernel
private theorem c76 : B 3111972 12 = true := by decide +kernel
private theorem c77 : B 3116068 12 = true := by decide +kernel
private theorem c78 : B 3120164 12 = true := by decide +kernel
private theorem c79 : B 3124260 12 = true := by decide +kernel
private theorem c80 : B 3128356 12 = true := by decide +kernel
private theorem c81 : B 3132452 11 = true := by decide +kernel
private theorem c82 : B 3134500 9 = true := by decide +kernel
private theorem c83 : B 3135012 6 = true := by decide +kernel
private theorem c84 : B 3135076 5 = true := by decide +kernel
private theorem c85 : B 3135108 4 = true := by decide +kernel
private theorem c86 : B 3135124 3 = true := by decide +kernel
private theorem c87 : B 3135132 1 = true := by decide +kernel
private theorem c88 : B 3135134 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H1_R1_H4_R1.H3 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))) (joinSeg (seg c80) (joinSeg (seg c81) (seg c82)))) (joinSeg (joinSeg (seg c83) (joinSeg (seg c84) (seg c85))) (joinSeg (seg c86) (joinSeg (seg c87) (seg c88))))))))
