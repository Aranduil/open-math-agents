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

private theorem c0 : B 2466216 12 = true := by decide +kernel
private theorem c1 : B 2470312 12 = true := by decide +kernel
private theorem c2 : B 2474408 12 = true := by decide +kernel
private theorem c3 : B 2478504 12 = true := by decide +kernel
private theorem c4 : B 2482600 12 = true := by decide +kernel
private theorem c5 : B 2486696 12 = true := by decide +kernel
private theorem c6 : B 2490792 12 = true := by decide +kernel
private theorem c7 : B 2494888 12 = true := by decide +kernel
private theorem c8 : B 2498984 12 = true := by decide +kernel
private theorem c9 : B 2503080 12 = true := by decide +kernel
private theorem c10 : B 2507176 12 = true := by decide +kernel
private theorem c11 : B 2511272 12 = true := by decide +kernel
private theorem c12 : B 2515368 12 = true := by decide +kernel
private theorem c13 : B 2519464 12 = true := by decide +kernel
private theorem c14 : B 2523560 12 = true := by decide +kernel
private theorem c15 : B 2527656 12 = true := by decide +kernel
private theorem c16 : B 2531752 12 = true := by decide +kernel
private theorem c17 : B 2535848 12 = true := by decide +kernel
private theorem c18 : B 2539944 12 = true := by decide +kernel
private theorem c19 : B 2544040 12 = true := by decide +kernel
private theorem c20 : B 2548136 12 = true := by decide +kernel
private theorem c21 : B 2552232 12 = true := by decide +kernel
private theorem c22 : B 2556328 12 = true := by decide +kernel
private theorem c23 : B 2560424 12 = true := by decide +kernel
private theorem c24 : B 2564520 12 = true := by decide +kernel
private theorem c25 : B 2568616 12 = true := by decide +kernel
private theorem c26 : B 2572712 12 = true := by decide +kernel
private theorem c27 : B 2576808 12 = true := by decide +kernel
private theorem c28 : B 2580904 12 = true := by decide +kernel
private theorem c29 : B 2585000 12 = true := by decide +kernel
private theorem c30 : B 2589096 12 = true := by decide +kernel
private theorem c31 : B 2593192 12 = true := by decide +kernel
private theorem c32 : B 2597288 12 = true := by decide +kernel
private theorem c33 : B 2601384 12 = true := by decide +kernel
private theorem c34 : B 2605480 12 = true := by decide +kernel
private theorem c35 : B 2609576 12 = true := by decide +kernel
private theorem c36 : B 2613672 12 = true := by decide +kernel
private theorem c37 : B 2617768 12 = true := by decide +kernel
private theorem c38 : B 2621864 12 = true := by decide +kernel
private theorem c39 : B 2625960 12 = true := by decide +kernel
private theorem c40 : B 2630056 12 = true := by decide +kernel
private theorem c41 : B 2634152 12 = true := by decide +kernel
private theorem c42 : B 2638248 12 = true := by decide +kernel
private theorem c43 : B 2642344 12 = true := by decide +kernel
private theorem c44 : B 2646440 12 = true := by decide +kernel
private theorem c45 : B 2650536 12 = true := by decide +kernel
private theorem c46 : B 2654632 12 = true := by decide +kernel
private theorem c47 : B 2658728 12 = true := by decide +kernel
private theorem c48 : B 2662824 12 = true := by decide +kernel
private theorem c49 : B 2666920 12 = true := by decide +kernel
private theorem c50 : B 2671016 12 = true := by decide +kernel
private theorem c51 : B 2675112 12 = true := by decide +kernel
private theorem c52 : B 2679208 12 = true := by decide +kernel
private theorem c53 : B 2683304 12 = true := by decide +kernel
private theorem c54 : B 2687400 12 = true := by decide +kernel
private theorem c55 : B 2691496 12 = true := by decide +kernel
private theorem c56 : B 2695592 12 = true := by decide +kernel
private theorem c57 : B 2699688 12 = true := by decide +kernel
private theorem c58 : B 2703784 12 = true := by decide +kernel
private theorem c59 : B 2707880 12 = true := by decide +kernel
private theorem c60 : B 2711976 12 = true := by decide +kernel
private theorem c61 : B 2716072 12 = true := by decide +kernel
private theorem c62 : B 2720168 12 = true := by decide +kernel
private theorem c63 : B 2724264 12 = true := by decide +kernel
private theorem c64 : B 2728360 12 = true := by decide +kernel
private theorem c65 : B 2732456 12 = true := by decide +kernel
private theorem c66 : B 2736552 12 = true := by decide +kernel
private theorem c67 : B 2740648 12 = true := by decide +kernel
private theorem c68 : B 2744744 12 = true := by decide +kernel
private theorem c69 : B 2748840 12 = true := by decide +kernel
private theorem c70 : B 2752936 12 = true := by decide +kernel
private theorem c71 : B 2757032 12 = true := by decide +kernel
private theorem c72 : B 2761128 12 = true := by decide +kernel
private theorem c73 : B 2765224 12 = true := by decide +kernel
private theorem c74 : B 2769320 12 = true := by decide +kernel
private theorem c75 : B 2773416 12 = true := by decide +kernel
private theorem c76 : B 2777512 12 = true := by decide +kernel
private theorem c77 : B 2781608 12 = true := by decide +kernel
private theorem c78 : B 2785704 12 = true := by decide +kernel
private theorem c79 : B 2789800 12 = true := by decide +kernel
private theorem c80 : B 2793896 12 = true := by decide +kernel
private theorem c81 : B 2797992 11 = true := by decide +kernel
private theorem c82 : B 2800040 9 = true := by decide +kernel
private theorem c83 : B 2800552 6 = true := by decide +kernel
private theorem c84 : B 2800616 5 = true := by decide +kernel
private theorem c85 : B 2800648 4 = true := by decide +kernel
private theorem c86 : B 2800664 3 = true := by decide +kernel
private theorem c87 : B 2800672 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H1_R1_H4_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (seg c78)) (joinSeg (seg c79) (joinSeg (seg c80) (seg c81)))) (joinSeg (joinSeg (seg c82) (joinSeg (seg c83) (seg c84))) (joinSeg (seg c85) (joinSeg (seg c86) (seg c87))))))))
