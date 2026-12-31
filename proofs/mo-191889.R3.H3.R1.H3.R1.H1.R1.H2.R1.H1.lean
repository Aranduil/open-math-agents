import OMAReductions.R_mo_191889_R3_H3_R1_H3_R1_H1_R1_H2_R1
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

private theorem c0 : B 459459 12 = true := by decide +kernel
private theorem c1 : B 463555 12 = true := by decide +kernel
private theorem c2 : B 467651 12 = true := by decide +kernel
private theorem c3 : B 471747 12 = true := by decide +kernel
private theorem c4 : B 475843 12 = true := by decide +kernel
private theorem c5 : B 479939 12 = true := by decide +kernel
private theorem c6 : B 484035 12 = true := by decide +kernel
private theorem c7 : B 488131 12 = true := by decide +kernel
private theorem c8 : B 492227 12 = true := by decide +kernel
private theorem c9 : B 496323 12 = true := by decide +kernel
private theorem c10 : B 500419 12 = true := by decide +kernel
private theorem c11 : B 504515 12 = true := by decide +kernel
private theorem c12 : B 508611 12 = true := by decide +kernel
private theorem c13 : B 512707 12 = true := by decide +kernel
private theorem c14 : B 516803 12 = true := by decide +kernel
private theorem c15 : B 520899 12 = true := by decide +kernel
private theorem c16 : B 524995 12 = true := by decide +kernel
private theorem c17 : B 529091 12 = true := by decide +kernel
private theorem c18 : B 533187 12 = true := by decide +kernel
private theorem c19 : B 537283 12 = true := by decide +kernel
private theorem c20 : B 541379 12 = true := by decide +kernel
private theorem c21 : B 545475 12 = true := by decide +kernel
private theorem c22 : B 549571 12 = true := by decide +kernel
private theorem c23 : B 553667 12 = true := by decide +kernel
private theorem c24 : B 557763 12 = true := by decide +kernel
private theorem c25 : B 561859 12 = true := by decide +kernel
private theorem c26 : B 565955 12 = true := by decide +kernel
private theorem c27 : B 570051 12 = true := by decide +kernel
private theorem c28 : B 574147 12 = true := by decide +kernel
private theorem c29 : B 578243 12 = true := by decide +kernel
private theorem c30 : B 582339 12 = true := by decide +kernel
private theorem c31 : B 586435 12 = true := by decide +kernel
private theorem c32 : B 590531 12 = true := by decide +kernel
private theorem c33 : B 594627 12 = true := by decide +kernel
private theorem c34 : B 598723 12 = true := by decide +kernel
private theorem c35 : B 602819 12 = true := by decide +kernel
private theorem c36 : B 606915 12 = true := by decide +kernel
private theorem c37 : B 611011 12 = true := by decide +kernel
private theorem c38 : B 615107 12 = true := by decide +kernel
private theorem c39 : B 619203 12 = true := by decide +kernel
private theorem c40 : B 623299 12 = true := by decide +kernel
private theorem c41 : B 627395 12 = true := by decide +kernel
private theorem c42 : B 631491 12 = true := by decide +kernel
private theorem c43 : B 635587 12 = true := by decide +kernel
private theorem c44 : B 639683 12 = true := by decide +kernel
private theorem c45 : B 643779 12 = true := by decide +kernel
private theorem c46 : B 647875 12 = true := by decide +kernel
private theorem c47 : B 651971 12 = true := by decide +kernel
private theorem c48 : B 656067 12 = true := by decide +kernel
private theorem c49 : B 660163 12 = true := by decide +kernel
private theorem c50 : B 664259 12 = true := by decide +kernel
private theorem c51 : B 668355 12 = true := by decide +kernel
private theorem c52 : B 672451 12 = true := by decide +kernel
private theorem c53 : B 676547 12 = true := by decide +kernel
private theorem c54 : B 680643 12 = true := by decide +kernel
private theorem c55 : B 684739 12 = true := by decide +kernel
private theorem c56 : B 688835 12 = true := by decide +kernel
private theorem c57 : B 692931 12 = true := by decide +kernel
private theorem c58 : B 697027 12 = true := by decide +kernel
private theorem c59 : B 701123 12 = true := by decide +kernel
private theorem c60 : B 705219 12 = true := by decide +kernel
private theorem c61 : B 709315 12 = true := by decide +kernel
private theorem c62 : B 713411 12 = true := by decide +kernel
private theorem c63 : B 717507 12 = true := by decide +kernel
private theorem c64 : B 721603 12 = true := by decide +kernel
private theorem c65 : B 725699 12 = true := by decide +kernel
private theorem c66 : B 729795 12 = true := by decide +kernel
private theorem c67 : B 733891 12 = true := by decide +kernel
private theorem c68 : B 737987 12 = true := by decide +kernel
private theorem c69 : B 742083 12 = true := by decide +kernel
private theorem c70 : B 746179 12 = true := by decide +kernel
private theorem c71 : B 750275 12 = true := by decide +kernel
private theorem c72 : B 754371 12 = true := by decide +kernel
private theorem c73 : B 758467 12 = true := by decide +kernel
private theorem c74 : B 762563 12 = true := by decide +kernel
private theorem c75 : B 766659 12 = true := by decide +kernel
private theorem c76 : B 770755 12 = true := by decide +kernel
private theorem c77 : B 774851 12 = true := by decide +kernel
private theorem c78 : B 778947 12 = true := by decide +kernel
private theorem c79 : B 783043 12 = true := by decide +kernel
private theorem c80 : B 787139 12 = true := by decide +kernel
private theorem c81 : B 791235 11 = true := by decide +kernel
private theorem c82 : B 793283 9 = true := by decide +kernel
private theorem c83 : B 793795 6 = true := by decide +kernel
private theorem c84 : B 793859 5 = true := by decide +kernel
private theorem c85 : B 793891 4 = true := by decide +kernel
private theorem c86 : B 793907 3 = true := by decide +kernel
private theorem c87 : B 793915 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H1_R1_H2_R1.H1 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (seg c78)) (joinSeg (seg c79) (joinSeg (seg c80) (seg c81)))) (joinSeg (joinSeg (seg c82) (joinSeg (seg c83) (seg c84))) (joinSeg (seg c85) (joinSeg (seg c86) (seg c87))))))))
