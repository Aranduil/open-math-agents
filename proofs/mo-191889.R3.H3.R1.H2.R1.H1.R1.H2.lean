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

private theorem c0 : B 1076923 14 = true := by decide +kernel
private theorem c1 : B 1093307 14 = true := by decide +kernel
private theorem c2 : B 1109691 14 = true := by decide +kernel
private theorem c3 : B 1126075 14 = true := by decide +kernel
private theorem c4 : B 1142459 14 = true := by decide +kernel
private theorem c5 : B 1158843 14 = true := by decide +kernel
private theorem c6 : B 1175227 14 = true := by decide +kernel
private theorem c7 : B 1191611 14 = true := by decide +kernel
private theorem c8 : B 1207995 14 = true := by decide +kernel
private theorem c9 : B 1224379 14 = true := by decide +kernel
private theorem c10 : B 1240763 14 = true := by decide +kernel
private theorem c11 : B 1257147 14 = true := by decide +kernel
private theorem c12 : B 1273531 14 = true := by decide +kernel
private theorem c13 : B 1289915 14 = true := by decide +kernel
private theorem c14 : B 1306299 14 = true := by decide +kernel
private theorem c15 : B 1322683 14 = true := by decide +kernel
private theorem c16 : B 1339067 14 = true := by decide +kernel
private theorem c17 : B 1355451 14 = true := by decide +kernel
private theorem c18 : B 1371835 14 = true := by decide +kernel
private theorem c19 : B 1388219 14 = true := by decide +kernel
private theorem c20 : B 1404603 14 = true := by decide +kernel
private theorem c21 : B 1420987 14 = true := by decide +kernel
private theorem c22 : B 1437371 14 = true := by decide +kernel
private theorem c23 : B 1453755 14 = true := by decide +kernel
private theorem c24 : B 1470139 14 = true := by decide +kernel
private theorem c25 : B 1486523 14 = true := by decide +kernel
private theorem c26 : B 1502907 14 = true := by decide +kernel
private theorem c27 : B 1519291 14 = true := by decide +kernel
private theorem c28 : B 1535675 14 = true := by decide +kernel
private theorem c29 : B 1552059 14 = true := by decide +kernel
private theorem c30 : B 1568443 14 = true := by decide +kernel
private theorem c31 : B 1584827 14 = true := by decide +kernel
private theorem c32 : B 1601211 14 = true := by decide +kernel
private theorem c33 : B 1617595 14 = true := by decide +kernel
private theorem c34 : B 1633979 14 = true := by decide +kernel
private theorem c35 : B 1650363 14 = true := by decide +kernel
private theorem c36 : B 1666747 14 = true := by decide +kernel
private theorem c37 : B 1683131 14 = true := by decide +kernel
private theorem c38 : B 1699515 14 = true := by decide +kernel
private theorem c39 : B 1715899 14 = true := by decide +kernel
private theorem c40 : B 1732283 14 = true := by decide +kernel
private theorem c41 : B 1748667 14 = true := by decide +kernel
private theorem c42 : B 1765051 14 = true := by decide +kernel
private theorem c43 : B 1781435 14 = true := by decide +kernel
private theorem c44 : B 1797819 14 = true := by decide +kernel
private theorem c45 : B 1814203 14 = true := by decide +kernel
private theorem c46 : B 1830587 14 = true := by decide +kernel
private theorem c47 : B 1846971 14 = true := by decide +kernel
private theorem c48 : B 1863355 14 = true := by decide +kernel
private theorem c49 : B 1879739 14 = true := by decide +kernel
private theorem c50 : B 1896123 14 = true := by decide +kernel
private theorem c51 : B 1912507 14 = true := by decide +kernel
private theorem c52 : B 1928891 14 = true := by decide +kernel
private theorem c53 : B 1945275 14 = true := by decide +kernel
private theorem c54 : B 1961659 14 = true := by decide +kernel
private theorem c55 : B 1978043 14 = true := by decide +kernel
private theorem c56 : B 1994427 14 = true := by decide +kernel
private theorem c57 : B 2010811 14 = true := by decide +kernel
private theorem c58 : B 2027195 10 = true := by decide +kernel
private theorem c59 : B 2028219 9 = true := by decide +kernel
private theorem c60 : B 2028731 6 = true := by decide +kernel
private theorem c61 : B 2028795 5 = true := by decide +kernel
private theorem c62 : B 2028827 4 = true := by decide +kernel
private theorem c63 : B 2028843 1 = true := by decide +kernel
private theorem c64 : B 2028845 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H2_R1_H1_R1.H2 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (seg c3))) (joinSeg (joinSeg (seg c4) (seg c5)) (joinSeg (seg c6) (seg c7)))) (joinSeg (joinSeg (joinSeg (seg c8) (seg c9)) (joinSeg (seg c10) (seg c11))) (joinSeg (joinSeg (seg c12) (seg c13)) (joinSeg (seg c14) (seg c15))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c16) (seg c17)) (joinSeg (seg c18) (seg c19))) (joinSeg (joinSeg (seg c20) (seg c21)) (joinSeg (seg c22) (seg c23)))) (joinSeg (joinSeg (joinSeg (seg c24) (seg c25)) (joinSeg (seg c26) (seg c27))) (joinSeg (joinSeg (seg c28) (seg c29)) (joinSeg (seg c30) (seg c31)))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c32) (seg c33)) (joinSeg (seg c34) (seg c35))) (joinSeg (joinSeg (seg c36) (seg c37)) (joinSeg (seg c38) (seg c39)))) (joinSeg (joinSeg (joinSeg (seg c40) (seg c41)) (joinSeg (seg c42) (seg c43))) (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (seg c47))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c48) (seg c49)) (joinSeg (seg c50) (seg c51))) (joinSeg (joinSeg (seg c52) (seg c53)) (joinSeg (seg c54) (seg c55)))) (joinSeg (joinSeg (joinSeg (seg c56) (seg c57)) (joinSeg (seg c58) (seg c59))) (joinSeg (joinSeg (seg c60) (seg c61)) (joinSeg (seg c62) (joinSeg (seg c63) (seg c64))))))))
