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

private theorem c0 : B 1462838 12 = true := by decide +kernel
private theorem c1 : B 1466934 12 = true := by decide +kernel
private theorem c2 : B 1471030 12 = true := by decide +kernel
private theorem c3 : B 1475126 12 = true := by decide +kernel
private theorem c4 : B 1479222 12 = true := by decide +kernel
private theorem c5 : B 1483318 12 = true := by decide +kernel
private theorem c6 : B 1487414 12 = true := by decide +kernel
private theorem c7 : B 1491510 12 = true := by decide +kernel
private theorem c8 : B 1495606 12 = true := by decide +kernel
private theorem c9 : B 1499702 12 = true := by decide +kernel
private theorem c10 : B 1503798 12 = true := by decide +kernel
private theorem c11 : B 1507894 12 = true := by decide +kernel
private theorem c12 : B 1511990 12 = true := by decide +kernel
private theorem c13 : B 1516086 12 = true := by decide +kernel
private theorem c14 : B 1520182 12 = true := by decide +kernel
private theorem c15 : B 1524278 12 = true := by decide +kernel
private theorem c16 : B 1528374 12 = true := by decide +kernel
private theorem c17 : B 1532470 12 = true := by decide +kernel
private theorem c18 : B 1536566 12 = true := by decide +kernel
private theorem c19 : B 1540662 12 = true := by decide +kernel
private theorem c20 : B 1544758 12 = true := by decide +kernel
private theorem c21 : B 1548854 12 = true := by decide +kernel
private theorem c22 : B 1552950 12 = true := by decide +kernel
private theorem c23 : B 1557046 12 = true := by decide +kernel
private theorem c24 : B 1561142 12 = true := by decide +kernel
private theorem c25 : B 1565238 12 = true := by decide +kernel
private theorem c26 : B 1569334 12 = true := by decide +kernel
private theorem c27 : B 1573430 12 = true := by decide +kernel
private theorem c28 : B 1577526 12 = true := by decide +kernel
private theorem c29 : B 1581622 12 = true := by decide +kernel
private theorem c30 : B 1585718 12 = true := by decide +kernel
private theorem c31 : B 1589814 12 = true := by decide +kernel
private theorem c32 : B 1593910 12 = true := by decide +kernel
private theorem c33 : B 1598006 12 = true := by decide +kernel
private theorem c34 : B 1602102 12 = true := by decide +kernel
private theorem c35 : B 1606198 12 = true := by decide +kernel
private theorem c36 : B 1610294 12 = true := by decide +kernel
private theorem c37 : B 1614390 12 = true := by decide +kernel
private theorem c38 : B 1618486 12 = true := by decide +kernel
private theorem c39 : B 1622582 12 = true := by decide +kernel
private theorem c40 : B 1626678 12 = true := by decide +kernel
private theorem c41 : B 1630774 12 = true := by decide +kernel
private theorem c42 : B 1634870 12 = true := by decide +kernel
private theorem c43 : B 1638966 12 = true := by decide +kernel
private theorem c44 : B 1643062 12 = true := by decide +kernel
private theorem c45 : B 1647158 12 = true := by decide +kernel
private theorem c46 : B 1651254 12 = true := by decide +kernel
private theorem c47 : B 1655350 12 = true := by decide +kernel
private theorem c48 : B 1659446 12 = true := by decide +kernel
private theorem c49 : B 1663542 12 = true := by decide +kernel
private theorem c50 : B 1667638 12 = true := by decide +kernel
private theorem c51 : B 1671734 12 = true := by decide +kernel
private theorem c52 : B 1675830 12 = true := by decide +kernel
private theorem c53 : B 1679926 12 = true := by decide +kernel
private theorem c54 : B 1684022 12 = true := by decide +kernel
private theorem c55 : B 1688118 12 = true := by decide +kernel
private theorem c56 : B 1692214 12 = true := by decide +kernel
private theorem c57 : B 1696310 12 = true := by decide +kernel
private theorem c58 : B 1700406 12 = true := by decide +kernel
private theorem c59 : B 1704502 12 = true := by decide +kernel
private theorem c60 : B 1708598 12 = true := by decide +kernel
private theorem c61 : B 1712694 12 = true := by decide +kernel
private theorem c62 : B 1716790 12 = true := by decide +kernel
private theorem c63 : B 1720886 12 = true := by decide +kernel
private theorem c64 : B 1724982 12 = true := by decide +kernel
private theorem c65 : B 1729078 12 = true := by decide +kernel
private theorem c66 : B 1733174 12 = true := by decide +kernel
private theorem c67 : B 1737270 12 = true := by decide +kernel
private theorem c68 : B 1741366 12 = true := by decide +kernel
private theorem c69 : B 1745462 12 = true := by decide +kernel
private theorem c70 : B 1749558 12 = true := by decide +kernel
private theorem c71 : B 1753654 12 = true := by decide +kernel
private theorem c72 : B 1757750 12 = true := by decide +kernel
private theorem c73 : B 1761846 12 = true := by decide +kernel
private theorem c74 : B 1765942 12 = true := by decide +kernel
private theorem c75 : B 1770038 12 = true := by decide +kernel
private theorem c76 : B 1774134 12 = true := by decide +kernel
private theorem c77 : B 1778230 12 = true := by decide +kernel
private theorem c78 : B 1782326 12 = true := by decide +kernel
private theorem c79 : B 1786422 12 = true := by decide +kernel
private theorem c80 : B 1790518 12 = true := by decide +kernel
private theorem c81 : B 1794614 11 = true := by decide +kernel
private theorem c82 : B 1796662 9 = true := by decide +kernel
private theorem c83 : B 1797174 6 = true := by decide +kernel
private theorem c84 : B 1797238 5 = true := by decide +kernel
private theorem c85 : B 1797270 4 = true := by decide +kernel
private theorem c86 : B 1797286 3 = true := by decide +kernel
private theorem c87 : B 1797294 1 = true := by decide +kernel
private theorem c88 : B 1797296 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_mo_191889_R3_H3_R1_H3_R1_H1_R1_H2_R1.H4 :=
  (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c0) (seg c1)) (joinSeg (seg c2) (joinSeg (seg c3) (seg c4)))) (joinSeg (joinSeg (seg c5) (joinSeg (seg c6) (seg c7))) (joinSeg (seg c8) (joinSeg (seg c9) (seg c10))))) (joinSeg (joinSeg (joinSeg (seg c11) (seg c12)) (joinSeg (seg c13) (joinSeg (seg c14) (seg c15)))) (joinSeg (joinSeg (seg c16) (joinSeg (seg c17) (seg c18))) (joinSeg (seg c19) (joinSeg (seg c20) (seg c21)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c22) (seg c23)) (joinSeg (seg c24) (joinSeg (seg c25) (seg c26)))) (joinSeg (joinSeg (seg c27) (joinSeg (seg c28) (seg c29))) (joinSeg (seg c30) (joinSeg (seg c31) (seg c32))))) (joinSeg (joinSeg (joinSeg (seg c33) (seg c34)) (joinSeg (seg c35) (joinSeg (seg c36) (seg c37)))) (joinSeg (joinSeg (seg c38) (joinSeg (seg c39) (seg c40))) (joinSeg (seg c41) (joinSeg (seg c42) (seg c43))))))) (joinSeg (joinSeg (joinSeg (joinSeg (joinSeg (seg c44) (seg c45)) (joinSeg (seg c46) (joinSeg (seg c47) (seg c48)))) (joinSeg (joinSeg (seg c49) (joinSeg (seg c50) (seg c51))) (joinSeg (seg c52) (joinSeg (seg c53) (seg c54))))) (joinSeg (joinSeg (joinSeg (seg c55) (seg c56)) (joinSeg (seg c57) (joinSeg (seg c58) (seg c59)))) (joinSeg (joinSeg (seg c60) (joinSeg (seg c61) (seg c62))) (joinSeg (seg c63) (joinSeg (seg c64) (seg c65)))))) (joinSeg (joinSeg (joinSeg (joinSeg (seg c66) (seg c67)) (joinSeg (seg c68) (joinSeg (seg c69) (seg c70)))) (joinSeg (joinSeg (seg c71) (joinSeg (seg c72) (seg c73))) (joinSeg (seg c74) (joinSeg (seg c75) (seg c76))))) (joinSeg (joinSeg (joinSeg (seg c77) (joinSeg (seg c78) (seg c79))) (joinSeg (seg c80) (joinSeg (seg c81) (seg c82)))) (joinSeg (joinSeg (seg c83) (joinSeg (seg c84) (seg c85))) (joinSeg (seg c86) (joinSeg (seg c87) (seg c88))))))))
