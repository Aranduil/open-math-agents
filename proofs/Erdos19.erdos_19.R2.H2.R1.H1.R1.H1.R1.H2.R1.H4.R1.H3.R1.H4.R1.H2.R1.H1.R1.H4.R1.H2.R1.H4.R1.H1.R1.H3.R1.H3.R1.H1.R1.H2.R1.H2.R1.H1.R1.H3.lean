import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
/-! SubA2 CertTree.c0=1 Farkas certificate leaf H1 (308 buckets). -/
open private
  RowTag CertTree checkBucket p m eAc eC0 eC1 eC2 eC3 eC4 eC5 eD0 eD0s eD1 eD1v eDyv eE2 eFy eLm
  eNhw eNy ePy1 eQ0 eQ3 eQm eQs eR1s eR1v eR2s eR2v eRed eTd0 eTd3 eTdH eTdY eUf3 eUo0 eUo3 eUoY
  eW51 eW0 eW1 eWa0 eWaU eY0 eY1 eY6 eYa0 eYaU uC01 uC02 uC03 uC04 uC05 uC06 uC2q uCr1 uCr2 uCr3
  uCr4 uCr5 uCrL uCf1 uCf2 uCfC uCo2 uCo3 uCy uE2 uEn1 uEp uFo1 uFo3 uFo4 uFo5 uFp0 uFlc uHiy
  uK6 uL0 uLo1 uLo2 uL3 uLp1 uLp2 uLp3 uLp4 uLp6 uMpd uMru uN1c uNy1 uNy2 uPw1 uPw2 uPw3 uPw4
  uPy1 uPy2 uPy3 uPy4 uPy5 uPy6 uPy7 uPy8 uPy9 uPyA uP55 uP66 uRu4 uR01 uR02 uR03 uR04 uR05 uR31
  uR32 uR33 uR34 uR35 uS2 uTc uTf1 uTf2 uTf3 uTf4 uTfn uTfc uTfq uTo1 uTo2 uTo3 uToq uU04 uU13
  uWpd uWtd uWto uWuf uWy1 uWy2 uY35 wC2 wCa1 wCa0 wCa2 wCr1 wCr0 wCr2 wCr6 wCy0 wLc0 wLin wM2
  wN3 wNo2 wP0 wPc1 wPc0 wPc2 wPc6 wRc0 wTf0 wTf1 wW0c wW3c wYr wYra yP55 yP66 yPy0 yPy1 yS2 b1Fb
  m0Cr m0Co m0E2 m0Ln m0R1 m0R2 m0To m0V1 m1Dc m1Dy m1E1 m1No m1R1 m1R2 sB1 sE0 sS2 sSy sU0b dC2o
  dCo2 dD3y dDyo hC0 hC1 hSu oFb oMo tCo2 tE1 tW0b tWco b1Cov sEx dHic dLoc hS0 hS1 oEx tHic tLoc
  tS0 tS1 lf ef CertTree.c0 wS yS CertTree.n1R CertTree.n1D n2M n2SD n2SB n2C n2CR n2CD n2O n2OR n3C n3E
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private checkC0Child checkBucket_c0_14 checkWSChild checkC0Child_wS checkTreeListM_nil checkTreeListM_cons from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1


private def t_3_8_0_0 : CertTree := lf [m eC3 3,p uK6 1]
private lemma ok_3_8_0_0 : checkBucket 3 8 0 0 t_3_8_0_0 = true := by decide +kernel
private def t_3_8_0_1 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_3_8_0_1 : checkBucket 3 8 0 1 t_3_8_0_1 = true := by decide +kernel
private def t_3_8_0_2 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_3_8_0_2 : checkBucket 3 8 0 2 t_3_8_0_2 = true := by decide +kernel
private def t_3_8_0_3 : CertTree := lf [p eC1 576,p eC2 144,m eC4 300,p eLm 324,m eNhw 1389,p eWaU 60,p eUf3 108,m eTd3 12,m eTd0 96,m eQ0 24,m eQs 288,p eQm 12,p eUo3 12,p eUo0 72,p eTdY 120,m eUoY 12,p eAc 12,m eTdH 120,p uC2q 288,p uTo1 120,p uTfq 120,p uWto 24,p uCrL 24,p uFo3 108,p uLp1 48,p uLp6 110,p uEp 99,p uCr5 72,p uE2 3,p uC01 18,p uU13 32,p uRu4 40,p uLo1 46,p uL0 46,p uMpd 108]
private lemma ok_3_8_0_3 : checkBucket 3 8 0 3 t_3_8_0_3 = true := by decide +kernel
private def t_3_8_1_0 : CertTree := lf [m eC3 3,p uK6 1]
private lemma ok_3_8_1_0 : checkBucket 3 8 1 0 t_3_8_1_0 = true := by decide +kernel
private def t_3_8_1_1 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_3_8_1_1 : checkBucket 3 8 1 1 t_3_8_1_1 = true := by decide +kernel
private def t_3_8_1_2 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_3_8_1_2 : checkBucket 3 8 1 2 t_3_8_1_2 = true := by decide +kernel
private def t_3_8_1_3 : CertTree := lf [p eC0 53808,p eC1 212043,p eC2 175560,p eC3 1,m eC4 95760,p eLm 88920,m eNy 322848,m eNhw 410400,p eUf3 11703,m eTd3 11703,m eTd0 45904,m eQs 218880,p eQm 20520,p eUo3 4864,p eUo0 18544,p eTdY 29488,m eUoY 18544,p eAc 18544,p eRed 9576,p ePy1 16416,p uC2q 218880,p uTo1 13680,p uTo3 13680,p uWto 13680,p uCrL 13680,p uFo3 10944,p uLp1 13680,p uLp2 13680,p uLp4 13680,p uC01 1368,p uPw4 16416,p uPy6 16416,p uPy9 16416,p uU13 38304,p uRu4 8208,p uMpd 27360]
private lemma ok_3_8_1_3 : checkBucket 3 8 1 3 t_3_8_1_3 = true := by decide +kernel
private def t_3_8_2_0 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_3_8_2_0 : checkBucket 3 8 2 0 t_3_8_2_0 = true := by decide +kernel
private def t_3_8_2_1 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1,p uFp0 1]
private lemma ok_3_8_2_1 : checkBucket 3 8 2 1 t_3_8_2_1 = true := by decide +kernel
private def t_3_8_2_2 : CertTree := lf [m eC3 4,m eC4 2,p eLm 2,m eFy 1,p uNy1 2]
private lemma ok_3_8_2_2 : checkBucket 3 8 2 2 t_3_8_2_2 = true := by decide +kernel
private def t_3_8_2_3 : CertTree := lf [p eC0 5506,p eC1 10655,p eC2 8756,m eC4 3069,p eLm 2029,m eNy 14924,m eNhw 18018,p eUf3 573,m eTd3 249,m eTd0 1146,m eQs 9932,p eQm 155,p eUo0 782,p eTdY 782,m eUoY 782,p eAc 782,p eRed 806,m eFy 546,p ePy1 728,p uC2q 9932,p uWto 364,p uCrL 364,p uFo1 89,p uLp1 364,p uLp2 782,p uLp4 782,p uPw4 728,p uPy6 728,p uPy9 728,p uP66 546,p uU13 1690,p uRu4 494,p uMpd 988]
private lemma ok_3_8_2_3 : checkBucket 3 8 2 3 t_3_8_2_3 = true := by decide +kernel
private def t_3_8_3_0 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_3_8_3_0 : checkBucket 3 8 3 0 t_3_8_3_0 = true := by decide +kernel
private def t_3_8_3_1 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1,p uFp0 1]
private lemma ok_3_8_3_1 : checkBucket 3 8 3 1 t_3_8_3_1 = true := by decide +kernel
private def t_3_8_3_2 : CertTree := lf [p eC0 649,p eC1 1484,p eC2 1329,m eC4 551,p eLm 447,m eNy 2632,m eNhw 2792,p eUf3 102,m eTd3 115,m eTd0 245,m eQs 1568,p eQm 65,p eUo3 31,p eUo0 141,p eTdY 141,m eUoY 141,p eAc 141,p eRed 184,m eFy 136,p ePy1 136,p uC2q 1568,p uTo1 72,p uTo3 72,p uWto 16,p uCrL 16,p uLp1 32,p uLp2 110,p uLp4 110,p uPw4 136,p uPy6 136,p uPy9 136,p uP66 136,p uU13 244,p uRu4 92,p uLo1 16,p uWuf 13,p uL0 16,p uMpd 184]
private lemma ok_3_8_3_2 : checkBucket 3 8 3 2 t_3_8_3_2 = true := by decide +kernel
private def t_3_8_3_3 : CertTree := lf [p eC0 179,p eC1 244,p eC2 324,p eLm 30,m eNy 800,m eNhw 809,p eWaU 5,p eYaU 5,p eUf3 15,m eTd3 25,m eTd0 10,m eQs 274,p eQm 10,m eUo3 5,p eUo0 5,p eTdY 10,m eUoY 5,p eRed 60,p uC2q 274,p uTo1 5,p uTo3 5,p uFo3 5,p uC01 1,p uU13 54,p uRu4 30,p uWuf 10,p uMpd 70]
private lemma ok_3_8_3_3 : checkBucket 3 8 3 3 t_3_8_3_3 = true := by decide +kernel
private def t_3_8_4_0 : CertTree := lf [m eC0 93,p eC1 72,m eC3 618,m eC4 954,p eLm 624,m eNy 4005,p eUf3 281,m eTd3 281,m eTd0 320,p eQ3 177,m eQs 393,p eQm 54,p eUo3 137,p eUo0 410,p eTdY 209,m eUoY 209,p eAc 281,p eRed 375,m eFy 444,p uC2q 216,p uLp4 237,p uCy 144,p uCr2 132,p uCr4 15,p uPy6 51,p uP66 51,p uU04 12,p uRu4 132,p uLo1 360,p uNy1 642,p uHiy 282,p uMpd 216]
private lemma ok_3_8_4_0 : checkBucket 3 8 4 0 t_3_8_4_0 = true := by decide +kernel
private def t_3_8_4_1 : CertTree := lf [p eC0 609,p eC1 1404,p eC2 1365,m eC4 459,p eLm 459,m eNy 2808,m eNhw 2808,p eUf3 94,m eTd3 175,m eTd0 265,m eQs 1512,p eQm 117,p eUo3 67,p eUo0 229,p eTdY 121,m eUoY 121,p eAc 121,p eRed 216,m eFy 144,p ePy1 144,p uC2q 1512,p uTo1 36,p uTo3 36,p uLp2 54,p uLp4 54,p uPw4 144,p uPy6 144,p uPy9 144,p uP66 144,p uU13 216,p uRu4 108,p uWuf 81,p uMpd 216]
private lemma ok_3_8_4_1 : checkBucket 3 8 4 1 t_3_8_4_1 = true := by decide +kernel
private def t_3_8_4_2 : CertTree := lf [p eC0 4971,p eC1 6100,p eC2 8181,p eLm 360,m eNy 19170,m eNhw 19215,p eYaU 40,m eTd3 513,m eTd0 103,m eQs 6820,m eUo3 207,p eUo0 53,p eTdY 103,m eUoY 53,p eAc 13,p eRed 1490,p uC2q 6820,p uTo1 50,p uTo3 50,p uFo3 50,p uLp2 180,p uLp4 180,p uC01 5,p uU13 1345,p uRu4 745,p uWuf 513,p uMpd 1580]
private lemma ok_3_8_4_2 : checkBucket 3 8 4 2 t_3_8_4_2 = true := by decide +kernel
private def t_3_8_4_3 : CertTree := lf [p eC1 2,p eC2 4,m eNy 18,m eNhw 18,m eQs 2,p eRed 2,p uC2q 2,p uRu4 1,p uMpd 2]
private lemma ok_3_8_4_3 : checkBucket 3 8 4 3 t_3_8_4_3 = true := by decide +kernel
private def t_3_8_5_0 : CertTree := lf [p eC1 88,p eC2 45,m eC4 126,p eLm 236,m eNy 1938,p eUf3 110,m eTd3 152,m eTd0 126,m eQ0 2,p eQ3 74,m eQs 200,p eQm 44,p eUo3 114,p eUo0 126,p eTdY 110,p eAc 63,p eRed 135,m eFy 95,p uC2q 126,p uWto 2,p uLp4 12,p uCy 126,p uCr2 28,p uU13 24,p uRu4 52,p uY35 22,p uWuf 42,p uNy1 64,p uHiy 64,p uMpd 151]
private lemma ok_3_8_5_0 : checkBucket 3 8 5 0 t_3_8_5_0 = true := by decide +kernel
private def t_3_8_5_1 : CertTree := lf [p eC0 1682714100,p eC1 2082680832,p eC2 2749805400,p eLm 114719220,m eNy 6256446350,m eNhw 5735961000,m eTd3 175779450,m eQs 2201682000,p eRed 489812400,p uC2q 2201682000,p uLp2 108983259,p uLp4 108983259,p uEp 172989300,p uU13 430197075,p uRu4 244906200,p uWuf 172989300,p uMpd 518967900]
private lemma ok_3_8_5_1 : checkBucket 3 8 5 1 t_3_8_5_1 = true := by decide +kernel
private def t_3_8_5_2 : CertTree := lf [p eC1 2,p eC2 4,m eNy 18,m eNhw 18,m eQs 2,p eRed 2,p uC2q 2,p uRu4 1,p uMpd 2]
private lemma ok_3_8_5_2 : checkBucket 3 8 5 2 t_3_8_5_2 = true := by decide +kernel
private def t_3_8_5_3 : CertTree := lf [p eC1 2,p eC2 4,m eNy 18,m eNhw 18,m eQs 2,p eRed 2,p uC2q 2,p uRu4 1,p uMpd 2]
private lemma ok_3_8_5_3 : checkBucket 3 8 5 3 t_3_8_5_3 = true := by decide +kernel
private def t_3_8_6_0 : CertTree := lf [p eC1 2,p eC2 4,p eC3 2,m eNy 69832,p eUf3 1913,m eTd0 1454,p eQ0 152,p eQ3 2841,m eQs 5683,m eQm 630,p eUo3 1913,p eUo0 4146,p eTdY 1378,p eUoY 1068,p eAc 1539,p eRed 4861,m eFy 2607,p uC2q 2841,p uCy 5214,p uCr2 931,p uU13 1731,p uRu4 1127,p uY35 1061,p uMpd 3258,p uMru 2860]
private lemma ok_3_8_6_0 : checkBucket 3 8 6 0 t_3_8_6_0 = true := by decide +kernel
private def t_3_8_6_1 : CertTree := lf [p eC2 459,m eNy 42900,m eNhw 4350,p eUf3 2030,m eTd3 1556,m eTd0 1166,p eQ3 1380,m eQs 2928,p eUo3 2030,p eUo0 2156,p eTdY 902,p eUoY 1078,p eAc 539,p eRed 3993,m eFy 1617,p uC2q 1548,p uLp4 126,p uCy 3234,p uCr2 390,p uU13 192,p uRu4 1188,p uY35 594,p uMpd 2811,p uMru 990]
private lemma ok_3_8_6_1 : checkBucket 3 8 6 1 t_3_8_6_1 = true := by decide +kernel
private def t_3_8_6_2 : CertTree := lf [p eC1 2,p eC2 4,m eNy 18,m eNhw 18,m eQs 2,p eRed 2,p uC2q 2,p uRu4 1,p uMpd 2]
private lemma ok_3_8_6_2 : checkBucket 3 8 6 2 t_3_8_6_2 = true := by decide +kernel
private def t_3_8_6_3 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_3_8_6_3 : checkBucket 3 8 6 3 t_3_8_6_3 = true := by decide +kernel
private def t_3_9_0_0 : CertTree := lf [m eC3 3,p uK6 1]
private lemma ok_3_9_0_0 : checkBucket 3 9 0 0 t_3_9_0_0 = true := by decide +kernel
private def t_3_9_0_1 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_3_9_0_1 : checkBucket 3 9 0 1 t_3_9_0_1 = true := by decide +kernel
private def t_3_9_0_2 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_3_9_0_2 : checkBucket 3 9 0 2 t_3_9_0_2 = true := by decide +kernel
private def t_3_9_0_3 : CertTree := CertTree.c0 [lf [m eNhw 1,p eWa0 1],lf [m eNhw 1,p eWa0 1],lf [p eC1 7170,p eC2 8337,m eC4 2412,m eC5 660,m eNhw 139128,p eWa0 293,m eYa0 8568,p eUf3 5070,p eTd3 112,m eTd0 308,m eQ0 4926,p eQ3 2478,m eQs 4926,m eQm 2704,p eTdY 1841,p ePy1 915,p uC2q 4926,p uWto 3498,p uCrL 3498,p uFo3 4575,p uLp6 9879,p uK6 1788,p uCy 330,p uCr3 1038,p uCr4 420,p uCr5 3438,p uC03 25122,p uPw1 915,p uPw2 915,p uPw3 604,p uPw4 915,p uPy4 311,p uPy5 311,p uU13 1137,p uRu4 2856,p uLo1 6849,p uL0 6849,p uMpd 5834,p uMru 2734],lf [p eC0 11,p eC1 3,p eC2 6,p eC3 3,m eC4 2,p eC5 3,m eNhw 160,m eYa0 11,p eUf3 4,p eTd0 1,m eQ0 5,p eQ3 1,m eQs 4,m eQm 5,p eTdY 3,p eUoY 1,p uC2q 4,p uWto 4,p uCrL 4,p uFo3 7,p uLp4 1,p uK6 2,p uCy 1,p uCr4 2,p uCr5 15,p uC03 28,p uRu4 3,p uLo1 7,p uL0 7,p uMpd 7,p uMru 3],lf [m eNhw 1,p eWa0 1],lf [p eC1 232,p eC2 30,m eC4 126,m eNhw 656,p eWa0 72,m eYa0 32,p eUf3 78,m eTd0 14,m eQ0 24,p eQ3 16,m eQs 104,m eQm 8,p eUo3 30,p eUo0 46,p eTdY 14,m eUoY 46,p eAc 46,p ePy1 72,p uC2q 104,p uLp1 72,p uLp2 7,p uLp4 16,p uLp6 48,p uCr4 9,p uCr5 48,p uC03 56,p uPw1 72,p uPw2 72,p uPw3 72,p uPw4 72,p uU13 16,p uRu4 16,p uLo1 32,p uWtd 2,p uL0 32,p uMru 32],lf [p eC1 360,p eC2 174,m eC4 60,m eNhw 2532,m eYa0 153,p eUf3 108,m eQ0 96,m eQs 96,m eQm 54,p eTdY 31,p ePy1 8,p uC2q 96,p uWto 30,p uCrL 30,p uFo3 76,p uLp1 30,p uLp2 15,p uK6 15,p uCr5 271,p uC03 414,p uPyA 8,p uU13 22,p uRu4 47,p uLo1 128,p uWtd 30,p uL0 128,p uMpd 108,p uMru 45],lf [m eNhw 1,p eWa0 1],lf [p eC0 195,p eC1 264,p eC2 75,m eC4 207,p eLm 84,m eNhw 956,m eWa0 120,m eYa0 24,p eUf3 75,m eTd0 51,p eQ3 12,m eQs 132,m eQm 36,p eUo3 27,p eUo0 39,p eTdY 11,m eUoY 39,p eAc 39,p ePy1 40,m eTdH 96,p uC2q 120,p uTo1 144,p uCo2 48,p uTfq 96,p uCrL 48,p uR33 48,p uFo3 8,p uLp2 12,p uLp4 12,p uLp6 56,p uC04 144,p uPw1 40,p uPw2 40,p uPw3 32,p uPw4 40,p uPy5 8,p uPy6 8,p uU13 8,p uRu4 16,p uLo1 40,p uWtd 9,p uL0 40,p uMru 36],lf [p eC0 382,p eC1 486,p eC2 174,m eC4 268,m eC5 32,m eNhw 2716,m eWa0 362,m eYa0 154,p eUf3 126,m eTd0 44,p eQ3 22,m eQs 178,m eQm 104,p eUo3 16,m eUoY 16,p eAc 16,m eTdH 146,p uC2q 156,p uTo1 252,p uCo2 106,p uTfq 146,p uCrL 106,p uR33 106,p uFo3 110,p uLp1 84,p uLp2 32,p uLp3 32,p uLp6 165,p uCr5 4,p uC02 11,p uC04 354,p uRu4 44,p uLo1 99,p uWtd 88,p uL0 99,p uMpd 28,p uMru 104],lf [p eC1 2046,m eC4 3309,m eC5 522,m eNhw 34408,m eWa0 2580,m eYa0 2283,p eUf3 851,m eTd0 595,p eQ3 372,m eQs 930,m eQm 248,p eUo3 107,p eTdY 231,m eUoY 107,p eAc 107,m eTdH 376,p uC2q 744,p uTo1 1650,p uCo2 1274,p uTfq 376,p uWto 372,p uCrL 1646,p uR33 1274,p uFo3 1911,p uLp1 1108,p uLp2 368,p uLp3 368,p uCr5 1660,p uC02 93,p uC04 4752,p uRu4 372,p uLo1 1818,p uWtd 1308,p uL0 1818,p uMpd 496,p uMru 1601],lf [p eC0 1126,p eC1 504,p eC2 132,m eC4 228,m eC5 70,m eNhw 3258,m eWa0 472,m eYa0 84,p eUf3 126,m eTd0 32,p eQ0 40,p eQ3 42,m eQs 168,m eQm 72,p eUo0 30,m eTdY 12,m eUoY 60,p eAc 30,p ePy1 4,m eTdH 190,p uC2q 126,p uTo1 266,p uCo2 76,p uTfq 190,p uCrL 76,p uR33 76,p uFo3 42,p uLp2 40,p uLp3 40,p uLp6 135,p uCr5 50,p uC02 21,p uC04 434,p uPw1 4,p uPw2 4,p uPw3 4,p uPw4 4,p uRu4 42,p uLo1 93,p uWtd 114,p uL0 93,p uMru 114],lf [p eC0 2039,p eC1 904,m eC4 819,m eNhw 9209,m eWa0 1349,m eYa0 484,p eUf3 364,p eTd3 12,m eTd0 68,m eQs 240,m eQm 376,p eUo3 68,m eTdY 40,m eUoY 68,p eAc 68,p ePy1 28,m eTdH 524,p uC2q 240,p uTo1 809,p uCo2 285,p uTfq 524,p uWto 46,p uCrL 331,p uR33 285,p uFo1 33,p uFo3 268,p uLp1 136,p uLp2 68,p uLp3 68,p uLp6 412,p uC02 54,p uC04 1130,p uPw4 28,p uPy6 28,p uPy9 28,p uRu4 89,p uLo1 387,p uWtd 286,p uL0 387,p uMru 422],lf [p eC0 10805,m eC4 5066,m eNhw 54347,m eWa0 6989,m eYa0 3346,p eUf3 1712,m eTd0 460,p eQ3 972,m eQs 1272,m eQm 704,p eUo3 212,m eTdY 82,m eUoY 212,p eAc 212,p ePy1 118,m eTdH 1816,p uC2q 1272,p uTo1 4279,p uCo2 2463,p uTfq 1816,p uWto 258,p uCrL 2721,p uR33 2463,p uFo3 2262,p uLp1 424,p uLp2 212,p uLp3 212,p uCr5 1449,p uC02 271,p uC04 6880,p uPw4 118,p uPy6 118,p uPy9 118,p uRu4 365,p uLo1 2710,p uWtd 1144,p uL0 2710,p uMpd 248,p uMru 2556]]
private lemma ok_3_9_0_3 : checkBucket 3 9 0 3 t_3_9_0_3 = true := by decide +kernel
private def t_3_9_1_0 : CertTree := lf [m eC3 3,p uK6 1]
private lemma ok_3_9_1_0 : checkBucket 3 9 1 0 t_3_9_1_0 = true := by decide +kernel
private def t_3_9_1_1 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_3_9_1_1 : checkBucket 3 9 1 1 t_3_9_1_1 = true := by decide +kernel
private def t_3_9_1_2 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_3_9_1_2 : checkBucket 3 9 1 2 t_3_9_1_2 = true := by decide +kernel
private def t_3_9_1_3 : CertTree := lf [p eC0 639,p eC1 1932,p eC2 1371,m eC4 255,m eNy 2100,m eNhw 3444,p eUf3 175,m eTd0 159,p eQ3 12,m eQs 1440,m eQm 112,p eUo3 7,p eUo0 19,p eTdY 75,m eUoY 103,p eAc 103,p eRed 72,p ePy1 84,p uC2q 1440,p uLp1 336,p uLp2 180,p uLp3 84,p uLp4 96,p uCr5 168,p uPw4 84,p uPy6 84,p uPy9 84,p uU13 258,p uRu4 78,p uWtd 21,p uMpd 128,p uMru 28]
private lemma ok_3_9_1_3 : checkBucket 3 9 1 3 t_3_9_1_3 = true := by decide +kernel
private def t_3_9_2_0 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_3_9_2_0 : checkBucket 3 9 2 0 t_3_9_2_0 = true := by decide +kernel
private def t_3_9_2_1 : CertTree := CertTree.c0 [lf [m eNy 1,p eYa0 1],lf [m eNhw 1,p eWa0 1],lf [p eC1 98468,m eC3 3062048,m eC4 1536372,m eC5 40860,p eLm 1300422,m eNy 342552,p eWa0 465534,m eYa0 64968,p eUf3 156788,m eTd3 149892,m eTd0 151616,p eQ0 85398,p eQ3 108504,m eQs 194904,p eQm 159702,p eUo3 141272,p eUo0 164378,p eTdY 86648,m eUoY 119168,p eAc 151616,m eFy 710847,p ePy1 609156,m eTdH 158322,p uC2q 162384,p uTo1 158322,p uTfq 158322,p uR32 20520,p uR01 20520,p uWy2 20520,p uFo1 8620,p uLp3 19686,p uLp4 42792,p uK6 151038,p uCy 85326,p uFp0 266724,p uCr4 128190,p uC01 1470,p uC03 170628,p uPw1 609156,p uPw2 609156,p uPw3 609156,p uPw4 609156,p uPy8 25576,p uP66 12788,p uU13 51666,p uRu4 5172,p uLo1 45024,p uNy1 1310792,p uL0 45024],lf [p eC1 123,p eC2 408,m eC4 295,p eLm 103,m eNy 411,m eNhw 210,m eYa0 402,p eUf3 113,m eTd3 87,m eTd0 68,p eQ0 32,p eQ3 51,m eQs 102,p eQm 38,p eUo3 81,p eUo0 100,p eTdY 36,m eUoY 87,p eAc 100,p eRed 26,m eFy 119,p ePy1 13,p eTdH 26,p uC2q 51,p uCo2 26,p uCrL 26,p uR31 26,p uFo1 6,p uLp3 13,p uLp4 32,p uCy 26,p uFp0 154,p uCr4 38,p uC03 64,p uPw4 13,p uPy6 13,p uPy8 134,p uPy9 13,p uP66 80,p uU13 19,p uLo1 45,p uNy1 52,p uL0 45,p uHiy 13],lf [m eC3 4,m eC4 2,p eLm 2,m eNhw 2,m eFy 1,m eTdH 2,p uTo1 2,p uTfq 2,p uNy1 2],lf [m eC3 26,m eC4 10,p eLm 10,p eNhw 4,m eFy 5,p ePy1 4,m eTdH 4,p uTo1 4,p uTfq 4,p uK6 2,p uPw1 4,p uPw2 4,p uPw3 4,p uPw4 4,p uNy1 10],lf [m eC0 46200,m eC3 106569,m eC4 103080,p eLm 54366,m eNy 71154,m eNhw 366,p eWa0 3120,m eYa0 15558,p eUf3 24082,m eTd3 23602,m eTd0 20899,p eQ0 13893,p eQ3 16356,m eQs 16716,p eQm 18072,p eUo3 21802,p eUo0 26065,p eTdY 8164,m eUoY 16522,p eAc 23722,p eRed 8940,m eFy 44523,p ePy1 7200,p eTdH 10716,p uC2q 8358,p uTo1 8826,p uCo2 19542,p uCrL 19542,p uR31 21564,p uR01 2022,p uWy1 2022,p uFo1 1800,p uLp3 4857,p uLp4 9120,p uCy 14400,p uFp0 43146,p uCr4 1671,p uC01 780,p uPw4 7200,p uPy6 7652,p uPy8 7266,p uPy9 7200,p uP66 11285,p uRu4 240,p uLo1 2592,p uNy1 52076,p uL0 2592],lf [m eC3 4,m eC4 2,p eLm 2,m eNhw 2,p eYa0 3,m eFy 1,m eTdH 2,p uTo1 2,p uTfq 2,p uP55 1,p uP66 1],lf [m eC3 26,m eC4 10,p eLm 10,p eNhw 4,m eFy 5,p ePy1 4,m eTdH 4,p uTo1 4,p uTfq 4,p uK6 2,p uPw1 4,p uPw2 4,p uPw3 4,p uPw4 4,p uNy1 10],lf [p eC1 12480,m eC3 248850,m eC4 161280,p eLm 93024,m eNy 117984,m eNhw 8496,m eYa0 12000,p eUf3 23056,m eTd3 20560,m eTd0 14800,p eQ0 21789,p eQ3 21309,m eQs 29421,p eQm 28212,p eUo3 17440,p eUo0 23824,p eTdY 6259,m eUoY 13357,p eAc 21184,p eRed 21915,m eFy 56211,p ePy1 10752,p eTdH 15888,p uC2q 25248,p uTo1 10752,p uTo3 1248,p uCo2 25392,p uCrL 25392,p uR31 28032,p uR01 2640,p uWy1 2640,p uFo1 3120,p uLp3 5187,p uLp4 19203,p uCy 15654,p uFp0 56736,p uCr4 1104,p uC01 408,p uPw4 10752,p uPy6 10752,p uPy8 5088,p uPy9 10752,p uP66 13296,p uU04 624,p uRu4 1248,p uLo1 23184,p uNy1 70176,p uL0 12912],lf [p eC1 1419,p eC2 6921,m eC4 5001,p eLm 1425,m eNy 6774,m eNhw 2901,m eWa0 318,m eYa0 6498,p eUf3 1799,m eTd3 1541,m eTd0 908,p eQ0 522,p eQ3 894,m eQs 1788,p eQm 519,p eUo3 1292,p eUo0 1796,p eTdY 518,m eUoY 1412,p eAc 1670,p eRed 447,m eFy 1992,p ePy1 258,p eTdH 456,p uC2q 894,p uTo1 318,p uCo2 774,p uCrL 774,p uR31 900,p uR01 126,p uWy1 126,p uFo1 249,p uLp2 252,p uLp3 132,p uLp4 636,p uCy 516,p uFp0 2310,p uPw4 258,p uPy6 258,p uPy8 2166,p uPy9 258,p uP66 1341,p uU13 318,p uLo1 507,p uNy1 786,p uL0 252,p uHiy 129],lf [p eC0 6,m eC2 12,m eC4 18,p eLm 18,m eNhw 18,m eWa0 18,p eUf3 4,m eTd3 4,m eTd0 4,p eUo3 4,p eUo0 4,p eTdY 4,m eUoY 4,p eAc 4,m eFy 9,m eTdH 18,p uTo1 18,p uTfq 18,p uNy1 18],lf [p eC0 6,m eC2 12,m eC4 18,p eLm 18,m eNhw 18,m eWa0 18,p eUf3 4,m eTd3 4,m eTd0 4,p eUo3 4,p eUo0 4,p eTdY 4,m eUoY 4,p eAc 4,m eFy 9,m eTdH 18,p uTo1 18,p uTfq 18,p uNy1 18],lf [p eC0 6,m eC2 12,m eC4 18,p eLm 18,m eNhw 18,m eWa0 18,p eUf3 4,m eTd3 4,m eTd0 4,p eUo3 4,p eUo0 4,p eTdY 4,m eUoY 4,p eAc 4,m eFy 9,m eTdH 18,p uTo1 18,p uTfq 18,p uNy1 18]]
private lemma ok_3_9_2_1 : checkBucket 3 9 2 1 t_3_9_2_1 = true := by decide +kernel
private def t_3_9_2_2 : CertTree := lf [p eC0 1863,p eC1 2701,p eC2 2247,m eC4 1019,m eNy 4896,m eNhw 5280,p eUf3 219,m eTd0 51,p eQ3 504,m eQs 2784,p eUo0 243,p eTdY 51,m eUoY 243,p eAc 243,p eRed 384,m eFy 288,p ePy1 192,p uC2q 2784,p uCf2 48,p uTfq 48,p uWto 48,p uR35 48,p uFo1 59,p uLp1 192,p uLp2 264,p uLp4 312,p uPw4 192,p uPy6 192,p uPy9 192,p uP66 192,p uU13 480,p uRu4 144,p uLo1 192,p uWtd 133,p uNy1 192,p uL0 192,p uMpd 96,p uMru 192]
private lemma ok_3_9_2_2 : checkBucket 3 9 2 2 t_3_9_2_2 = true := by decide +kernel
private def t_3_9_2_3 : CertTree := lf [p eC0 8088,p eC1 11943,p eC2 12588,m eC4 3510,m eNy 20664,m eNhw 24948,p eUf3 558,m eTd0 676,p eQ3 1251,m eQs 13752,p eUo0 928,p eTdY 172,m eUoY 928,p eAc 928,p eRed 1116,m eFy 756,p ePy1 1008,p uC2q 13752,p uWto 504,p uCrL 504,p uLp1 504,p uLp2 1251,p uLp4 1251,p uPw4 1008,p uPy6 1008,p uPy9 1008,p uP66 756,p uU13 2340,p uRu4 684,p uWtd 198,p uMpd 612,p uMru 756]
private lemma ok_3_9_2_3 : checkBucket 3 9 2 3 t_3_9_2_3 = true := by decide +kernel
private def t_3_9_3_0 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_3_9_3_0 : checkBucket 3 9 3 0 t_3_9_3_0 = true := by decide +kernel
private def t_3_9_3_1 : CertTree := lf [p eC0 17328,p eC1 56394,p eC2 13737,m eC4 37584,p eLm 11637,m eNy 88452,m eNhw 69930,p eUf3 16094,m eTd3 7787,m eTd0 4997,p eQ0 5832,m eQs 46278,p eUo3 9506,p eUo0 13394,p eTdY 5753,m eUoY 9884,p eAc 12017,p eRed 11151,m eFy 11205,p ePy1 6723,p uC2q 46278,p uFo1 2412,p uLp2 1134,p uLp3 756,p uLp4 6021,p uCy 4266,p uFp0 8667,p uCr2 1377,p uPw2 405,p uPw3 459,p uPw4 6723,p uPy3 459,p uPy6 6318,p uPy9 6264,p uP66 6318,p uU13 5265,p uRu4 3132,p uLo1 5508,p uNy1 5508,p uL0 4131,p uMru 4131]
private lemma ok_3_9_3_1 : checkBucket 3 9 3 1 t_3_9_3_1 = true := by decide +kernel
private def t_3_9_3_2 : CertTree := lf [p eC0 9947550,p eC1 19789773,p eC2 16824026,m eC4 3471890,m eNy 31247010,m eNhw 31247010,p eUf3 1388756,m eTd0 853332,p eQ3 1041567,m eQs 16665072,p eUo0 853332,m eUoY 853332,p eAc 853332,p eRed 2083134,m eFy 694378,p ePy1 694378,p eTdH 694378,p uC2q 16665072,p uTo3 694378,p uLp2 1041567,p uLp4 1041567,p uPw4 694378,p uPy6 694378,p uPy9 694378,p uP66 694378,p uU13 3124701,p uRu4 1041567,p uWtd 694378,p uMpd 1388756,p uMru 694378]
private lemma ok_3_9_3_2 : checkBucket 3 9 3 2 t_3_9_3_2 = true := by decide +kernel
private def t_3_9_3_3 : CertTree := lf [p eC0 1690857025,p eC1 2311389729,p eC2 3054451400,p eC4 283780200,m eNy 7545973500,m eNhw 7629817650,p eUf3 141890100,m eTd3 141890100,m eQs 2582399820,p eRed 567560400,p uC2q 2582399820,p uU13 509684175,p uRu4 283780200,p uWuf 129119991,p uMpd 567560400,p uMru 129119991]
private lemma ok_3_9_3_3 : checkBucket 3 9 3 3 t_3_9_3_3 = true := by decide +kernel
private def t_3_9_4_0 : CertTree := lf [p eC1 79932,m eC4 134112,m eNy 534228,p eUf3 59088,m eTd3 19912,m eTd0 21184,p eQ0 1704,p eQ3 32148,m eQs 63864,m eQm 16016,p eUo3 37944,p eUo0 60048,p eTdY 15676,m eUoY 37944,p eAc 48996,p eRed 32844,m eFy 62472,p uC2q 31716,p uTo1 5508,p uTo3 5508,p uLp4 35772,p uCy 22104,p uCr2 13668,p uPy6 7560,p uP66 7560,p uU04 10389,p uU13 11697,p uRu4 7479,p uLo1 50694,p uNy1 87720,p uHiy 37026,p uMpd 2632,p uMru 21836]
private lemma ok_3_9_4_0 : checkBucket 3 9 4 0 t_3_9_4_0 = true := by decide +kernel
private def t_3_9_4_1 : CertTree := lf [p eC0 9947550,p eC1 19789773,p eC2 16824026,m eC4 3471890,m eNy 31247010,m eNhw 31247010,p eUf3 1388756,m eTd0 853332,p eQ3 1041567,m eQs 16665072,p eUo0 853332,m eUoY 853332,p eAc 853332,p eRed 2083134,m eFy 694378,p ePy1 694378,p uC2q 16665072,p uTo1 694378,p uTo3 694378,p uLp2 1041567,p uLp4 1041567,p uPw4 694378,p uPy6 694378,p uPy9 694378,p uP66 694378,p uU13 3124701,p uRu4 1041567,p uWtd 694378,p uMpd 1388756,p uMru 694378]
private lemma ok_3_9_4_1 : checkBucket 3 9 4 1 t_3_9_4_1 = true := by decide +kernel
private def t_3_9_4_2 : CertTree := lf [p eC0 1116000,p eC1 1535058,p eC2 2040885,p eC4 195300,m eNy 5082000,m eNhw 5115000,p eUf3 97650,m eTd3 97650,m eQs 1718640,p eRed 381920,p uC2q 1718640,p uU13 343728,p uRu4 190960,p uWuf 85932,p uMpd 381920,p uMru 85932]
private lemma ok_3_9_4_2 : checkBucket 3 9 4 2 t_3_9_4_2 = true := by decide +kernel
private def t_3_9_4_3 : CertTree := lf [p eC1 2,p eC2 4,m eNy 18,m eNhw 18,m eQs 2,p eRed 2,p uC2q 2,p uRu4 1,p uMpd 2]
private lemma ok_3_9_4_3 : checkBucket 3 9 4 3 t_3_9_4_3 = true := by decide +kernel
private def t_3_9_5_0 : CertTree := lf [p eC0 12,p eC1 60,p eC2 62,m eC4 49,m eLm 70,m eNy 1362,p eUf3 98,m eTd3 30,m eTd0 5,p eQ0 2,p eQ3 70,m eQs 160,p eUo3 73,p eUo0 79,p eTdY 11,m eUoY 7,p eAc 43,p eRed 67,m eFy 69,p uC2q 102,p uLp4 6,p uCy 72,p uU13 24,p uRu4 32,p uY35 16,p uWuf 6,p uNy1 66,p uHiy 66,p uMpd 32,p uMru 74]
private lemma ok_3_9_5_0 : checkBucket 3 9 5 0 t_3_9_5_0 = true := by decide +kernel
private def t_3_9_5_1 : CertTree := lf [p eC0 1018823940,p eC1 1386732585,p eC2 1869751800,m eNy 4781836500,m eNhw 4358302410,p eUf3 113202660,m eTd3 113202660,m eQs 1556536575,p eUo0 79241862,p eRed 368566800,p uC2q 1556536575,p uFo3 79241862,p uEp 141503325,p uU13 310752400,p uRu4 184283400,p uWuf 79241862,p uMpd 368566800,p uMru 79241862]
private lemma ok_3_9_5_1 : checkBucket 3 9 5 1 t_3_9_5_1 = true := by decide +kernel
private def t_3_9_5_2 : CertTree := lf [p eC1 2,p eC2 4,m eNy 18,m eNhw 18,m eQs 2,p eRed 2,p uC2q 2,p uRu4 1,p uMpd 2]
private lemma ok_3_9_5_2 : checkBucket 3 9 5 2 t_3_9_5_2 = true := by decide +kernel
private def t_3_9_5_3 : CertTree := lf [p eC1 2,p eC2 4,m eNy 18,m eNhw 18,m eQs 2,p eRed 2,p uC2q 2,p uRu4 1,p uMpd 2]
private lemma ok_3_9_5_3 : checkBucket 3 9 5 3 t_3_9_5_3 = true := by decide +kernel
private def t_3_9_6_0 : CertTree := lf [p eC1 2,p eC2 4,p eC3 2,m eNy 69832,p eUf3 1913,m eTd0 1454,p eQ0 152,p eQ3 2841,m eQs 5683,m eQm 630,p eUo3 1913,p eUo0 4146,p eTdY 1378,p eUoY 1068,p eAc 1539,p eRed 4861,m eFy 2607,p uC2q 2841,p uCy 5214,p uCr2 931,p uU13 1731,p uRu4 1127,p uY35 1061,p uMpd 3258,p uMru 2860]
private lemma ok_3_9_6_0 : checkBucket 3 9 6 0 t_3_9_6_0 = true := by decide +kernel
private def t_3_9_6_1 : CertTree := lf [p eC2 459,m eNy 42900,m eNhw 4350,p eUf3 2030,m eTd3 1556,m eTd0 1166,p eQ3 1380,m eQs 2928,p eUo3 2030,p eUo0 2156,p eTdY 902,p eUoY 1078,p eAc 539,p eRed 3993,m eFy 1617,p uC2q 1548,p uLp4 126,p uCy 3234,p uCr2 390,p uU13 192,p uRu4 1188,p uY35 594,p uMpd 2811,p uMru 990]
private lemma ok_3_9_6_1 : checkBucket 3 9 6 1 t_3_9_6_1 = true := by decide +kernel
private def t_3_9_6_2 : CertTree := lf [p eC1 2,p eC2 4,m eNy 18,m eNhw 18,m eQs 2,p eRed 2,p uC2q 2,p uRu4 1,p uMpd 2]
private lemma ok_3_9_6_2 : checkBucket 3 9 6 2 t_3_9_6_2 = true := by decide +kernel
private def t_3_9_6_3 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_3_9_6_3 : checkBucket 3 9 6 3 t_3_9_6_3 = true := by decide +kernel
private def t_3_10_0_0 : CertTree := lf [m eC3 3,p uK6 1]
private lemma ok_3_10_0_0 : checkBucket 3 10 0 0 t_3_10_0_0 = true := by decide +kernel
private def t_3_10_0_1_0 : CertTree := lf [m eNhw 1,p eWa0 1]
private lemma ok_3_10_0_1_0 : checkC0Child 3 10 0 1 0 0 t_3_10_0_1_0 = true := by decide +kernel
private def t_3_10_0_1_1 : CertTree := lf [m eNhw 1,p eWa0 1]
private lemma ok_3_10_0_1_1 : checkC0Child 3 10 0 1 0 2 t_3_10_0_1_1 = true := by decide +kernel
private def t_3_10_0_1_2 : CertTree := lf [m eC3 3,p eNhw 2,p ePy1 2,m eTdH 2,p uTo1 2,p uTfq 2,p uK6 1,p uPw1 2,p uPw2 2,p uPw3 2,p uPw4 2]
private lemma ok_3_10_0_1_2 : checkC0Child 3 10 0 1 0 4 t_3_10_0_1_2 = true := by decide +kernel
private def t_3_10_0_1_3 : CertTree := lf [m eC3 16,m eC4 4,m eC5 6,p eLm 2,m eNhw 5,p eQm 1,p uTo1 1,p uCo2 1,p uCrL 1,p uR31 2,p uR01 1,p uWy1 1,p uLp2 1,p uCy 2,p uFp0 3,p uC03 1]
private lemma ok_3_10_0_1_3 : checkC0Child 3 10 0 1 0 6 t_3_10_0_1_3 = true := by decide +kernel
private def t_3_10_0_1_4 : CertTree := lf [m eNhw 1,m eTdH 1,p uTo1 1,p uTfq 1]
private lemma ok_3_10_0_1_4 : checkC0Child 3 10 0 1 1 1 t_3_10_0_1_4 = true := by decide +kernel
private def t_3_10_0_1_5 : CertTree := lf [m eC3 3,p eNhw 2,p ePy1 2,m eTdH 2,p uTo1 2,p uTfq 2,p uK6 1,p uPw1 2,p uPw2 2,p uPw3 2,p uPw4 2]
private lemma ok_3_10_0_1_5 : checkC0Child 3 10 0 1 1 3 t_3_10_0_1_5 = true := by decide +kernel
private def t_3_10_0_1_6 : CertTree := wS [lf [m eC3 3,p ePy1 2,p uTfq 4,p uK6 1,p uPw3 2,p uPw4 2,p wTf1 4,p wPc1 2,p wPc0 2],lf [m eC3 114,p eC4 6,m eC5 12,m eLm 26,p eWa0 10,m eYa0 8,p eUf3 12,m eTd3 12,m eTd0 12,p eQ0 8,p eQ3 8,m eQs 8,p eQm 16,p eUo3 12,p eUo0 12,p eTdY 4,m eUoY 4,p eAc 12,p ePy1 12,m eW51 332,p uC2q 4,p uTfc 172,p uTfn 20,p uR31 8,p uR32 20,p uLp4 10,p uK6 54,p uCy 26,p uFp0 26,p uCr4 18,p uPw2 12,p wRc0 28,p wTf1 192,p wPc2 2,p wPc6 2,p wCr1 8,p wCa1 2,p wYra 18,p wM2 5],lf [m eW1 1,p uTfq 1,p wTf1 1],lf [m eC3 28,m eC4 9,m eC5 2,p eLm 9,p eYa0 5,m eTdH 5,m eW0 30,p uCo3 5,p uTfq 5,p uR32 5,p uK6 1,p uCy 1,p wRc0 5,p wYra 5]]
private lemma ok_3_10_0_1_6 : checkC0Child 3 10 0 1 1 5 t_3_10_0_1_6 = true := by decide +kernel
private def t_3_10_0_1_7 : CertTree := lf [m eNhw 1,m eTdH 1,p uTo1 1,p uTfq 1]
private lemma ok_3_10_0_1_7 : checkC0Child 3 10 0 1 2 0 t_3_10_0_1_7 = true := by decide +kernel
private def t_3_10_0_1_8 : CertTree := lf [m eC3 3,p eNhw 2,p ePy1 2,m eTdH 2,p uTo1 2,p uTfq 2,p uK6 1,p uPw1 2,p uPw2 2,p uPw3 2,p uPw4 2]
private lemma ok_3_10_0_1_8 : checkC0Child 3 10 0 1 2 2 t_3_10_0_1_8 = true := by decide +kernel
private def t_3_10_0_1_9 : CertTree := wS [lf [m eC3 3,p ePy1 2,p uTfq 4,p uK6 1,p uPw3 2,p uPw4 2,p wTf1 4,p wPc1 2,p wPc0 2],lf [m eC3 1,m eW51 2,p uTfc 2,p uK6 1,p wTf1 2],lf [m eW1 1,p uTfq 1,p wTf1 1],lf [m eC3 41,m eC4 14,m eC5 1,p eLm 13,m eNhw 40,p eYa0 8,m eTdH 7,m eW0 7,p uCo3 7,p uTfq 7,p uR31 1,p uR32 7,p uR01 1,p uR02 7,p uLp1 1,p uLp2 1,p uK6 2,p uCy 1,p wYra 8]]
private lemma ok_3_10_0_1_9 : checkC0Child 3 10 0 1 2 4 t_3_10_0_1_9 = true := by decide +kernel
private def t_3_10_0_1_10 : CertTree := wS [lf [m eC3 3,p ePy1 2,p uTfq 4,p uK6 1,p uPw4 2,p wTf1 4,p wPc1 2,p wPc0 2,p wPc2 2],lf [m eC3 240,m eC5 14,m eLm 59,m eYa0 26,p eUf3 42,m eTd3 42,m eTd0 42,p eQ0 26,p eQ3 26,m eQs 26,p eQm 52,p eUo3 42,p eUo0 42,p eTdY 16,m eUoY 22,p eAc 42,m eRed 3,p ePy1 20,m eW51 1012,p uC2q 13,p uTfc 551,p uTfn 46,p uR31 27,p uR32 46,p uR01 73,p uLp1 79,p uLp4 20,p uK6 146,p uCy 67,p uCr4 53,p uPw2 20,p uU13 3,p wTf1 597,p wCr1 20,p wYra 53,p wM2 10],lf [m eW1 1,p uTfq 1,p wTf1 1],yS [CertTree.n1R [lf [m eC0 3,p eC2 3,p eUf3 1,m eTd3 1,m eTd0 1,p eUo3 1,p eUo0 1,p eTdY 1,m eUoY 1,p eAc 1,m eW0 30,p eR1v 6,p eR2v 6,p uK6 3,p wYra 6],lf [m eC0 8036,p eC2 5488,p eC3 6,p eC4 6,m eC5 4686,m eLm 1764,m eNhw 77910,p eUf3 3465,m eTd3 3465,m eTd0 3465,p eQ0 294,p eQ3 294,m eQs 294,p eUo3 3465,p eUo0 3465,p eTdY 3168,m eUoY 3168,p eAc 3465,m eW0 294,p eR1v 15876,p eR2v 14700,p uEn1 588,p uR31 588,p uWy1 294,p uLp3 294,p uLp4 294,p uK6 3528,p uCy 2940,p uFp0 1176,p uCr4 1176,p wCr0 294,p wYra 14994],lf [m eC3 4,m eC4 2,p eLm 2,m eTdH 1,m eW0 1,m eR2v 1,p uCo3 1,p uTfq 1,p uR32 1],lf [m eC0 30,m eC5 18,m eNhw 225,p eYa0 15,p eUf3 10,m eTd3 10,m eTd0 10,p eUo3 10,p eUo0 10,p eTdY 10,m eUoY 10,p eAc 10,p eR1v 45,p eR2v 45,p uK6 9,p uCy 9,p wYra 45],CertTree.n1D [lf [m eC3 3,m eNhw 10,p eDyv 2,p uK6 1],lf [m eC3 10,m eC5 2,m eNhw 25,p eDyv 5,p uK6 1,p uCy 1,p (b1Cov 1 1 4) 1],lf [m eC3 6,m eC5 2,m eNhw 10,p eDyv 2,p uCy 1,p (b1Cov 1 1 5) 2],lf [m eC3 4,m eC5 2,p uCy 1,p (b1Cov 1 1 6) 2]],lf [m eC3 4,m eC4 2,p eLm 2,m eTdH 1,m eW0 1,m eR2v 1,p uCo3 1,p uTfq 1,p uR32 1],CertTree.n1D [lf [m eC3 3,m eW0 10,p eDyv 2,p uK6 1],lf [m eC3 10,m eC5 2,m eW0 25,p eDyv 5,p uK6 1,p uCy 1,p (b1Cov 2 0 4) 1],lf [m eC3 6,m eC5 2,m eW0 10,p eDyv 2,p uCy 1,p (b1Cov 2 0 5) 2],lf [m eC3 4,m eC5 2,p uCy 1,p (b1Cov 2 0 6) 2]],CertTree.n1D [lf [m eC3 3,m eNhw 10,p eDyv 2,p uK6 1],lf [m eC3 10,m eC5 2,m eNhw 25,p eDyv 5,p uK6 1,p uCy 1,p (b1Cov 2 1 3) 1],lf [m eC3 6,m eC5 2,m eNhw 10,p eDyv 2,p uCy 1,p (b1Cov 2 1 4) 1],lf [m eC3 4,m eC5 2,p uCy 1,p (b1Cov 2 1 5) 2],lf [m eC5 2,p eNhw 24,m eW0 4,m eDyv 4,p uCy 1,p (b1Cov 2 1 6) 2]],lf [m eC3 4,m eC4 2,p eLm 2,m eTdH 1,m eW0 1,m eR2v 1,p uCo3 1,p uTfq 1,p uR32 1]]]]
private lemma ok_3_10_0_1_10 : checkC0Child 3 10 0 1 2 6 t_3_10_0_1_10 = true := by decide +kernel
private def t_3_10_0_1_11 : CertTree := lf [p eC0 3,m eC2 3,m eWa0 6,p eUf3 1,m eTd3 1,m eTd0 1,p eUo3 1,p eUo0 1,p eTdY 1,m eUoY 1,p eAc 1,p ePy1 6,m eTdH 12,p uTo1 12,p uTfq 12,p uK6 3,p uPw1 6,p uPw2 6,p uPw3 6,p uPw4 6]
private lemma ok_3_10_0_1_11 : checkC0Child 3 10 0 1 3 1 t_3_10_0_1_11 = true := by decide +kernel
private def t_3_10_0_1_12 : CertTree := lf [p eC0 1,m eNhw 1,m eWa0 1,m eTdH 1,p uTo1 1,p uTfq 1]
private lemma ok_3_10_0_1_12 : checkC0Child 3 10 0 1 3 3 t_3_10_0_1_12 = true := by decide +kernel
private def t_3_10_0_1_13 : CertTree := lf [p eC0 1,m eNhw 1,m eWa0 1,m eTdH 1,p uTo1 1,p uTfq 1]
private lemma ok_3_10_0_1_13 : checkC0Child 3 10 0 1 3 5 t_3_10_0_1_13 = true := by decide +kernel
private def t_3_10_0_1 : CertTree := CertTree.c0 [t_3_10_0_1_0,t_3_10_0_1_1,t_3_10_0_1_2,t_3_10_0_1_3,t_3_10_0_1_4,t_3_10_0_1_5,t_3_10_0_1_6,t_3_10_0_1_7,t_3_10_0_1_8,t_3_10_0_1_9,t_3_10_0_1_10,t_3_10_0_1_11,t_3_10_0_1_12,t_3_10_0_1_13]
private lemma ok_3_10_0_1 : checkBucket 3 10 0 1 t_3_10_0_1 = true := checkBucket_c0_14 3 10 0 1 t_3_10_0_1_0 t_3_10_0_1_1 t_3_10_0_1_2 t_3_10_0_1_3 t_3_10_0_1_4 t_3_10_0_1_5 t_3_10_0_1_6 t_3_10_0_1_7 t_3_10_0_1_8 t_3_10_0_1_9 t_3_10_0_1_10 t_3_10_0_1_11 t_3_10_0_1_12 t_3_10_0_1_13 ok_3_10_0_1_0 ok_3_10_0_1_1 ok_3_10_0_1_2 ok_3_10_0_1_3 ok_3_10_0_1_4 ok_3_10_0_1_5 ok_3_10_0_1_6 ok_3_10_0_1_7 ok_3_10_0_1_8 ok_3_10_0_1_9 ok_3_10_0_1_10 ok_3_10_0_1_11 ok_3_10_0_1_12 ok_3_10_0_1_13
private def t_3_10_0_2_0 : CertTree := lf [m eNhw 1,p eWa0 1]
private lemma ok_3_10_0_2_0 : checkC0Child 3 10 0 2 0 0 t_3_10_0_2_0 = true := by decide +kernel
private def t_3_10_0_2_1 : CertTree := lf [m eNhw 1,p eWa0 1]
private lemma ok_3_10_0_2_1 : checkC0Child 3 10 0 2 0 2 t_3_10_0_2_1 = true := by decide +kernel
private def t_3_10_0_2_2 : CertTree := lf [p eC2 900,m eC4 9150,m eC5 354,m eLm 1860,m eNhw 14463,p eWa0 21960,m eYa0 2745,p eUf3 6061,m eTd3 6061,m eTd0 6784,p eQ3 6597,m eQs 6597,p eUo3 6061,p eUo0 7168,p eTdY 3124,m eUoY 5338,p eAc 6799,p ePy1 21960,m eTdH 1653,p uC2q 5490,p uCo3 1653,p uTfq 1653,p uWto 915,p uR32 738,p uR34 1653,p uLp3 1092,p uLp4 2199,p uK6 5244,p uCy 3099,p uFp0 1446,p uCr4 6036,p uCr5 177,p uC03 10242,p uPw1 21960,p uPw2 21960,p uPw3 21960,p uPw4 21960,p uU13 2472,p uRu4 273,p uLo1 3483,p uL0 3483,p uMpd 177]
private lemma ok_3_10_0_2_2 : checkC0Child 3 10 0 2 0 4 t_3_10_0_2_2 = true := by decide +kernel
private def t_3_10_0_2_3 : CertTree := lf [p eC1 1619046,p eC2 854256,p eC3 4,m eC4 380946,p eC5 6,m eNhw 6952374,m eYa0 380952,p eUf3 638768,m eTd3 243386,m eTd0 99086,p eQ3 49062,m eQs 525252,m eQm 346320,p eUo3 257816,p eUo0 116402,p eTdY 99086,m eUoY 116402,p eAc 187110,m eTdH 285714,p uC2q 476190,p uTo3 95238,p uCo3 380952,p uTfq 285714,p uR32 380952,p uR33 190476,p uR34 571428,p uFo3 95238,p uLp1 141414,p uLp3 141414,p uCy 141414,p uCr5 419913,p uC03 1333332,p uU13 158730,p uRu4 126984,p uLo1 341991,p uL0 341991,p uMpd 246753,p uMru 14430]
private lemma ok_3_10_0_2_3 : checkC0Child 3 10 0 2 0 6 t_3_10_0_2_3 = true := by decide +kernel
private def t_3_10_0_2_4 : CertTree := lf [m eNhw 1,p eWa0 1]
private lemma ok_3_10_0_2_4 : checkC0Child 3 10 0 2 1 1 t_3_10_0_2_4 = true := by decide +kernel
private def t_3_10_0_2_5 : CertTree := wS [lf [p eC0 1679391,p eC1 557955,p eC2 30843881705,p eC4 395402,m eNhw 112227542763,p eWa0 5442906231,m eYa0 11663370495,p eUf3 950551038,m eTd3 9071510385,p eQ3 5961278253,m eQs 11144998473,m eQm 691162696,m eUo3 3715197192,p eUo0 1209534718,m eTdY 518372022,m eUoY 1209534718,p eAc 1209534718,p eW0 518372022,p eW51 23326740990,p uC2q 11144998473,p uTo3 518372022,p uCo3 518372022,p uWto 518372022,p uLp2 4924534209,p uLp4 4924534209,p uWuf 12959300550,p uMpd 9935277156,p uMru 1727906740,p wRc0 518372022,p wCr6 34212553452,p wYra 518372022,p wNo2 518372022],lf [p eC0 9,p eC2 2,m eC4 7,m eLm 25,m eNhw 114,p eWa0 13,p eUf3 17,m eTd3 11,m eTd0 9,p eQ0 3,p eQ3 8,m eQs 9,p eUo3 8,p eUo0 17,p eTdY 3,m eUoY 7,p eAc 12,p ePy1 31,p uC2q 4,p uTfq 17,p uLp2 2,p uLp4 9,p uK6 5,p uCy 10,p uCr4 13,p uC01 3,p uPw1 15,p uPw4 31,p uU13 2,p uRu4 1,p uLo1 1,p uL0 1,p uMru 4,p wRc0 10,p wTf1 17,p wPc0 31,p wPc2 31,p wLin 7,p wCa1 16,p wYr 2,p wYra 7,p wW3c 10,p wNo2 6],lf [p eC0 5,p eC1 2,p eC2 11,p eC3 2,p eC4 1,p eC5 1,m eLm 29,p eUf3 7,m eTd3 9,m eTd0 1,p eQ0 1,p eQ3 9,m eQs 10,p eUo3 2,p eUo0 13,m eUoY 5,p eAc 9,p ePy1 31,m eW51 83,p uC2q 9,p uLp2 8,p uLp4 10,p uCy 7,p uCr4 3,p uCr5 7,p uPw1 15,p uPw2 31,p uU04 1,p uLo1 8,p uWuf 10,p uL0 8,p uMpd 1,p uMru 5,p wPc2 31,p wPc6 31,p wP0 15,p wLin 1,p wCr1 9,p wCa1 16],lf [p eC2 158,m eC4 190,m eLm 54,m eNhw 3850,p eWa0 814,p eYa0 948,p eUf3 222,m eTd3 204,m eTd0 194,p eQ3 142,m eQs 142,m eUo3 138,p eUo0 118,p eTdY 62,m eUoY 80,p eAc 99,p ePy1 18,p eW0 968,m eW1 378,p eW51 1120,p uC2q 132,p uTo1 94,p uTo3 94,p uTfq 474,p uR31 19,p uR33 379,p uLp4 256,p uCy 38,p uCr4 294,p uPw3 18,p uPw4 18,p uLo1 19,p uL0 19,p uMpd 105,p uMru 18,p wRc0 398,p wTf1 474,p wPc1 18,p wPc0 18,p wLin 38,p wCr6 1080,p wYr 246,p wYra 152],lf [p eC1 90,p eC2 24,m eLm 126,m eNhw 414,p eWa0 126,p eYa0 72,p eUf3 58,m eTd3 40,m eTd0 22,p eQ3 36,m eQs 36,p eUo3 22,p eUo0 58,p eTdY 4,m eUoY 22,p eAc 40,p ePy1 144,m eW1 54,m eW51 36,p uC2q 18,p uTo1 18,p uTo3 18,p uTfq 36,p uR33 36,p uLp2 21,p uLp4 36,p uK6 18,p uCy 36,p uCr4 15,p uCr5 18,p uPw3 90,p uLo1 18,p uL0 18,p uMru 18,p wRc0 36,p wTf1 36,p wPc0 144,p wPc6 144,p wLin 36,p wCa1 144,p wCa2 54,p wYr 36],lf [p eC0 1,p eC1 1,p eC2 3,p eC3 1,m eC4 7,p eC5 2,m eNhw 152,p eUf3 13,m eTd3 13,m eTd0 13,m eQ0 4,p eQ3 10,m eQs 10,p eUo3 7,p eUo0 14,p eTdY 7,m eUoY 7,p eAc 11,m eRed 2,p ePy1 22,m eTdH 3,p uC2q 10,p uTo3 1,p uCo3 4,p uTfq 4,p uWto 4,p uLp1 3,p uLp4 7,p uK6 5,p uCy 7,p uCr4 11,p uC01 2,p uPw2 19,p uPw4 22,p uMpd 6,p wRc0 18,p wTf1 1,p wPc1 22,p wPc2 22,p wLin 1,p wCr6 13,p wCa0 4,p wYr 12,p wYra 6,p wW3c 14],lf [p eC0 6,p eC1 3,p eC2 2,m eC4 124,m eLm 2757,m eNhw 11373,p eYa0 300,p eUf3 1560,m eTd3 1022,m eTd0 278,m eQ0 41,p eQ3 826,m eQs 851,p eQm 446,p eUo3 507,p eUo0 1374,p eTdY 237,m eUoY 803,p eAc 1088,p ePy1 3757,p uC2q 426,p uTo3 41,p uCo3 41,p uWto 41,p uR01 145,p uLp2 426,p uLp4 867,p uLp6 851,p uK6 21,p uCy 571,p uCr4 442,p uCr5 322,p uC01 182,p uPw1 1613,p uPw2 2786,p uU04 426,p uLo1 1173,p uWuf 78,p uL0 1173,p uMru 566,p wPc2 3757,p wPc6 3757,p wP0 2636,p wCa1 2144,p wCa0 971,p wYr 63,p wYra 82,p wW3c 104],lf [p eC2 135,m eC4 81,m eLm 261,m eNhw 1035,p eWa0 63,m eYa0 18,p eUf3 140,m eTd3 101,m eTd0 71,p eQ0 42,p eQ3 153,m eQs 162,p eQm 24,p eUo3 59,p eUo0 170,p eTdY 29,m eUoY 50,p eAc 110,p ePy1 243,m eW1 99,p uC2q 81,p uTfq 162,p uR33 153,p uLp1 42,p uLp2 153,p uLp4 111,p uCy 120,p uPw2 180,p uPw3 162,p uLo1 21,p uLo2 21,p uMru 21,p wRc0 162,p wTf1 162,p wPc1 243,p wPc6 243,p wCa0 63,p wCa2 81,p wYr 81,p wYra 81,p wW3c 9],lf [m eC4 5604,m eC5 2646,m eLm 6555,p eYa0 2646,p eUf3 7318,m eTd3 6961,m eTd0 6151,p eQ0 312,p eQ3 3768,m eQs 3768,p eQm 981,p eUo3 7318,p eUo0 8128,p eTdY 3193,m eUoY 5794,p eAc 6961,m eRed 2802,p ePy1 23970,m eW0 7782,p uC2q 2646,p uLp4 810,p uK6 5448,p uCy 4980,p uCr4 6414,p uC01 1323,p uPw2 21324,p uPw3 5292,p uMru 357,p wPc1 23970,p wPc2 18678,p wPc6 23970,p wLin 5604,p wCa0 2646]]
private lemma ok_3_10_0_2_5 : checkC0Child 3 10 0 2 1 3 t_3_10_0_2_5 = true := by decide +kernel
private def t_3_10_0_2_6 : CertTree := wS [lf [p eC0 737973,p eC2 13553694115,p eC3 454666,p eC4 154642,m eNhw 49316029689,p eWa0 2391770493,m eYa0 5125222485,p eUf3 417383388,m eTd3 3986284155,p eQ3 2619558159,m eQs 4897434819,m eQm 303716888,m eUo3 1632555594,p eUo0 531504554,m eTdY 227787666,m eUoY 531504554,p eAc 531504554,p eW0 227787666,p eW51 10250444970,p uC2q 4897434819,p uTo3 227787666,p uCo3 227787666,p uWto 227787666,p uLp2 2163982827,p uLp4 2163982827,p uWuf 5694691650,p uMpd 4365848268,p uMru 759292220,p wRc0 227787666,p wCr6 15033985956,p wYra 227787666,p wNo2 227787666],lf [p eC0 2,p eC2 15,p eC3 2,p eC4 2,p eC5 2,m eLm 23,m eNhw 122,p eWa0 12,m eYa0 9,p eUf3 13,m eTd3 9,m eTd0 6,p eQ3 9,m eQs 9,p eUo3 3,p eUo0 11,m eUoY 3,p eAc 7,p ePy1 22,p uC2q 6,p uTo1 5,p uTo3 5,p uTfq 14,p uR33 11,p uLp2 3,p uLp4 8,p uK6 1,p uCy 7,p uCr4 6,p uC01 3,p uPw4 22,p uU13 1,p uMpd 3,p uMru 3,p wRc0 11,p wTf1 14,p wPc0 22,p wPc2 22,p wLin 1,p wCa1 22,p wYr 11],lf [p eC2 18990,m eC5 3192,m eLm 8184,m eYa0 9634,p eUf3 2770,m eTd3 8066,p eQ3 8066,m eQs 9634,p eQm 924,p eUo0 5156,m eUoY 2910,p eAc 3501,p ePy1 10432,m eW51 85569,p uC2q 9634,p uLp2 3037,p uLp4 5156,p uCy 2246,p uCr4 2119,p uCr5 2970,p uPw2 10432,p uPw3 9634,p uLo1 2970,p uWuf 11342,p uL0 2970,p uMpd 6133,p uMru 2910,p wPc6 9634,p wP0 5940,p wCr1 15707,p wCa1 9634,p wC2 266],lf [p eC0 4,p eC2 26,p eC3 4,m eLm 8,m eNhw 139,p eWa0 3,m eYa0 10,p eUf3 11,m eTd3 10,m eTd0 6,p eQ3 2,m eQs 10,p eUo0 5,m eUoY 3,p eAc 4,p ePy1 9,p eW0 24,m eW1 7,p eW51 26,p uC2q 8,p uTo1 6,p uTo3 6,p uTfq 14,p uLp4 5,p uCy 2,p uCr4 5,p uPw4 9,p uMpd 6,p uMru 1,p wRc0 12,p wTf1 14,p wPc1 9,p wPc0 9,p wCr6 13,p wCa2 9,p wYr 11,p wYra 1,p wW3c 12],lf [p eC0 1,p eC2 29,p eC3 5,p eC4 1,m eLm 23,m eNhw 176,p eWa0 5,m eYa0 13,p eUf3 18,m eTd3 11,m eTd0 7,p eQ0 2,p eQ3 11,m eQs 13,p eUo0 9,m eUoY 4,p eAc 7,p ePy1 17,m eW1 43,m eW51 3,p uC2q 6,p uTo1 6,p uTo3 6,p uTfq 23,p uR33 19,p uLp3 1,p uLp4 10,p uCy 6,p uCr4 11,p uPw3 3,p uMpd 6,p uMru 4,p wRc0 21,p wTf1 23,p wPc0 17,p wPc6 17,p wLin 2,p wCr1 1,p wCa1 17,p wCa2 14,p wYr 21,p wW3c 2],lf [p eC2 24,p eC3 4,p eC4 3,m eC5 1,m eLm 6,m eNhw 164,m eYa0 11,p eUf3 14,m eTd3 10,m eTd0 4,m eQ0 3,p eQ3 11,m eQs 11,p eUo3 3,p eUo0 7,m eUoY 4,p eAc 5,p ePy1 10,p eW1 6,p eW51 21,p uC2q 7,p uTo3 1,p uCo3 1,p uTfq 4,p uWto 1,p uR32 1,p uLp4 2,p uK6 2,p uCy 2,p uCr4 3,p uPw4 10,p uMpd 6,p uMru 4,p wRc0 14,p wTf1 4,p wPc1 10,p wPc2 10,p wLin 1,p wCr6 21,p wCa0 10,p wYr 14,p wW3c 13],lf [p eC2 10914,m eC4 42,m eLm 5832,m eNhw 51282,m eYa0 5172,p eUf3 4916,m eTd3 5022,m eTd0 1272,p eQ3 5064,m eQs 5172,p eQm 364,p eUo3 1496,p eUo0 2702,m eUoY 1826,p eAc 2681,p ePy1 7758,m eW0 28842,m eW51 19374,p uC2q 2586,p uTo3 396,p uCo3 396,p uWto 42,p uR32 354,p uR33 2190,p uLp3 834,p uLp4 2040,p uLp6 1908,p uCy 1710,p uCr4 2916,p uC01 2367,p uLo1 1950,p uWuf 2148,p uL0 1950,p uMpd 2491,p uMru 1826,p wRc0 2586,p wPc0 2586,p wPc2 7758,p wPc6 7758,p wP0 3858,p wLin 1710,p wCr1 2586,p wCa1 7758,p wCa0 5172,p wYr 2586],lf [p eC2 56,p eC3 2,p eC4 2,m eC5 2,m eLm 30,m eNhw 333,m eYa0 21,p eUf3 33,m eTd3 20,m eTd0 9,m eQ0 2,p eQ3 20,m eQs 23,p eUo3 4,p eUo0 18,m eUoY 7,p eAc 11,m eRed 3,p ePy1 24,m eW0 1,m eW1 48,p uC2q 11,p uTfq 27,p uR33 33,p uLp1 7,p uLp2 9,p uLp4 11,p uCy 9,p uCr4 9,p uMpd 12,p uMru 7,p wRc0 36,p wTf1 27,p wPc1 24,p wPc0 9,p wPc6 24,p wCa0 15,p wCr2 11,p wCa2 24,p wYr 26,p wYra 10,p wW3c 3],lf [p eC2 3321,m eC4 2260,m eWa0 296,m eYa0 1060,p eUf3 1388,m eTd3 864,m eTd0 116,p eQ3 764,m eQs 1528,m eQm 104,p eUo3 344,p eUo0 516,m eTdY 180,m eUoY 516,p eAc 516,m eRed 113,m eTdH 748,m eW0 14723,p uC2q 764,p uTo3 296,p uCo3 1044,p uTfq 748,p uR32 1044,p uR34 226,p uFo1 1044,p uLp4 172,p uCr4 172,p uC06 226,p uMpd 364,p uMru 524,p wRc0 818,p wCr0 1313,p wYr 522,p wYra 296]]
private lemma ok_3_10_0_2_6 : checkC0Child 3 10 0 2 1 5 t_3_10_0_2_6 = true := by decide +kernel
private def t_3_10_0_2_7 : CertTree := wS [lf [p eC1 1,m eNhw 1,p eWa0 1,p eYa0 1,p wCr6 1],lf [m eW51 1],lf [m eC5 22900,m eLm 6309,m eNhw 143460,p eUf3 14260,m eTd3 8501,m eTd0 5605,p eQ3 2896,m eQs 4596,p eUo3 8924,p eUo0 17156,p eTdY 4309,m eUoY 11264,p eAc 5706,m eRed 1580,p ePy1 14730,p uC2q 1296,p uTfq 15389,p uFo1 4932,p uLp4 6936,p uCy 4596,p uCr4 6936,p uCr5 3701,p uPw1 550,p uPw2 12334,p uPw4 2946,p uPy3 2396,p uPy6 2396,p uLo1 541,p uL0 541,p uMpd 3199,p uMru 4951,p wTf1 15389,p wP0 4242,p wCr2 10625,p wCa2 2946,p wC2 3928],lf [m eW0 1]]
private lemma ok_3_10_0_2_7 : checkC0Child 3 10 0 2 2 0 t_3_10_0_2_7 = true := by decide +kernel
private def t_3_10_0_2_8 : CertTree := wS [lf [p eC1 10854,m eC4 3759,m eLm 2952,m eNhw 72213,p eWa0 6516,p eYa0 26958,p eUf3 3826,m eTd3 1849,m eTd0 1849,p eQ0 822,p eQ3 1644,m eQs 1644,m eUo3 1826,p eUo0 1786,p eTdY 205,m eUoY 1786,p eAc 1786,p eW0 14655,p eW51 16737,p uC2q 822,p uTo1 780,p uTo3 780,p uTfq 7359,p uR33 3258,p uR02 3258,p uLp2 4476,p uLp4 3612,p uK6 552,p uCr5 2394,p uU04 1218,p uLo1 3258,p uL0 3258,p uMpd 63,p uMru 1977,p wTf1 7359,p wLin 6516,p wCr6 27810,p wYra 3258],lf [p eC1 243,p eC2 27,m eLm 630,m eNhw 2106,p eWa0 486,p eYa0 405,p eUf3 292,m eTd3 205,m eTd0 55,p eQ0 12,p eQ3 162,m eQs 162,p eQm 30,p eUo3 49,p eUo0 280,p eTdY 43,m eUoY 130,p eAc 205,p ePy1 729,m eW51 162,p uC2q 81,p uTo1 81,p uTo3 81,p uTfq 162,p uR02 81,p uLp1 93,p uLp2 162,p uLp4 231,p uK6 81,p uCy 150,p uCr5 237,p uPw3 486,p uU04 81,p uLo1 168,p uL0 168,p uMru 87,p wTf1 162,p wPc0 729,p wPc6 729,p wLin 243,p wCa1 729,p wCa2 243,p wYr 81,p wW3c 81],lf [p eC2 225,m eC5 3966,m eLm 999,m eNhw 5004,m eYa0 600,p eUf3 1621,m eTd3 886,m eTd0 583,p eQ3 300,m eQs 600,p eUo3 889,p eUo0 1924,p eTdY 340,m eUoY 1267,p eAc 604,p ePy1 1605,m eW1 11505,p uC2q 300,p uTfq 1788,p uFo1 624,p uLp4 792,p uCy 414,p uCr4 792,p uCr5 267,p uLo1 267,p uL0 267,p uMpd 336,p uMru 627,p wTf1 1788,p wPc1 300,p wPc0 1605,p wPc6 300,p wP0 534,p wCr2 1296,p wCa2 300,p wC2 435],lf [p eC1 40139,p eC2 1253120,p eC3 765,m eLm 1879680,m eNhw 9085120,m eWa0 626560,p eYa0 469920,p eUf3 1267200,m eTd3 611875,p eQ3 611875,m eQs 1253120,p eQm 469920,p eUo3 23496,p eUo0 626560,m eUoY 626560,p eAc 626560,p ePy1 2192960,m eW0 2349600,p uC2q 626560,p uTfq 156640,p uR33 156640,p uR02 156640,p uLp1 2192960,p uLp2 299040,p uLp4 611875,p uCr4 313280,p uCr5 1096480,p uPw2 469920,p uPw3 939840,p uU04 469920,p uLo1 1096480,p uL0 1096480,p uMru 626560,p wTf1 156640,p wPc1 2192960,p wPc6 2192960,p wCa0 1723040,p wCa2 1253120,p wYr 156640]]
private lemma ok_3_10_0_2_8 : checkC0Child 3 10 0 2 2 2 t_3_10_0_2_8 = true := by decide +kernel
private def t_3_10_0_2_9 : CertTree := wS [lf [p eC2 10686,m eC5 6594,m eLm 7448,m eNhw 78566,m eYa0 5344,p eUf3 7514,m eTd3 4955,m eTd0 2705,p eQ3 1522,m eQs 5344,p eUo3 259,p eUo0 6660,m eUoY 1781,p eAc 2704,p ePy1 5276,p eW0 13653,p eW51 13196,p uC2q 3501,p uTo1 990,p uTo3 990,p uTfq 7387,p uR33 1522,p uR02 1911,p uLp3 264,p uLp4 3368,p uCy 1846,p uCr4 1786,p uCr5 6267,p uPw4 5276,p uLo1 4421,p uL0 4421,p uMpd 2640,p uMru 1781,p wTf1 7387,p wPc1 5276,p wPc0 5276,p wLin 9370,p wCr6 8777,p wCa2 5276,p wYra 1911,p wW3c 389],lf [p eC0 6,p eC1 2,p eC2 1704,p eC3 4,p eC4 12,m eC5 3633,m eLm 3167,m eNhw 19777,m eYa0 638,p eUf3 2437,m eTd3 1021,m eTd0 433,p eQ0 433,p eQ3 1021,m eQs 1276,p eQm 264,p eUo3 141,p eUo0 2387,m eUoY 906,p eAc 928,p ePy1 2344,m eW1 6786,m eW51 3429,p uC2q 638,p uTfq 2719,p uR02 383,p uLp3 93,p uLp4 1383,p uCy 617,p uCr4 859,p uCr5 2510,p uU04 638,p uLo1 1892,p uL0 1892,p uMpd 348,p uMru 906,p wTf1 2719,p wPc0 2344,p wPc6 1914,p wLin 3971,p wCr1 255,p wCa1 1914,p wCa2 1914,p wYr 383,p wW3c 383,p wC2 144],lf [p eC0 5,p eC1 3,p eC2 96,p eC3 4,p eC4 7,m eC5 411,m eLm 112,m eNhw 413,m eYa0 92,p eUf3 136,m eTd3 58,m eTd0 36,p eQ0 5,p eQ3 31,m eQs 61,p eUo3 78,p eUo0 158,m eUoY 102,p eAc 56,p ePy1 132,m eW1 865,p uC2q 31,p uTfq 116,p uLp4 47,p uCy 23,p uCr4 49,p uCr5 23,p uLo1 25,p uL0 25,p uMpd 5,p uMru 71,p wTf1 116,p wPc1 46,p wPc0 132,p wPc6 46,p wP0 48,p wLin 2,p wCr2 113,p wCa2 46,p wC2 29],lf [p eC1 1255,p eC2 2366,m eLm 1832,m eNhw 19604,m eWa0 1490,m eYa0 766,p eUf3 2271,m eTd3 975,m eQ0 220,p eQ3 901,m eQs 1284,p eUo3 79,p eUo0 810,p eTdY 74,m eUoY 604,p eAc 707,p ePy1 1440,m eW1 556,p eW51 258,p uC2q 752,p uTo1 132,p uTo3 132,p uTfq 1148,p uR33 525,p uR02 908,p uLp1 1478,p uLp2 525,p uLp4 731,p uCy 206,p uCr5 1387,p uE2 442,p uLo1 1181,p uL0 1181,p uMpd 651,p uMru 530,p wTf1 1148,p wPc1 1440,p wPc0 14,p wPc6 1440,p wCa0 1426,p wCr2 752,p wCa2 1440,p wYr 532,p wYra 376,p wW3c 383]]
private lemma ok_3_10_0_2_9 : checkC0Child 3 10 0 2 2 4 t_3_10_0_2_9 = true := by decide +kernel
private def t_3_10_0_2_10 : CertTree := wS [lf [p eC2 2852,m eC5 780,m eLm 436,m eNhw 11452,m eYa0 982,p eUf3 996,m eTd3 968,m eTd0 688,p eQ3 270,m eQs 982,p eQm 404,p eUo3 14,p eUo0 768,m eUoY 284,p eAc 331,p ePy1 686,p eW0 2060,p eW51 2178,p uC2q 698,p uTo1 392,p uTo3 392,p uTfq 982,p uR02 284,p uLp4 364,p uLp6 745,p uCy 94,p uCr4 270,p uPw4 686,p uLo1 651,p uL0 651,p uMpd 651,p wTf1 982,p wPc1 686,p wPc0 686,p wLin 1302,p wCr6 1408,p wCa2 686,p wYra 284,p wW3c 284],lf [p eC0 9277,p eC1 5710,p eC2 137649649,m eC5 244701600,m eLm 73410480,m eNhw 994100250,m eWa0 45881550,m eYa0 61175400,p eUf3 89723920,m eTd3 61175400,m eTd0 24470160,p eQ0 3058770,p eQ3 61175400,m eQs 61175400,p eQm 23450570,p eUo3 43842370,p eUo0 80547610,m eUoY 59136220,p eAc 39253500,p ePy1 91763100,p eW0 253877910,m eW1 76469250,p uC2q 30587700,p uTo1 45881550,p uTo3 45881550,p uTfq 55057860,p uR02 15293850,p uLp2 15293850,p uLp4 36705240,p uCy 21411390,p uCr5 71881095,p uLo1 50469705,p uL0 50469705,p uMpd 21920472,p uMru 28548520,p wTf1 55057860,p wPc0 91763100,p wPc6 45881550,p wLin 100939410,p wCr1 45881550,p wCa1 45881550,p wCa2 45881550,p wYr 15293850,p wW3c 15293850,p wC2 15293850],lf [p eC2 1104,m eLm 228,m eNhw 2466,m eWa0 648,m eYa0 792,p eUf3 574,m eTd3 378,m eTd0 144,m eQs 396,p eQm 47,p eUo3 34,p eUo0 160,m eUoY 160,p eAc 160,p ePy1 396,m eW1 2097,p uC2q 396,p uTo1 18,p uTo3 18,p uTfq 603,p uLp2 147,p uLp4 126,p uCr4 105,p uLo1 126,p uL0 126,p uMpd 236,p uMru 160,p wTf1 603,p wPc1 396,p wPc0 396,p wPc6 396,p wP0 252,p wCr2 666,p wCa2 396],lf [p eC2 35940,m eLm 4570,m eNhw 128940,m eWa0 10196,m eYa0 11980,p eUf3 13406,m eTd3 10554,m eTd0 4756,m eQ0 2140,p eQ3 10554,m eQs 11980,p eQm 5013,p eUo3 572,p eUo0 3924,m eUoY 3924,p eAc 3924,p ePy1 9342,m eW1 9129,p eW51 1806,p uC2q 8056,p uTo1 2972,p uTo3 2972,p uTfq 4373,p uR33 5136,p uR02 6562,p uLp1 7224,p uLp2 5136,p uLp4 3352,p uLp6 6272,p uE2 4444,p uLo1 8056,p uL0 8056,p uMpd 8056,p wTf1 4373,p wPc1 9342,p wPc0 3924,p wPc6 9342,p wCa0 5418,p wCr2 8056,p wCa2 9342,p wYr 3924,p wYra 2638,p wW3c 1426]]
private lemma ok_3_10_0_2_10 : checkC0Child 3 10 0 2 2 6 t_3_10_0_2_10 = true := by decide +kernel
private def t_3_10_0_2_11 : CertTree := lf [p eC0 11188356,p eC1 1600248,p eC2 3680838,m eC4 2314070,m eC5 120420,m eLm 656289,m eNhw 10100562,m eWa0 11441238,m eYa0 850968,p eUf3 1073076,m eTd3 607452,m eTd0 244854,p eQ0 578016,p eQ3 810828,m eQs 1621656,m eQm 272952,p eUo0 301050,m eTdY 112392,m eUoY 618156,p eAc 618156,p eRed 20070,p ePy1 256896,m eTdH 1273776,p uC2q 810828,p uTo1 1450392,p uTo3 176616,p uTfq 1273776,p uFo1 607452,p uFo3 40140,p uLp1 754632,p uLp2 935262,p uLp3 317106,p uLp4 714492,p uCr5 216756,p uC02 871038,p uPw1 216756,p uPw2 216756,p uPw4 256896,p uPy5 216756,p uPy6 256896,p uPy9 40140,p uU04 385344,p uRu4 40140,p uMpd 80280]
private lemma ok_3_10_0_2_11 : checkC0Child 3 10 0 2 3 1 t_3_10_0_2_11 = true := by decide +kernel
private def t_3_10_0_2_12 : CertTree := lf [p eC0 11826,p eC1 1756,p eC2 3852,m eC4 2341,m eC5 270,m eLm 683,m eNhw 11400,m eWa0 13164,m eYa0 1038,p eUf3 1236,m eTd3 692,m eTd0 426,p eQ0 756,p eQ3 816,m eQs 1632,m eQm 180,p eUo0 318,m eTdY 72,m eUoY 666,p eAc 666,p ePy1 300,m eTdH 1404,p uC2q 816,p uTo1 1572,p uTo3 168,p uTfq 1404,p uFo1 692,p uFo3 78,p uLp1 996,p uLp2 1014,p uLp3 438,p uLp4 696,p uCr5 240,p uC02 1008,p uPw1 228,p uPw2 228,p uPw4 300,p uPy4 228,p uPy5 228,p uPy6 72,p uPy9 72,p uU04 414,p uRu4 30,p uMpd 150]
private lemma ok_3_10_0_2_12 : checkC0Child 3 10 0 2 3 3 t_3_10_0_2_12 = true := by decide +kernel
private def t_3_10_0_2_13 : CertTree := lf [p eC0 33790365180,p eC1 10058869876,p eC2 7981315199,p eC3 88206075,m eLm 2605059600,m eNhw 29741097100,m eWa0 34082863100,m eYa0 3039236200,p eUf3 3137912700,m eTd3 531031380,m eTd0 115056799,m eQs 1736706400,p eQm 217088300,p eUo3 115056799,p eUo0 115056799,m eTdY 338402350,m eUoY 115056799,p eAc 115056799,p ePy1 868353200,m eTdH 2822147900,p uC2q 868353200,p uTo1 3690501100,p uTo3 868353200,p uTfq 2822147900,p uFo1 1302529800,p uFo3 434176600,p uLp1 434176600,p uCr5 434176600,p uC02 2822147900,p uPw4 868353200,p uPy6 868353200,p uPy9 868353200,p uU04 868353200,p uLo1 217088300,p uLo2 217088300,p uMpd 1302529800]
private lemma ok_3_10_0_2_13 : checkC0Child 3 10 0 2 3 5 t_3_10_0_2_13 = true := by decide +kernel
private def t_3_10_0_2 : CertTree := CertTree.c0 [t_3_10_0_2_0,t_3_10_0_2_1,t_3_10_0_2_2,t_3_10_0_2_3,t_3_10_0_2_4,t_3_10_0_2_5,t_3_10_0_2_6,t_3_10_0_2_7,t_3_10_0_2_8,t_3_10_0_2_9,t_3_10_0_2_10,t_3_10_0_2_11,t_3_10_0_2_12,t_3_10_0_2_13]
private lemma ok_3_10_0_2 : checkBucket 3 10 0 2 t_3_10_0_2 = true := checkBucket_c0_14 3 10 0 2 t_3_10_0_2_0 t_3_10_0_2_1 t_3_10_0_2_2 t_3_10_0_2_3 t_3_10_0_2_4 t_3_10_0_2_5 t_3_10_0_2_6 t_3_10_0_2_7 t_3_10_0_2_8 t_3_10_0_2_9 t_3_10_0_2_10 t_3_10_0_2_11 t_3_10_0_2_12 t_3_10_0_2_13 ok_3_10_0_2_0 ok_3_10_0_2_1 ok_3_10_0_2_2 ok_3_10_0_2_3 ok_3_10_0_2_4 ok_3_10_0_2_5 ok_3_10_0_2_6 ok_3_10_0_2_7 ok_3_10_0_2_8 ok_3_10_0_2_9 ok_3_10_0_2_10 ok_3_10_0_2_11 ok_3_10_0_2_12 ok_3_10_0_2_13
private def t_3_10_0_3 : CertTree := lf [p eC1 31584,p eC2 9474,m eC4 2016,m eNhw 137215,p eWaU 1176,p eUf3 8308,m eTd3 188,p eTd0 956,m eQ0 1144,m eQs 7896,m eQm 896,p eUo3 412,m eUo0 4072,p eTdY 5228,m eUoY 2260,m eAc 659,p ePy1 588,p uC2q 7896,p uFo3 3192,p uLp1 14596,p uLp2 2342,p uLp3 1670,p uLp4 672,p uLp6 10619,p uEp 7623,p uCr5 7896,p uPw3 588,p uPw4 588,p uPy3 588,p uPy6 588,p uU13 1652,p uRu4 2632,p uLo1 7987,p uL0 7987,p uMpd 8743,p uMru 224]
private lemma ok_3_10_0_3 : checkBucket 3 10 0 3 t_3_10_0_3 = true := by decide +kernel
private def t_3_10_1_0 : CertTree := lf [m eC3 3,p uK6 1]
private lemma ok_3_10_1_0 : checkBucket 3 10 1 0 t_3_10_1_0 = true := by decide +kernel
private def t_3_10_1_1_0 : CertTree := lf [m eNy 1,p eYa0 1]
private lemma ok_3_10_1_1_0 : checkC0Child 3 10 1 1 0 0 t_3_10_1_1_0 = true := by decide +kernel
private def t_3_10_1_1_1 : CertTree := lf [m eNhw 1,p eWa0 1]
private lemma ok_3_10_1_1_1 : checkC0Child 3 10 1 1 0 2 t_3_10_1_1_1 = true := by decide +kernel
private def t_3_10_1_1_2 : CertTree := lf [m eC3 3,p eNhw 2,p ePy1 2,m eTdH 2,p uTo1 2,p uTfq 2,p uK6 1,p uPw1 2,p uPw2 2,p uPw3 2,p uPw4 2]
private lemma ok_3_10_1_1_2 : checkC0Child 3 10 1 1 0 4 t_3_10_1_1_2 = true := by decide +kernel
private def t_3_10_1_1_3 : CertTree := lf [p eC1 10,m eC3 292,m eC4 112,m eC5 180,p eLm 24,m eNy 84,m eNhw 150,m eYa0 8,p eUf3 26,m eTd3 22,m eTd0 24,p eQ0 23,p eQ3 25,m eQs 27,p eQm 44,p eUo3 18,p eUo0 20,p eTdY 13,m eUoY 23,p eAc 24,p eRed 5,p ePy1 4,p uC2q 20,p uTo1 34,p uCo2 34,p uCrL 34,p uR31 56,p uR01 22,p uWy1 22,p uFo1 4,p uLp3 5,p uLp4 7,p uCy 62,p uFp0 108,p uCr4 36,p uC03 46,p uPw4 4,p uPy6 4,p uPy9 4,p uU04 1,p uU13 4,p uLo1 12,p uL0 12,p uHiy 4]
private lemma ok_3_10_1_1_3 : checkC0Child 3 10 1 1 0 6 t_3_10_1_1_3 = true := by decide +kernel
private def t_3_10_1_1_4 : CertTree := lf [m eNhw 1,m eTdH 1,p uTo1 1,p uTfq 1]
private lemma ok_3_10_1_1_4 : checkC0Child 3 10 1 1 1 1 t_3_10_1_1_4 = true := by decide +kernel
private def t_3_10_1_1_5 : CertTree := lf [m eC3 3,p eNhw 2,p ePy1 2,m eTdH 2,p uTo1 2,p uTfq 2,p uK6 1,p uPw1 2,p uPw2 2,p uPw3 2,p uPw4 2]
private lemma ok_3_10_1_1_5 : checkC0Child 3 10 1 1 1 3 t_3_10_1_1_5 = true := by decide +kernel
private def t_3_10_1_1_6 : CertTree := wS [lf [m eC0 16380,p eC1 8818,p eC2 13456,m eC3 16380,m eC4 9122,p eC5 946,m eLm 16380,m eNy 16380,m eNhw 16380,p eWa0 16380,m eYa0 11180,p eUf3 14018,m eTd3 16380,m eTd0 14018,p eQ0 5980,p eQ3 11180,m eQs 11180,p eQm 16380,p eUo3 14018,p eUo0 16380,p eTdY 2838,m eUoY 8428,p eAc 14018,p eRed 390,p eFy 16380,p ePy1 16380,m eTdH 6304,p eW0 16380,p eW1 16380,p eW51 16380,p uC2q 5590,p uTo1 16380,p uCo2 10076,p uTfc 6304,p uTfq 16380,p uCrL 10076,p uEn1 11960,p uR31 11570,p uR01 11960,p uR03 12828,p uLp3 390,p uLp4 5590,p uK6 2648,p uCy 12126,p uFp0 16380,p uCr4 6694,p uPw4 15434,p uWtd 2362,p uNy1 16380,p wRc0 1494,p wTf1 16380,p wPc1 16380,p wPc0 16380,p wPc2 16380,p wCr6 14018,p wYra 14322,p wC2 473],lf [m eC0 4536,p eC1 3402,p eC2 3048,m eC3 4536,p eC4 710,m eC5 234,m eLm 3780,m eNy 4536,m eNhw 4536,p eWa0 4536,m eYa0 2268,p eUf3 2764,m eTd3 4536,m eTd0 2764,p eQ0 2268,p eQ3 2268,m eQs 2268,p eQm 4536,p eUo3 2764,p eUo0 2764,p eTdY 496,m eUoY 1630,p eAc 2764,p eFy 4536,p ePy1 4536,m eTdH 2706,p eW0 4536,p eW1 4536,m eW51 4536,p uC2q 1134,p uTo1 4536,p uCo2 1830,p uTfc 4536,p uCfC 2706,p uTfn 2706,p uCrL 1830,p uEn1 1440,p uR31 2574,p uR01 1440,p uR03 390,p uLp4 1134,p uK6 1682,p uCy 2952,p uFp0 4536,p uCr4 1878,p uPw1 1890,p uWtd 1772,p uNy1 4536,p wRc0 744,p wTf1 4536,p wPc0 4536,p wPc2 4536,p wPc6 4536,p wCr1 2268,p wCa1 2268,p wYra 1134,p wC2 189],lf [m eW1 1,p uTfq 1,p wTf1 1],lf [m eC0 40273584,p eC1 9293904,p eC2 655,m eC3 192846846,m eC4 227700648,m eNy 327610116,m eNhw 858911628,p eWa0 4646952,m eYa0 25558236,p eUf3 99393140,m eTd3 97069664,m eTd0 97069664,p eQ0 42984306,p eQ3 66219066,m eQs 68542542,p eUo3 97069664,p eUo0 99393140,p eTdY 30850875,m eUoY 56409300,p eAc 99393140,p eRed 44533290,m eTdH 58086900,m eW0 79772676,p uC2q 25558236,p uCo3 58086900,p uTfq 58086900,p uR31 109203372,p uR32 58086900,p uLp3 42984306,p uLp4 45307782,p uCy 85968612,p uFp0 178907652,p uCr4 111526848,p uC01 2323476,p uU04 774492,p uRu4 774492,p wRc0 167290272,p wCr0 2323476,p wYr 81321660,p wYra 85968612]]
private lemma ok_3_10_1_1_6 : checkC0Child 3 10 1 1 1 5 t_3_10_1_1_6 = true := by decide +kernel
private def t_3_10_1_1_7 : CertTree := lf [m eNhw 1,m eTdH 1,p uTo1 1,p uTfq 1]
private lemma ok_3_10_1_1_7 : checkC0Child 3 10 1 1 2 0 t_3_10_1_1_7 = true := by decide +kernel
private def t_3_10_1_1_8 : CertTree := lf [m eC3 3,p eNhw 2,p ePy1 2,m eTdH 2,p uTo1 2,p uTfq 2,p uK6 1,p uPw1 2,p uPw2 2,p uPw3 2,p uPw4 2]
private lemma ok_3_10_1_1_8 : checkC0Child 3 10 1 1 2 2 t_3_10_1_1_8 = true := by decide +kernel
private def t_3_10_1_1_9 : CertTree := wS [lf [m eC3 3,p ePy1 2,p uTfq 4,p uK6 1,p uPw4 2,p wTf1 4,p wPc1 2,p wPc0 2,p wPc2 2],lf [p eC1 990,m eLm 9855,m eNy 14826,p eWa0 990,m eYa0 2964,p eUf3 4784,m eTd3 4445,m eTd0 2651,p eQ0 1170,p eQ3 2964,m eQs 2964,p eQm 2679,p eUo3 4784,p eUo0 6578,p eTdY 1481,m eUoY 2312,p eAc 4445,p eRed 156,m eW51 96858,p uC2q 1482,p uTfc 37062,p uTfn 5436,p uR31 1482,p uR32 5436,p uR01 6918,p uLp1 6606,p uLp2 2964,p uLp4 1794,p uK6 10872,p uCy 4266,p uU13 1977,p uMru 339,p wTf1 42498,p wCr1 990,p wYr 492,p wYra 6426],lf [m eW1 1,p uTfq 1,p wTf1 1],lf [m eC0 258300,p eC1 2409075,p eC2 9388620,m eC4 16060500,p eLm 1606050,m eNy 19272600,p eYa0 11242350,p eUf3 8387150,m eTd3 7585200,m eTd0 5976000,p eQ0 4818150,p eQ3 5621175,m eQs 6424200,p eQm 9636300,p eUo3 6781100,p eUo0 7585200,p eTdY 1156356,m eUoY 7585200,p eAc 7585200,p ePy1 803025,m eTdH 12045375,m eW0 105999300,p uC2q 6424200,p uCo3 12045375,p uTfq 12045375,p uR31 4818150,p uR32 12045375,p uR01 12848400,p uR05 3212100,p uFo1 803025,p uLp1 12848400,p uLp4 803025,p uCr4 5621175,p uPw3 803025,p uU04 1606050,p wPc1 803025,p wPc6 803025,p wCa0 803025,p wYra 16863525,p wW0c 803025]]
private lemma ok_3_10_1_1_9 : checkC0Child 3 10 1 1 2 4 t_3_10_1_1_9 = true := by decide +kernel
private def t_3_10_1_1_10 : CertTree := wS [lf [p eC1 3,p eC2 1,m eLm 6,m eNy 9,m eNhw 16,p eWa0 3,m eYa0 3,p eUf3 3,m eTd3 3,m eTd0 2,p eQ3 2,m eQs 2,p eUo3 3,p eUo0 4,p eTdY 1,m eUoY 2,p eAc 3,p eRed 1,p ePy1 11,p eW51 1,p uC2q 1,p uTfq 19,p uR31 3,p uR01 3,p uLp1 1,p uLp2 2,p uLp4 1,p uK6 3,p uCy 2,p uFp0 1,p uPw3 11,p uPw4 11,p wTf1 19,p wPc1 11,p wPc0 11,p wCr6 3,p wYra 3],lf [p eC1 54,p eC2 156,m eLm 207,m eNy 324,m eNhw 675,p eWa0 54,m eYa0 108,p eUf3 80,m eTd3 77,m eTd0 47,p eQ0 42,p eQ3 72,m eQs 72,p eQm 87,p eUo3 80,p eUo0 110,p eTdY 5,m eUoY 44,p eAc 77,p eRed 6,m eW51 783,p uC2q 36,p uTfc 594,p uTfn 54,p uR31 54,p uR32 54,p uR01 108,p uLp1 96,p uLp2 72,p uLp4 30,p uK6 162,p uCy 66,p uFp0 54,p uU13 27,p uMru 3,p wTf1 648,p wCr1 54,p wYra 108],lf [m eW1 1,p uTfq 1,p wTf1 1],lf [p eC2 81,m eLm 108,m eNy 288,m eNhw 480,m eYa0 96,p eUf3 54,m eTd3 48,m eTd0 34,m eQ0 14,p eQ3 48,m eQs 48,p eUo3 54,p eUo0 68,m eUoY 6,p eAc 37,p eRed 31,m eW0 48,p uC2q 48,p uR31 96,p uR01 96,p uLp1 34,p uLp2 47,p uLp4 14,p uCy 62,p uCr4 1,p uMpd 11,p uMru 6,p wYr 48,p wYra 48]]
private lemma ok_3_10_1_1_10 : checkC0Child 3 10 1 1 2 6 t_3_10_1_1_10 = true := by decide +kernel
private def t_3_10_1_1_11 : CertTree := lf [p eC0 3,m eC2 3,m eWa0 6,p eUf3 1,m eTd3 1,m eTd0 1,p eUo3 1,p eUo0 1,p eTdY 1,m eUoY 1,p eAc 1,p ePy1 6,m eTdH 12,p uTo1 12,p uTfq 12,p uK6 3,p uPw1 6,p uPw2 6,p uPw3 6,p uPw4 6]
private lemma ok_3_10_1_1_11 : checkC0Child 3 10 1 1 3 1 t_3_10_1_1_11 = true := by decide +kernel
private def t_3_10_1_1_12 : CertTree := lf [p eC0 1,m eNhw 1,m eWa0 1,m eTdH 1,p uTo1 1,p uTfq 1]
private lemma ok_3_10_1_1_12 : checkC0Child 3 10 1 1 3 3 t_3_10_1_1_12 = true := by decide +kernel
private def t_3_10_1_1_13 : CertTree := lf [p eC0 1,m eNhw 1,m eWa0 1,m eTdH 1,p uTo1 1,p uTfq 1]
private lemma ok_3_10_1_1_13 : checkC0Child 3 10 1 1 3 5 t_3_10_1_1_13 = true := by decide +kernel
private def t_3_10_1_1 : CertTree := CertTree.c0 [t_3_10_1_1_0,t_3_10_1_1_1,t_3_10_1_1_2,t_3_10_1_1_3,t_3_10_1_1_4,t_3_10_1_1_5,t_3_10_1_1_6,t_3_10_1_1_7,t_3_10_1_1_8,t_3_10_1_1_9,t_3_10_1_1_10,t_3_10_1_1_11,t_3_10_1_1_12,t_3_10_1_1_13]
private lemma ok_3_10_1_1 : checkBucket 3 10 1 1 t_3_10_1_1 = true := checkBucket_c0_14 3 10 1 1 t_3_10_1_1_0 t_3_10_1_1_1 t_3_10_1_1_2 t_3_10_1_1_3 t_3_10_1_1_4 t_3_10_1_1_5 t_3_10_1_1_6 t_3_10_1_1_7 t_3_10_1_1_8 t_3_10_1_1_9 t_3_10_1_1_10 t_3_10_1_1_11 t_3_10_1_1_12 t_3_10_1_1_13 ok_3_10_1_1_0 ok_3_10_1_1_1 ok_3_10_1_1_2 ok_3_10_1_1_3 ok_3_10_1_1_4 ok_3_10_1_1_5 ok_3_10_1_1_6 ok_3_10_1_1_7 ok_3_10_1_1_8 ok_3_10_1_1_9 ok_3_10_1_1_10 ok_3_10_1_1_11 ok_3_10_1_1_12 ok_3_10_1_1_13
private def t_3_10_1_2 : CertTree := CertTree.c0 [lf [m eNhw 1,p eWa0 1],lf [m eNhw 1,p eWa0 1],lf [p eC1 168,p eC2 12,m eC4 72,m eC5 24,m eLm 126,m eNy 648,m eNhw 591,p eWa0 297,m eYa0 60,p eUf3 124,m eTd3 34,m eTd0 58,m eQ0 24,p eQ3 156,m eQs 180,p eQm 18,p eUo3 76,p eUo0 100,p eTdY 22,m eUoY 64,p eAc 82,p eRed 60,p ePy1 297,p uC2q 180,p uWto 24,p uCrL 24,p uR33 24,p uR34 24,p uLp4 24,p uK6 63,p uCy 48,p uCr4 48,p uC03 204,p uPw1 297,p uPw2 297,p uPw3 297,p uPw4 297,p uU13 45,p uRu4 15,p uLo1 132,p uNy1 12,p uL0 132,p uMru 42],lf [p eC1 1878,p eC2 840,m eC4 394,m eLm 300,m eNy 7478,m eNhw 11072,m eYa0 890,p eUf3 652,m eTd0 108,m eQ0 122,p eQ3 788,m eQs 1076,p eQm 136,p eUo3 122,p eUo0 54,p eTdY 230,p eUoY 122,p eRed 716,p uC2q 1034,p uTo3 176,p uCo3 176,p uR32 176,p uR33 242,p uR34 418,p uFo3 516,p uLp2 164,p uLp3 122,p uCy 244,p uCr5 46,p uC03 2444,p uU13 313,p uRu4 61,p uLo1 1694,p uNy1 944,p uL0 1694,p uMpd 604,p uMru 122],lf [m eNhw 1,p eWa0 1],lf [p eC1 4617,p eC2 5259,m eC4 6318,m eLm 8286,m eNy 66096,m eNhw 55242,m eYa0 5184,p eUf3 9527,m eTd3 4455,m eTd0 3282,m eQ0 1902,p eQ3 9477,m eQs 11664,p eQm 1696,p eUo3 293,p eUo0 6326,m eUoY 2156,p eAc 3431,p eRed 9699,p ePy1 8424,m eTdH 4050,p uC2q 11664,p uTo1 4050,p uTfq 4050,p uFo1 6318,p uFo4 648,p uFo5 810,p uLp1 1662,p uLp2 3645,p uLp4 3603,p uK6 972,p uCy 930,p uC03 11988,p uPw1 6966,p uPw2 6966,p uPw3 5508,p uPw4 8424,p uPy4 1458,p uPy5 1458,p uPy6 1458,p uPy9 1458,p uU13 1458,p uRu4 1458,p uLo1 13608,p uNy1 12636,p uL0 13608,p uMpd 1753,p uMru 2156],lf [p eC1 42,p eC2 342,m eC4 199,m eC5 18,m eLm 65,m eNy 1008,m eNhw 960,m eYa0 96,p eUf3 106,m eTd3 90,m eTd0 70,p eQ0 24,p eQ3 180,m eQs 264,p eQm 48,p eUo0 40,m eTdY 2,m eUoY 46,p eAc 46,p eRed 120,p ePy1 48,m eTdH 96,p uC2q 216,p uTo1 126,p uTo3 30,p uTfq 96,p uFo1 90,p uLp1 48,p uLp2 108,p uLp3 24,p uLp4 84,p uC03 162,p uC06 30,p uPw2 8,p uPw4 48,p uPy4 8,p uPy6 40,p uPy9 48,p uU13 36,p uRu4 12,p uLo1 192,p uNy1 192,p uL0 192,p uMpd 48],lf [p eC0 24,p eC1 32,p eC2 1,m eC4 204,m eC5 30,m eLm 70,m eNy 506,m eNhw 422,p eUf3 52,m eTd3 26,m eTd0 30,p eQ3 82,m eQs 100,p eQm 2,p eUo3 2,p eUo0 20,m eUoY 30,p eAc 30,p eRed 109,p ePy1 10,m eTdH 92,p uC2q 100,p uTo1 186,p uCo2 94,p uTfq 92,p uCrL 94,p uR31 94,p uFo1 34,p uLp1 50,p uLp2 38,p uLp3 10,p uLp4 102,p uC02 15,p uC05 178,p uPw4 10,p uPy6 10,p uPy9 10,p uU13 10,p uRu4 10,p uLo1 104,p uL0 104,p uMru 10],wS [lf [p eC2 439,m eLm 334,m eNy 1730,m eNhw 3805,p eWa0 260,p eYa0 168,p eUf3 312,m eTd3 232,m eTd0 92,p eQ3 106,m eQs 232,p eQm 25,p eUo0 162,m eUoY 80,p eAc 121,p eRed 41,p ePy1 26,p eW0 759,p eW51 941,p uC2q 126,p uTo1 174,p uTo3 174,p uTfq 299,p uR33 312,p uR01 82,p uR02 230,p uLp4 162,p uCy 82,p uCr4 80,p uPw4 26,p uU04 116,p uMpd 111,p uMru 80,p wTf1 299,p wPc1 26,p wPc0 26,p wLin 82,p wCr6 784,p wCa2 26,p wYra 312],lf [p eC1 5154,p eC2 9660,m eLm 9012,m eNy 45900,m eNhw 75636,p eUf3 8942,m eTd3 6120,m eTd0 2538,p eQ0 2538,p eQ3 6120,m eQs 6120,p eQm 6544,p eUo3 2744,p eUo0 5018,m eUoY 2822,p eAc 3920,p eRed 1098,p ePy1 8814,p eW0 2694,m eW1 5832,p uC2q 3060,p uTo1 4446,p uTo3 4446,p uTfq 4446,p uR31 288,p uR01 3609,p uR02 2877,p uLp2 366,p uLp4 2274,p uK6 288,p uCy 2196,p uPw3 3060,p uU04 3060,p uMpd 2200,p uMru 2822,p wTf1 4446,p wPc0 8814,p wPc6 8814,p wLin 5022,p wCr1 9180,p wCa1 8814,p wCa2 5754,p wYr 3060,p wYra 3426,p wW3c 6198],lf [p eC0 4,p eC1 2,p eC2 1269,p eC3 3,p eC4 2,m eC5 2524,m eLm 341,m eNy 3803,m eNhw 3560,m eYa0 847,p eUf3 1472,m eTd3 819,m eTd0 698,m eQ0 99,p eQ3 50,m eQs 847,p eQm 111,p eUo3 449,p eUo0 1395,m eUoY 647,p eAc 390,p ePy1 846,m eW1 8939,p uC2q 797,p uTfq 1330,p uLp4 248,p uK6 49,p uCy 49,p uCr4 248,p uPw2 846,p uMpd 458,p uMru 596,p wTf1 1330,p wPc1 424,p wPc6 424,p wCr2 1901,p wCa2 424,p wC2 141],lf [p eC2 1494,m eC4 18,m eLm 692,m eNy 3224,m eNhw 8052,m eWa0 128,m eYa0 100,p eUf3 738,m eTd3 358,m eTd0 100,p eQ3 946,m eQs 1084,p eQm 394,p eUo0 276,m eUoY 240,p eAc 258,p eRed 18,p ePy1 638,m eW1 176,p eW51 738,p uC2q 756,p uTfq 204,p uR31 136,p uR01 285,p uR02 589,p uLp1 534,p uLp2 376,p uLp4 276,p uK6 50,p uCy 36,p uU04 189,p uMpd 170,p uMru 240,p wTf1 204,p wPc1 638,p wPc6 638,p wCa0 638,p wCr2 100,p wCa2 638,p wYr 756,p wYra 118,p wW3c 738]],lf [p eC1 10,p eC2 84,m eC4 43,m eLm 23,m eNy 252,m eNhw 246,m eWa0 42,m eYa0 24,p eUf3 27,m eTd3 23,m eTd0 24,p eQ0 12,p eQ3 45,m eQs 66,p eQm 12,m eUoY 12,p eAc 12,p eRed 30,p ePy1 12,m eTdH 24,p uC2q 54,p uTo1 36,p uTo3 12,p uTfq 24,p uFo1 23,p uLp1 24,p uLp2 33,p uLp3 12,p uLp4 21,p uE2 24,p uPw2 2,p uPw4 12,p uPy4 2,p uPy6 10,p uPy9 12,p uU13 9,p uRu4 3,p uLo1 48,p uNy1 48,p uL0 48,p uMpd 12],lf [m eC0 13431,p eC1 5832,m eC2 3792,p eC3 14445,m eC4 14445,m eC5 1188,p eLm 11691,m eNy 14445,m eNhw 14445,m eWa0 6075,m eYa0 5319,p eUf3 7384,m eTd3 5836,m eTd0 6223,p eQ0 1377,p eQ3 1566,m eQs 2754,p eQm 459,p eUo3 5836,p eUo0 5116,p eTdY 4279,m eUoY 5656,p eAc 5656,p eRed 972,p eFy 14445,p ePy1 1026,m eTdH 1188,p uC2q 1377,p uTo1 1188,p uTfq 1188,p uLp1 2484,p uLp2 1350,p uLp3 1134,p uE2 1080,p uC02 351,p uPw1 459,p uPw2 459,p uPw4 1026,p uPy5 459,p uPy6 567,p uPy8 459,p uPy9 567,p uU13 405,p uLo1 2160,p uNy1 14445,p uL0 2160,p uMpd 567],lf [p eC0 37,p eC1 80,p eC2 39,m eC4 24,m eC5 66,m eLm 24,m eNy 336,m eNhw 385,m eWa0 115,m eYa0 24,p eUf3 44,m eTd3 20,m eTd0 24,p eQ3 12,m eQs 72,p eQm 3,p eUo0 2,m eUoY 8,p eAc 8,p eRed 57,p ePy1 16,m eTdH 43,p uC2q 72,p uTo1 61,p uTo3 18,p uTfq 43,p uFo1 28,p uLp1 78,p uLp2 18,p uLp3 6,p uLp4 12,p uC02 3,p uPw4 16,p uPy6 16,p uPy9 16,p uRu4 12,p uLo1 66,p uNy1 66,p uL0 66,p uMpd 16,p uMru 8],lf [p eC0 117766386500,p eC1 19532309800,p eC2 40245401724,m eC4 20419230000,m eC5 1811224200,m eLm 1306456800,m eNy 21734690400,m eNhw 130408142400,m eWa0 147916643000,m eYa0 12074828000,p eUf3 16301017800,m eTd3 10663263600,m eTd0 9659862400,p eQ0 4829931200,p eQ3 7244896800,m eQs 16904759200,p eQm 2414965600,p eUo3 3622448400,p eUo0 4226189800,m eUoY 7244896800,p eAc 7244896800,p eRed 905612100,p ePy1 7244896800,m eTdH 11471086600,p uC2q 9659862400,p uTo1 17508500600,p uTo3 6037414000,p uTfq 11471086600,p uFo1 7031811600,p uLp1 7848638200,p uLp2 6641155400,p uLp3 3622448400,p uLp4 3622448400,p uCr5 603741400,p uE2 603741400,p uC02 11176578600,p uPw1 2414965600,p uPw2 2414965600,p uPw4 7244896800,p uPy5 2414965600,p uPy6 7244896800,p uPy9 4829931200,p uU04 4226189800,p uLo1 1811224200,p uNy1 1811224200,p uL0 1811224200,p uMpd 4829931200],lf [p eC0 893784,p eC1 159668,p eC2 398724,m eC4 104810,m eLm 109270,m eNy 254220,m eNhw 1161384,m eWa0 1287156,m eYa0 115068,p eUf3 131124,m eTd3 81172,m eTd0 93660,p eQ0 69576,p eQ3 69576,m eQs 144504,p eQm 21408,p eUo3 16056,m eTdY 16056,m eUoY 53520,p eAc 53520,p eRed 18732,p ePy1 61548,m eTdH 112392,p uC2q 74928,p uTo1 168588,p uTo3 56196,p uTfq 112392,p uFo1 65116,p uLp1 112392,p uLp2 90984,p uLp3 53520,p uLp4 37464,p uE2 16056,p uC02 96336,p uPw1 21408,p uPw2 21408,p uPw4 61548,p uPy5 21408,p uPy6 61548,p uPy9 40140,p uU04 37464,p uLo1 37464,p uNy1 37464,p uL0 37464,p uMpd 40140]]
private lemma ok_3_10_1_2 : checkBucket 3 10 1 2 t_3_10_1_2 = true := by decide +kernel
private def t_3_10_1_3 : CertTree := lf [p eC0 4,p eC1 24,p eC2 9,m eNy 40,m eNhw 79,p eUf3 4,m eQs 12,m eUo0 4,p eTdY 4,m eAc 1,p eRed 1,p uC2q 12,p uFo3 4,p uLp1 12,p uLp2 2,p uLp3 2,p uEp 1,p uCr5 4,p uU13 4,p uLo1 6,p uNy1 2,p uL0 6,p uMpd 5]
private lemma ok_3_10_1_3 : checkBucket 3 10 1 3 t_3_10_1_3 = true := by decide +kernel
private def t_3_10_2_0 : CertTree := lf [m eC3 6,m eFy 3,p uK6 2,p uNy1 6]
private lemma ok_3_10_2_0 : checkBucket 3 10 2 0 t_3_10_2_0 = true := by decide +kernel
private def t_3_10_2_1 : CertTree := CertTree.c0 [lf [m eNy 1,p eYa0 1],lf [m eNhw 1,p eWa0 1],lf [p eC1 90396,p eC2 117048,m eLm 76776,m eNy 412128,m eNhw 214083,p eWa0 37665,m eYa0 35964,p eUf3 46712,m eTd3 11664,m eTd0 20148,m eQ0 4152,p eQ3 48600,m eQs 63180,p eQm 7900,p eUo3 25328,p eUo0 42116,m eUoY 25328,p eAc 28862,p eRed 48732,m eFy 59586,p ePy1 58077,p uC2q 51516,p uFo4 26244,p uLp1 1680,p uLp4 7068,p uK6 567,p uCy 7068,p uCr4 8748,p uC01 1458,p uC03 60264,p uPw1 27945,p uPw2 44469,p uPw3 33777,p uPw4 58077,p uPy1 5832,p uPy6 13608,p uPy8 15876,p uPy9 24300,p uP66 21546,p uU13 1944,p uRu4 9720,p uLo1 60264,p uWuf 3888,p uNy1 69012,p uL0 60264,p uHiy 8748,p uMpd 7102,p uMru 13664],lf [p eC1 320,p eC2 1545,m eC4 149,m eLm 505,m eNy 2031,m eNhw 1235,m eYa0 1341,p eUf3 351,m eTd3 251,m eTd0 231,p eQ0 55,p eQ3 321,m eQs 367,p eUo3 260,p eUo0 301,m eUoY 108,p eAc 237,p eRed 175,m eFy 571,p ePy1 127,p eTdH 11,p uC2q 268,p uTo1 89,p uCo2 100,p uCrL 100,p uR31 100,p uLp3 108,p uLp4 107,p uCy 259,p uFp0 375,p uCr4 154,p uC03 444,p uPw4 127,p uPy6 127,p uPy8 447,p uPy9 127,p uP66 351,p uU13 46,p uLo1 289,p uNy1 183,p uL0 289,p uHiy 46,p uMpd 60,p uMru 9],wS [lf [p eC1 1,m eNhw 1,p eWa0 1,p eYa0 1,p wCr6 1],lf [m eW51 1],lf [p eC1 3744,p eC2 4503,m eC5 954,m eLm 3156,m eNy 23400,m eNhw 29778,m eYa0 1080,p eUf3 2414,m eTd3 828,m eTd0 1206,p eQ0 1206,p eQ3 2736,m eQs 3960,p eQm 2836,p eUo3 902,p eUo0 2366,m eUoY 578,p eAc 995,p eRed 2829,m eFy 3969,p uC2q 1980,p uTo1 762,p uTo3 474,p uCo2 288,p uTfq 1104,p uCrL 288,p uR31 4428,p uR01 5040,p uFo1 72,p uLp1 390,p uLp4 510,p uCy 834,p uP55 1644,p uP66 1644,p uU04 468,p uRu4 252,p uLo1 3816,p uNy1 3816,p uMpd 985,p uMru 578,p wTf1 1104,p wCr2 972,p wYr 1080,p wYra 3960,p wW3c 900],lf [m eW0 1]],lf [p eC1 65934,p eC2 98007,m eLm 61572,m eNy 306180,m eNhw 134595,m eYa0 27648,p eUf3 46384,m eTd3 18252,m eTd0 15114,m eQ0 3138,p eQ3 41472,m eQs 57672,p eQm 7976,p eUo3 20950,p eUo0 30730,m eUoY 18736,p eAc 23410,p eRed 34617,m eFy 44418,p ePy1 40176,p uC2q 48276,p uTo1 11178,p uCo2 11178,p uCrL 11178,p uR31 15876,p uR01 4698,p uWy1 4698,p uFo1 6642,p uFo4 19008,p uFo5 2214,p uLp1 17436,p uLp3 1782,p uLp4 4920,p uCy 4920,p uPw1 23922,p uPw2 28134,p uPw3 19656,p uPw4 40176,p uPy1 216,p uPy5 4482,p uPy6 12042,p uPy8 8478,p uPy9 16038,p uP66 16281,p uU13 81,p uRu4 9315,p uLo1 38961,p uNy1 51354,p uL0 20574,p uHiy 11907,p uMpd 4238,p uMru 9340],lf [p eC1 114210,p eC2 424470,m eLm 215280,m eNy 784170,m eNhw 283860,m eYa0 120078,p eUf3 93590,m eTd3 56150,m eTd0 56930,p eQ0 44250,p eQ3 130590,m eQs 152640,p eQm 55080,p eUo3 35990,p eUo0 74090,m eTdY 45208,m eUoY 26342,p eAc 48020,p eRed 78090,m eFy 126915,p ePy1 38880,p eTdH 43380,p uC2q 81090,p uTo1 15570,p uCo2 58950,p uCrL 58950,p uEn1 9360,p uR31 58950,p uR05 9360,p uFo1 20160,p uFo4 5832,p uFo5 9648,p uLp1 44340,p uLp3 34200,p uLp4 24060,p uCy 24060,p uFp0 58860,p uCr2 9360,p uPw4 38880,p uPy6 38880,p uPy8 36810,p uPy9 38880,p uP66 57285,p uU13 5130,p uRu4 13590,p uLo1 96480,p uNy1 115200,p uL0 43560,p uHiy 18720,p uMpd 26850],lf [m eNhw 2,p eYa0 3,m eFy 1,m eTdH 2,p uTo1 2,p uTfq 2,p uP55 1,p uP66 1],wS [lf [p eC0 4,p eC2 498,m eLm 1173,m eNy 7534,m eNhw 10154,p eWa0 928,p eUf3 664,m eTd3 619,m eTd0 228,p eQ3 495,m eQs 700,p eUo3 241,p eUo0 674,m eUoY 248,p eAc 461,p eRed 784,m eFy 1328,p eW0 990,p eW1 62,p eW51 1964,p uC2q 350,p uTo3 396,p uCo3 396,p uR31 1157,p uR32 396,p uR01 1553,p uLp4 433,p uK6 23,p uCy 426,p uCr4 30,p uPy8 156,p uP55 467,p uP66 545,p uU04 350,p uLo1 1142,p uWuf 284,p uNy1 1142,p uL0 7,p uMpd 239,p uMru 248,p wCr6 1727,p wYra 1553],lf [m eLm 528,m eNy 2307,m eWa0 15,m eYa0 12,p eUf3 237,m eTd3 150,m eTd0 16,p eQ0 16,p eQ3 96,m eQs 186,p eUo3 63,p eUo0 221,m eUoY 111,p eAc 166,p eRed 196,m eFy 439,m eW51 3852,p uC2q 105,p uTo1 78,p uTo3 78,p uR31 297,p uR33 186,p uR01 627,p uLp1 235,p uLp2 38,p uLp4 158,p uK6 15,p uCy 110,p uCr4 25,p uPy8 4,p uP66 2,p uU04 90,p uU13 93,p uLo1 282,p uWuf 60,p uNy1 764,p uMpd 20,p uMru 111,p wCr1 138,p wYra 627,p wW3c 144],lf [p eC0 4157650,p eC1 1630079040,p eC2 864427200,p eC3 2073575,p eC4 2866720,m eC5 302506610,m eLm 1370023200,m eNy 8930521600,m eWa0 659640800,m eYa0 811865600,p eUf3 575600025,m eTd3 101483200,m eTd0 405932800,p eQ3 405932800,m eQs 811865600,p eQm 50234184,p eUo3 220809600,p eUo0 575600025,m eUoY 118198080,p eAc 322014000,p eRed 1217798400,m eFy 1217798400,m eW1 10148320000,p uC2q 405932800,p uTo1 558157600,p uTo3 558157600,p uTfq 101483200,p uR31 1623731200,p uR01 1826697600,p uLp3 101483200,p uLp4 304449600,p uCy 405932800,p uPy7 405932800,p uP66 202966400,p uU04 101483200,p uRu4 101483200,p uLo1 1623731200,p uWuf 50741600,p uNy1 1623731200,p uMpd 490089600,p uMru 118198080,p wTf1 101483200,p wCr2 202966400,p wYr 608899200,p wYra 1217798400,p wW3c 202966400],lf [m eC4 4608,m eLm 24384,m eNy 112608,m eNhw 176544,m eWa0 8352,p eYa0 13536,p eUf3 11950,m eTd3 7026,m eTd0 4608,p eQ3 5874,m eQs 11058,p eQm 1760,p eUo3 5614,p eUo0 11488,m eUoY 6016,p eAc 8752,p eRed 12816,m eFy 26064,m eW0 9504,p uC2q 10656,p uTo3 7776,p uCo3 7776,p uWto 1152,p uR31 22464,p uR32 6624,p uR01 34272,p uFo1 2304,p uLp1 8640,p uLp2 213,p uLp4 5874,p uK6 2304,p uCy 5472,p uCr4 2493,p uPy8 6912,p uP66 3456,p uU04 4032,p uU13 1152,p uLo1 20160,p uNy1 39744,p uMpd 2306,p uMru 4636,p wYra 34272,p wW3c 4032]],lf [p eC1 17766,p eC2 47292,m eLm 26748,m eNy 97146,m eNhw 37800,m eWa0 4536,m eYa0 14742,p eUf3 12478,m eTd3 7942,m eTd0 7090,p eQ0 4134,p eQ3 13302,m eQs 19728,p eUo3 5674,p eUo0 8794,m eTdY 4604,m eUoY 2722,p eAc 7234,p eRed 11316,m eFy 16419,p ePy1 5292,p eTdH 3024,p uC2q 12474,p uTo1 5670,p uTo3 2268,p uCo2 6426,p uCrL 6426,p uR31 6426,p uFo1 2268,p uFo4 1512,p uFo5 2268,p uLp1 5952,p uLp3 5220,p uLp4 3804,p uCy 4488,p uFp0 5292,p uPw4 5292,p uPy6 5292,p uPy8 4158,p uPy9 5292,p uP66 7371,p uRu4 2268,p uLo1 11340,p uNy1 13608,p uL0 4536,p uHiy 2268,p uMpd 2976],lf [p eC1 810,p eC2 6198,m eLm 2988,m eNy 9234,m eNhw 2754,m eWa0 162,m eYa0 2646,p eUf3 1108,m eTd3 784,m eTd0 652,p eQ0 516,p eQ3 1458,m eQs 1620,p eQm 252,p eUo3 460,p eUo0 1078,m eTdY 566,m eUoY 244,p eAc 688,p eRed 714,m eFy 1767,p ePy1 486,p eTdH 648,p uC2q 810,p uTo1 162,p uCo2 810,p uCrL 810,p uR31 810,p uFo1 324,p uFo4 108,p uFo5 216,p uLp1 516,p uLp3 486,p uLp4 456,p uCy 456,p uFp0 810,p uPw4 486,p uPy6 486,p uPy8 810,p uPy9 486,p uP66 891,p uU13 162,p uLo1 1134,p uNy1 1296,p uL0 486,p uHiy 162,p uMpd 258],lf [p eC1 3240,p eC2 1077,m eC5 2430,m eLm 2982,m eNy 13122,m eNhw 6156,m eWa0 1458,m eYa0 1134,p eUf3 2284,m eTd3 1134,m eTd0 642,m eQ0 330,p eQ3 324,m eQs 2430,p eQm 290,p eUo3 826,p eUo0 994,m eUoY 664,p eAc 910,p eRed 1785,m eFy 2514,p ePy1 3402,m eTdH 162,p uC2q 2430,p uTo1 1134,p uTo3 972,p uTfq 162,p uFo1 810,p uLp1 2262,p uLp3 162,p uLp4 330,p uCy 492,p uC02 81,p uPw1 2268,p uPw2 2430,p uPw3 2268,p uPw4 3402,p uPy6 972,p uPy8 162,p uPy9 1134,p uP66 1053,p uU04 324,p uRu4 162,p uLo1 2430,p uNy1 2430,p uL0 2430,p uMpd 386,p uMru 502],lf [p eC0 456,p eC1 840,p eC2 2028,m eC5 108,m eLm 1092,m eNy 5076,m eNhw 2538,m eWa0 1212,m eYa0 780,p eUf3 668,m eTd3 428,m eTd0 428,p eQ0 180,p eQ3 684,m eQs 924,p eUo3 308,p eUo0 380,m eTdY 232,m eUoY 68,p eAc 344,p eRed 600,m eFy 825,p ePy1 444,m eTdH 210,p uC2q 624,p uTo1 618,p uTo3 168,p uCo2 240,p uTfq 210,p uCrL 240,p uR31 240,p uFo1 120,p uFo5 186,p uLp1 408,p uLp3 276,p uLp4 156,p uCy 180,p uPw1 150,p uPw2 198,p uPw4 444,p uPy5 150,p uPy6 246,p uPy8 198,p uPy9 294,p uP66 345,p uRu4 120,p uLo1 660,p uNy1 780,p uL0 288,p uHiy 120,p uMpd 204],lf [p eC0 20830044,p eC1 15532928,p eC2 174008532,m eC5 32141196,m eLm 68464332,m eNy 401466240,m eNhw 194997888,m eWa0 117452772,m eYa0 55440576,p eUf3 43279760,m eTd3 34676910,m eTd0 32526200,p eQ0 23179896,p eQ3 53648316,m eQs 59264064,p eQm 26405964,p eUo3 18785540,p eUo0 18188120,m eTdY 16462240,m eUoY 13169792,p eAc 18486830,p eRed 34889328,m eFy 60190065,p ePy1 33336036,m eTdH 25629318,p uC2q 29632032,p uTo1 64222650,p uTo3 20790216,p uCo2 17803116,p uTfq 25629318,p uCrL 17803116,p uR31 17803116,p uFo1 6452136,p uFo5 2210454,p uLp1 31543776,p uLp3 17803116,p uLp4 6213168,p uCy 6213168,p uPw1 9737946,p uPw2 17743374,p uPw4 33336036,p uPy5 9737946,p uPy6 15592662,p uPy8 17743374,p uPy9 23598090,p uP66 24464349,p uU13 2568906,p uRu4 6452136,p uLo1 51497604,p uNy1 65238264,p uL0 19953828,p uHiy 13740660,p uMpd 20491506]]
private lemma ok_3_10_2_1 : checkBucket 3 10 2 1 t_3_10_2_1 = true := by decide +kernel
private def t_3_10_2_2 : CertTree := lf [p eC0 23070,p eC1 30267,p eC2 31332,m eC4 6822,m eNy 49140,m eNhw 55944,p eUf3 1620,m eTd0 1526,p eQ3 5805,m eQs 31212,p eQm 2016,p eUo0 1778,p eTdY 770,m eUoY 1778,p eAc 1778,p eRed 3186,m eFy 1512,p ePy1 2268,p uC2q 31212,p uWto 756,p uCrL 756,p uLp1 1512,p uLp2 2781,p uLp4 2781,p uPw4 2268,p uPy6 2268,p uPy9 2268,p uP66 1512,p uU13 5211,p uRu4 1593,p uLo1 756,p uWtd 252,p uL0 756,p uMpd 2556,p uMru 252]
private lemma ok_3_10_2_2 : checkBucket 3 10 2 2 t_3_10_2_2 = true := by decide +kernel
private def t_3_10_2_3 : CertTree := lf [p eC0 159,p eC1 244,p eC2 309,p eC3 4,m eC4 4,m eLm 21,m eNy 750,m eNhw 860,p eWaU 5,p eUf3 24,m eTd3 5,p eQ3 19,m eQs 280,p eTdY 1,m eUoY 7,p eAc 4,p eRed 52,p ePy1 8,p uC2q 280,p uWto 7,p uCrL 7,p uFo3 13,p uLp1 28,p uLp2 8,p uLp3 6,p uK6 2,p uC01 1,p uPw4 8,p uPy6 8,p uPy9 8,p uU13 53,p uRu4 26,p uLo1 8,p uL0 8,p uMpd 49,p uMru 19]
private lemma ok_3_10_2_3 : checkBucket 3 10 2 3 t_3_10_2_3 = true := by decide +kernel
private def t_3_10_3_0 : CertTree := lf [p eC1 46899,p eC2 13377,m eC4 2412,m eLm 18144,m eNy 169020,p eWaU 4968,m eYaU 7796,p eUf3 17876,m eTd3 7040,m eTd0 11528,p eQ0 3372,p eQ3 7884,m eQs 19476,p eUo3 7040,p eUo0 15800,m eUoY 900,p eAc 11420,p eRed 23955,m eFy 22740,p uC2q 19476,p uFo4 844,p uFo5 7796,p uLp1 2076,p uLp3 3312,p uLp4 7104,p uCy 5448,p uCr2 4968,p uC01 828,p uPy6 3180,p uPy8 2208,p uP66 4284,p uU04 729,p uRu4 4968,p uLo1 27027,p uWuf 933,p uNy1 31464,p uHiy 4437,p uMpd 7212]
private lemma ok_3_10_3_0 : checkBucket 3 10 3 0 t_3_10_3_0 = true := by decide +kernel
private def t_3_10_3_1 : CertTree := lf [p eC0 1025,p eC1 1781,p eC2 1740,m eC4 396,m eLm 64,m eNy 4289,m eNhw 2975,p eWaU 18,p eUf3 238,m eTd0 139,p eQ3 394,m eQs 1463,p eQm 164,m eUo3 2,p eUo0 132,m eUoY 114,p eAc 114,p eRed 319,m eFy 139,p uC2q 1463,p uTo1 38,p uTo3 7,p uCo2 31,p uCrL 31,p uR31 31,p uFo1 2,p uLp2 98,p uLp4 116,p uFp0 114,p uCr2 101,p uC06 6,p uU13 277,p uRu4 149,p uLo1 160,p uNy1 278,p uL0 24,p uHiy 118,p uMpd 241]
private lemma ok_3_10_3_1 : checkBucket 3 10 3 1 t_3_10_3_1 = true := by decide +kernel
private def t_3_10_3_2 : CertTree := lf [p eC0 1062880,p eC1 1134861,p eC2 1594320,p eC4 546,m eNy 3454360,m eNhw 3454360,m eTd3 73073,p eQ3 66430,m eQs 1328600,m eUo3 60060,p eRed 265720,p uC2q 1328600,p uLp2 66430,p uLp4 66430,p uU13 265720,p uRu4 132860,p uWuf 73073,p uMpd 265720]
private lemma ok_3_10_3_2 : checkBucket 3 10 3 2 t_3_10_3_2 = true := by decide +kernel
private def t_3_10_3_3 : CertTree := lf [p eC1 2,p eC2 4,m eNy 18,m eNhw 18,m eQs 2,p eRed 2,p uC2q 2,p uRu4 1,p uMpd 2]
private lemma ok_3_10_3_3 : checkBucket 3 10 3 3 t_3_10_3_3 = true := by decide +kernel
private def t_3_10_4_0 : CertTree := lf [p eC1 423,p eC2 33,m eLm 1134,m eNy 22320,p eUf3 775,m eTd3 775,m eTd0 1102,m eQ0 294,p eQ3 423,m eQs 1692,m eUo3 71,p eUo0 1384,p eTdY 352,m eUoY 352,p eAc 661,p eRed 3693,m eFy 2001,p uC2q 1368,p uTo1 234,p uTo3 234,p uLp1 102,p uLp4 1041,p uCy 618,p uCr2 288,p uCr4 135,p uRu4 846,p uLo1 3384,p uNy1 3384,p uMpd 1383]
private lemma ok_3_10_4_0 : checkBucket 3 10 4 0 t_3_10_4_0 = true := by decide +kernel
private def t_3_10_4_1 : CertTree := lf [p eC1 328302,p eC2 766042,m eNy 2983266,m eNhw 1793766,p eUf3 111020,m eTd3 76128,m eTd0 123708,p eQ3 152256,m eQs 585234,p eQm 117364,p eUo3 6344,p eUo0 158600,m eTdY 28548,m eUoY 6344,p eAc 6344,p eRed 323544,m eFy 76128,p uC2q 585234,p uEp 61854,p uU13 80886,p uRu4 130845,p uLo1 137982,p uNy1 152256,p uL0 123708,p uHiy 14274,p uMpd 226800,p uMru 34892]
private lemma ok_3_10_4_1 : checkBucket 3 10 4 1 t_3_10_4_1 = true := by decide +kernel
private def t_3_10_4_2 : CertTree := lf [p eC1 2,p eC2 4,m eNy 18,m eNhw 18,m eQs 2,p eRed 2,p uC2q 2,p uRu4 1,p uMpd 2]
private lemma ok_3_10_4_2 : checkBucket 3 10 4 2 t_3_10_4_2 = true := by decide +kernel
private def t_3_10_4_3 : CertTree := lf [p eC1 2,p eC2 4,m eNy 18,m eNhw 18,m eQs 2,p eRed 2,p uC2q 2,p uRu4 1,p uMpd 2]
private lemma ok_3_10_4_3 : checkBucket 3 10 4 3 t_3_10_4_3 = true := by decide +kernel
private def t_3_10_5_0 : CertTree := lf [p eC1 248,m eLm 6667,m eNy 96542,p eUf3 4220,m eTd3 781,m eQ0 211,p eQ3 4642,m eQs 8436,p eUo3 3650,p eUo0 4431,p eTdY 781,p eUoY 633,p eAc 1899,p eRed 8905,m eFy 4568,p uC2q 5306,p uLp4 781,p uCy 5064,p uU13 877,p uRu4 2464,p uY35 1169,p uLo1 3481,p uNy1 4072,p uHiy 591,p uMpd 3810,p uMru 4431]
private lemma ok_3_10_5_0 : checkBucket 3 10 5 0 t_3_10_5_0 = true := by decide +kernel
private def t_3_10_5_1 : CertTree := lf [p eC1 6,p eC2 12,m eNy 54,m eNhw 48,m eQs 6,p eRed 6,p uC2q 6,p uEp 2,p uRu4 3,p uMpd 6]
private lemma ok_3_10_5_1 : checkBucket 3 10 5 1 t_3_10_5_1 = true := by decide +kernel
private def t_3_10_5_2 : CertTree := lf [p eC1 2,p eC2 4,m eNy 18,m eNhw 18,m eQs 2,p eRed 2,p uC2q 2,p uRu4 1,p uMpd 2]
private lemma ok_3_10_5_2 : checkBucket 3 10 5 2 t_3_10_5_2 = true := by decide +kernel
private def t_3_10_5_3 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_3_10_5_3 : checkBucket 3 10 5 3 t_3_10_5_3 = true := by decide +kernel
private def t_3_10_6_0 : CertTree := lf [p eC0 63756396,p eC1 272026755,p eC3 421354206,p eC4 519947064,p eC5 904431528,m eNy 26011153350,m eWaU 440188749,p eYaU 440188749,p eUf3 494594100,p eQ3 440188749,m eQs 440188749,p eUo3 494594100,p eUo0 721620900,p eTdY 889270200,p eAc 440188749,p eRed 2173771600,m eFy 733647915,p uCy 1467295830,p uRu4 721620900,p uY35 440188749,p uMpd 2418619500,p uMru 440188749]
private lemma ok_3_10_6_0 : checkBucket 3 10 6 0 t_3_10_6_0 = true := by decide +kernel
private def t_3_10_6_1 : CertTree := lf [p eC2 1,p eC3 4,p eC4 6,m eNy 55,p eYaU 1,p eUf3 1,m eTd3 1,m eTd0 2,p eQ3 2,m eQs 2,p eUo3 1,p eUo0 3,p eTdY 2,p eUoY 1,p eRed 5,m eFy 2,p uCy 4,p uRu4 2,p uY35 1,p uMpd 5,p uMru 1]
private lemma ok_3_10_6_1 : checkBucket 3 10 6 1 t_3_10_6_1 = true := by decide +kernel
private def t_3_10_6_2 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_3_10_6_2 : checkBucket 3 10 6 2 t_3_10_6_2 = true := by decide +kernel
private def t_3_10_6_3 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_3_10_6_3 : checkBucket 3 10 6 3 t_3_10_6_3 = true := by decide +kernel
private def t_4_8_0_0 : CertTree := lf [m eC3 3,p uK6 1]
private lemma ok_4_8_0_0 : checkBucket 4 8 0 0 t_4_8_0_0 = true := by decide +kernel
private def t_4_8_0_1 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_4_8_0_1 : checkBucket 4 8 0 1 t_4_8_0_1 = true := by decide +kernel
private def t_4_8_0_2 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_4_8_0_2 : checkBucket 4 8 0 2 t_4_8_0_2 = true := by decide +kernel
private def t_4_8_0_3 : CertTree := lf [p eC1 4584,p eC2 7356,m eC4 7776,p eLm 8226,m eNhw 56517,p eUf3 1294,m eTd3 1294,m eTd0 4354,m eQ0 3300,p eQ3 2196,m eQs 8310,p eQm 126,m eUo3 236,p eUo0 310,p eTdY 3622,m eUoY 682,p eAc 496,p ePy1 492,p uC2q 6114,p uTo1 984,p uTo3 984,p uWto 3060,p uCrL 3060,p uFo3 2940,p uLp1 3060,p uLp2 2070,p uLp4 2070,p uLp6 6054,p uEp 4161,p uE2 363,p uPw3 492,p uPw4 492,p uPy3 492,p uPy6 492,p uU13 1404,p uRu4 1530,p uLo1 2994,p uL0 2994,p uMpd 3858]
private lemma ok_4_8_0_3 : checkBucket 4 8 0 3 t_4_8_0_3 = true := by decide +kernel
private def t_4_8_1_0 : CertTree := lf [m eC3 3,p uK6 1]
private lemma ok_4_8_1_0 : checkBucket 4 8 1 0 t_4_8_1_0 = true := by decide +kernel
private def t_4_8_1_1 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_4_8_1_1 : checkBucket 4 8 1 1 t_4_8_1_1 = true := by decide +kernel
private def t_4_8_1_2 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_4_8_1_2 : checkBucket 4 8 1 2 t_4_8_1_2 = true := by decide +kernel
private def t_4_8_1_3 : CertTree := lf [p eC0 335,p eC1 1710,p eC2 1490,m eC4 780,p eLm 1365,m eNy 3236,m eNhw 7711,p eUf3 195,m eTd3 195,m eTd0 585,m eQ0 385,m eQs 1905,p eTdY 525,m eUoY 10,p eAc 5,p ePy1 60,p uC2q 1905,p uTo1 10,p uTo3 10,p uWto 390,p uCrL 390,p uFo3 515,p uLp1 390,p uLp2 185,p uLp6 396,p uK6 60,p uEp 386,p uC01 1,p uPw4 60,p uPy6 60,p uPy9 60,p uU13 378,p uRu4 195,p uLo1 191,p uL0 191,p uMpd 580]
private lemma ok_4_8_1_3 : checkBucket 4 8 1 3 t_4_8_1_3 = true := by decide +kernel
private def t_4_8_2_0 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_4_8_2_0 : checkBucket 4 8 2 0 t_4_8_2_0 = true := by decide +kernel
private def t_4_8_2_1 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1,p uFp0 1]
private lemma ok_4_8_2_1 : checkBucket 4 8 2 1 t_4_8_2_1 = true := by decide +kernel
private def t_4_8_2_2 : CertTree := lf [p eC1 10884,p eC2 2280,m eC4 24282,p eLm 20442,m eNy 23832,m eNhw 25320,p eUf3 3428,m eTd3 3428,m eTd0 5372,p eQ3 2904,m eQs 14268,p eQm 744,p eUo3 2948,p eUo0 5108,p eTdY 5204,m eUoY 5108,p eAc 5108,p eRed 1392,m eFy 9801,p ePy1 1032,p uC2q 11364,p uTo1 264,p uTo3 264,p uFo3 96,p uLp1 864,p uLp2 2160,p uLp4 2160,p uC01 12,p uPw3 72,p uPw4 1032,p uPy3 72,p uPy6 1032,p uPy8 32,p uPy9 960,p uP55 28,p uP66 1076,p uU13 2532,p uRu4 480,p uLo1 864,p uNy1 17450,p uL0 864,p uMpd 1056]
private lemma ok_4_8_2_2 : checkBucket 4 8 2 2 t_4_8_2_2 = true := by decide +kernel
private def t_4_8_2_3 : CertTree := lf [p eC0 912,p eC1 3840,p eC2 3290,m eC4 1308,p eLm 1308,m eNy 6174,m eNhw 9768,p eUf3 132,m eTd3 132,m eTd0 744,m eQs 3972,p eTdY 602,m eUoY 282,p eAc 240,p eRed 52,m eFy 52,p ePy1 226,p uC2q 3972,p uWto 264,p uCrL 264,p uFo3 320,p uLp1 744,p uLp2 480,p uLp3 198,p uLp4 198,p uK6 72,p uPw4 226,p uPy6 226,p uPy9 226,p uP66 52,p uU13 847,p uRu4 113,p uMpd 588]
private lemma ok_4_8_2_3 : checkBucket 4 8 2 3 t_4_8_2_3 = true := by decide +kernel
private def t_4_8_3_0 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_4_8_3_0 : checkBucket 4 8 3 0 t_4_8_3_0 = true := by decide +kernel
private def t_4_8_3_1 : CertTree := lf [p eC1 1926,p eC2 624,m eC4 3408,p eLm 3114,m eNy 3717,m eNhw 3822,p eUf3 706,m eTd3 706,m eTd0 898,p eQ0 105,p eQ3 339,m eQs 2331,p eQm 357,p eUo3 580,p eUo0 772,p eTdY 772,m eUoY 772,p eAc 772,p eRed 210,m eFy 231,p ePy1 231,p uC2q 1932,p uTo1 126,p uTo3 126,p uFo1 36,p uLp4 192,p uFp0 2547,p uCr4 192,p uPw3 21,p uPw4 231,p uPy3 21,p uPy6 231,p uPy9 210,p uP66 231,p uU13 357,p uRu4 105,p uMpd 210]
private lemma ok_4_8_3_1 : checkBucket 4 8 3 1 t_4_8_3_1 = true := by decide +kernel
private def t_4_8_3_2 : CertTree := lf [p eC0 1814,p eC1 1948,p eC2 2718,m eC4 757,p eLm 333,m eNy 4496,m eNhw 4496,m eTd0 286,p eQ3 424,m eQs 2496,p eQm 211,m eUo3 124,p eUo0 150,p eTdY 150,m eUoY 150,p eAc 150,p eRed 248,m eFy 136,p ePy1 136,p eTdH 136,p uC2q 2072,p uTo3 136,p uLp2 274,p uLp4 274,p uPw4 136,p uPy6 136,p uPy9 136,p uP66 136,p uU13 460,p uRu4 124,p uMpd 248]
private lemma ok_4_8_3_2 : checkBucket 4 8 3 2 t_4_8_3_2 = true := by decide +kernel
private def t_4_8_3_3 : CertTree := lf [p eC1 3,p eC2 7,m eNy 29,m eNhw 29,m eQs 9,p eRed 2,p uC2q 9,p uU13 2,p uRu4 1,p uMpd 1,p uMru 2]
private lemma ok_4_8_3_3 : checkBucket 4 8 3 3 t_4_8_3_3 = true := by decide +kernel
private def t_4_8_4_0 : CertTree := lf [p eC0 3,p eC1 98863130,m eC4 1210606958,p eLm 681288734,m eNy 5494090546,p eUf3 228449532,m eTd3 322923618,m eTd0 435392768,p eQ3 285177874,m eQs 570355748,p eQm 22603556,p eUo3 136608870,p eUo0 497826862,p eTdY 320948550,m eUoY 320948550,p eAc 409387706,p eRed 461068652,m eFy 502819395,p uC2q 285177874,p uLp1 6803012,p uLp4 361217992,p uCy 176878312,p uCr2 107641206,p uCr4 184339680,p uU13 49431564,p uRu4 186314748,p uLo1 414380239,p uWuf 94474086,p uNy1 828760478,p uHiy 414380239,p uMpd 284190340]
private lemma ok_4_8_4_0 : checkBucket 4 8 4 0 t_4_8_4_0 = true := by decide +kernel
private def t_4_8_4_1 : CertTree := lf [p eC0 141,p eC1 150,p eC2 273,m eC4 18,p eLm 18,m eNy 654,m eNhw 462,m eTd3 15,m eTd0 21,p eQ3 30,m eQs 204,p eQm 18,m eUo3 9,p eUo0 21,p eTdY 3,m eUoY 3,p eAc 3,p eRed 48,m eFy 9,p uC2q 174,p uLp2 12,p uLp4 12,p uEp 22,p uU13 39,p uRu4 24,p uLo1 9,p uWuf 15,p uNy1 18,p uHiy 9,p uMpd 48]
private lemma ok_4_8_4_1 : checkBucket 4 8 4 1 t_4_8_4_1 = true := by decide +kernel
private def t_4_8_4_2 : CertTree := lf [p eC1 3,p eC2 7,m eNy 29,m eNhw 29,m eQs 9,p eRed 2,p uC2q 9,p uU13 2,p uRu4 1,p uMpd 1,p uMru 2]
private lemma ok_4_8_4_2 : checkBucket 4 8 4 2 t_4_8_4_2 = true := by decide +kernel
private def t_4_8_4_3 : CertTree := lf [p eC1 2,p eC2 4,m eNy 18,m eNhw 18,m eQs 2,p eRed 2,p uC2q 2,p uRu4 1,p uMpd 2]
private lemma ok_4_8_4_3 : checkBucket 4 8 4 3 t_4_8_4_3 = true := by decide +kernel
private def t_4_8_5_0 : CertTree := lf [p eC1 48,p eC2 7,m eC4 160,m eNy 2622,p eUf3 120,m eTd3 40,m eTd0 40,p eQ3 120,m eQs 288,p eUo3 120,p eUo0 160,p eTdY 80,p eAc 80,p eRed 132,m eFy 120,p uC2q 168,p uLp4 40,p uCy 160,p uU13 66,p uRu4 46,p uY35 35,p uNy1 80,p uHiy 80,p uMpd 98,p uMru 120]
private lemma ok_4_8_5_0 : checkBucket 4 8 5 0 t_4_8_5_0 = true := by decide +kernel
private def t_4_8_5_1 : CertTree := lf [p eC1 114,p eC2 266,m eNy 1102,m eNhw 912,m eQs 342,p eRed 76,p uC2q 342,p uEp 63,p uU13 76,p uRu4 38,p uMpd 38,p uMru 76]
private lemma ok_4_8_5_1 : checkBucket 4 8 5 1 t_4_8_5_1 = true := by decide +kernel
private def t_4_8_5_2 : CertTree := lf [p eC1 2,p eC2 4,m eNy 18,m eNhw 18,m eQs 2,p eRed 2,p uC2q 2,p uRu4 1,p uMpd 2]
private lemma ok_4_8_5_2 : checkBucket 4 8 5 2 t_4_8_5_2 = true := by decide +kernel
private def t_4_8_5_3 : CertTree := lf [p eC2 67,m eNy 352,m eNhw 353,m eTd3 4,m eQ0 4,p eQ3 8,m eQs 20,p eRed 41,p uC2q 12,p uLp4 2,p uCy 2,p uCr2 2,p uRu4 20,p uMpd 40]
private lemma ok_4_8_5_3 : checkBucket 4 8 5 3 t_4_8_5_3 = true := by decide +kernel
private def t_4_8_6_0 : CertTree := lf [p eC0 2,p eC3 1,m eNy 478,p eUf3 17,m eTd0 5,p eQ3 21,m eQs 42,p eUo3 17,p eUo0 24,p eTdY 14,p eUoY 6,p eAc 9,p eRed 15,m eFy 15,p uC2q 21,p uLp2 2,p uCy 30,p uU04 1,p uU13 22,p uY35 9,p uMpd 22,p uMru 24]
private lemma ok_4_8_6_0 : checkBucket 4 8 6 0 t_4_8_6_0 = true := by decide +kernel
private def t_4_8_6_1 : CertTree := lf [p eC2 2,p eC3 2,p eC4 1,m eNy 48,p eUf3 1,m eTd0 1,p eQ3 2,m eQs 4,p eUo3 1,p eUo0 3,p eTdY 1,p eUoY 1,p eAc 1,p eRed 3,m eFy 2,p uC2q 2,p uCy 4,p uU13 1,p uRu4 1,p uY35 1,p uMpd 3,p uMru 2]
private lemma ok_4_8_6_1 : checkBucket 4 8 6 1 t_4_8_6_1 = true := by decide +kernel
private def t_4_8_6_2 : CertTree := lf [p eC2 2103,m eNy 11670,m eNhw 11238,m eTd3 150,m eQ0 90,p eQ3 210,m eQs 590,p eUo0 60,p eUoY 30,p eAc 15,p eRed 1371,m eFy 45,p uC2q 310,p uLp4 60,p uCy 90,p uCr2 60,p uRu4 663,p uY35 6,p uMpd 1311]
private lemma ok_4_8_6_2 : checkBucket 4 8 6 2 t_4_8_6_2 = true := by decide +kernel
private def t_4_8_6_3 : CertTree := lf [p eC2 1056,m eNy 5700,m eNhw 5628,m eTd3 84,m eQ0 36,p eQ3 96,m eQs 296,p eUo0 24,p eUoY 12,p eAc 6,p eRed 672,m eFy 18,p uC2q 148,p uLp4 36,p uCy 36,p uCr2 36,p uRu4 327,p uMpd 642]
private lemma ok_4_8_6_3 : checkBucket 4 8 6 3 t_4_8_6_3 = true := by decide +kernel
private def t_4_9_0_0 : CertTree := lf [m eC3 3,p uK6 1]
private lemma ok_4_9_0_0 : checkBucket 4 9 0 0 t_4_9_0_0 = true := by decide +kernel
private def t_4_9_0_1 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_4_9_0_1 : checkBucket 4 9 0 1 t_4_9_0_1 = true := by decide +kernel
private def t_4_9_0_2 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_4_9_0_2 : checkBucket 4 9 0 2 t_4_9_0_2 = true := by decide +kernel
private def t_4_9_0_3 : CertTree := lf [p eC1 8949,p eC2 7461,m eC4 2073,m eNhw 34398,p eUf3 1237,m eTd0 1331,m eQ0 115,p eQ3 1881,m eQs 6726,m eQm 76,m eUo3 815,m eUo0 301,p eTdY 876,m eUoY 382,p eAc 382,p uC2q 4845,p uWto 1026,p uCrL 1026,p uFo3 1254,p uLp1 2392,p uLp2 1880,p uLp3 683,p uLp4 1197,p uLp6 3249,p uEp 2479,p uCr5 1539,p uE2 770,p uU13 855,p uRu4 1026,p uLo1 1710,p uWtd 1062,p uL0 1710,p uMpd 1121,p uMru 760]
private lemma ok_4_9_0_3 : checkBucket 4 9 0 3 t_4_9_0_3 = true := by decide +kernel
private def t_4_9_1_0 : CertTree := lf [m eC3 3,p uK6 1]
private lemma ok_4_9_1_0 : checkBucket 4 9 1 0 t_4_9_1_0 = true := by decide +kernel
private def t_4_9_1_1 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_4_9_1_1 : checkBucket 4 9 1 1 t_4_9_1_1 = true := by decide +kernel
private def t_4_9_1_2 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_4_9_1_2 : checkBucket 4 9 1 2 t_4_9_1_2 = true := by decide +kernel
private def t_4_9_1_3 : CertTree := lf [p eC0 720,p eC1 876,p eC2 1165,m eC4 267,m eNy 1650,m eNhw 2400,p eUf3 66,m eTd0 102,m eQ0 42,p eQ3 168,m eQs 1110,p eUo0 30,p eTdY 40,m eUoY 60,p eAc 57,p eRed 17,p ePy1 62,p uC2q 942,p uWto 90,p uCrL 90,p uFo1 21,p uFo3 46,p uLp1 138,p uLp2 126,p uLp3 24,p uLp4 102,p uPw4 62,p uPy6 62,p uPy9 62,p uU13 227,p uRu4 31,p uMpd 45,p uMru 66]
private lemma ok_4_9_1_3 : checkBucket 4 9 1 3 t_4_9_1_3 = true := by decide +kernel
private def t_4_9_2_0 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_4_9_2_0 : checkBucket 4 9 2 0 t_4_9_2_0 = true := by decide +kernel
private def t_4_9_2_1 : CertTree := lf [p eC0 2816,p eC1 11864,p eC2 5694,p eC3 4,m eC4 9060,p eC5 4,p eLm 4288,m eNy 19238,m eNhw 13507,p eUf3 3766,m eTd3 1563,m eTd0 1631,p eQ0 1149,p eQ3 2435,m eQs 9389,p eQm 2785,p eUo3 1964,p eUo0 2343,p eTdY 1563,m eUoY 2274,p eAc 2309,p eRed 1475,m eFy 2292,p ePy1 994,m eTdH 56,p uC2q 6208,p uTo1 602,p uCo2 546,p uTfc 56,p uCrL 546,p uR31 546,p uFo1 1057,p uLp1 254,p uLp2 311,p uLp4 913,p uCy 69,p uFp0 2920,p uCr2 125,p uPw2 37,p uPw3 356,p uPw4 994,p uPy1 37,p uPy3 319,p uPy6 958,p uPy9 638,p uP55 233,p uP66 1190,p uU13 1268,p uRu4 373,p uLo1 1763,p uNy1 2136,p uL0 856,p uHiy 373,p uMru 712]
private lemma ok_4_9_2_1 : checkBucket 4 9 2 1 t_4_9_2_1 = true := by decide +kernel
private def t_4_9_2_2 : CertTree := lf [p eC0 394,p eC1 332,p eC2 484,m eC4 157,m eNy 678,m eNhw 777,p eUf3 9,m eTd0 23,p eQ3 105,m eQs 447,p eQm 22,p eUo0 32,p eTdY 11,m eUoY 32,p eAc 32,p eRed 28,m eFy 32,p ePy1 31,m eTdH 3,p uC2q 342,p uTo1 6,p uTo3 3,p uTfq 3,p uWto 9,p uCrL 9,p uLp1 19,p uLp2 62,p uLp4 62,p uPw3 3,p uPw4 31,p uPy3 3,p uPy6 31,p uPy9 28,p uP55 1,p uP66 32,p uU13 80,p uRu4 14,p uLo1 9,p uWtd 12,p uL0 9,p uMpd 6,p uMru 22]
private lemma ok_4_9_2_2 : checkBucket 4 9 2 2 t_4_9_2_2 = true := by decide +kernel
private def t_4_9_2_3 : CertTree := lf [p eC0 10770,p eC1 16224,p eC2 18200,m eC4 4056,m eNy 28686,m eNhw 42804,p eUf3 702,m eTd0 546,p eQ3 1632,m eQs 18558,p eTdY 644,m eUoY 1296,p eAc 792,p eRed 268,m eFy 268,p ePy1 1018,p uC2q 16926,p uWto 1404,p uCrL 1404,p uFo3 878,p uLp1 2076,p uLp2 1584,p uLp3 288,p uLp4 1200,p uK6 96,p uPw4 1018,p uPy6 1018,p uPy9 1018,p uP66 268,p uU13 3841,p uRu4 509,p uWtd 828,p uMpd 870,p uMru 1530]
private lemma ok_4_9_2_3 : checkBucket 4 9 2 3 t_4_9_2_3 = true := by decide +kernel
private def t_4_9_3_0 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_4_9_3_0 : checkBucket 4 9 3 0 t_4_9_3_0 = true := by decide +kernel
private def t_4_9_3_1 : CertTree := lf [p eC0 90,p eC1 134,p eC2 166,m eC4 64,m eNy 275,m eNhw 282,p eUf3 12,m eTd0 10,p eQ0 7,p eQ3 27,m eQs 171,p eQm 11,p eUo3 2,p eUo0 16,m eUoY 16,p eAc 16,p eRed 16,m eFy 17,p ePy1 17,p uC2q 144,p uTo1 10,p uTo3 10,p uFo1 2,p uLp2 14,p uLp4 14,p uFp0 7,p uPw3 1,p uPw4 17,p uPy3 1,p uPy6 17,p uPy9 16,p uP66 17,p uU13 26,p uRu4 8,p uWtd 4,p uMru 16]
private lemma ok_4_9_3_1 : checkBucket 4 9 3 1 t_4_9_3_1 = true := by decide +kernel
private def t_4_9_3_2 : CertTree := lf [p eC0 162,p eC1 152,p eC2 218,m eC4 22,m eNy 426,m eNhw 426,m eTd0 4,p eQ3 18,m eQs 184,m eUo3 14,p eUo0 4,p eTdY 4,m eUoY 4,p eAc 4,p eRed 28,p uC2q 166,p uLp2 18,p uLp4 18,p uU13 39,p uRu4 14,p uMpd 28]
private lemma ok_4_9_3_2 : checkBucket 4 9 3 2 t_4_9_3_2 = true := by decide +kernel
private def t_4_9_3_3 : CertTree := lf [p eC1 3,p eC2 7,m eNy 29,m eNhw 29,m eQs 9,p eRed 2,p uC2q 9,p uU13 2,p uRu4 1,p uMpd 1,p uMru 2]
private lemma ok_4_9_3_3 : checkBucket 4 9 3 3 t_4_9_3_3 = true := by decide +kernel
private def t_4_9_4_0 : CertTree := lf [p eC1 2484,p eC2 4428,m eC4 13128,m eNy 63144,p eUf3 3064,m eTd3 322,m eTd0 2482,p eQ0 738,p eQ3 4488,m eQs 8976,p eUo3 1060,p eUo0 5224,p eTdY 958,m eUoY 3700,p eAc 4291,p eRed 4770,m eFy 4995,p uC2q 4488,p uLp1 738,p uLp4 3822,p uCy 1182,p uCr2 786,p uCr4 2298,p uU13 1242,p uRu4 2004,p uLo1 4575,p uNy1 8808,p uHiy 4233,p uMpd 675,p uMru 2742]
private lemma ok_4_9_4_0 : checkBucket 4 9 4 0 t_4_9_4_0 = true := by decide +kernel
private def t_4_9_4_1 : CertTree := lf [p eC0 120,p eC1 126,p eC2 216,m eC4 18,m eNy 504,m eNhw 369,p eUf3 10,m eTd3 6,m eTd0 12,p eQ3 24,m eQs 168,p eQm 8,m eUo3 8,p eUo0 16,m eUoY 4,p eAc 4,p eRed 36,m eFy 6,p uC2q 144,p uLp2 12,p uLp4 12,p uEp 17,p uU13 33,p uRu4 18,p uLo1 6,p uNy1 12,p uHiy 6,p uMpd 32,p uMru 4]
private lemma ok_4_9_4_1 : checkBucket 4 9 4 1 t_4_9_4_1 = true := by decide +kernel
private def t_4_9_4_2 : CertTree := lf [p eC1 3,p eC2 7,m eNy 29,m eNhw 29,m eQs 9,p eRed 2,p uC2q 9,p uU13 2,p uRu4 1,p uMpd 1,p uMru 2]
private lemma ok_4_9_4_2 : checkBucket 4 9 4 2 t_4_9_4_2 = true := by decide +kernel
private def t_4_9_4_3 : CertTree := lf [p eC1 2,p eC2 4,m eNy 18,m eNhw 18,m eQs 2,p eRed 2,p uC2q 2,p uRu4 1,p uMpd 2]
private lemma ok_4_9_4_3 : checkBucket 4 9 4 3 t_4_9_4_3 = true := by decide +kernel
private def t_4_9_5_0 : CertTree := lf [p eC1 48,p eC2 7,m eC4 160,m eNy 2622,p eUf3 120,m eTd3 40,m eTd0 40,p eQ3 120,m eQs 288,p eUo3 120,p eUo0 160,p eTdY 80,p eAc 80,p eRed 132,m eFy 120,p uC2q 168,p uLp4 40,p uCy 160,p uU13 66,p uRu4 46,p uY35 35,p uNy1 80,p uHiy 80,p uMpd 98,p uMru 120]
private lemma ok_4_9_5_0 : checkBucket 4 9 5 0 t_4_9_5_0 = true := by decide +kernel
private def t_4_9_5_1 : CertTree := lf [p eC1 114,p eC2 266,m eNy 1102,m eNhw 912,m eQs 342,p eRed 76,p uC2q 342,p uEp 63,p uU13 76,p uRu4 38,p uMpd 38,p uMru 76]
private lemma ok_4_9_5_1 : checkBucket 4 9 5 1 t_4_9_5_1 = true := by decide +kernel
private def t_4_9_5_2 : CertTree := lf [p eC1 2,p eC2 4,m eNy 18,m eNhw 18,m eQs 2,p eRed 2,p uC2q 2,p uRu4 1,p uMpd 2]
private lemma ok_4_9_5_2 : checkBucket 4 9 5 2 t_4_9_5_2 = true := by decide +kernel
private def t_4_9_5_3 : CertTree := lf [p eC2 22842639261,p eC3 12294,m eLm 283407435,m eNy 119767982031,m eNhw 119824663518,m eTd3 1246992714,m eQ0 1133629740,p eQ3 2890755837,m eQs 6631733979,p eUo0 283407435,p eUoY 283407435,p eRed 13886964315,m eFy 141700644,p uC2q 3740978142,p uFo3 283407435,p uLp4 906903792,p uLp6 340088922,p uCy 566814870,p uCr2 623496357,p uU13 70854164,p uRu4 6801778440,p uMpd 13603556880]
private lemma ok_4_9_5_3 : checkBucket 4 9 5 3 t_4_9_5_3 = true := by decide +kernel
private def t_4_9_6_0 : CertTree := lf [p eC0 2,p eC3 1,m eNy 478,p eUf3 17,m eTd0 5,p eQ3 21,m eQs 42,p eUo3 17,p eUo0 24,p eTdY 14,p eUoY 6,p eAc 9,p eRed 15,m eFy 15,p uC2q 21,p uLp2 2,p uCy 30,p uU04 1,p uU13 22,p uY35 9,p uMpd 22,p uMru 24]
private lemma ok_4_9_6_0 : checkBucket 4 9 6 0 t_4_9_6_0 = true := by decide +kernel
private def t_4_9_6_1 : CertTree := lf [p eC2 2,p eC3 2,p eC4 1,m eNy 48,p eUf3 1,m eTd0 1,p eQ3 2,m eQs 4,p eUo3 1,p eUo0 3,p eTdY 1,p eUoY 1,p eAc 1,p eRed 3,m eFy 2,p uC2q 2,p uCy 4,p uU13 1,p uRu4 1,p uY35 1,p uMpd 3,p uMru 2]
private lemma ok_4_9_6_1 : checkBucket 4 9 6 1 t_4_9_6_1 = true := by decide +kernel
private def t_4_9_6_2 : CertTree := lf [p eC2 1683,m eLm 70,m eNy 9780,m eNhw 9348,m eTd3 80,m eQ0 90,p eQ3 210,m eQs 450,p eUo0 60,p eUoY 30,p eAc 15,p eRed 1161,m eFy 45,p uC2q 240,p uLp4 60,p uCy 90,p uCr2 60,p uRu4 558,p uY35 6,p uMpd 1101]
private lemma ok_4_9_6_2 : checkBucket 4 9 6 2 t_4_9_6_2 = true := by decide +kernel
private def t_4_9_6_3 : CertTree := lf [p eC2 3414,m eLm 144,m eNy 19176,m eNhw 18888,m eTd3 192,m eQ0 144,p eQ3 384,m eQs 872,p eUo0 96,p eUoY 48,p eAc 24,p eRed 2310,m eFy 72,p uC2q 436,p uLp4 144,p uCy 144,p uCr2 144,p uU13 3,p uRu4 1119,p uTc 6,p uMpd 2172]
private lemma ok_4_9_6_3 : checkBucket 4 9 6 3 t_4_9_6_3 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro qM Lm ny nhw hslice hval
  rcases hval with ⟨hqM, hLm1, hLm2, hny, hnhw⟩
  have hq34 : qM = 3 ∨ qM = 4 := hslice
  have hqge : 3 ≤ qM := by omega
  interval_cases qM
  ·
    simp only [show ¬(3 = 0) by decide, ite_false] at hLm2
    have hLm_ub : Lm ≤ 10 := by omega
    interval_cases Lm
    ·
      interval_cases ny <;> interval_cases nhw
      · exact ⟨t_3_8_0_0, ok_3_8_0_0⟩
      · exact ⟨t_3_8_0_1, ok_3_8_0_1⟩
      · exact ⟨t_3_8_0_2, ok_3_8_0_2⟩
      · exact ⟨t_3_8_0_3, ok_3_8_0_3⟩
      · exact ⟨t_3_8_1_0, ok_3_8_1_0⟩
      · exact ⟨t_3_8_1_1, ok_3_8_1_1⟩
      · exact ⟨t_3_8_1_2, ok_3_8_1_2⟩
      · exact ⟨t_3_8_1_3, ok_3_8_1_3⟩
      · exact ⟨t_3_8_2_0, ok_3_8_2_0⟩
      · exact ⟨t_3_8_2_1, ok_3_8_2_1⟩
      · exact ⟨t_3_8_2_2, ok_3_8_2_2⟩
      · exact ⟨t_3_8_2_3, ok_3_8_2_3⟩
      · exact ⟨t_3_8_3_0, ok_3_8_3_0⟩
      · exact ⟨t_3_8_3_1, ok_3_8_3_1⟩
      · exact ⟨t_3_8_3_2, ok_3_8_3_2⟩
      · exact ⟨t_3_8_3_3, ok_3_8_3_3⟩
      · exact ⟨t_3_8_4_0, ok_3_8_4_0⟩
      · exact ⟨t_3_8_4_1, ok_3_8_4_1⟩
      · exact ⟨t_3_8_4_2, ok_3_8_4_2⟩
      · exact ⟨t_3_8_4_3, ok_3_8_4_3⟩
      · exact ⟨t_3_8_5_0, ok_3_8_5_0⟩
      · exact ⟨t_3_8_5_1, ok_3_8_5_1⟩
      · exact ⟨t_3_8_5_2, ok_3_8_5_2⟩
      · exact ⟨t_3_8_5_3, ok_3_8_5_3⟩
      · exact ⟨t_3_8_6_0, ok_3_8_6_0⟩
      · exact ⟨t_3_8_6_1, ok_3_8_6_1⟩
      · exact ⟨t_3_8_6_2, ok_3_8_6_2⟩
      · exact ⟨t_3_8_6_3, ok_3_8_6_3⟩
    ·
      interval_cases ny <;> interval_cases nhw
      · exact ⟨t_3_9_0_0, ok_3_9_0_0⟩
      · exact ⟨t_3_9_0_1, ok_3_9_0_1⟩
      · exact ⟨t_3_9_0_2, ok_3_9_0_2⟩
      · exact ⟨t_3_9_0_3, ok_3_9_0_3⟩
      · exact ⟨t_3_9_1_0, ok_3_9_1_0⟩
      · exact ⟨t_3_9_1_1, ok_3_9_1_1⟩
      · exact ⟨t_3_9_1_2, ok_3_9_1_2⟩
      · exact ⟨t_3_9_1_3, ok_3_9_1_3⟩
      · exact ⟨t_3_9_2_0, ok_3_9_2_0⟩
      · exact ⟨t_3_9_2_1, ok_3_9_2_1⟩
      · exact ⟨t_3_9_2_2, ok_3_9_2_2⟩
      · exact ⟨t_3_9_2_3, ok_3_9_2_3⟩
      · exact ⟨t_3_9_3_0, ok_3_9_3_0⟩
      · exact ⟨t_3_9_3_1, ok_3_9_3_1⟩
      · exact ⟨t_3_9_3_2, ok_3_9_3_2⟩
      · exact ⟨t_3_9_3_3, ok_3_9_3_3⟩
      · exact ⟨t_3_9_4_0, ok_3_9_4_0⟩
      · exact ⟨t_3_9_4_1, ok_3_9_4_1⟩
      · exact ⟨t_3_9_4_2, ok_3_9_4_2⟩
      · exact ⟨t_3_9_4_3, ok_3_9_4_3⟩
      · exact ⟨t_3_9_5_0, ok_3_9_5_0⟩
      · exact ⟨t_3_9_5_1, ok_3_9_5_1⟩
      · exact ⟨t_3_9_5_2, ok_3_9_5_2⟩
      · exact ⟨t_3_9_5_3, ok_3_9_5_3⟩
      · exact ⟨t_3_9_6_0, ok_3_9_6_0⟩
      · exact ⟨t_3_9_6_1, ok_3_9_6_1⟩
      · exact ⟨t_3_9_6_2, ok_3_9_6_2⟩
      · exact ⟨t_3_9_6_3, ok_3_9_6_3⟩
    ·
      interval_cases ny <;> interval_cases nhw
      · exact ⟨t_3_10_0_0, ok_3_10_0_0⟩
      · exact ⟨t_3_10_0_1, ok_3_10_0_1⟩
      · exact ⟨t_3_10_0_2, ok_3_10_0_2⟩
      · exact ⟨t_3_10_0_3, ok_3_10_0_3⟩
      · exact ⟨t_3_10_1_0, ok_3_10_1_0⟩
      · exact ⟨t_3_10_1_1, ok_3_10_1_1⟩
      · exact ⟨t_3_10_1_2, ok_3_10_1_2⟩
      · exact ⟨t_3_10_1_3, ok_3_10_1_3⟩
      · exact ⟨t_3_10_2_0, ok_3_10_2_0⟩
      · exact ⟨t_3_10_2_1, ok_3_10_2_1⟩
      · exact ⟨t_3_10_2_2, ok_3_10_2_2⟩
      · exact ⟨t_3_10_2_3, ok_3_10_2_3⟩
      · exact ⟨t_3_10_3_0, ok_3_10_3_0⟩
      · exact ⟨t_3_10_3_1, ok_3_10_3_1⟩
      · exact ⟨t_3_10_3_2, ok_3_10_3_2⟩
      · exact ⟨t_3_10_3_3, ok_3_10_3_3⟩
      · exact ⟨t_3_10_4_0, ok_3_10_4_0⟩
      · exact ⟨t_3_10_4_1, ok_3_10_4_1⟩
      · exact ⟨t_3_10_4_2, ok_3_10_4_2⟩
      · exact ⟨t_3_10_4_3, ok_3_10_4_3⟩
      · exact ⟨t_3_10_5_0, ok_3_10_5_0⟩
      · exact ⟨t_3_10_5_1, ok_3_10_5_1⟩
      · exact ⟨t_3_10_5_2, ok_3_10_5_2⟩
      · exact ⟨t_3_10_5_3, ok_3_10_5_3⟩
      · exact ⟨t_3_10_6_0, ok_3_10_6_0⟩
      · exact ⟨t_3_10_6_1, ok_3_10_6_1⟩
      · exact ⟨t_3_10_6_2, ok_3_10_6_2⟩
      · exact ⟨t_3_10_6_3, ok_3_10_6_3⟩
  ·
    simp only [show ¬(4 = 0) by decide, ite_false] at hLm2
    have hLm_ub : Lm ≤ 9 := by omega
    interval_cases Lm
    ·
      interval_cases ny <;> interval_cases nhw
      · exact ⟨t_4_8_0_0, ok_4_8_0_0⟩
      · exact ⟨t_4_8_0_1, ok_4_8_0_1⟩
      · exact ⟨t_4_8_0_2, ok_4_8_0_2⟩
      · exact ⟨t_4_8_0_3, ok_4_8_0_3⟩
      · exact ⟨t_4_8_1_0, ok_4_8_1_0⟩
      · exact ⟨t_4_8_1_1, ok_4_8_1_1⟩
      · exact ⟨t_4_8_1_2, ok_4_8_1_2⟩
      · exact ⟨t_4_8_1_3, ok_4_8_1_3⟩
      · exact ⟨t_4_8_2_0, ok_4_8_2_0⟩
      · exact ⟨t_4_8_2_1, ok_4_8_2_1⟩
      · exact ⟨t_4_8_2_2, ok_4_8_2_2⟩
      · exact ⟨t_4_8_2_3, ok_4_8_2_3⟩
      · exact ⟨t_4_8_3_0, ok_4_8_3_0⟩
      · exact ⟨t_4_8_3_1, ok_4_8_3_1⟩
      · exact ⟨t_4_8_3_2, ok_4_8_3_2⟩
      · exact ⟨t_4_8_3_3, ok_4_8_3_3⟩
      · exact ⟨t_4_8_4_0, ok_4_8_4_0⟩
      · exact ⟨t_4_8_4_1, ok_4_8_4_1⟩
      · exact ⟨t_4_8_4_2, ok_4_8_4_2⟩
      · exact ⟨t_4_8_4_3, ok_4_8_4_3⟩
      · exact ⟨t_4_8_5_0, ok_4_8_5_0⟩
      · exact ⟨t_4_8_5_1, ok_4_8_5_1⟩
      · exact ⟨t_4_8_5_2, ok_4_8_5_2⟩
      · exact ⟨t_4_8_5_3, ok_4_8_5_3⟩
      · exact ⟨t_4_8_6_0, ok_4_8_6_0⟩
      · exact ⟨t_4_8_6_1, ok_4_8_6_1⟩
      · exact ⟨t_4_8_6_2, ok_4_8_6_2⟩
      · exact ⟨t_4_8_6_3, ok_4_8_6_3⟩
    ·
      interval_cases ny <;> interval_cases nhw
      · exact ⟨t_4_9_0_0, ok_4_9_0_0⟩
      · exact ⟨t_4_9_0_1, ok_4_9_0_1⟩
      · exact ⟨t_4_9_0_2, ok_4_9_0_2⟩
      · exact ⟨t_4_9_0_3, ok_4_9_0_3⟩
      · exact ⟨t_4_9_1_0, ok_4_9_1_0⟩
      · exact ⟨t_4_9_1_1, ok_4_9_1_1⟩
      · exact ⟨t_4_9_1_2, ok_4_9_1_2⟩
      · exact ⟨t_4_9_1_3, ok_4_9_1_3⟩
      · exact ⟨t_4_9_2_0, ok_4_9_2_0⟩
      · exact ⟨t_4_9_2_1, ok_4_9_2_1⟩
      · exact ⟨t_4_9_2_2, ok_4_9_2_2⟩
      · exact ⟨t_4_9_2_3, ok_4_9_2_3⟩
      · exact ⟨t_4_9_3_0, ok_4_9_3_0⟩
      · exact ⟨t_4_9_3_1, ok_4_9_3_1⟩
      · exact ⟨t_4_9_3_2, ok_4_9_3_2⟩
      · exact ⟨t_4_9_3_3, ok_4_9_3_3⟩
      · exact ⟨t_4_9_4_0, ok_4_9_4_0⟩
      · exact ⟨t_4_9_4_1, ok_4_9_4_1⟩
      · exact ⟨t_4_9_4_2, ok_4_9_4_2⟩
      · exact ⟨t_4_9_4_3, ok_4_9_4_3⟩
      · exact ⟨t_4_9_5_0, ok_4_9_5_0⟩
      · exact ⟨t_4_9_5_1, ok_4_9_5_1⟩
      · exact ⟨t_4_9_5_2, ok_4_9_5_2⟩
      · exact ⟨t_4_9_5_3, ok_4_9_5_3⟩
      · exact ⟨t_4_9_6_0, ok_4_9_6_0⟩
      · exact ⟨t_4_9_6_1, ok_4_9_6_1⟩
      · exact ⟨t_4_9_6_2, ok_4_9_6_2⟩
      · exact ⟨t_4_9_6_3, ok_4_9_6_3⟩
