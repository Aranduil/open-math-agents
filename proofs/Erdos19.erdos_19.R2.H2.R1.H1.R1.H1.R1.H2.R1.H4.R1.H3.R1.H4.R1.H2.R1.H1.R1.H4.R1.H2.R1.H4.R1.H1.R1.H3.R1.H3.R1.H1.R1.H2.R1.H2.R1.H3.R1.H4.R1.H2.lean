import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
/-! SubA2 CertTree.c0=1 Farkas certificate leaf H3 (112 buckets). -/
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


private def t_1_12_0_0 : CertTree := lf [m eC3 3,p uK6 1]
private lemma ok_1_12_0_0 : checkBucket 1 12 0 0 t_1_12_0_0 = true := by decide +kernel
private def t_1_12_0_1 : CertTree := lf [m eC3 1,p eQm 1,p uFp0 1]
private lemma ok_1_12_0_1 : checkBucket 1 12 0 1 t_1_12_0_1 = true := by decide +kernel
private def t_1_12_0_2_0 : CertTree := lf [m eNhw 1,p eWa0 1]
private lemma ok_1_12_0_2_0 : checkC0Child 1 12 0 2 0 0 t_1_12_0_2_0 = true := by decide +kernel
private def t_1_12_0_2_1 : CertTree := lf [m eNhw 1,p eWa0 1]
private lemma ok_1_12_0_2_1 : checkC0Child 1 12 0 2 0 2 t_1_12_0_2_1 = true := by decide +kernel
private def t_1_12_0_2_2 : CertTree := lf [p eC0 185556,p eC2 2042,m eLm 450072,p eWa0 488565,m eYa0 76986,p eUf3 74354,m eTd3 74354,m eTd0 98042,p eQ0 62181,p eQ3 62181,m eQs 62181,p eQm 100674,p eUo3 74354,p eUo0 175028,p eTdY 35844,m eUoY 21056,p eAc 98042,p ePy1 512253,m eTdH 17766,p uTo1 142128,p uTo3 124362,p uTfq 17766,p uFo3 62181,p uLp2 100674,p uLp4 100674,p uLp6 50337,p uK6 26649,p uCy 153972,p uFp0 115479,p uC01 11844,p uC03 100674,p uPw1 512253,p uPw2 512253,p uPw3 512253,p uPw4 512253,p uU13 38493,p uLo1 50337,p uL0 50337]
private lemma ok_1_12_0_2_2 : checkC0Child 1 12 0 2 0 4 t_1_12_0_2_2 = true := by decide +kernel
private def t_1_12_0_2_3 : CertTree := lf [p eC2 54,m eLm 72,m eNhw 990,m eYa0 99,m eTd0 28,m eQ0 12,p eQm 27,p eUo0 52,p eTdY 40,p eUoY 59,m eAc 47,p uFo3 99,p uLp3 12,p uLp4 24,p uCy 24,p uCr4 12,p uCr5 111,p uC03 198,p uLo1 87,p uL0 87,p uMpd 87]
private lemma ok_1_12_0_2_3 : checkC0Child 1 12 0 2 0 6 t_1_12_0_2_3 = true := by decide +kernel
private def t_1_12_0_2_4 : CertTree := lf [m eNhw 1,p eWa0 1]
private lemma ok_1_12_0_2_4 : checkC0Child 1 12 0 2 1 1 t_1_12_0_2_4 = true := by decide +kernel
private def t_1_12_0_2_5 : CertTree := lf [p eC0 9,m eC2 3,m eC5 3,m eLm 9,p eNhw 3,p eUf3 1,m eTd3 1,m eTd0 1,p eUo3 1,p eUo0 1,p eTdY 1,m eUoY 1,p eAc 1,p ePy1 9,m eTdH 3,p uTo1 9,p uTo3 6,p uTfq 3,p uLp4 3,p uLp6 3,p uCy 3,p uPw1 9,p uPw2 9,p uPw3 9,p uPw4 9]
private lemma ok_1_12_0_2_5 : checkC0Child 1 12 0 2 1 3 t_1_12_0_2_5 = true := by decide +kernel
private def t_1_12_0_2_6 : CertTree := wS [lf [p eC2 7360,m eC5 1158,m eLm 6788,m eNhw 51414,m eYa0 5836,p eUf3 640,m eTd3 1628,m eTd0 3852,m eQ0 1584,m eUo3 916,p eUo0 3454,m eUoY 612,p eAc 1454,p eRed 792,p ePy1 4302,p eW51 300,p uTo1 4278,p uTo3 4278,p uTfq 200,p uR32 2918,p uR01 792,p uLp4 3212,p uCy 1684,p uCr4 1628,p uPw3 2239,p uPw4 4302,p uWuf 2652,p uMpd 4382,p uMru 612,p wRc0 2126,p wTf1 200,p wPc1 4302,p wPc0 4302,p wPc2 2063,p wCr6 11622,p wYra 2918],lf [p eC2 246,m eLm 744,m eNhw 4176,p eWa0 24,m eYa0 306,p eUf3 386,m eTd3 234,m eTd0 180,p eQ3 126,m eQs 126,p eQm 280,p eUo3 98,p eUo0 332,m eUoY 80,p eAc 206,p ePy1 684,p eW0 216,p uTo1 180,p uTo3 180,p uTfc 720,p uTfq 72,p uLp2 69,p uLp4 234,p uCy 252,p uCr4 165,p uC01 78,p uPw1 252,p uPw4 684,p uMpd 100,p uMru 80,p wRc0 408,p wTf1 792,p wPc0 684,p wPc2 684,p wCa1 432,p wYr 408,p wW3c 408],lf [p eC2 566,m eLm 468,m eNhw 2950,m eYa0 424,p eUf3 456,m eTd3 310,m eTd0 362,p eQm 506,p eUo0 94,m eUoY 32,p eAc 94,p eRed 62,p ePy1 221,m eW51 1284,p uTo1 424,p uTo3 424,p uTfc 1222,p uLp3 62,p uLp4 295,p uCy 124,p uCr4 233,p uPw3 221,p uMpd 330,p uMru 32,p wTf1 1222,p wPc0 221,p wPc6 221,p wCr1 830,p wCa1 221],lf [p eC0 4,p eC1 6,p eC2 2,p eC4 1,m eLm 39861,m eNhw 78642,p eWa0 4640,m eYa0 8589,p eUf3 12170,m eTd3 7359,m eTd0 8589,p eQ0 1229,m eQs 1229,p eUo3 1107,p eUo0 11132,m eUoY 2352,p eAc 8027,p ePy1 23965,p eW0 5575,p uTo1 16123,p uTo3 16123,p uTfc 9189,p uTfq 12049,p uFo1 4868,p uLp2 5061,p uLp3 2570,p uLp4 12596,p uLp6 10105,p uCy 11350,p uPw3 20131,p uPw4 23965,p uMpd 561,p uMru 2352,p wRc0 6634,p wTf1 21238,p wPc1 23965,p wPc0 23965,p wLin 5140,p wCr6 6098,p wCa2 3834,p wYr 1880,p wYra 4754,p wW3c 6634],lf [p eQm 1,m eW1 1,m eW51 1,p uTfc 1,p wTf1 1],lf [p eC2 3466,m eC5 1855,m eLm 3150,m eNhw 23947,m eYa0 1350,p eUf3 744,m eTd3 744,m eTd0 1473,p eQ3 525,m eQs 525,p eQm 41,p eUo0 2523,m eUoY 286,p eAc 668,p eRed 5,p ePy1 759,p eW0 3537,p eW1 2936,p eW51 3537,p uTfq 973,p uR33 1850,p uLp3 382,p uLp4 1279,p uCy 764,p uCr4 897,p uCr5 754,p uPw4 759,p uMpd 1330,p wRc0 1850,p wTf1 973,p wPc1 759,p wPc0 387,p wPc2 759,p wLin 754,p wCr6 1860,p wCa0 372,p wYra 1850],lf [p eC1 1272,p eC2 2148,m eC5 318,m eLm 2088,m eNhw 8586,m eYa0 112,p eUf3 1160,m eTd3 524,m eTd0 812,p eQ0 176,p eQ3 524,m eQs 524,p eQm 1280,m eUo3 112,p eUo0 872,m eUoY 412,p eAc 554,p ePy1 1272,m eW0 1908,m eW51 7314,p uTo1 636,p uTo3 636,p uTfc 1590,p uLp3 142,p uLp4 808,p uLp6 619,p uCy 284,p uCr4 666,p uC01 795,p uPw2 1272,p uLo1 335,p uL0 335,p uMpd 606,p wRc0 636,p wTf1 1590,p wPc2 1272,p wPc6 1272,p wP0 954,p wCa1 1272,p wYra 636,p wW3c 636],lf [p eC1 5692,p eC2 3745,m eC5 1736,m eLm 4410,m eNhw 24199,m eYa0 1978,p eUf3 3265,m eTd3 1231,m eTd0 1634,p eQ0 887,p eQ3 484,m eQs 1473,p eUo3 56,p eUo0 2620,m eUoY 298,p eAc 884,p eRed 586,p ePy1 242,m eW1 6539,p uTo1 484,p uTo3 484,p uTfq 4561,p uFo1 989,p uLp3 586,p uLp4 1414,p uCy 1172,p uCr4 828,p uPw3 242,p uMpd 1336,p uMru 56,p wRc0 3209,p wTf1 4561,p wPc1 242,p wPc6 242,p wCa0 242,p wCr2 2220,p wYr 1231,p wYra 1978,p wW3c 3209],lf [p eC1 192,p eC2 178,m eC5 73,m eLm 96,m eYa0 57,p eTd3 32,m eTd0 20,m eQ0 12,p eQm 41,p eUo0 44,p eUoY 25,m eAc 25,p ePy1 32,m eW0 405,p uFo3 57,p uLp1 8,p uLp2 4,p uLp3 4,p uCr5 8,p uPw3 32,p uLo1 8,p uL0 8,p uMpd 57,p wPc1 32,p wPc6 32,p wP0 16,p wCr0 49,p wCa0 32]]
private lemma ok_1_12_0_2_6 : checkC0Child 1 12 0 2 1 5 t_1_12_0_2_6 = true := by decide +kernel
private def t_1_12_0_2_7 : CertTree := lf [m eNhw 1,p eQm 1,m eTdH 1,p uTo1 1,p uTfc 1]
private lemma ok_1_12_0_2_7 : checkC0Child 1 12 0 2 2 0 t_1_12_0_2_7 = true := by decide +kernel
private def t_1_12_0_2_8 : CertTree := lf [p eC0 39,m eC2 6,m eLm 27,m eNhw 9,m eWa0 9,p eUf3 2,m eTd3 2,m eTd0 2,p eUo3 2,p eUo0 2,p eTdY 2,m eUoY 2,p eAc 2,p ePy1 18,m eTdH 9,p uTo1 27,p uTo3 18,p uTfq 9,p uLp4 9,p uLp6 9,p uCy 9,p uPw1 18,p uPw2 18,p uPw3 18,p uPw4 18]
private lemma ok_1_12_0_2_8 : checkC0Child 1 12 0 2 2 2 t_1_12_0_2_8 = true := by decide +kernel
private def t_1_12_0_2_9 : CertTree := wS [lf [m eNhw 1,p eQm 1,p eW0 1,p uTfc 1,p wTf1 1],lf [p eQm 1,m eW1 1,m eW51 1,p uTfc 1,p wTf1 1],lf [p eQm 1,m eW1 1,p uTfc 1,p wTf1 1],lf [p eC1 720,p eC2 1546,m eC5 584,m eLm 822,m eNhw 3544,m eYa0 268,p eUf3 486,m eTd3 218,m eTd0 304,p eQ0 238,p eQ3 152,m eQs 286,p eQm 455,p eUo0 400,m eTdY 166,m eUoY 84,p eAc 96,p ePy1 250,m eW1 747,p uTo1 202,p uTo3 202,p uTfq 777,p uR02 268,p uFo1 200,p uLp4 158,p uCy 24,p uCr4 134,p uCr5 280,p uE2 256,p uPw3 250,p uLo1 256,p uL0 256,p uMpd 256,p wTf1 777,p wPc1 250,p wPc6 250,p wCa0 18,p wCy0 232,p wCr2 286,p wYra 268,p wW3c 268]]
private lemma ok_1_12_0_2_9 : checkC0Child 1 12 0 2 2 4 t_1_12_0_2_9 = true := by decide +kernel
private def t_1_12_0_2_10 : CertTree := lf [p eC2 126,m eC5 396,m eLm 276,m eNhw 1683,m eWa0 198,m eYa0 198,p eUf3 86,m eTd3 6,m eQ0 6,p eQm 82,p eUo3 86,p eUo0 92,p eTdY 6,p eUoY 112,m eAc 106,m eTdH 198,p uTo1 198,p uTfq 198,p uFo3 198,p uLp3 6,p uLp4 12,p uCy 12,p uEp 99,p uCr4 6,p uCr5 204,p uE2 99,p uLo1 192,p uL0 192,p uMpd 112,p uMru 80]
private lemma ok_1_12_0_2_10 : checkC0Child 1 12 0 2 2 6 t_1_12_0_2_10 = true := by decide +kernel
private def t_1_12_0_2_11 : CertTree := lf [p eC0 1,m eNhw 1,m eWa0 1,p eQm 1,m eTdH 1,p uTo1 1,p uTfq 1]
private lemma ok_1_12_0_2_11 : checkC0Child 1 12 0 2 3 1 t_1_12_0_2_11 = true := by decide +kernel
private def t_1_12_0_2_12 : CertTree := lf [p eC0 1,m eNhw 1,m eWa0 1,p eQm 1,m eTdH 1,p uTo1 1,p uTfc 1]
private lemma ok_1_12_0_2_12 : checkC0Child 1 12 0 2 3 3 t_1_12_0_2_12 = true := by decide +kernel
private def t_1_12_0_2_13 : CertTree := lf [p eC0 1,m eNhw 1,m eWa0 1,p eQm 1,m eTdH 1,p uTo1 1,p uTfc 1]
private lemma ok_1_12_0_2_13 : checkC0Child 1 12 0 2 3 5 t_1_12_0_2_13 = true := by decide +kernel
private def t_1_12_0_2 : CertTree := CertTree.c0 [t_1_12_0_2_0,t_1_12_0_2_1,t_1_12_0_2_2,t_1_12_0_2_3,t_1_12_0_2_4,t_1_12_0_2_5,t_1_12_0_2_6,t_1_12_0_2_7,t_1_12_0_2_8,t_1_12_0_2_9,t_1_12_0_2_10,t_1_12_0_2_11,t_1_12_0_2_12,t_1_12_0_2_13]
private lemma ok_1_12_0_2 : checkBucket 1 12 0 2 t_1_12_0_2 = true := checkBucket_c0_14 1 12 0 2 t_1_12_0_2_0 t_1_12_0_2_1 t_1_12_0_2_2 t_1_12_0_2_3 t_1_12_0_2_4 t_1_12_0_2_5 t_1_12_0_2_6 t_1_12_0_2_7 t_1_12_0_2_8 t_1_12_0_2_9 t_1_12_0_2_10 t_1_12_0_2_11 t_1_12_0_2_12 t_1_12_0_2_13 ok_1_12_0_2_0 ok_1_12_0_2_1 ok_1_12_0_2_2 ok_1_12_0_2_3 ok_1_12_0_2_4 ok_1_12_0_2_5 ok_1_12_0_2_6 ok_1_12_0_2_7 ok_1_12_0_2_8 ok_1_12_0_2_9 ok_1_12_0_2_10 ok_1_12_0_2_11 ok_1_12_0_2_12 ok_1_12_0_2_13
private def t_1_12_0_3 : CertTree := lf [p eC0 66229020,p eC1 29009967855,p eC2 23582474600,p eC3 3567272,p eC5 19129176,m eLm 13619973312,m eNhw 216217076328,p eWaU 7944984432,p eYaU 5107489992,p eUf3 8512483320,m eQ0 6809986656,p eQ3 1134997776,m eQs 4539991104,p eTdY 6334204760,m eAc 5388051240,p ePy1 4444268400,p uFo3 10877062020,p uLp1 26672447736,p uLp2 4539991104,p uLp3 2269995552,p uLp4 2269995552,p uLp6 24402452184,p uEp 10214979984,p uCr5 2561626925,p uPw3 3972492216,p uPw4 3972492216,p uPy2 3972492216,p uPy3 3972492216,p uPyA 472915740,p uU13 1702496664,p uRu4 2837494440,p uLo1 15606219420,p uL0 15606219420,p uMpd 16732441440]
private lemma ok_1_12_0_3 : checkBucket 1 12 0 3 t_1_12_0_3 = true := by decide +kernel
private def t_1_12_1_0 : CertTree := lf [m eC3 3,p uK6 1]
private lemma ok_1_12_1_0 : checkBucket 1 12 1 0 t_1_12_1_0 = true := by decide +kernel
private def t_1_12_1_1 : CertTree := lf [m eC3 1,p eQm 1,p uFp0 1]
private lemma ok_1_12_1_1 : checkBucket 1 12 1 1 t_1_12_1_1 = true := by decide +kernel
private def t_1_12_1_2 : CertTree := CertTree.c0 [lf [m eNhw 1,p eWa0 1],lf [m eNhw 1,p eWa0 1],lf [m eLm 27453,m eNy 33486,m eNhw 16662,p eWa0 25719,m eYa0 5703,p eUf3 3401,m eTd3 890,m eTd0 3785,p eQ0 3192,p eQ3 3192,m eQs 3192,p eQm 6000,p eUo3 3401,p eUo0 6977,p eTdY 227,m eUoY 593,p eAc 3785,p eRed 3192,p ePy1 26154,p uTo1 7683,p uTo3 7683,p uFo3 5337,p uLp2 4788,p uLp4 3576,p uK6 2616,p uCy 6384,p uFp0 7212,p uCr5 501,p uC01 798,p uC03 9810,p uPw1 25788,p uPw2 26154,p uPw3 25788,p uPw4 26154,p uPy4 366,p uPy9 366,p uU13 1596,p uLo1 8097,p uL0 8097,p uMru 2511],lf [p eC0 751032,p eC2 464053,p eC3 587308,p eC4 447370,m eLm 88886028,m eNy 1066632336,m eNhw 1066632336,m eYa0 133329042,m eTd0 34630920,m eQ0 7407169,p eQ3 7407169,m eQs 7407169,p eQm 74071690,p eUo0 64254960,p eTdY 42103908,p eUoY 76500270,m eAc 69261840,p eRed 140736211,p uFo3 133329042,p uLp3 7407169,p uLp4 22221507,p uCy 14814338,p uCr4 14814338,p uC03 266658084,p uLo1 266658084,p uNy1 266658084,p uL0 266658084,p uMpd 118514704],lf [m eNhw 1,p eWa0 1],lf [p eC0 3970508400,p eC2 1271900,p eC3 1299155,p eC4 1260170,m eC5 650195280,m eLm 3483189000,m eNy 4644252000,p eWa0 30187638,m eYa0 255106800,p eUf3 255106800,m eTd3 209636375,m eTd0 232212600,p eQ0 232212600,p eQ3 209636375,m eQs 232212600,p eQm 464425200,p eUo0 255106800,m eUoY 209636375,p eAc 232212600,p eRed 928850400,p ePy1 2786551200,m eTdH 928850400,p uTo1 2763657000,p uTo3 1834185600,p uTfq 928850400,p uFo1 255106800,p uFo3 255106800,p uLp1 464425200,p uLp2 209636375,p uLp4 905629140,p uCy 696637800,p uPw1 2786551200,p uPw2 2786551200,p uPw3 2786551200,p uPw4 2786551200,p uLo1 1161063000,p uNy1 1161063000,p uL0 1161063000],lf [m eC5 15516,m eLm 30816,m eNy 165504,m eNhw 165504,m eYa0 20688,p eUf3 8129,m eTd3 2143,m eQ0 1616,p eQ3 527,m eQs 1266,p eQm 3952,p eUo0 5100,p eTdY 1616,p eUoY 12032,m eAc 10416,p eRed 22304,m eTdH 20688,p uTo1 25860,p uTo3 5172,p uTfq 20688,p uFo1 8129,p uFo3 20688,p uLp3 1616,p uLp4 3759,p uCy 3232,p uCr4 2143,p uC03 36204,p uC06 5172,p uLo1 41376,p uNy1 41376,p uL0 41376,p uMpd 13298,p uMru 4508],lf [m eNhw 1,p eQm 1,m eTdH 1,p uTo1 1,p uTfc 1],lf [p eC0 8265,p eC3 2,p eC4 2,m eLm 10875,m eNy 19720,m eNhw 7395,m eWa0 580,m eYa0 1885,p eUf3 1275,m eTd3 609,m eTd0 725,p eQ0 725,p eQ3 609,m eQs 725,p eQm 2755,p eUo0 580,p eAc 290,p eRed 3335,p ePy1 7395,m eTdH 2465,p uTo1 7975,p uTo3 5510,p uTfq 2465,p uFo1 1275,p uFo3 1885,p uLp1 3190,p uLp2 609,p uLp4 2349,p uCy 1740,p uPw1 7395,p uPw2 7395,p uPw3 7395,p uPw4 7395,p uLo1 4930,p uNy1 4930,p uL0 4930,p uMpd 435,p uMru 435],lf [m eC2 3,m eC5 12,m eLm 15,m eNy 96,m eNhw 96,m eWa0 18,m eYa0 12,p eUf3 6,m eTd3 1,m eTd0 1,p eQm 7,p eUo3 6,p eUoY 6,m eAc 6,p eRed 12,p ePy1 1,m eTdH 12,p uTo1 18,p uTo3 6,p uTfq 12,p uFo3 11,p uE2 12,p uPyA 1,p uLo1 24,p uNy1 24,p uL0 24,p uMpd 7,p uMru 5],lf [m eC2 3,m eC5 12,m eLm 15,m eNy 96,m eNhw 96,m eWa0 18,m eYa0 12,p eUf3 6,m eTd3 1,m eTd0 1,p eQm 7,p eUo3 6,p eUoY 6,m eAc 6,p eRed 12,p ePy1 1,m eTdH 12,p uTo1 18,p uTo3 6,p uTfq 12,p uFo3 11,p uE2 12,p uPyA 1,p uLo1 24,p uNy1 24,p uL0 24,p uMpd 7,p uMru 5],lf [p eC0 1,m eNhw 1,m eWa0 1,p eQm 1,m eTdH 1,p uTo1 1,p uTfc 1],lf [p eC0 1,m eNhw 1,m eWa0 1,p eQm 1,m eTdH 1,p uTo1 1,p uTfc 1],lf [p eC0 1,m eNhw 1,m eWa0 1,p eQm 1,m eTdH 1,p uTo1 1,p uTfq 1]]
private lemma ok_1_12_1_2 : checkBucket 1 12 1 2 t_1_12_1_2 = true := by decide +kernel
private def t_1_12_1_3 : CertTree := lf [p eC1 315,m eLm 522,m eNy 11952,m eNhw 15624,p eWaU 654,p eYaU 213,p eUf3 1164,m eTd3 816,m eQ0 885,p eQ3 87,m eQs 174,p eTdY 648,m eAc 390,p eRed 1302,p ePy1 603,p uFo1 816,p uFo3 822,p uLp1 2484,p uLp2 174,p uLp3 87,p uLp4 87,p uCr5 87,p uE2 234,p uPw2 26,p uPw3 366,p uPw4 366,p uPy1 26,p uPy2 71,p uPy3 340,p uPy6 269,p uPyA 237,p uU13 408,p uLo1 2691,p uNy1 2604,p uL0 2691,p uMpd 1449]
private lemma ok_1_12_1_3 : checkBucket 1 12 1 3 t_1_12_1_3 = true := by decide +kernel
private def t_1_12_2_0 : CertTree := lf [m eC3 2,p eQm 2,m eFy 1,p uNy1 2]
private lemma ok_1_12_2_0 : checkBucket 1 12 2 0 t_1_12_2_0 = true := by decide +kernel
private def t_1_12_2_1 : CertTree := CertTree.c0 [lf [m eNy 1,p eYa0 1],lf [m eNhw 1,p eWa0 1],lf [p eC0 7449,p eC2 11880,m eC3 3909,m eLm 11880,m eNy 11880,m eNhw 4368,p eWa0 11880,m eYa0 1332,p eUf3 815,m eTd3 815,m eTd0 815,p eQ0 2610,p eQ3 2610,m eQs 2610,p eQm 5058,p eUo3 815,p eUo0 1169,m eTdY 2071,m eUoY 161,p eAc 665,p eRed 1209,m eFy 8274,p ePy1 7512,p uTo1 3942,p uTo3 3942,p uFo3 1056,p uLp2 2148,p uLp4 2148,p uCy 1008,p uFp0 4134,p uC01 837,p uC03 11880,p uC04 11880,p uPw1 7020,p uPw2 7020,p uPw3 7236,p uPw4 7512,p uPy3 216,p uPy6 492,p uPy8 2676,p uPy9 276,p uP66 1830,p uU13 252,p uLo1 2418,p uNy1 11880,p uL0 2418,p uMpd 150],lf [m eLm 16830,m eNy 62064,m eNhw 46548,m eYa0 7758,p eUf3 4675,m eTd3 935,m eQ0 226,p eQ3 709,m eQs 1134,p eQm 11588,p eUo0 5610,p eTdY 226,p eUoY 2374,m eAc 2148,p eRed 7984,m eFy 9277,p uFo1 4675,p uFo3 7758,p uLp3 226,p uLp4 1161,p uCy 452,p uFp0 18102,p uCr4 935,p uC03 15516,p uPy8 2586,p uP66 1293,p uLo1 15516,p uNy1 15516,p uL0 15516,p uMpd 3508,p uMru 2890],lf [p eC1 162,p eC2 474,m eLm 558,m eNy 1296,m eNhw 324,p eWa0 81,p eUf3 262,m eTd3 181,m eTd0 103,p eQ0 84,p eQ3 162,m eQs 162,p eQm 333,p eUo3 100,p eUo0 178,m eTdY 62,m eUoY 100,p eAc 139,p eRed 120,m eFy 525,p ePy1 243,p uTo1 243,p uTo3 81,p uCo2 162,p uCrL 162,p uR31 162,p uFo1 81,p uLp1 84,p uLp4 78,p uCy 78,p uFp0 486,p uPw1 162,p uPw2 243,p uPw3 162,p uPw4 243,p uPy8 108,p uPy9 81,p uP55 108,p uP66 162,p uU04 81,p uLo1 162,p uNy1 648,p uL0 162,p uMpd 42],lf [p eC0 4,p eC1 2,p eC2 2,p eC3 3,p eC4 6,m eC5 58,m eLm 252,m eNy 868,m eNhw 570,m eYa0 99,p eUf3 136,m eTd3 85,m eTd0 41,m eQ0 34,p eQ3 9,m eQs 13,p eQm 64,p eUo3 18,p eUo0 122,m eUoY 26,p eAc 44,p eRed 116,m eFy 211,p ePy1 159,p uTo1 47,p uTo3 38,p uCo2 9,p uCrL 9,p uR31 53,p uR01 44,p uWy1 44,p uFo1 99,p uFo3 23,p uLp1 102,p uLp4 43,p uCy 34,p uFp0 100,p uPw1 84,p uPw2 121,p uPw3 84,p uPw4 159,p uPy6 39,p uPy8 37,p uPy9 76,p uP55 12,p uP66 69,p uU04 19,p uLo1 198,p uNy1 250,p uL0 145,p uMpd 45,p uMru 24],lf [m eC5 24570,m eLm 69996,m eNy 196560,m eNhw 137592,m eYa0 24570,p eUf3 13504,m eTd3 5064,m eQ0 279,p eQ3 4785,m eQs 4785,p eQm 23354,p eUo3 13504,p eUo0 18568,p eTdY 279,p eUoY 6281,m eAc 3620,p eRed 27231,m eFy 31326,p uTo1 9828,p uCo2 9828,p uCrL 9828,p uR31 19656,p uR01 9828,p uWy1 9828,p uFo3 24570,p uLp1 24420,p uLp3 5043,p uLp4 10107,p uCy 5322,p uFp0 37674,p uPy8 8190,p uP66 4095,p uLo1 49140,p uNy1 49140,p uL0 29484,p uMpd 8684,p uMru 8440],lf [m eC3 2,p eYa0 3,p eQm 2,m eFy 1,p uFp0 2,p uP55 1,p uP66 1],lf [m eC5 72072,m eLm 132195,m eNy 386568,m eNhw 148239,m eYa0 45864,p eUf3 44686,m eTd3 27411,m eTd0 11268,m eQ0 8388,p eQ3 7755,m eQs 7755,p eQm 20189,p eUo3 25030,p eUo0 46087,m eUoY 1663,p eAc 9760,p eRed 53961,m eFy 78531,p ePy1 64701,p uTo1 25389,p uTo3 9828,p uCo2 15561,p uCrL 15561,p uR31 15561,p uFo1 14742,p uFo3 26208,p uLp1 60024,p uLp3 7806,p uLp4 23949,p uCy 16194,p uFp0 40950,p uPw1 45045,p uPw2 64701,p uPw3 45045,p uPw4 64701,p uPy8 19656,p uPy9 19656,p uP55 13104,p uP66 22932,p uU04 4914,p uLo1 91728,p uNy1 95004,p uL0 76167,p uMpd 17651,p uMru 12361],lf [m eC5 49140,m eLm 69996,m eNy 196560,m eNhw 137592,m eYa0 24570,p eUf3 13504,m eTd3 5064,m eQ0 279,p eQ3 4785,m eQs 4785,p eQm 23354,p eUo3 13504,p eUo0 18568,p eTdY 279,p eUoY 6281,m eAc 3620,p eRed 27231,m eFy 31326,p uTo1 9828,p uCo2 9828,p uCrL 9828,p uR31 19656,p uR01 9828,p uWy1 9828,p uFo3 24570,p uLp1 24420,p uLp3 5043,p uLp4 10107,p uCy 5322,p uFp0 37674,p uPy8 8190,p uP66 4095,p uLo1 49140,p uNy1 49140,p uL0 29484,p uMpd 8684,p uMru 8440],lf [p eC2 222,m eC5 1704,m eLm 2394,m eNy 7158,m eNhw 2499,m eYa0 1080,p eUf3 608,m eTd3 228,m eQ0 228,p eQm 430,p eUo3 608,p eUo0 836,p eUoY 244,m eAc 73,p eRed 342,m eFy 1317,p ePy1 114,p uTo1 228,p uCo2 228,p uCrL 228,p uR31 228,p uFo3 738,p uLp3 114,p uLp4 342,p uCy 342,p uFp0 1836,p uPw4 114,p uPy6 114,p uPy8 360,p uPy9 114,p uP66 294,p uLo1 1023,p uNy1 1704,p uL0 228,p uHiy 681,p uMpd 301,p uMru 380],lf [m eC5 41448,m eLm 41124,m eNy 82896,m eNhw 165792,m eWa0 10362,m eYa0 10362,p eUf3 10744,m eTd3 3288,m eQ0 324,p eQ3 2964,m eQs 3906,p eQm 27092,p eUo3 382,p eUo0 3670,p eTdY 324,m eUoY 3346,p eAc 3508,p eRed 10524,m eFy 20886,p ePy1 20724,p uTo1 10362,p uTo3 10362,p uR32 20724,p uR01 20724,p uWy2 20724,p uFo1 10362,p uFo3 10362,p uLp1 41124,p uLp4 3288,p uCy 324,p uCr4 2964,p uPw1 20724,p uPw2 20724,p uPw3 20724,p uPw4 20724,p uPy8 3454,p uP66 1727,p uLo1 20724,p uNy1 37994,p uL0 20724,p uMpd 722,p uMru 5572],lf [m eC5 2184,m eLm 7734,m eNy 18288,m eNhw 9144,m eWa0 3082,m eYa0 2286,p eUf3 1130,m eTd3 504,m eTd0 76,p eQ0 76,p eQ3 504,m eQs 504,p eQm 868,p eUo3 1130,p eUoY 652,m eAc 180,p eRed 2758,m eFy 3139,p uTo1 3082,p uTo3 1558,p uCo2 1524,p uCrL 1524,p uR31 1524,p uFo3 2286,p uLp1 2620,p uLp3 1020,p uLp4 1448,p uCy 944,p uFp0 3810,p uPy8 762,p uP66 381,p uLo1 4572,p uNy1 4572,p uL0 3048,p uMpd 684,p uMru 626],lf [p eC3 2,m eC5 14300400,m eLm 53226930,m eNy 128703600,m eNhw 62753520,m eWa0 20980930,m eYa0 16087950,p eUf3 8082530,m eTd3 3238620,p eQ3 3238620,m eQs 3238620,p eQm 6953920,p eUo3 8082530,p eUoY 4766800,m eAc 1556220,p eRed 17700250,m eFy 21979854,p uTo1 20980930,p uTo3 11321150,p uCo2 9659780,p uCrL 9659780,p uR31 9659780,p uFo3 16087950,p uLp1 16080940,p uLp3 6421160,p uLp4 9659780,p uCy 6421160,p uFp0 27878770,p uPy8 5362650,p uP66 2681325,p uLo1 30577620,p uNy1 32175900,p uL0 19319560,p uHiy 1598280,p uMpd 4794840,p uMru 4843910]]
private lemma ok_1_12_2_1 : checkBucket 1 12 2 1 t_1_12_2_1 = true := by decide +kernel
private def t_1_12_2_2 : CertTree := lf [p eC0 2785,p eC2 7735,m eLm 5340,m eNy 7120,m eNhw 4655,p eWaU 300,p eUf3 264,m eTd3 216,p eTd0 460,p eQ0 835,p eQ3 1756,m eQs 1780,m eQm 300,m eTdY 1540,m eUoY 240,p eAc 240,p eRed 445,m eFy 1010,p ePy1 540,m eTdH 540,p uTo1 1180,p uTo3 240,p uCo2 400,p uTfq 540,p uCrL 400,p uR31 400,p uFo1 264,p uLp1 1080,p uLp2 1006,p uLp3 540,p uLp4 866,p uEp 45,p uC01 40,p uPw3 540,p uPw4 540,p uPy3 540,p uPy6 540,p uPy8 50,p uP66 565,p uU13 405,p uLo1 890,p uNy1 890,p uL0 490]
private lemma ok_1_12_2_2 : checkBucket 1 12 2 2 t_1_12_2_2 = true := by decide +kernel
private def t_1_12_2_3 : CertTree := lf [p eC2 26775889,p eC3 1142,m eNy 162856092,m eNhw 270693234,p eUf3 5868688,m eTd3 5868688,p eTd0 11003790,p eQm 5868688,p eUo3 5868688,m eUo0 11003790,p eTdY 9414496,m eAc 5501895,p ePy1 2322736,p uFo3 9414496,p uLp1 22741166,p uLp6 14304927,p uEp 2934344,p uPyA 2322736,p uU13 13204548,p uLo1 14304927,p uL0 14304927,p uMpd 27509475]
private lemma ok_1_12_2_3 : checkBucket 1 12 2 3 t_1_12_2_3 = true := by decide +kernel
private def t_1_12_3_0 : CertTree := lf [p eC1 2005,p eC2 23115,m eLm 23634,m eNy 90072,p eUf3 1235,m eTd3 425,m eTd0 3698,p eQ0 2382,p eQ3 6156,m eQs 6156,p eQm 7227,p eUo0 3470,m eTdY 304,p eUoY 304,p eAc 1583,p eRed 1887,m eFy 15819,p eTdH 7776,p uTo3 7776,p uFo1 425,p uFo3 6156,p uLp1 2382,p uLp2 3078,p uLp4 6852,p uCy 3774,p uC01 1296,p uPy6 3132,p uPy8 3456,p uP66 4860,p uU04 1296,p uLo1 9072,p uNy1 18144,p uHiy 9072,p uMpd 5889]
private lemma ok_1_12_3_0 : checkBucket 1 12 3 0 t_1_12_3_0 = true := by decide +kernel
private def t_1_12_3_1 : CertTree := lf [p eC0 980,p eC1 5138,p eC2 10857,m eLm 9396,m eNy 28896,m eNhw 8568,p eWaU 1370,p eUf3 1740,m eTd0 614,p eQ0 2088,p eQ3 3132,m eQs 3132,p eQm 2164,m eUo3 82,p eUo0 808,m eTdY 2038,m eUoY 482,p eAc 482,p eRed 3873,m eFy 2857,p ePy1 28,p eTdH 100,p uTo1 2330,p uTo3 850,p uCo2 1580,p uCrL 1580,p uR31 1580,p uFo1 82,p uFo3 612,p uLp1 2088,p uLp2 238,p uLp3 1044,p uLp4 1566,p uFp0 2498,p uCr2 792,p uC01 261,p uC06 218,p uPw4 28,p uPy6 28,p uPy8 696,p uPy9 28,p uP66 376,p uU13 348,p uRu4 696,p uLo1 4962,p uNy1 4962,p uL0 2590,p uMpd 1176]
private lemma ok_1_12_3_1 : checkBucket 1 12 3 1 t_1_12_3_1 = true := by decide +kernel
private def t_1_12_3_2 : CertTree := lf [p eC2 42,m eLm 12,m eNy 208,m eNhw 208,p eTd0 4,p eQ3 4,m eQs 4,m eQm 2,m eTdY 4,p eRed 26,p uLp4 2,p uCr4 2,p uRu4 13,p uMpd 24]
private lemma ok_1_12_3_2 : checkBucket 1 12 3 2 t_1_12_3_2 = true := by decide +kernel
private def t_1_12_3_3 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_1_12_3_3 : checkBucket 1 12 3 3 t_1_12_3_3 = true := by decide +kernel
private def t_1_12_4_0 : CertTree := lf [p eC0 6,p eC1 1692,p eC2 146,m eLm 3025,m eNy 18789,p eWaU 215,p eUf3 563,m eTd0 759,m eQ0 408,p eQ3 478,m eQs 478,p eUo0 1109,p eTdY 200,p eUoY 183,p eAc 267,p eRed 2973,m eFy 1911,p uTo1 818,p uTo3 818,p uFo3 862,p uLp1 211,p uLp4 1140,p uCy 902,p uCr4 239,p uC01 108,p uPy8 287,p uP66 144,p uRu4 603,p uLo1 2634,p uNy1 2634,p uMpd 1377]
private lemma ok_1_12_4_0 : checkBucket 1 12 4 0 t_1_12_4_0 = true := by decide +kernel
private def t_1_12_4_1 : CertTree := lf [p eC0 7,p eC1 2,p eC2 35,p eC3 2,p eC4 4,p eC5 3,m eLm 18,m eNy 177,m eNhw 80,p eUf3 1,m eTd0 6,m eQ0 1,p eQ3 5,m eQs 5,m eUo3 4,p eUo0 12,m eTdY 6,p eUoY 1,p eRed 26,m eFy 8,p uLp4 5,p uCy 1,p uEp 3,p uCr2 5,p uRu4 9,p uLo1 15,p uNy1 15,p uL0 10,p uMpd 15]
private lemma ok_1_12_4_1 : checkBucket 1 12 4 1 t_1_12_4_1 = true := by decide +kernel
private def t_1_12_4_2 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_1_12_4_2 : checkBucket 1 12 4 2 t_1_12_4_2 = true := by decide +kernel
private def t_1_12_4_3 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_1_12_4_3 : checkBucket 1 12 4 3 t_1_12_4_3 = true := by decide +kernel
private def t_1_12_5_0 : CertTree := lf [m eC0 528,p eC1 486,p eC2 1134,p eC3 1134,m eLm 954,m eNy 1134,p eNhw 1134,p eUf3 275,m eTd3 167,m eTd0 212,p eQ0 367,p eQ3 403,m eQs 403,p eQm 471,p eUo3 248,p eUo0 248,m eTdY 155,m eUoY 220,p eAc 248,p eRed 137,m eFy 234,m ePy1 1134,p uTf3 1134,p uTfc 1134,p uCfC 1134,p uTfn 1134,p uR32 1134,p uR33 1134,p uR01 1134,p uR02 1134,p uFo3 28,p uLp1 558,p uLp2 360,p uLp3 28,p uLp4 28,p uCy 56,p uCr2 18,p uP55 206,p uP66 206,p uRu4 27,p uLo1 110,p uLo2 55]
private lemma ok_1_12_5_0 : checkBucket 1 12 5 0 t_1_12_5_0 = true := by decide +kernel
private def t_1_12_5_1 : CertTree := lf [m eC0 6,p eC2 6,m eNy 48,m eNhw 42,p eRed 6,p uEp 2,p uRu4 3,p uMpd 6]
private lemma ok_1_12_5_1 : checkBucket 1 12 5 1 t_1_12_5_1 = true := by decide +kernel
private def t_1_12_5_2 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_1_12_5_2 : checkBucket 1 12 5 2 t_1_12_5_2 = true := by decide +kernel
private def t_1_12_5_3 : CertTree := lf [p eC2 2,m eNy 16,m eNhw 18,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_1_12_5_3 : checkBucket 1 12 5 3 t_1_12_5_3 = true := by decide +kernel
private def t_1_12_6_0 : CertTree := lf [p eC0 6,p eC2 3,m eNy 60,p eYaU 1,m eTd3 1,m eTd0 1,p eQ3 1,m eQs 1,p eUo3 1,p eUo0 2,p eTdY 2,p eRed 6,m eFy 2,p uCy 4,p uCr4 1,p uRu4 2,p uY35 1,p uWuf 1,p uMpd 6]
private lemma ok_1_12_6_0 : checkBucket 1 12 6 0 t_1_12_6_0 = true := by decide +kernel
private def t_1_12_6_1 : CertTree := lf [p eC3 7,p eC4 6,p eC5 3,m eNy 60016,p eYaU 373,m eTd3 1291,m eTd0 1398,p eQ3 625,m eQs 625,p eUo3 1401,p eUo0 2785,p eTdY 1398,p eUoY 1378,p eAc 331,p eRed 6565,m eFy 2081,p uLp4 638,p uCy 4163,p uEp 126,p uCr2 638,p uC01 47,p uRu4 2242,p uY35 702,p uWuf 1401,p uMpd 5863,p uMru 111]
private lemma ok_1_12_6_1 : checkBucket 1 12 6 1 t_1_12_6_1 = true := by decide +kernel
private def t_1_12_6_2 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_1_12_6_2 : checkBucket 1 12 6 2 t_1_12_6_2 = true := by decide +kernel
private def t_1_12_6_3 : CertTree := lf [p eC2 2,m eNy 16,m eNhw 18,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_1_12_6_3 : checkBucket 1 12 6 3 t_1_12_6_3 = true := by decide +kernel
private def t_1_13_0_0 : CertTree := lf [m eC3 3,p uK6 1]
private lemma ok_1_13_0_0 : checkBucket 1 13 0 0 t_1_13_0_0 = true := by decide +kernel
private def t_1_13_0_1 : CertTree := lf [m eC3 1,p eQm 1,p uFp0 1]
private lemma ok_1_13_0_1 : checkBucket 1 13 0 1 t_1_13_0_1 = true := by decide +kernel
private def t_1_13_0_2 : CertTree := CertTree.c0 [lf [m eNhw 1,p eWa0 1],lf [m eNhw 1,p eWa0 1],lf [m eLm 198,m eNhw 882,m eYa0 111,m eTd0 50,p eUo0 38,p eTdY 50,p eUoY 61,m eAc 25,p ePy1 84,p uTo1 84,p uTo3 84,p uFo3 111,p uLp2 27,p uLp3 27,p uLp4 63,p uLp6 138,p uCy 72,p uFp0 21,p uCr2 9,p uC03 204,p uPw1 84,p uPw2 84,p uPw3 84,p uPw4 84,p uLo1 75,p uL0 75,p uMpd 75],lf [p eC0 1105506740,p eC1 224837613,p eC2 11463041700,p eC3 220885900,p eC4 119672510,p eC5 59459400,m eLm 15054062400,m eNhw 206993358000,m eYa0 20699335800,m eTd0 5854357600,m eQ0 2498195700,p eQm 5645273400,p eUo0 10867151295,p eTdY 8359347150,p eUoY 12331519200,m eAc 9823413600,p uFo3 20699335800,p uLp3 2498195700,p uLp4 4996391400,p uCy 4996391400,p uCr4 2498195700,p uCr5 23183256096,p uC03 41398671600,p uLo1 18111918825,p uL0 18111918825,p uMpd 18111918825],lf [m eNhw 1,p eWa0 1],lf [p eC0 108,m eC5 48,m eLm 234,m eNhw 204,m eYa0 35,p eUf3 35,m eTd3 5,m eTd0 8,p eQ0 3,m eQs 3,p eQm 30,p eUo3 2,p eUo0 32,p eTdY 5,p eAc 8,m eRed 27,p ePy1 153,m eTdH 51,p uTo1 153,p uTo3 102,p uTfq 51,p uFo1 33,p uFo3 35,p uLp1 54,p uLp4 48,p uLp6 102,p uCy 48,p uPw1 153,p uPw2 153,p uPw3 153,p uPw4 153,p uMru 24],lf [p eC0 85663140,p eC1 77759385,p eC2 10626420350,p eC4 59778125,m eC5 19294083270,m eLm 14056467425,m eNhw 154957420800,m eYa0 19369677600,m eTd0 5463242400,m eQ0 2341389600,p eQm 5288883600,p eUo0 10146021600,p eTdY 7812436632,p eUoY 11541099570,m eAc 9191101920,p uFo3 19369677600,p uLp3 2341389600,p uLp4 4682779200,p uCy 4682779200,p uEp 12913118400,p uCr4 2341389600,p uCr5 21724422720,p uC03 12913118400,p uLo1 17015723725,p uL0 17015723725,p uMpd 17015723725],lf [p eC2 42,m eC5 198,m eLm 156,m eNhw 1101,p eUf3 40,m eTd3 12,p eQm 11,p eUo3 40,p eUo0 52,p eTdY 12,m eUoY 40,m eAc 47,p eRed 12,m eTdH 111,p uTo1 111,p uTfq 111,p uLp3 12,p uLp4 24,p uCy 24,p uCr4 12,p uC02 99,p uMpd 59,p uMru 28],lf [p eC0 4,m eLm 63,m eNhw 77,m eWa0 10,m eYa0 10,p eUf3 10,p eQm 7,p eUo3 10,m eRed 10,p ePy1 36,m eTdH 14,p uTo1 46,p uTo3 32,p uTfq 14,p uFo3 10,p uLp1 14,p uLp4 11,p uLp6 31,p uCy 11,p uEp 3,p uPw1 36,p uPw2 36,p uPw3 36,p uPw4 36,p uMru 10],lf [p eC2 61,m eC5 204,m eLm 42,m eNhw 824,m eWa0 59,m eYa0 102,m eTd0 36,m eQ0 7,p eQm 60,p eUo0 50,p eTdY 43,p eUoY 59,m eAc 52,m eTdH 59,p uTo1 59,p uTfq 59,p uFo3 102,p uLp3 7,p uLp4 14,p uLp6 109,p uCy 14,p uEp 51,p uCr4 7,p uE2 51,p uLo1 95,p uL0 95,p uMpd 95],lf [p eC2 108,m eC5 396,m eLm 144,m eNhw 1485,m eYa0 198,m eTd0 56,m eQ0 24,p eQm 54,p eUo0 104,p eTdY 80,p eUoY 118,m eAc 94,p uFo3 198,p uLp3 24,p uLp4 48,p uCy 48,p uEp 99,p uCr4 24,p uCr5 222,p uE2 99,p uLo1 174,p uL0 174,p uMpd 174],lf [p eC0 31,m eC5 10,m eLm 51,m eNhw 55,m eWa0 17,p eUf3 6,p eQm 2,p eUo3 6,m eUoY 6,m eRed 6,p ePy1 26,m eTdH 15,p uTo1 43,p uTo3 28,p uTfq 15,p uLp1 4,p uLp4 11,p uLp6 23,p uCy 11,p uEp 4,p uPw1 26,p uPw2 26,p uPw3 26,p uPw4 26,p uMru 6],lf [p eC2 120,m eC5 600,m eLm 240,m eNhw 1565,m eWa0 400,m eYa0 80,p eUf3 80,p eQm 100,p eUo3 80,m eAc 100,m eTdH 180,p uTo1 260,p uTo3 80,p uTfq 180,p uFo3 80,p uLp6 166,p uEp 83,p uE2 83,p uC02 14,p uLo1 166,p uL0 166,p uMpd 100,p uMru 80],lf [p eC2 120,m eC5 300,m eNhw 1505,m eWa0 400,m eYa0 180,m eTd0 80,p eQm 180,p eTdY 80,p eUoY 100,m eAc 100,m eTdH 100,p uTo1 180,p uTo3 80,p uTfq 100,p uFo3 180,p uEp 79,p uCr5 158,p uE2 79,p uC02 22,p uLo1 158,p uL0 158,p uMpd 180]]
private lemma ok_1_13_0_2 : checkBucket 1 13 0 2 t_1_13_0_2 = true := by decide +kernel
private def t_1_13_0_3 : CertTree := lf [p eC2 66,m eLm 77,m eNhw 1256,p eWaU 88,p eYaU 41,p eUf3 5,m eTd0 13,m eQ0 51,p eQm 32,m eUo3 16,p eTdY 64,m eAc 65,p ePy1 20,p uTo1 64,p uTo3 64,p uFo3 64,p uLp1 46,p uLp2 8,p uLp4 34,p uLp6 158,p uCy 26,p uEp 81,p uCr5 12,p uE2 25,p uC01 11,p uPw3 20,p uPw4 20,p uPy2 20,p uPy3 20,p uU13 3,p uRu4 7,p uLo1 115,p uL0 115,p uMpd 129]
private lemma ok_1_13_0_3 : checkBucket 1 13 0 3 t_1_13_0_3 = true := by decide +kernel
private def t_1_13_1_0 : CertTree := lf [m eC3 3,p uK6 1]
private lemma ok_1_13_1_0 : checkBucket 1 13 1 0 t_1_13_1_0 = true := by decide +kernel
private def t_1_13_1_1 : CertTree := lf [m eC3 1,p eQm 1,p uFp0 1]
private lemma ok_1_13_1_1 : checkBucket 1 13 1 1 t_1_13_1_1 = true := by decide +kernel
private def t_1_13_1_2 : CertTree := lf [m eLm 7980,m eNy 38940,m eNhw 36201,p eWaU 3793,p eYaU 2320,p eUf3 2596,m eTd3 364,p eQ3 364,m eQs 600,p eQm 2950,p eUo0 1773,m eAc 2170,p eRed 4980,p ePy1 1860,m eTdH 4350,p uTo1 5537,p uTo3 1187,p uTfq 4350,p uFo1 2596,p uFo3 2360,p uLp1 1260,p uLp4 364,p uCy 300,p uCr4 64,p uE2 3639,p uC01 150,p uC06 822,p uPw3 1860,p uPw4 1860,p uPy2 1860,p uPy3 1860,p uLo1 9660,p uNy1 9660,p uL0 9660,p uMpd 2770,p uMru 1760]
private lemma ok_1_13_1_2 : checkBucket 1 13 1 2 t_1_13_1_2 = true := by decide +kernel
private def t_1_13_1_3 : CertTree := lf [p eC2 720,m eLm 120,m eNy 6702,m eNhw 13104,p eWaU 870,p eYaU 570,p eTd0 80,m eQ0 400,p eQm 600,p eTdY 720,m eAc 720,p uFo3 720,p uLp1 1080,p uLp4 40,p uLp6 1089,p uCy 40,p uEp 509,p uC01 87,p uU13 304,p uLo1 1049,p uL0 1049,p uMpd 1440]
private lemma ok_1_13_1_3 : checkBucket 1 13 1 3 t_1_13_1_3 = true := by decide +kernel
private def t_1_13_2_0 : CertTree := lf [m eC3 2,p eQm 2,m eFy 1,p uNy1 2]
private lemma ok_1_13_2_0 : checkBucket 1 13 2 0 t_1_13_2_0 = true := by decide +kernel
private def t_1_13_2_1 : CertTree := lf [p eC2 2,p eC3 2,p eC4 2,m eLm 102,m eNy 260,m eNhw 95,p eWaU 4,p eUf3 16,m eTd3 3,m eTd0 1,p eQ0 1,p eQ3 5,m eQs 5,p eQm 8,p eUoY 13,m eAc 4,p eRed 19,m eFy 45,p ePy1 2,p uTo1 43,p uTo3 35,p uCo2 8,p uCrL 8,p uR31 8,p uFo1 16,p uFo3 29,p uLp3 9,p uLp4 19,p uCy 18,p uFp0 53,p uCr2 2,p uC01 4,p uPw3 2,p uPw4 2,p uPy3 2,p uPy6 2,p uPy8 11,p uP66 8,p uLo1 39,p uNy1 58,p uL0 10,p uHiy 18,p uMpd 10,p uMru 11]
private lemma ok_1_13_2_1 : checkBucket 1 13 2 1 t_1_13_2_1 = true := by decide +kernel
private def t_1_13_2_2 : CertTree := lf [p eC2 35,m eLm 96,m eNy 544,m eNhw 343,p eWaU 36,p eYaU 32,m eTd0 16,p eQ0 4,p eQ3 16,m eQs 16,p eTdY 12,m eAc 24,p eRed 65,m eFy 8,p uTo1 24,p uTo3 24,p uFo3 28,p uLp1 24,p uLp3 20,p uLp4 24,p uCy 16,p uCr2 28,p uE2 19,p uC01 4,p uC06 4,p uU13 7,p uRu4 4,p uLo1 98,p uNy1 98,p uL0 70,p uMpd 52]
private lemma ok_1_13_2_2 : checkBucket 1 13 2 2 t_1_13_2_2 = true := by decide +kernel
private def t_1_13_2_3 : CertTree := lf [p eC2 1764,m eLm 540,m eNy 14740,m eNhw 18470,p eWaU 400,p eYaU 320,p eTd0 360,m eQ0 360,p eTdY 420,m eAc 360,p eRed 1296,p ePy1 120,p uFo3 420,p uLp1 540,p uLp4 180,p uLp6 815,p uCy 180,p uEp 455,p uC01 40,p uPyA 120,p uU13 189,p uRu4 603,p uLo1 815,p uL0 815,p uMpd 2160]
private lemma ok_1_13_2_3 : checkBucket 1 13 2 3 t_1_13_2_3 = true := by decide +kernel
private def t_1_13_3_0 : CertTree := lf [p eC1 3,p eC2 4,p eC3 1,m eLm 265,m eNy 1250,p eWaU 59,p eUf3 25,m eTd0 44,m eQ0 23,p eQ3 17,m eQs 20,p eQm 53,p eUo0 111,p eTdY 51,p eUoY 39,p eRed 39,m eFy 205,p eTdH 39,p uTo3 39,p uFo1 25,p uFo3 130,p uLp1 12,p uLp4 86,p uCy 79,p uCr4 8,p uC01 16,p uPy6 17,p uPy8 43,p uP66 39,p uU04 13,p uLo1 127,p uNy1 254,p uHiy 127,p uMpd 87,p uMru 20]
private lemma ok_1_13_3_0 : checkBucket 1 13 3 0 t_1_13_3_0 = true := by decide +kernel
private def t_1_13_3_1 : CertTree := lf [p eC2 888,m eLm 3096,m eNy 20736,m eNhw 8292,p eWaU 1728,m eTd0 1348,p eQ3 84,m eQs 84,p eQm 591,p eUo0 2380,p eTdY 526,p eUoY 1118,m eAc 644,p eRed 1854,m eFy 1770,p uFo3 1728,p uLp3 474,p uLp4 990,p uCy 948,p uCr2 516,p uU13 432,p uRu4 432,p uLo1 1812,p uNy1 2592,p uL0 516,p uHiy 780,p uMpd 2076]
private lemma ok_1_13_3_1 : checkBucket 1 13 3 1 t_1_13_3_1 = true := by decide +kernel
private def t_1_13_3_2 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_1_13_3_2 : checkBucket 1 13 3 2 t_1_13_3_2 = true := by decide +kernel
private def t_1_13_3_3 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_1_13_3_3 : checkBucket 1 13 3 3 t_1_13_3_3 = true := by decide +kernel
private def t_1_13_4_0 : CertTree := lf [p eC1 3,m eLm 1176,m eNy 9331,p eUf3 15,m eTd0 374,m eQ0 327,p eQ3 32,m eQs 49,p eUo0 784,p eTdY 390,p eUoY 363,m eAc 117,p eRed 649,m eFy 886,p uTo1 146,p uTo3 146,p uFo3 817,p uLp4 524,p uCy 492,p uCr4 32,p uU13 204,p uRu4 168,p uLo1 707,p uNy1 1281,p uHiy 573,p uMpd 867,p uMru 15]
private lemma ok_1_13_4_0 : checkBucket 1 13 4 0 t_1_13_4_0 = true := by decide +kernel
private def t_1_13_4_1 : CertTree := lf [m eC0 6,p eC2 6,m eNy 48,m eNhw 42,p eRed 6,p uEp 2,p uRu4 3,p uMpd 6]
private lemma ok_1_13_4_1 : checkBucket 1 13 4 1 t_1_13_4_1 = true := by decide +kernel
private def t_1_13_4_2 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_1_13_4_2 : checkBucket 1 13 4 2 t_1_13_4_2 = true := by decide +kernel
private def t_1_13_4_3 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_1_13_4_3 : checkBucket 1 13 4 3 t_1_13_4_3 = true := by decide +kernel
private def t_1_13_5_0 : CertTree := lf [p eC2 6,p eC4 1,m eLm 12,m eNy 735,p eYaU 18,m eTd0 20,m eQ0 10,p eQ3 8,m eQs 8,p eUo0 39,p eTdY 30,p eAc 5,p eRed 55,m eFy 36,p uFo3 3,p uLp4 10,p uCy 46,p uCr2 1,p uCr4 9,p uC01 2,p uU13 1,p uRu4 23,p uY35 7,p uNy1 26,p uHiy 26,p uMpd 74]
private lemma ok_1_13_5_0 : checkBucket 1 13 5 0 t_1_13_5_0 = true := by decide +kernel
private def t_1_13_5_1 : CertTree := lf [m eC0 6,p eC2 6,m eNy 48,m eNhw 42,p eRed 6,p uEp 2,p uRu4 3,p uMpd 6]
private lemma ok_1_13_5_1 : checkBucket 1 13 5 1 t_1_13_5_1 = true := by decide +kernel
private def t_1_13_5_2 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_1_13_5_2 : checkBucket 1 13 5 2 t_1_13_5_2 = true := by decide +kernel
private def t_1_13_5_3 : CertTree := lf [p eC2 2,m eNy 16,m eNhw 18,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_1_13_5_3 : checkBucket 1 13 5 3 t_1_13_5_3 = true := by decide +kernel
private def t_1_13_6_0 : CertTree := lf [p eC2 8,m eNy 46,p eYaU 1,p eUo0 1,p eTdY 1,p eRed 5,m eFy 1,p uLp4 1,p uCy 2,p uRu4 2,p uMpd 5]
private lemma ok_1_13_6_0 : checkBucket 1 13 6 0 t_1_13_6_0 = true := by decide +kernel
private def t_1_13_6_1 : CertTree := lf [m eC0 6,p eC2 6,m eNy 48,p eRed 6,p uEp 2,p uRu4 3,p uMpd 6]
private lemma ok_1_13_6_1 : checkBucket 1 13 6 1 t_1_13_6_1 = true := by decide +kernel
private def t_1_13_6_2 : CertTree := lf [m eC0 6,p eC2 6,m eNy 48,m eNhw 42,p eRed 6,p uEp 2,p uRu4 3,p uMpd 6]
private lemma ok_1_13_6_2 : checkBucket 1 13 6 2 t_1_13_6_2 = true := by decide +kernel
private def t_1_13_6_3 : CertTree := lf [p eC2 2,m eNy 16,m eNhw 18,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_1_13_6_3 : checkBucket 1 13 6 3 t_1_13_6_3 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro qM Lm ny nhw hslice hval
  rcases hval with ⟨hqM, hLm1, hLm2, hny, hnhw⟩
  rcases hslice with ⟨rfl, hL12⟩
  simp only [show ¬(1 = 0) by decide, ite_false] at hLm2
  have hLm_ub : Lm ≤ 13 := by omega
  interval_cases Lm
  ·
    interval_cases ny <;> interval_cases nhw
    · exact ⟨t_1_12_0_0, ok_1_12_0_0⟩
    · exact ⟨t_1_12_0_1, ok_1_12_0_1⟩
    · exact ⟨t_1_12_0_2, ok_1_12_0_2⟩
    · exact ⟨t_1_12_0_3, ok_1_12_0_3⟩
    · exact ⟨t_1_12_1_0, ok_1_12_1_0⟩
    · exact ⟨t_1_12_1_1, ok_1_12_1_1⟩
    · exact ⟨t_1_12_1_2, ok_1_12_1_2⟩
    · exact ⟨t_1_12_1_3, ok_1_12_1_3⟩
    · exact ⟨t_1_12_2_0, ok_1_12_2_0⟩
    · exact ⟨t_1_12_2_1, ok_1_12_2_1⟩
    · exact ⟨t_1_12_2_2, ok_1_12_2_2⟩
    · exact ⟨t_1_12_2_3, ok_1_12_2_3⟩
    · exact ⟨t_1_12_3_0, ok_1_12_3_0⟩
    · exact ⟨t_1_12_3_1, ok_1_12_3_1⟩
    · exact ⟨t_1_12_3_2, ok_1_12_3_2⟩
    · exact ⟨t_1_12_3_3, ok_1_12_3_3⟩
    · exact ⟨t_1_12_4_0, ok_1_12_4_0⟩
    · exact ⟨t_1_12_4_1, ok_1_12_4_1⟩
    · exact ⟨t_1_12_4_2, ok_1_12_4_2⟩
    · exact ⟨t_1_12_4_3, ok_1_12_4_3⟩
    · exact ⟨t_1_12_5_0, ok_1_12_5_0⟩
    · exact ⟨t_1_12_5_1, ok_1_12_5_1⟩
    · exact ⟨t_1_12_5_2, ok_1_12_5_2⟩
    · exact ⟨t_1_12_5_3, ok_1_12_5_3⟩
    · exact ⟨t_1_12_6_0, ok_1_12_6_0⟩
    · exact ⟨t_1_12_6_1, ok_1_12_6_1⟩
    · exact ⟨t_1_12_6_2, ok_1_12_6_2⟩
    · exact ⟨t_1_12_6_3, ok_1_12_6_3⟩
  ·
    interval_cases ny <;> interval_cases nhw
    · exact ⟨t_1_13_0_0, ok_1_13_0_0⟩
    · exact ⟨t_1_13_0_1, ok_1_13_0_1⟩
    · exact ⟨t_1_13_0_2, ok_1_13_0_2⟩
    · exact ⟨t_1_13_0_3, ok_1_13_0_3⟩
    · exact ⟨t_1_13_1_0, ok_1_13_1_0⟩
    · exact ⟨t_1_13_1_1, ok_1_13_1_1⟩
    · exact ⟨t_1_13_1_2, ok_1_13_1_2⟩
    · exact ⟨t_1_13_1_3, ok_1_13_1_3⟩
    · exact ⟨t_1_13_2_0, ok_1_13_2_0⟩
    · exact ⟨t_1_13_2_1, ok_1_13_2_1⟩
    · exact ⟨t_1_13_2_2, ok_1_13_2_2⟩
    · exact ⟨t_1_13_2_3, ok_1_13_2_3⟩
    · exact ⟨t_1_13_3_0, ok_1_13_3_0⟩
    · exact ⟨t_1_13_3_1, ok_1_13_3_1⟩
    · exact ⟨t_1_13_3_2, ok_1_13_3_2⟩
    · exact ⟨t_1_13_3_3, ok_1_13_3_3⟩
    · exact ⟨t_1_13_4_0, ok_1_13_4_0⟩
    · exact ⟨t_1_13_4_1, ok_1_13_4_1⟩
    · exact ⟨t_1_13_4_2, ok_1_13_4_2⟩
    · exact ⟨t_1_13_4_3, ok_1_13_4_3⟩
    · exact ⟨t_1_13_5_0, ok_1_13_5_0⟩
    · exact ⟨t_1_13_5_1, ok_1_13_5_1⟩
    · exact ⟨t_1_13_5_2, ok_1_13_5_2⟩
    · exact ⟨t_1_13_5_3, ok_1_13_5_3⟩
    · exact ⟨t_1_13_6_0, ok_1_13_6_0⟩
    · exact ⟨t_1_13_6_1, ok_1_13_6_1⟩
    · exact ⟨t_1_13_6_2, ok_1_13_6_2⟩
    · exact ⟨t_1_13_6_3, ok_1_13_6_3⟩
