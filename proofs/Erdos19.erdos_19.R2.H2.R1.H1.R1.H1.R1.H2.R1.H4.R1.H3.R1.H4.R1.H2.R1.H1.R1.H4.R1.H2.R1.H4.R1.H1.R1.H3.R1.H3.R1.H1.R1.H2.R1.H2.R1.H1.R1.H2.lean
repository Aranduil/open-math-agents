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


private def t_0_8_0_0 : CertTree := lf [m eC3 1,p eQm 1]
private lemma ok_0_8_0_0 : checkBucket 0 8 0 0 t_0_8_0_0 = true := by decide +kernel
private def t_0_8_0_1 : CertTree := lf [m eC3 1,p eQm 1,p uFp0 1]
private lemma ok_0_8_0_1 : checkBucket 0 8 0 1 t_0_8_0_1 = true := by decide +kernel
private def t_0_8_0_2 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_0_8_0_2 : checkBucket 0 8 0 2 t_0_8_0_2 = true := by decide +kernel
private def t_0_8_0_3 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1,p eQm 1]
private lemma ok_0_8_0_3 : checkBucket 0 8 0 3 t_0_8_0_3 = true := by decide +kernel
private def t_0_8_1_0 : CertTree := lf [m eC3 1,p eQm 1]
private lemma ok_0_8_1_0 : checkBucket 0 8 1 0 t_0_8_1_0 = true := by decide +kernel
private def t_0_8_1_1 : CertTree := lf [m eC3 1,p eQm 1,p uFp0 1]
private lemma ok_0_8_1_1 : checkBucket 0 8 1 1 t_0_8_1_1 = true := by decide +kernel
private def t_0_8_1_2 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_0_8_1_2 : checkBucket 0 8 1 2 t_0_8_1_2 = true := by decide +kernel
private def t_0_8_1_3 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1,m eQ3 1]
private lemma ok_0_8_1_3 : checkBucket 0 8 1 3 t_0_8_1_3 = true := by decide +kernel
private def t_0_8_2_0 : CertTree := lf [m eC3 2,p eQm 2,m eFy 1,p uNy1 2]
private lemma ok_0_8_2_0 : checkBucket 0 8 2 0 t_0_8_2_0 = true := by decide +kernel
private def t_0_8_2_1 : CertTree := lf [m eC3 10,m eC4 4,p eLm 4,p eQm 2,m eFy 1,p uFp0 2,p uNy1 2]
private lemma ok_0_8_2_1 : checkBucket 0 8 2 1 t_0_8_2_1 = true := by decide +kernel
private def t_0_8_2_2 : CertTree := lf [m eC3 4,m eC4 2,p eLm 2,m eFy 1,p uNy1 2]
private lemma ok_0_8_2_2 : checkBucket 0 8 2 2 t_0_8_2_2 = true := by decide +kernel
private def t_0_8_2_3 : CertTree := lf [m eC3 4,m eC4 2,p eLm 2,m eQ3 2,m eFy 1,p uNy1 2]
private lemma ok_0_8_2_3 : checkBucket 0 8 2 3 t_0_8_2_3 = true := by decide +kernel
private def t_0_8_3_0 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_0_8_3_0 : checkBucket 0 8 3 0 t_0_8_3_0 = true := by decide +kernel
private def t_0_8_3_1 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1,p eQm 1]
private lemma ok_0_8_3_1 : checkBucket 0 8 3 1 t_0_8_3_1 = true := by decide +kernel
private def t_0_8_3_2_0 : CertTree := lf [m eNy 1,p eYa0 1]
private lemma ok_0_8_3_2_0 : checkC0Child 0 8 3 2 0 0 t_0_8_3_2_0 = true := by decide +kernel
private def t_0_8_3_2_1 : CertTree := lf [m eNhw 1,p eWa0 1]
private lemma ok_0_8_3_2_1 : checkC0Child 0 8 3 2 0 2 t_0_8_3_2_1 = true := by decide +kernel
private def t_0_8_3_2_2 : CertTree := lf [m eC0 139254800,p eC1 37426200,m eC2 55478613,m eC3 1082573940,m eC4 529695300,p eLm 529695300,m eNy 446059200,p eWa0 130100600,m eYa0 41818050,p eUf3 55757400,m eTd3 32461500,m eTd0 41818050,p eQm 278787000,p eTdY 27878700,p eRed 55757400,m eFy 62727075,p ePy1 167272200,p uTo1 27878700,p uCo2 27878700,p uCrL 27878700,p uR31 27878700,p uFo1 32461500,p uFo3 13939350,p uLp4 13939350,p uCr4 13939350,p uC03 111514800,p uPw1 167272200,p uPw2 167272200,p uPw3 162695100,p uPw4 167272200,p uPy5 4739379,p uPy8 13939350,p uP66 6969675,p uU13 13939350,p uLo1 111514800,p uNy1 111514800,p uL0 111514800,p uMpd 41818050]
private lemma ok_0_8_3_2_2 : checkC0Child 0 8 3 2 0 4 t_0_8_3_2_2 = true := by decide +kernel
private def t_0_8_3_2_3 : CertTree := lf [m eC0 3243,p eC2 78,m eC4 3663,p eLm 3771,m eNy 3600,m eNhw 1872,m eYa0 3186,p eUf3 1150,m eTd3 1024,m eTd0 1060,p eQm 1053,p eUo3 646,p eUo0 925,p eTdY 1024,m eUoY 646,p eAc 646,p eRed 450,m eFy 981,p uTo1 99,p uCo2 99,p uCrL 99,p uR31 135,p uR01 36,p uWy1 36,p uFo1 342,p uFo3 342,p uCr4 36,p uC03 972,p uPy8 1062,p uP66 531,p uU13 54,p uLo1 900,p uNy1 900,p uL0 900,p uMpd 414]
private lemma ok_0_8_3_2_3 : checkC0Child 0 8 3 2 0 6 t_0_8_3_2_3 = true := by decide +kernel
private def t_0_8_3_2_4 : CertTree := lf [m eNhw 1,p eWa0 1]
private lemma ok_0_8_3_2_4 : checkC0Child 0 8 3 2 1 1 t_0_8_3_2_4 = true := by decide +kernel
private def t_0_8_3_2_5 : CertTree := lf [m eC3 5,m eC4 3,p eLm 3,p eNhw 1,p eQm 1,p ePy1 1,m eTdH 1,p uTf2 1,p uTo1 1,p uPw1 1,p uPw2 1,p uPw3 1,p uPw4 1]
private lemma ok_0_8_3_2_5 : checkC0Child 0 8 3 2 1 3 t_0_8_3_2_5 = true := by decide +kernel
private def t_0_8_3_2_6 : CertTree := wS [lf [m eC0 96,p eLm 204,m eNy 900,m eNhw 1436,p eUf3 24,m eTd3 140,m eTd0 68,p eQm 80,p eUo0 12,p eTdY 56,m eUoY 12,p eAc 12,p eRed 88,m eFy 12,p eW0 276,p eW1 276,p eW51 256,p uR31 12,p uLp4 12,p uCr4 24,p uP55 12,p uP66 12,p uU04 9,p uRu4 44,p uWuf 116,p uMpd 128,p wRc0 12,p wCr6 306,p wYra 12],lf [m eC0 288,m eC3 944,m eC4 372,p eLm 504,m eNy 828,m eNhw 1200,p eWa0 72,m eYa0 132,p eUf3 108,m eTd3 108,m eTd0 108,p eQm 192,p eUo3 48,p eUo0 48,p eTdY 48,p eUoY 24,p eAc 12,p eRed 48,m eFy 70,p ePy1 120,p eW0 192,p eW1 108,p uTo1 12,p uTo3 12,p uR31 144,p uR01 48,p uCy 72,p uCr4 48,p uPw4 120,p uPy8 44,p uP66 22,p uU04 15,p uU13 48,p uLo1 24,p uNy1 24,p uMpd 96,p wRc0 96,p wPc0 120,p wPc2 120,p wCa1 120,p wCr6 60,p wYr 132,p wYra 12],lf [m eC0 72,m eC3 147,m eC4 87,m eC5 24,p eLm 144,m eNy 228,m eYa0 36,p eUf3 44,m eTd3 41,m eTd0 44,p eQm 72,p eUo3 8,p eUo0 32,p eTdY 20,m eUoY 8,p eAc 8,p eRed 12,m eFy 6,p ePy1 24,m eW51 327,p uPy8 12,p uP66 6,p uU13 9,p uRu4 6,p uMpd 36,p wPc0 24,p wPc2 24,p wPc6 24,p wCr1 45,p wCa1 24],lf [m eC0 22,p eC1 12,m eC3 38,m eC4 12,p eLm 28,m eNy 52,m eNhw 60,p eWa0 16,m eYa0 4,p eUf3 6,m eTd3 6,m eTd0 6,m eQ3 12,p eUo3 2,p eUo0 2,p eTdY 6,p eUoY 2,p eRed 2,m eFy 2,p eW0 16,p eW51 10,p uR31 4,p uR01 2,p uCy 4,p uU04 1,p uU13 2,p uMpd 6,p wRc0 2,p wCr6 26,p wYra 4],lf [m eC0 66,m eC3 178,m eC4 64,p eLm 96,m eNy 152,m eNhw 136,p eWa0 20,m eYa0 28,p eUf3 18,m eTd3 18,m eTd0 18,m eQ3 36,p eUo3 6,p eUo0 6,p eTdY 10,p eUoY 6,p eRed 10,m eFy 10,p ePy1 28,m eW1 20,m eW51 44,p uTo1 8,p uTo3 8,p uR31 20,p uR01 10,p uCy 12,p uPw3 8,p uU04 1,p uU13 8,p uLo1 8,p uNy1 8,p uMpd 18,p wRc0 10,p wPc0 28,p wPc2 12,p wPc6 28,p wCa1 28,p wCa2 8,p wYr 16,p wYra 4],lf [m eC0 112,m eC2 26,m eC3 156,m eC4 44,p eLm 132,m eNy 156,m eNhw 360,m eYa0 4,p eUf3 28,m eTd3 28,m eTd0 28,m eQ3 60,p eTdY 28,p eUoY 4,m eAc 2,p eRed 2,m eFy 8,p eW0 32,p eW1 32,p eW51 60,p uR31 4,p uR33 28,p uR01 2,p uCy 4,p uPy8 12,p uP66 6,p uU04 7,p uMpd 30,p wRc0 30,p wCr6 84,p wYr 24,p wYra 8],lf [m eC0 339,m eC1 99,m eC3 3519,m eC4 763,m eC5 30,p eLm 1216,m eNy 1640,m eNhw 2108,m eYa0 270,p eUf3 99,m eTd3 99,m eTd0 99,m eQ3 414,p eUo0 19,p eTdY 69,p eUoY 205,m eAc 108,p eRed 207,m eFy 321,p ePy1 194,m eW0 80,p uR31 414,p uR01 207,p uCy 194,p uPy8 228,p uP66 114,p uLo1 220,p uNy1 220,p uMpd 207,p wRc0 207,p wPc0 194,p wPc2 194,p wPc6 194,p wCr1 4,p wCa1 194,p wYr 190,p wYra 224],lf [m eC0 456,m eC1 36,m eC3 2956,m eC4 828,m eC5 60,p eLm 1152,m eNy 1668,m eNhw 2040,m eYa0 228,p eUf3 128,m eTd3 128,m eTd0 128,m eQ3 408,p eUo3 92,p eUo0 56,p eTdY 68,p eUoY 148,m eAc 76,p eRed 204,m eFy 230,p ePy1 72,m eW1 72,p uR31 408,p uR01 204,p uCy 144,p uPy8 52,p uP66 26,p uU04 9,p uLo1 264,p uNy1 264,p uMpd 204,p wRc0 204,p wPc1 72,p wPc0 72,p wPc6 72,p wCa2 72,p wYr 144,p wYra 264],lf [m eC0 895583223,p eC1 384,m eC3 1091712766,m eC4 758576252,m eC5 149984305,p eLm 885488082,m eNy 1107581184,m eWa0 63455172,m eYa0 213440124,p eUf3 277376760,m eTd3 277376760,m eTd0 277376760,p eQm 426880248,p eUo3 277376760,p eUo0 213920845,p eTdY 127391065,m eUoY 63936540,p eAc 63936540,p eRed 44707053,m eFy 165848745,p ePy1 149984952,m eW0 1274872092,p uR31 31727586,p uR01 2884326,p uC01 18748119,p uPy8 242283384,p uP66 121141692,p uLo1 89414106,p uNy1 89414106,p uL0 57686520,p uMpd 213440124,p wRc0 28843260,p wPc1 149984952,p wPc2 149984952,p wPc6 149984952,p wP0 31727586,p wCa0 149984952,p wYra 31727586]]
private lemma ok_0_8_3_2_6 : checkC0Child 0 8 3 2 1 5 t_0_8_3_2_6 = true := by decide +kernel
private def t_0_8_3_2_7 : CertTree := lf [m eC3 4,m eC4 2,p eLm 2,m eNhw 2,p eYa0 3,p eQm 2,m eFy 1,m eTdH 2,p uTo1 2,p uTfc 2,p uP55 1,p uP66 1]
private lemma ok_0_8_3_2_7 : checkC0Child 0 8 3 2 2 0 t_0_8_3_2_7 = true := by decide +kernel
private def t_0_8_3_2_8 : CertTree := lf [m eC3 5,m eC4 3,p eLm 3,p eNhw 1,p eQm 1,p ePy1 1,m eTdH 1,p uTo1 1,p uTfc 1,p uPw1 1,p uPw2 1,p uPw3 1,p uPw4 1]
private lemma ok_0_8_3_2_8 : checkC0Child 0 8 3 2 2 2 t_0_8_3_2_8 = true := by decide +kernel
private def t_0_8_3_2_9 : CertTree := lf [m eC2 6,m eC3 174,m eC4 114,m eC5 36,p eLm 114,m eNy 144,m eNhw 78,m eWa0 42,m eYa0 18,p eUf3 14,m eTd3 14,m eTd0 14,p eQm 42,p eUo3 14,p eUo0 14,p eTdY 14,p eUoY 4,m eAc 4,m eFy 21,m eTdH 42,p uTo1 42,p uTfc 42,p uFo3 18,p uPy8 6,p uP66 3,p uLo1 18,p uNy1 36,p uHiy 18,p uMpd 18]
private lemma ok_0_8_3_2_9 : checkC0Child 0 8 3 2 2 4 t_0_8_3_2_9 = true := by decide +kernel
private def t_0_8_3_2_10 : CertTree := lf [p eC0 51,p eC2 87,m eC4 54,p eLm 54,m eNy 72,m eNhw 108,m eWa0 117,m eYa0 126,p eUf3 16,m eTd3 16,m eTd0 16,p eQm 18,p eUo3 16,p eUo0 7,p eTdY 16,m eUoY 7,p eAc 7,m eFy 9,m eTdH 18,p uTo1 27,p uTo3 9,p uTfc 18,p uFo3 9,p uC02 9,p uPy8 18,p uP66 9,p uMpd 9]
private lemma ok_0_8_3_2_10 : checkC0Child 0 8 3 2 2 6 t_0_8_3_2_10 = true := by decide +kernel
private def t_0_8_3_2_11 : CertTree := lf [p eC0 6,m eC2 3,m eC4 9,p eLm 9,m eNhw 9,m eWa0 9,p eUf3 1,m eTd3 1,m eTd0 1,p eQm 9,p eUo3 1,p eUo0 1,p eTdY 1,m eUoY 1,p eAc 1,m eTdH 9,p uTo1 9,p uTfq 9]
private lemma ok_0_8_3_2_11 : checkC0Child 0 8 3 2 3 1 t_0_8_3_2_11 = true := by decide +kernel
private def t_0_8_3_2_12 : CertTree := lf [p eC0 6,m eC2 3,m eC4 9,p eLm 9,m eNhw 9,m eWa0 9,p eUf3 1,m eTd3 1,m eTd0 1,p eQm 9,p eUo3 1,p eUo0 1,p eTdY 1,m eUoY 1,p eAc 1,m eTdH 9,p uTo1 9,p uTfc 9]
private lemma ok_0_8_3_2_12 : checkC0Child 0 8 3 2 3 3 t_0_8_3_2_12 = true := by decide +kernel
private def t_0_8_3_2_13 : CertTree := lf [p eC0 165232,p eC2 209328,p eC3 1,m eC4 151704,p eLm 151704,m eNy 301644,m eNhw 360738,m eWa0 400428,m eYa0 317520,p eUf3 53703,m eTd3 53703,m eTd0 53703,m eQ3 70560,p eQm 3528,p eUo3 53703,p eUo0 16660,p eTdY 48412,m eUoY 16660,p eAc 16660,m eFy 7056,p ePy1 5292,m eTdH 3528,p uTo1 40572,p uTo3 37044,p uTfc 3528,p uFo3 31752,p uC02 34398,p uPw2 5292,p uPw4 5292,p uPy8 14112,p uPy9 5292,p uP66 7056,p uU13 2646,p uMpd 37044]
private lemma ok_0_8_3_2_13 : checkC0Child 0 8 3 2 3 5 t_0_8_3_2_13 = true := by decide +kernel
private def t_0_8_3_2 : CertTree := CertTree.c0 [t_0_8_3_2_0,t_0_8_3_2_1,t_0_8_3_2_2,t_0_8_3_2_3,t_0_8_3_2_4,t_0_8_3_2_5,t_0_8_3_2_6,t_0_8_3_2_7,t_0_8_3_2_8,t_0_8_3_2_9,t_0_8_3_2_10,t_0_8_3_2_11,t_0_8_3_2_12,t_0_8_3_2_13]
private lemma ok_0_8_3_2 : checkBucket 0 8 3 2 t_0_8_3_2 = true := checkBucket_c0_14 0 8 3 2 t_0_8_3_2_0 t_0_8_3_2_1 t_0_8_3_2_2 t_0_8_3_2_3 t_0_8_3_2_4 t_0_8_3_2_5 t_0_8_3_2_6 t_0_8_3_2_7 t_0_8_3_2_8 t_0_8_3_2_9 t_0_8_3_2_10 t_0_8_3_2_11 t_0_8_3_2_12 t_0_8_3_2_13 ok_0_8_3_2_0 ok_0_8_3_2_1 ok_0_8_3_2_2 ok_0_8_3_2_3 ok_0_8_3_2_4 ok_0_8_3_2_5 ok_0_8_3_2_6 ok_0_8_3_2_7 ok_0_8_3_2_8 ok_0_8_3_2_9 ok_0_8_3_2_10 ok_0_8_3_2_11 ok_0_8_3_2_12 ok_0_8_3_2_13
private def t_0_8_3_3 : CertTree := CertTree.c0 [lf [m eNy 1,p eYa0 1],lf [m eNhw 1,p eWa0 1],lf [m eC0 2358,m eC3 12942,m eC4 6450,p eLm 7002,m eNy 4734,m eNhw 7440,p eWa0 5678,m eYa0 978,p eUf3 978,m eTd3 978,m eTd0 828,p eQm 3852,p eUo3 978,p eTdY 564,p eRed 264,m eFy 1011,p ePy1 1758,p uFo3 288,p uCr4 552,p uC01 438,p uC03 1632,p uPw1 1620,p uPw2 1758,p uPw3 1528,p uPw4 1758,p uPy5 92,p uPy8 1494,p uPy9 138,p uP66 747,p uU13 276,p uLo1 1080,p uNy1 528,p uL0 1080,p uMpd 978],lf [m eC0 1816020,p eC2 617940,m eC4 1947000,p eLm 2141700,m eNy 1947000,m eNhw 3504600,m eYa0 2044350,p eUf3 702867,m eTd3 702867,m eTd0 605340,p eQm 1557600,p eUo3 702867,p eUo0 313500,p eTdY 605340,m eUoY 313500,p eAc 313500,m eFy 340725,p uFo3 194700,p uLp6 292050,p uCr4 194700,p uC03 973500,p uPy8 681450,p uP66 340725,p uU13 97350,p uLo1 486750,p uL0 486750,p uMpd 389400],lf [m eNhw 1,p eWa0 1],lf [m eC0 6,m eC3 103,m eC4 45,m eC5 6,p eLm 45,m eNy 48,m eNhw 17,m eYa0 6,p eUf3 2,m eTd3 2,m eTd0 2,p eQm 19,p eUo3 2,p eUo0 2,p eTdY 2,p eUoY 4,m eAc 4,p eRed 6,m eFy 7,p ePy1 7,m eTdH 7,p uTf2 7,p uTo1 7,p uFo3 6,p uC03 12,p uPw1 7,p uPw2 7,p uPw3 7,p uPw4 7,p uPy8 2,p uP66 1,p uLo1 12,p uNy1 12,p uL0 12,p uMpd 6],lf [m eC0 6,m eC3 82,m eC4 38,m eC5 6,p eLm 38,m eNy 48,m eNhw 24,m eYa0 6,p eUf3 2,m eTd3 2,m eTd0 2,p eQm 26,p eUo3 2,p eUo0 2,p eTdY 2,p eUoY 4,m eAc 4,p eRed 6,m eFy 7,p uFo3 6,p uC03 12,p uPy8 2,p uP66 1,p uLo1 12,p uNy1 12,p uL0 12,p uMpd 6],lf [m eNhw 1,p eWa0 1],lf [m eC2 69,m eC3 1815,m eC4 981,p eLm 981,m eNy 1224,m eNhw 975,m eWa0 258,m eYa0 144,p eUf3 182,m eTd3 146,m eTd0 146,p eQm 447,p eUo3 38,p eUo0 2,p eTdY 74,m eUoY 2,p eAc 2,p eRed 135,m eFy 195,p ePy1 195,m eTdH 123,p uTf2 123,p uTo1 267,p uTo3 72,p uCo2 72,p uCrL 72,p uR31 72,p uFo1 108,p uFo3 72,p uC02 9,p uC04 270,p uPw1 123,p uPw2 147,p uPw3 123,p uPw4 195,p uPy6 48,p uPy8 24,p uPy9 72,p uP66 60,p uU04 36,p uLo1 270,p uNy1 270,p uL0 270,p uMpd 144],lf [m eC2 63,m eC3 90,m eC4 156,p eLm 156,m eNy 168,m eNhw 210,m eWa0 84,m eYa0 24,p eUf3 32,m eTd3 32,m eTd0 32,p eQm 78,p eUo3 32,p eUo0 8,p eTdY 32,m eUoY 8,p eAc 8,p eRed 15,m eFy 15,m eTdH 30,p uTo1 54,p uTo3 24,p uTfq 30,p uFo3 24,p uC02 3,p uC04 30,p uU13 6,p uLo1 30,p uNy1 30,p uL0 30,p uMpd 24],lf [p eC0 15,p eC2 18,m eC4 12,p eLm 12,m eNy 24,m eNhw 30,m eWa0 33,m eYa0 27,p eUf3 4,m eTd3 4,m eTd0 4,p eQm 6,p eUo3 4,p eUo0 1,p eTdY 4,m eUoY 1,p eAc 1,p uTo1 3,p uTo3 3,p uFo3 3,p uC02 3,p uMpd 3],lf [p eC0 1821,m eC2 3657,m eC4 6258,p eLm 6366,m eNy 4860,m eNhw 9717,m eWa0 4992,m eYa0 576,p eUf3 1843,m eTd3 1618,m eTd0 1708,p eQm 3246,p eUo3 943,p eUo0 943,p eTdY 1555,m eUoY 943,p eAc 943,p eRed 522,m eFy 948,p ePy1 162,m eTdH 1581,p uTf2 1581,p uTo1 2292,p uTo3 711,p uFo1 675,p uFo3 558,p uC02 270,p uC04 1044,p uPw4 162,p uPy6 162,p uPy7 528,p uPy9 162,p uP66 426,p uU04 90,p uU13 108,p uLo1 1044,p uNy1 1044,p uL0 1044,p uMpd 765],lf [p eC0 29347345,m eC2 95022653,p eC3 1711,m eC4 173280328,p eLm 173280328,m eNy 117383448,m eNhw 256426937,m eWa0 166293218,m eYa0 25153596,p eUf3 45648811,m eTd3 45648811,m eTd0 45648811,p eQm 86640164,p eUo3 45648811,p eUo0 20495775,p eTdY 45648811,m eUoY 20495775,p eAc 20495775,p eRed 8384532,m eFy 18166486,m eTdH 36332972,p uTo1 61486568,p uTo3 25153596,p uTfq 36332972,p uFo3 25153596,p uC02 10480665,p uC04 16769064,p uPy7 19563908,p uP66 9781954,p uU13 6288399,p uLo1 16769064,p uNy1 16769064,p uL0 16769064,p uMpd 25153596],lf [p eC0 10092,p eC2 11118,m eC4 9774,p eLm 10638,m eNy 19548,m eNhw 24291,m eWa0 25722,m eYa0 19440,p eUf3 3692,m eTd3 3422,m eTd0 3530,p eQm 5310,p eUo3 2612,p eUo0 1010,p eTdY 3530,m eUoY 1046,p eAc 1046,p eRed 216,m eFy 180,p ePy1 180,m eTdH 216,p uTo1 2232,p uTo3 2016,p uTfq 216,p uFo1 810,p uFo3 2052,p uLp1 72,p uLp2 36,p uLp3 36,p uC02 2295,p uPw1 36,p uPw2 180,p uPw4 180,p uPy5 36,p uPy8 360,p uPy9 144,p uP66 180,p uU13 243,p uRu4 108,p uMpd 2484]]
private lemma ok_0_8_3_3 : checkBucket 0 8 3 3 t_0_8_3_3 = true := by decide +kernel
private def t_0_8_4_0 : CertTree := lf [m eC0 213,m eC3 585,m eC4 321,p eLm 321,m eNy 468,p eWaU 33,p eUf3 75,m eTd3 66,m eTd0 66,p eQm 105,p eUo3 39,p eUo0 51,p eTdY 30,m eUoY 18,p eAc 18,p eRed 6,m eFy 90,p uTo1 15,p uTo3 15,p uFo1 27,p uLp4 12,p uC01 6,p uPy6 28,p uPy8 16,p uP66 36,p uU04 9,p uLo1 60,p uNy1 108,p uHiy 48,p uMpd 48]
private lemma ok_0_8_4_0 : checkBucket 0 8 4 0 t_0_8_4_0 = true := by decide +kernel
private def t_0_8_4_1 : CertTree := CertTree.c0 [lf [m eNy 1,p eYa0 1],lf [m eNhw 1,p eWa0 1],lf [m eC0 7808742,p eC1 3904,p eC2 9548,m eC3 26418816,m eC4 11934816,p eLm 11413392,m eNy 16685568,p eWa0 2549184,m eYa0 2085696,p eUf3 2607120,m eTd3 2607120,m eTd0 2607120,p eQm 3649968,p eUo3 2607120,p eUo0 2607120,p eTdY 521424,m eUoY 521424,p eAc 781568,p eRed 2085696,m eFy 4403136,p ePy1 3649968,p uLp1 521424,p uLp4 521424,p uCy 521424,p uFp0 2027760,p uC01 259505,p uC03 2607120,p uPw1 1796016,p uPw2 3649968,p uPw3 1796016,p uPw4 3649968,p uPy8 1853952,p uPy9 1853952,p uP55 1390464,p uP66 2317440,p uLo1 3649968,p uNy1 3649968,p uL0 3649968,p uMpd 1824576],lf [m eC0 5514,p eC1 1638,p eC2 11118,m eC4 4806,p eLm 4806,m eNy 8316,m eNhw 324,m eYa0 14796,p eUf3 2288,m eTd3 1622,m eTd0 1802,p eQm 1890,p eUo3 1262,p eUo0 1262,p eTdY 1478,m eUoY 1262,p eAc 1262,m eFy 1242,p eTdH 216,p uTo3 216,p uFo1 360,p uFo3 216,p uFp0 2160,p uCr4 324,p uC02 918,p uC03 324,p uPy8 2484,p uP66 1242,p uU13 189,p uRu4 81,p uHiy 162,p uMpd 756],lf [m eC3 6,m eC4 2,p eLm 2,p eYa0 3,p eQm 2,m eFy 1,p uFp0 2,p uP55 1,p uP66 1],lf [m eC0 25848,m eC3 97924,m eC4 41096,m eC5 3330,p eLm 42779,m eNy 59688,m eNhw 23472,m eWa0 810,m eYa0 6408,p eUf3 9021,m eTd3 7320,m eTd0 7590,p eQm 17416,p eUo3 2217,p eUo0 4512,p eTdY 1758,m eUoY 1182,p eAc 1182,p eRed 7542,m eFy 12038,p ePy1 10719,p uTo1 5275,p uTo3 2106,p uCo2 3169,p uCfC 3169,p uR31 4221,p uR01 4221,p uWy1 1052,p uWy2 3169,p uFo1 4833,p uLp1 8973,p uLp4 135,p uC01 81,p uPw1 7187,p uPw2 10719,p uPw3 7187,p uPw4 10719,p uPy8 3532,p uPy9 3532,p uP55 3540,p uP66 5306,p uU04 891,p uRu4 405,p uLo1 13464,p uNy1 13464,p uL0 9108,p uMpd 6408],lf [m eC0 17365621,p eC2 3869,m eC3 1666097,m eC4 14441700,m eC5 1778959,p eLm 14023100,m eNy 17790500,m eNhw 2720900,m eYa0 10046400,p eUf3 5787145,m eTd3 5787145,m eTd0 5787145,p eQm 4813900,p eUo3 5787145,p eUo0 5787145,p eTdY 3906550,m eUoY 3594500,p eAc 3802981,p eRed 104650,m eFy 4918550,p ePy1 1255800,p uTo1 418600,p uCo2 418600,p uCrL 418600,p uR31 627900,p uR01 209300,p uWy1 209300,p uFo3 313950,p uCy 418600,p uFp0 5232500,p uPw4 1255800,p uPy6 1255800,p uPy8 3348800,p uPy9 1255800,p uP66 2930200,p uLo1 1674400,p uNy1 3558100,p uHiy 1883700,p uMpd 1988350],lf [m eC3 6,m eC4 2,p eLm 2,p eYa0 3,p eQm 2,m eFy 1,p uFp0 2,p uP55 1,p uP66 1],lf [m eC0 57,m eC3 233,m eC4 98,m eC5 18,p eLm 104,m eNy 132,m eNhw 61,m eWa0 6,m eYa0 15,p eUf3 20,m eTd3 17,m eTd0 17,p eQm 42,p eUo3 8,p eUo0 11,p eTdY 5,m eUoY 2,p eAc 2,p eRed 15,m eFy 28,p ePy1 22,p uTo1 12,p uTo3 3,p uCo2 9,p uCfC 9,p uR31 10,p uR01 10,p uWy1 1,p uWy2 9,p uFo1 9,p uLp1 20,p uFp0 3,p uPw1 14,p uPw2 22,p uPw3 14,p uPw4 22,p uPy8 8,p uPy9 8,p uP55 9,p uP66 13,p uU04 3,p uLo1 30,p uNy1 30,p uL0 20,p uMpd 15],lf [m eC0 12,m eC3 78,m eC4 38,m eC5 12,p eLm 38,m eNy 48,m eNhw 6,m eYa0 6,p eUf3 4,m eTd3 4,m eTd0 4,p eQm 14,p eUo3 4,p eUo0 4,p eTdY 4,p eUoY 2,m eAc 2,m eFy 7,p uFo3 6,p uFp0 14,p uPy8 2,p uP66 1,p uLo1 6,p uNy1 12,p uHiy 6,p uMpd 6],lf [m eC0 6,p eC2 9,m eC4 6,m eC5 2,p eLm 6,m eNy 8,m eYa0 14,p eUf3 2,m eTd3 2,m eTd0 2,p eQm 2,p eUo3 2,p eUo0 2,p eTdY 2,m eUoY 1,p eAc 1,m eFy 1,p uFo3 1,p uFp0 2,p uC02 1,p uPy8 2,p uP66 1,p uMpd 1],lf [m eC3 12642,m eC4 5636,m eC5 1765,p eLm 5636,m eNy 5280,m eNhw 4726,m eWa0 1674,p eYa0 1425,p eUf3 480,m eTd3 360,m eTd0 380,p eQm 2656,p eUo0 113,p eTdY 200,p eUoY 220,m eAc 220,p eRed 600,m eFy 1070,p ePy1 170,m eTdH 922,p uTo1 1674,p uTo3 147,p uCo2 605,p uTfq 922,p uCfC 434,p uCrL 171,p uR31 605,p uR01 434,p uWy2 434,p uFo1 360,p uFo3 420,p uLp1 766,p uPw4 170,p uPy6 170,p uPy7 450,p uPy9 170,p uP55 75,p uP66 470,p uU04 90,p uU13 30,p uLo1 1200,p uNy1 1200,p uL0 766,p uMpd 600],lf [m eC3 92,m eC4 52,m eC5 12,p eLm 52,m eNy 48,m eNhw 20,m eWa0 16,m eYa0 6,p eUf3 4,m eTd3 4,m eTd0 4,p eQm 26,p eUo3 4,p eUo0 2,p eTdY 4,p eUoY 2,m eAc 2,m eFy 7,m eTdH 14,p uTo1 16,p uTo3 2,p uTfq 14,p uFo3 6,p uPy8 2,p uP66 1,p uLo1 6,p uNy1 12,p uHiy 6,p uMpd 6],lf [p eC0 2778,p eC2 4344,m eC4 2700,p eLm 2700,m eNy 5589,m eNhw 6471,m eWa0 7434,m eYa0 6030,p eUf3 1114,m eTd3 1114,m eTd0 1114,p eQm 1350,p eUo3 1114,p eUo0 457,p eTdY 781,m eUoY 457,p eAc 457,m eFy 351,p ePy1 333,m eTdH 36,p uTo1 693,p uTo3 657,p uTfq 36,p uFo3 324,p uC02 630,p uPw2 147,p uPw4 333,p uPy6 186,p uPy8 330,p uPy9 333,p uP66 351,p uU13 27,p uMpd 657]]
private lemma ok_0_8_4_1 : checkBucket 0 8 4 1 t_0_8_4_1 = true := by decide +kernel
private def t_0_8_4_2 : CertTree := CertTree.c0 [lf [m eNy 1,p eYa0 1],lf [m eNhw 1,p eWa0 1],lf [m eC0 6075,m eC3 8592,m eC4 5964,p eLm 5964,m eNy 12852,m eNhw 3692,p eWa0 945,m eYa0 1428,p eUf3 2256,m eTd3 1836,m eTd0 2004,p eQm 3108,p eUo3 576,p eUo0 1941,p eTdY 576,m eUoY 576,p eAc 576,p eRed 1128,m eFy 1428,p ePy1 1428,p eTdH 48,p uTo1 15,p uTo3 63,p uFo1 1260,p uC01 126,p uC03 1836,p uPw1 512,p uPw2 1324,p uPw3 512,p uPw4 1428,p uPy6 104,p uPy8 812,p uPy9 916,p uP66 510,p uU13 531,p uRu4 105,p uLo1 1836,p uNy1 1836,p uL0 1836,p uMpd 1428],lf [m eC0 102,p eC2 186,m eC4 99,p eLm 99,m eNy 162,m eNhw 99,m eYa0 234,p eUf3 40,m eTd3 40,m eTd0 40,p eQm 36,p eUo3 40,p eUo0 40,p eTdY 22,m eUoY 22,p eAc 22,m eFy 27,p uR31 9,p uR01 9,p uWy1 9,p uCr4 9,p uC02 9,p uC03 18,p uPy8 54,p uP66 27,p uU13 9,p uMpd 18],lf [m eNhw 1,p eWa0 1],lf [m eC0 1257,m eC3 1103,m eC4 1051,m eC5 189,p eLm 1051,m eNy 2268,m eNhw 463,p eWa0 63,m eYa0 252,p eUf3 441,m eTd3 378,m eTd0 398,p eQm 547,p eUo3 189,p eUo0 335,p eTdY 146,m eUoY 146,p eAc 146,p eRed 66,m eFy 252,p ePy1 252,p uTo1 63,p uTo3 63,p uFo1 189,p uC01 15,p uPw1 100,p uPw2 224,p uPw3 100,p uPw4 252,p uPy6 28,p uPy8 124,p uPy9 152,p uP66 90,p uU13 72,p uRu4 33,p uLo1 162,p uNy1 324,p uHiy 162,p uMpd 252],lf [m eC0 420,p eC2 12,m eC4 270,m eC5 90,p eLm 270,m eNy 738,m eNhw 342,m eYa0 108,p eUf3 140,m eTd3 140,m eTd0 140,p eQm 180,p eUo3 140,p eUo0 140,p eTdY 50,m eUoY 50,p eAc 50,p eRed 36,m eFy 45,p uPy8 36,p uP66 18,p uU13 27,p uRu4 18,p uLo1 27,p uNy1 54,p uHiy 27,p uMpd 90],lf [m eC3 4,m eC4 2,p eLm 2,m eNhw 2,p eYa0 3,p eQm 2,m eFy 1,m eTdH 2,p uTo1 2,p uTfc 2,p uP55 1,p uP66 1],lf [m eC0 810,m eC3 1050,m eC4 798,m eC5 168,p eLm 798,m eNy 1512,m eNhw 278,m eWa0 114,m eYa0 168,p eUf3 294,m eTd3 252,m eTd0 252,m eQ3 420,p eUo3 126,p eUo0 168,p eTdY 84,m eUoY 84,p eAc 84,p eRed 84,m eFy 189,p ePy1 168,m eTdH 42,p uTo1 126,p uTo3 42,p uCo2 42,p uTfc 42,p uCrL 42,p uR31 42,p uFo1 126,p uPw1 68,p uPw2 124,p uPw3 68,p uPw4 168,p uPy6 44,p uPy8 56,p uPy9 100,p uP66 72,p uU13 9,p uRu4 42,p uLo1 117,p uNy1 234,p uHiy 117,p uMpd 168],lf [m eC0 48,m eC3 37,m eC4 46,m eC5 12,p eLm 46,m eNy 108,m eNhw 36,m eWa0 18,m eYa0 12,p eUf3 21,m eTd3 18,m eTd0 18,m eQ3 27,p eUo3 9,p eUo0 12,p eTdY 6,m eUoY 6,p eAc 6,p eRed 6,m eFy 8,p ePy1 4,p uTo1 6,p uTo3 3,p uCo2 3,p uCrL 3,p uR31 3,p uFo1 9,p uPw2 4,p uPw4 4,p uPy8 4,p uPy9 4,p uP66 2,p uU13 3,p uRu4 3,p uLo1 6,p uNy1 12,p uHiy 6,p uMpd 12],lf [p eC0 1650,p eC2 2136,m eC4 1548,p eLm 1548,m eNy 3078,m eNhw 3645,m eWa0 4050,m eYa0 3240,p eUf3 548,m eTd3 548,m eTd0 548,m eQ3 756,p eUo3 548,p eUo0 170,p eTdY 494,m eUoY 170,p eAc 170,m eFy 72,p ePy1 54,p uTo1 378,p uTo3 378,p uFo3 324,p uC02 351,p uPw2 54,p uPw4 54,p uPy8 144,p uPy9 54,p uP66 72,p uU13 27,p uMpd 378],lf [m eC0 189,m eC3 2739,m eC4 1683,m eC5 327,p eLm 1683,m eNy 2020,m eNhw 944,m eWa0 753,p eYa0 600,p eUf3 273,m eTd3 232,m eTd0 232,p eQm 589,p eUo3 109,p eUo0 109,p eTdY 150,p eRed 14,m eFy 397,p ePy1 82,m eTdH 630,p uTo1 753,p uTo3 39,p uCo2 84,p uTfq 630,p uCrL 84,p uR31 84,p uFo1 123,p uFo3 150,p uC04 28,p uPw4 82,p uPy6 82,p uPy7 200,p uPy9 82,p uP66 182,p uU04 41,p uU13 17,p uLo1 229,p uNy1 430,p uL0 28,p uHiy 201,p uMpd 232],lf [m eC3 1636,m eC4 1010,m eC5 192,p eLm 1010,m eNy 1320,m eNhw 869,m eWa0 640,m eYa0 192,p eUf3 128,m eTd3 128,m eTd0 128,m eQ3 142,p eQm 242,p eUo3 128,p eTdY 128,p eUoY 64,m eAc 64,m eFy 121,m eTdH 242,p uTo1 370,p uTo3 128,p uTfc 242,p uFo3 192,p uC02 27,p uPy7 8,p uP66 4,p uU13 48,p uLo1 117,p uNy1 234,p uHiy 117,p uMpd 192],lf [p eC0 5862,p eC2 7260,m eC4 5388,p eLm 5532,m eNy 11070,m eNhw 13029,m eWa0 14478,m eYa0 11340,p eUf3 2032,m eTd3 1960,m eTd0 1972,m eQ3 2784,p eUo3 1744,p eUo0 622,p eTdY 1774,m eUoY 622,p eAc 622,p eRed 108,m eFy 222,p ePy1 222,m eTdH 24,p uTo1 1302,p uTo3 1278,p uTfc 24,p uFo1 216,p uFo3 1080,p uC02 1251,p uPw2 222,p uPw4 222,p uPy8 444,p uPy9 222,p uP66 222,p uU13 63,p uRu4 54,p uMpd 1350]]
private lemma ok_0_8_4_2 : checkBucket 0 8 4 2 t_0_8_4_2 = true := by decide +kernel
private def t_0_8_4_3 : CertTree := lf [m eC0 30,p eC2 6,m eC4 18,p eLm 18,m eNy 144,m eNhw 144,p eUf3 22,m eTd3 22,m eTd0 4,p eQm 18,p eUo3 22,p eUo0 4,p eTdY 4,m eUoY 4,p eAc 4,p eRed 18,p uRu4 9,p uMpd 18]
private lemma ok_0_8_4_3 : checkBucket 0 8 4 3 t_0_8_4_3 = true := by decide +kernel
private def t_0_8_5_0 : CertTree := lf [m eC0 2588161212,p eC1 509505563,m eC3 6811120379,m eC4 2944504542,p eLm 3460261707,m eNy 6001537920,p eUf3 990878917,m eTd3 681424618,m eTd0 712682628,p eQm 1440994261,p eUo3 262567284,p eUo0 262567284,p eTdY 375096120,p eAc 131283642,p eRed 37509612,m eFy 897104887,p eTdH 64972908,p uTo1 272615616,p uTo3 337586508,p uR32 4018887,p uR01 4018887,p uWy2 4018887,p uFo1 390725125,p uCy 262567284,p uPy6 287573692,p uP66 287573692,p uU04 243812478,p uU13 28132209,p uRu4 18754806,p uLo1 346963911,p uNy1 956495106,p uHiy 609531195,p uMpd 581398986]
private lemma ok_0_8_5_0 : checkBucket 0 8 5 0 t_0_8_5_0 = true := by decide +kernel
private def t_0_8_5_1 : CertTree := lf [m eC0 2376,p eC1 516,m eC3 4584,m eC4 2532,p eLm 2628,m eNy 4800,m eNhw 408,p eUf3 916,m eTd3 628,m eTd0 664,m eQ3 1284,p eUo3 280,p eUo0 280,p eTdY 256,m eUoY 136,p eAc 208,p eRed 144,m eFy 696,p ePy1 240,p eTdH 183,p uTo1 225,p uTo3 288,p uCo2 120,p uCrL 120,p uR31 192,p uR01 72,p uWy1 72,p uFo1 348,p uCy 144,p uFp0 264,p uPw4 240,p uPy6 240,p uPy9 240,p uP66 240,p uU04 180,p uRu4 54,p uLo1 348,p uNy1 768,p uHiy 420,p uMpd 456]
private lemma ok_0_8_5_1 : checkBucket 0 8 5 1 t_0_8_5_1 = true := by decide +kernel
private def t_0_8_5_2 : CertTree := lf [m eC0 30,p eC2 6,m eC4 18,p eLm 18,m eNy 144,m eNhw 144,p eUf3 22,m eTd3 22,m eTd0 4,m eQ3 18,p eUo3 22,p eUo0 4,p eTdY 4,m eUoY 4,p eAc 4,p eRed 18,p uRu4 9,p uMpd 18]
private lemma ok_0_8_5_2 : checkBucket 0 8 5 2 t_0_8_5_2 = true := by decide +kernel
private def t_0_8_5_3 : CertTree := lf [p eC2 2,m eNy 16,m eNhw 18,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_8_5_3 : checkBucket 0 8 5 3 t_0_8_5_3 = true := by decide +kernel
private def t_0_8_6_0 : CertTree := lf [m eC0 364053957,p eC1 4,m eC3 1641806460,m eC4 579513510,p eLm 868824810,m eNy 2305862640,m eWaU 6564600,p eYaU 6564600,p eUf3 262068210,m eTd3 225775350,m eTd0 119944620,m eQ3 382012830,p eUo3 116896770,p eUo0 116896770,p eTdY 133073820,p eUoY 116896770,m eFy 123461370,p uFo1 72585720,p uCy 246922740,p uC01 820575,p uU04 87039563,p uU13 87039563,p uY35 17443080,p uHiy 123461370,p uMpd 225775350]
private lemma ok_0_8_6_0 : checkBucket 0 8 6 0 t_0_8_6_0 = true := by decide +kernel
private def t_0_8_6_1 : CertTree := lf [m eC0 144,p eC1 72,m eC3 486,m eC4 168,p eLm 240,m eNy 744,m eNhw 216,p eUf3 108,m eTd3 72,m eTd0 42,m eQ0 75,p eUo3 36,p eUo0 42,p eTdY 42,p eUoY 42,p eRed 18,m eFy 42,p uFo1 36,p uLp4 6,p uCy 84,p uEp 8,p uCr4 6,p uU04 36,p uU13 36,p uHiy 24,p uMpd 72]
private lemma ok_0_8_6_1 : checkBucket 0 8 6 1 t_0_8_6_1 = true := by decide +kernel
private def t_0_8_6_2 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_8_6_2 : checkBucket 0 8 6 2 t_0_8_6_2 = true := by decide +kernel
private def t_0_8_6_3 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_8_6_3 : checkBucket 0 8 6 3 t_0_8_6_3 = true := by decide +kernel
private def t_0_9_0_0 : CertTree := lf [m eC3 1,p eQm 1]
private lemma ok_0_9_0_0 : checkBucket 0 9 0 0 t_0_9_0_0 = true := by decide +kernel
private def t_0_9_0_1 : CertTree := lf [m eC3 1,p eQm 1,p uFp0 1]
private lemma ok_0_9_0_1 : checkBucket 0 9 0 1 t_0_9_0_1 = true := by decide +kernel
private def t_0_9_0_2 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_0_9_0_2 : checkBucket 0 9 0 2 t_0_9_0_2 = true := by decide +kernel
private def t_0_9_0_3 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1,p eQm 1]
private lemma ok_0_9_0_3 : checkBucket 0 9 0 3 t_0_9_0_3 = true := by decide +kernel
private def t_0_9_1_0 : CertTree := lf [m eC3 1,p eQm 1]
private lemma ok_0_9_1_0 : checkBucket 0 9 1 0 t_0_9_1_0 = true := by decide +kernel
private def t_0_9_1_1 : CertTree := lf [m eC3 1,p eQm 1,p uFp0 1]
private lemma ok_0_9_1_1 : checkBucket 0 9 1 1 t_0_9_1_1 = true := by decide +kernel
private def t_0_9_1_2 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_0_9_1_2 : checkBucket 0 9 1 2 t_0_9_1_2 = true := by decide +kernel
private def t_0_9_1_3 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1,m eQ3 1]
private lemma ok_0_9_1_3 : checkBucket 0 9 1 3 t_0_9_1_3 = true := by decide +kernel
private def t_0_9_2_0 : CertTree := lf [m eC3 2,p eQm 2,m eFy 1,p uNy1 2]
private lemma ok_0_9_2_0 : checkBucket 0 9 2 0 t_0_9_2_0 = true := by decide +kernel
private def t_0_9_2_1 : CertTree := lf [m eC3 10,m eC4 4,p eLm 4,p eQm 2,m eFy 1,p uFp0 2,p uNy1 2]
private lemma ok_0_9_2_1 : checkBucket 0 9 2 1 t_0_9_2_1 = true := by decide +kernel
private def t_0_9_2_2_0 : CertTree := lf [m eNy 1,p eYa0 1]
private lemma ok_0_9_2_2_0 : checkC0Child 0 9 2 2 0 0 t_0_9_2_2_0 = true := by decide +kernel
private def t_0_9_2_2_1 : CertTree := lf [m eNhw 1,p eWa0 1]
private lemma ok_0_9_2_2_1 : checkC0Child 0 9 2 2 0 2 t_0_9_2_2_1 = true := by decide +kernel
private def t_0_9_2_2_2 : CertTree := lf [m eC3 50,m eC4 20,p eLm 20,p eWa0 1,p eQm 8,m eFy 7,p ePy1 7,m eTdH 6,p uTo1 6,p uTfc 6,p uR32 1,p uR01 1,p uWy2 1,p uLp1 2,p uPw1 7,p uPw2 7,p uPw3 7,p uPw4 7,p uNy1 14]
private lemma ok_0_9_2_2_2 : checkC0Child 0 9 2 2 0 4 t_0_9_2_2_2 = true := by decide +kernel
private def t_0_9_2_2_3 : CertTree := lf [m eC0 6,m eC3 2,m eC4 8,p eLm 8,m eNy 8,m eNhw 6,m eYa0 6,p eUf3 2,m eTd3 2,m eTd0 2,p eQm 2,p eUo3 2,p eUo0 2,p eTdY 2,m eUoY 1,p eAc 1,p eRed 1,m eFy 2,p uFo3 1,p uC03 2,p uPy8 2,p uP66 1,p uLo1 2,p uNy1 2,p uL0 2,p uMpd 1]
private lemma ok_0_9_2_2_3 : checkC0Child 0 9 2 2 0 6 t_0_9_2_2_3 = true := by decide +kernel
private def t_0_9_2_2_4 : CertTree := lf [m eNhw 1,p eWa0 1]
private lemma ok_0_9_2_2_4 : checkC0Child 0 9 2 2 1 1 t_0_9_2_2_4 = true := by decide +kernel
private def t_0_9_2_2_5 : CertTree := lf [m eC3 7,m eC4 3,p eLm 3,p eNhw 1,p eQm 1,m eFy 1,p ePy1 1,m eTdH 1,p uTo1 1,p uTfq 1,p uPw1 1,p uPw2 1,p uPw3 1,p uPw4 1,p uNy1 2]
private lemma ok_0_9_2_2_5 : checkC0Child 0 9 2 2 1 3 t_0_9_2_2_5 = true := by decide +kernel
private def t_0_9_2_2_6 : CertTree := wS [lf [m eC0 858,p eC2 528,m eC5 162,p eLm 396,m eNy 1980,m eNhw 3684,m eYa0 396,p eUf3 52,m eTd3 376,m eTd0 412,p eQm 324,p eUo3 88,p eUo0 250,p eTdY 88,m eUoY 88,p eAc 88,m eFy 330,p ePy1 162,p eW0 12,p eW51 294,p uTo3 108,p uCo3 108,p uTfq 12,p uWto 108,p uR31 54,p uCr4 54,p uPw4 162,p uPy8 132,p uP55 264,p uP66 330,p uU04 99,p uWuf 324,p uMpd 396,p wRc0 162,p wTf1 12,p wPc1 162,p wPc0 162,p wPc2 162,p wCr6 828,p wYra 162,p wNo2 108],lf [m eC0 186,m eC3 486,m eC4 219,p eLm 267,m eNy 312,m eNhw 670,m eYa0 48,p eUf3 40,m eTd3 40,m eTd0 56,p eQm 77,p eUo3 20,p eUo0 20,p eTdY 20,m eUoY 8,p eAc 14,p eRed 24,m eFy 95,p ePy1 60,p eW0 139,p eW1 69,p uTo3 27,p uCo3 27,p uTfc 70,p uWto 16,p uR31 21,p uR32 11,p uR01 6,p uCy 12,p uCr4 9,p uPw4 60,p uPy8 16,p uP66 8,p uU13 12,p uRu4 9,p uNy1 162,p uMpd 42,p wRc0 57,p wTf1 70,p wPc0 60,p wPc2 60,p wCa1 60,p wYr 63,p wW3c 15,p wNo2 4],lf [m eC0 618,m eC4 510,m eC5 288,p eLm 954,m eNy 2820,m eYa0 396,p eUf3 284,m eTd3 602,m eTd0 422,p eQm 318,p eUo3 206,p eUo0 422,p eTdY 206,m eUoY 206,p eAc 194,p eRed 198,m eFy 306,p ePy1 216,m eW51 4488,p uTfq 180,p uPy8 132,p uP66 66,p uU13 99,p uRu4 99,p uWuf 318,p uNy1 480,p uMpd 408,p wTf1 180,p wPc0 216,p wPc2 198,p wPc6 198,p wCr1 606,p wCa1 198,p wC2 6],lf [m eC3 4,m eC4 2,p eLm 2,m eNhw 2,p eQm 2,m eFy 1,p eW0 2,p uTfq 2,p uNy1 2,p wTf1 2],lf [m eC3 4,m eC4 2,p eLm 2,p eQm 2,m eFy 1,m eW1 2,m eW51 2,p uTfq 2,p uNy1 2,p wTf1 2],lf [m eC0 222,m eC3 510,m eC4 174,m eC5 6,p eLm 264,m eNy 312,m eNhw 780,m eWa0 36,m eYa0 48,p eUf3 38,m eTd3 38,m eTd0 62,m eQ3 60,p eQm 24,p eUo3 20,p eUo0 26,p eTdY 32,p eUoY 4,p eAc 8,p eRed 12,m eFy 78,p ePy1 6,p eW0 84,p eW1 126,p eW51 120,p uTo3 24,p uCo3 24,p uWto 24,p uR31 24,p uR33 27,p uR01 12,p uCy 24,p uPw4 6,p uPy8 48,p uP66 24,p uU04 12,p uNy1 84,p uMpd 54,p wRc0 78,p wPc1 6,p wPc2 6,p wCr6 48,p wCa0 6,p wYr 18,p wYra 72,p wW3c 15],lf [m eC0 957,m eC1 147,m eC3 2637,m eC4 969,m eC5 129,p eLm 1386,m eNy 1716,m eNhw 3249,m eYa0 195,p eUf3 217,m eTd3 217,m eTd0 289,m eQ3 72,p eQm 366,p eUo3 70,p eUo0 199,p eTdY 133,p eUoY 2,p eAc 34,p eRed 111,m eFy 411,p ePy1 147,m eTdH 129,p uTo3 27,p uCo3 156,p uTfc 219,p uWto 72,p uR31 72,p uR32 84,p uR33 72,p uCy 72,p uC06 3,p uPy8 214,p uP66 107,p uU04 63,p uLo1 150,p uNy1 536,p uL0 150,p uMpd 255,p wRc0 372,p wTf1 90,p wPc0 72,p wPc2 147,p wPc6 147,p wP0 75,p wCr1 72,p wCa1 147,p wCa0 75,p wYr 144,p wYra 228,p wW3c 72],lf [m eC3 4,m eC4 2,p eLm 2,p eQm 2,m eFy 1,m eW1 2,p uTfq 2,p uNy1 2,p wTf1 2],lf [m eC0 822,m eC3 879,m eC4 675,m eC5 66,p eLm 708,m eNy 720,m eWa0 78,p eUf3 244,m eTd3 241,m eTd0 244,p eQm 312,p eUo3 232,p eUo0 154,p eTdY 100,m eUoY 88,p eAc 88,p eRed 12,m eFy 186,p ePy1 150,m eW0 1320,p uTo3 78,p uCo3 78,p uR32 78,p uR01 42,p uC01 12,p uPw3 150,p uPy8 184,p uP66 92,p uRu4 6,p uNy1 188,p uMpd 156,p wRc0 36,p wPc1 150,p wPc6 150,p wP0 84,p wCa0 150,p wYra 78]]
private lemma ok_0_9_2_2_6 : checkC0Child 0 9 2 2 1 5 t_0_9_2_2_6 = true := by decide +kernel
private def t_0_9_2_2_7 : CertTree := lf [m eNhw 2,p eYa0 3,p eQm 2,m eFy 1,m eTdH 2,p uTo1 2,p uTfc 2,p uP55 1,p uP66 1]
private lemma ok_0_9_2_2_7 : checkC0Child 0 9 2 2 2 0 t_0_9_2_2_7 = true := by decide +kernel
private def t_0_9_2_2_8 : CertTree := lf [m eC2 6,m eC3 36,m eC4 24,p eLm 24,m eWa0 6,p eUf3 2,m eTd3 2,m eTd0 2,p eQm 12,p eUo3 2,p eUo0 2,p eTdY 2,m eUoY 2,p eAc 2,m eFy 9,p ePy1 6,m eTdH 12,p uTo1 12,p uTfc 12,p uPw1 6,p uPw2 6,p uPw3 6,p uPw4 6,p uNy1 18]
private lemma ok_0_9_2_2_8 : checkC0Child 0 9 2 2 2 2 t_0_9_2_2_8 = true := by decide +kernel
private def t_0_9_2_2_9 : CertTree := lf [p eC0 6,m eC2 12,m eC4 18,p eLm 18,m eNhw 18,m eWa0 18,p eUf3 4,m eTd3 4,m eTd0 4,p eQm 18,p eUo3 4,p eUo0 4,p eTdY 4,m eUoY 4,p eAc 4,m eFy 9,m eTdH 18,p uTo1 18,p uTfc 18,p uNy1 18]
private lemma ok_0_9_2_2_9 : checkC0Child 0 9 2 2 2 4 t_0_9_2_2_9 = true := by decide +kernel
private def t_0_9_2_2_10 : CertTree := lf [p eC0 6,m eC4 18,p eLm 18,m eNhw 18,m eWa0 18,m eYa0 12,p eUf3 4,m eTd3 4,m eTd0 4,p eQm 18,p eUo3 4,p eUo0 4,p eTdY 4,m eUoY 4,p eAc 4,m eFy 9,m eTdH 18,p uTo1 18,p uTfc 18,p uNy1 18]
private lemma ok_0_9_2_2_10 : checkC0Child 0 9 2 2 2 6 t_0_9_2_2_10 = true := by decide +kernel
private def t_0_9_2_2_11 : CertTree := lf [p eC0 6,m eC2 12,m eC4 18,p eLm 18,m eNhw 18,m eWa0 18,p eUf3 4,m eTd3 4,m eTd0 4,p eQm 18,p eUo3 4,p eUo0 4,p eTdY 4,m eUoY 4,p eAc 4,m eFy 9,m eTdH 18,p uTo1 18,p uTfq 18,p uNy1 18]
private lemma ok_0_9_2_2_11 : checkC0Child 0 9 2 2 3 1 t_0_9_2_2_11 = true := by decide +kernel
private def t_0_9_2_2_12 : CertTree := lf [p eC0 6,m eC2 12,m eC4 18,p eLm 18,m eNhw 18,m eWa0 18,p eUf3 4,m eTd3 4,m eTd0 4,p eQm 18,p eUo3 4,p eUo0 4,p eTdY 4,m eUoY 4,p eAc 4,m eFy 9,m eTdH 18,p uTo1 18,p uTfc 18,p uNy1 18]
private lemma ok_0_9_2_2_12 : checkC0Child 0 9 2 2 3 3 t_0_9_2_2_12 = true := by decide +kernel
private def t_0_9_2_2_13 : CertTree := lf [p eC0 6,m eC2 12,m eC4 18,p eLm 18,m eNhw 18,m eWa0 18,p eUf3 4,m eTd3 4,m eTd0 4,p eQm 18,p eUo3 4,p eUo0 4,p eTdY 4,m eUoY 4,p eAc 4,m eFy 9,m eTdH 18,p uTo1 18,p uTfc 18,p uNy1 18]
private lemma ok_0_9_2_2_13 : checkC0Child 0 9 2 2 3 5 t_0_9_2_2_13 = true := by decide +kernel
private def t_0_9_2_2 : CertTree := CertTree.c0 [t_0_9_2_2_0,t_0_9_2_2_1,t_0_9_2_2_2,t_0_9_2_2_3,t_0_9_2_2_4,t_0_9_2_2_5,t_0_9_2_2_6,t_0_9_2_2_7,t_0_9_2_2_8,t_0_9_2_2_9,t_0_9_2_2_10,t_0_9_2_2_11,t_0_9_2_2_12,t_0_9_2_2_13]
private lemma ok_0_9_2_2 : checkBucket 0 9 2 2 t_0_9_2_2 = true := checkBucket_c0_14 0 9 2 2 t_0_9_2_2_0 t_0_9_2_2_1 t_0_9_2_2_2 t_0_9_2_2_3 t_0_9_2_2_4 t_0_9_2_2_5 t_0_9_2_2_6 t_0_9_2_2_7 t_0_9_2_2_8 t_0_9_2_2_9 t_0_9_2_2_10 t_0_9_2_2_11 t_0_9_2_2_12 t_0_9_2_2_13 ok_0_9_2_2_0 ok_0_9_2_2_1 ok_0_9_2_2_2 ok_0_9_2_2_3 ok_0_9_2_2_4 ok_0_9_2_2_5 ok_0_9_2_2_6 ok_0_9_2_2_7 ok_0_9_2_2_8 ok_0_9_2_2_9 ok_0_9_2_2_10 ok_0_9_2_2_11 ok_0_9_2_2_12 ok_0_9_2_2_13
private def t_0_9_2_3 : CertTree := CertTree.c0 [lf [m eNhw 1,p eWa0 1],lf [m eNhw 1,p eWa0 1],lf [m eC0 776,m eC1 20,m eC3 1232,m eC4 652,m eC5 184,p eLm 836,m eNy 2208,m eNhw 2296,p eWa0 216,m eYa0 96,p eUf3 52,m eTd3 44,m eTd0 248,p eQm 340,p eTdY 116,m eUoY 92,p eAc 46,p eRed 152,m eFy 178,p ePy1 224,p uWto 92,p uCrL 92,p uLp1 92,p uCr4 132,p uC01 12,p uC03 648,p uPw1 176,p uPw2 224,p uPw3 160,p uPw4 224,p uPy5 16,p uPy8 64,p uPy9 48,p uP66 32,p uU04 45,p uU13 93,p uRu4 3,p uLo1 516,p uNy1 292,p uL0 516,p uMpd 250],lf [m eC0 3700,m eC1 200,m eC3 2200,m eC4 2200,p eLm 3600,m eNy 7900,m eNhw 15700,m eYa0 1500,p eUf3 200,m eTd3 200,m eTd0 1000,p eQm 1600,p eTdY 1000,p uWto 400,p uCrL 400,p uFo3 600,p uLp6 1100,p uCr4 400,p uC03 3800,p uU04 89,p uU13 400,p uLo1 1900,p uL0 1900,p uMpd 1500],lf [m eNhw 1,p eWa0 1],lf [m eC0 2,m eC3 109,m eC4 39,m eC5 4,p eLm 39,m eNy 48,m eNhw 29,p eWa0 10,m eYa0 6,p eUf3 2,m eTd3 2,p eQm 13,p eUo3 2,p eTdY 2,p eUoY 4,m eAc 4,p eRed 6,m eFy 7,p ePy1 13,m eTdH 3,p uTf2 3,p uTo1 3,p uFo3 6,p uLp1 12,p uPw1 13,p uPw2 13,p uPw3 13,p uPw4 13,p uPy8 2,p uP66 1,p uLo1 12,p uNy1 12,p uL0 12,p uMpd 6],lf [m eC0 6,m eC3 82,m eC4 38,m eC5 6,p eLm 38,m eNy 48,m eNhw 36,m eYa0 6,p eUf3 2,m eTd3 2,m eTd0 2,p eQm 26,p eUo3 2,p eUo0 2,p eTdY 2,p eUoY 4,m eAc 4,p eRed 6,m eFy 7,p uFo3 6,p uC03 12,p uPy8 2,p uP66 1,p uLo1 12,p uNy1 12,p uL0 12,p uMpd 6],lf [m eNhw 1,p eWa0 1],lf [p eC0 216,m eC3 5398008,m eC4 2677722,p eLm 2677752,m eNy 3315312,m eNhw 3379068,m eWa0 467544,m eYa0 382536,p eUf3 446292,m eTd3 382536,m eTd0 375375,p eQm 1190112,p eUo3 191268,p eTdY 127512,p eRed 382536,m eFy 616308,p ePy1 616308,m eTdH 368368,p uTo1 743820,p uTo3 269100,p uCo2 106260,p uTfq 368368,p uCrL 106260,p uR31 106260,p uFo1 191268,p uFo3 127512,p uC04 765072,p uPw1 361284,p uPw2 446292,p uPw3 361284,p uPw4 616308,p uPy6 170016,p uPy8 127512,p uPy9 255024,p uP66 233772,p uU04 63756,p uLo1 765072,p uNy1 765072,p uL0 765072,p uMpd 382536],lf [m eC2 12,m eC3 46,m eC4 38,p eLm 38,m eNy 48,m eNhw 60,m eWa0 6,m eYa0 6,p eUf3 6,m eTd3 6,m eTd0 6,p eQm 26,p eUo3 6,p eTdY 6,p eRed 6,m eFy 7,p uTo1 6,p uTo3 6,p uFo3 6,p uC04 12,p uPy8 2,p uP66 1,p uLo1 12,p uNy1 12,p uL0 12,p uMpd 6],lf [p eC0 51,p eC2 60,m eC4 27,p eLm 27,m eNy 72,m eNhw 90,m eWa0 99,m eYa0 81,p eUf3 1,m eTd3 1,m eTd0 10,p eQm 9,p eUo3 1,p eUo0 1,p eTdY 10,m eUoY 1,p eAc 1,p uTo1 9,p uTo3 9,p uFo3 9,p uC02 9,p uMpd 9],lf [p eC0 1872,m eC2 3669,m eC4 5142,m eC5 381,p eLm 5262,m eNy 7344,m eNhw 14685,m eWa0 1878,m eYa0 672,p eUf3 1985,m eTd3 1745,m eTd0 1793,p eQm 3156,p eUo3 1025,p eUo0 1025,p eTdY 1457,m eUoY 1025,p eAc 1025,p eRed 834,m eFy 1002,p ePy1 240,m eTdH 1047,p uTf2 1047,p uTo1 1434,p uTo3 387,p uFo1 600,p uFo3 432,p uLp2 381,p uLp3 381,p uC02 30,p uC04 2430,p uPw2 144,p uPw4 240,p uPy6 96,p uPy8 144,p uPy9 240,p uP66 168,p uU04 168,p uU13 96,p uLo1 1668,p uNy1 1668,p uL0 1668,p uMpd 768],lf [p eC0 10389,m eC2 4416,m eC4 10314,m eC5 504,p eLm 13392,m eNy 28980,m eNhw 71424,m eWa0 8649,m eYa0 4536,p eUf3 3188,m eTd3 2864,m eTd0 6428,p eQm 6336,p eUo3 1892,p eUo0 1892,p eTdY 4160,m eUoY 1892,p eAc 1892,p eRed 1008,m eFy 1764,p ePy1 756,p uTo1 2979,p uTo3 990,p uCo2 1989,p uWto 2106,p uCrL 4095,p uR33 1989,p uFo3 2268,p uLp2 504,p uLp3 504,p uC02 567,p uC04 11214,p uPw4 756,p uPy6 756,p uPy9 756,p uP66 756,p uU04 1134,p uU13 1134,p uLo1 6111,p uNy1 2016,p uL0 6111,p uMpd 4536],lf [p eC0 69999,p eC2 82299,p eC3 1593,m eC4 36900,p eLm 36900,m eNy 98400,m eNhw 123000,m eWa0 135300,m eYa0 110700,p eUf3 1599,m eTd3 1599,m eTd0 13650,p eQm 12300,p eUo3 1599,p eUo0 1599,p eTdY 13650,m eUoY 1599,p eAc 1599,p uTo1 12300,p uTo3 12300,p uFo3 12300,p uC02 12300,p uMpd 12300]]
private lemma ok_0_9_2_3 : checkBucket 0 9 2 3 t_0_9_2_3 = true := by decide +kernel
private def t_0_9_3_0 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1]
private lemma ok_0_9_3_0 : checkBucket 0 9 3 0 t_0_9_3_0 = true := by decide +kernel
private def t_0_9_3_1 : CertTree := lf [m eC3 2,m eC4 1,p eLm 1,p eQm 1]
private lemma ok_0_9_3_1 : checkBucket 0 9 3 1 t_0_9_3_1 = true := by decide +kernel
private def t_0_9_3_2_0 : CertTree := lf [m eNy 1,p eYa0 1]
private lemma ok_0_9_3_2_0 : checkC0Child 0 9 3 2 0 0 t_0_9_3_2_0 = true := by decide +kernel
private def t_0_9_3_2_1 : CertTree := lf [m eNhw 1,p eWa0 1]
private lemma ok_0_9_3_2_1 : checkC0Child 0 9 3 2 0 2 t_0_9_3_2_1 = true := by decide +kernel
private def t_0_9_3_2_2 : CertTree := lf [m eC0 55,p eC1 2,p eC2 1,m eC3 331,m eC4 149,p eLm 156,m eNy 187,m eNhw 48,p eWa0 34,m eYa0 20,p eUf3 24,m eTd3 18,m eTd0 20,p eQm 81,p eUo3 2,p eUo0 16,p eTdY 7,p eRed 21,m eFy 31,p ePy1 48,p uFo1 15,p uFo3 4,p uCr4 2,p uC03 45,p uPw1 37,p uPw2 42,p uPw3 37,p uPw4 48,p uPy5 1,p uPy6 6,p uPy8 8,p uPy9 11,p uP66 10,p uU04 3,p uU13 3,p uLo1 43,p uNy1 42,p uL0 43,p uMpd 20]
private lemma ok_0_9_3_2_2 : checkC0Child 0 9 3 2 0 4 t_0_9_3_2_2 = true := by decide +kernel
private def t_0_9_3_2_3 : CertTree := lf [m eC0 1248,p eC2 750,m eC4 1296,p eLm 1368,m eNy 1746,m eNhw 2268,m eYa0 1674,p eUf3 500,m eTd3 500,m eTd0 500,p eQm 522,p eUo3 500,p eUo0 500,p eTdY 338,m eUoY 302,p eAc 302,p eRed 108,m eFy 387,p uR32 162,p uR01 162,p uWy2 162,p uCr4 126,p uC03 792,p uPy8 558,p uP66 279,p uU13 90,p uLo1 342,p uNy1 216,p uL0 342,p uMpd 198]
private lemma ok_0_9_3_2_3 : checkC0Child 0 9 3 2 0 6 t_0_9_3_2_3 = true := by decide +kernel
private def t_0_9_3_2_4 : CertTree := lf [m eNhw 1,p eWa0 1]
private lemma ok_0_9_3_2_4 : checkC0Child 0 9 3 2 1 1 t_0_9_3_2_4 = true := by decide +kernel
private def t_0_9_3_2_5 : CertTree := lf [m eC0 1952,m eC3 10461,m eC4 4023,m eC5 184,p eLm 4023,m eNy 5628,m eNhw 1200,p eWa0 532,m eYa0 672,p eUf3 551,m eTd3 488,m eTd0 488,p eQm 1407,p eUo3 299,p eTdY 236,p eUoY 184,m eAc 184,p eRed 636,m eFy 888,p ePy1 1524,p uTo1 488,p uTo3 488,p uFo1 189,p uFo3 420,p uLp1 1272,p uPw1 1272,p uPw2 1524,p uPw3 1272,p uPw4 1524,p uPy8 264,p uPy9 252,p uP55 120,p uP66 252,p uU04 63,p uU13 36,p uLo1 1272,p uNy1 1272,p uL0 1272,p uMpd 672]
private lemma ok_0_9_3_2_5 : checkC0Child 0 9 3 2 1 3 t_0_9_3_2_5 = true := by decide +kernel
private def t_0_9_3_2_6 : CertTree := wS [lf [p eC2 1074,p eLm 720,m eNy 9252,m eNhw 12060,p eWa0 1164,p eUf3 140,m eTd3 1220,m eTd0 320,m eUo3 220,p eUo0 140,p eTdY 140,m eUoY 140,p eAc 140,p eRed 954,m eFy 180,p ePy1 180,p eW0 1344,p eW51 1047,p uTo1 180,p uTo3 180,p uLp4 360,p uCr4 360,p uPw4 180,p uP55 180,p uP66 180,p uU04 135,p uRu4 477,p uWuf 1224,p uMpd 1224,p wPc1 180,p wPc0 180,p wPc2 180,p wCr6 3195],lf [m eC0 188,m eC3 61,p eLm 162,m eNy 708,m eNhw 960,p eUf3 27,m eTd3 86,m eTd0 64,p eQm 59,p eUo3 10,p eUo0 10,p eTdY 48,p eAc 5,p eRed 26,m eFy 26,p ePy1 26,p eW0 75,p eW1 59,p uTo1 16,p uTo3 16,p uR31 52,p uR01 26,p uCy 10,p uPw4 26,p uU04 33,p uU13 33,p uLo1 42,p uWuf 59,p uNy1 42,p uMpd 85,p wRc0 52,p wPc0 26,p wPc2 26,p wCa1 26,p wCr6 202,p wYr 78,p wW3c 26],lf [m eC0 8,p eC2 102,m eC5 42,p eLm 66,m eNy 588,m eYa0 84,p eUf3 20,m eTd3 82,m eTd0 50,p eQm 38,p eUo0 50,p eTdY 8,m eUoY 8,p eAc 8,p eRed 42,m eFy 14,p ePy1 42,m eW51 840,p uLp4 8,p uCr3 8,p uPy8 28,p uP66 14,p uU13 21,p uRu4 21,p uWuf 72,p uMpd 84,p wPc0 42,p wPc2 42,p wPc6 42,p wCr1 126,p wCa1 42],lf [m eC0 23,p eLm 15,m eNy 84,m eNhw 104,p eWa0 20,p eUf3 11,m eTd3 13,m eTd0 4,m eQ3 11,p eUo3 2,p eUo0 2,p eTdY 4,m eUoY 2,p eAc 2,p eRed 10,p eW0 20,p eW51 15,p uRu4 5,p uWuf 2,p uMpd 11,p wCr6 39],lf [m eC0 996,m eC1 276,m eC4 174,p eLm 558,m eNy 2970,m eNhw 3018,p eWa0 270,m eYa0 504,p eUf3 232,m eTd3 454,m eTd0 238,m eQ0 3,m eQ3 219,p eUo3 178,p eUo0 178,p eTdY 178,m eUoY 70,p eAc 124,p eRed 252,m eFy 168,p ePy1 168,m eW1 498,m eW51 564,p uTo1 60,p uTo3 60,p uR31 336,p uR01 168,p uCy 108,p uU13 126,p uRu4 42,p uLo1 228,p uWuf 222,p uNy1 228,p uMpd 336,p wRc0 168,p wPc0 168,p wPc6 168,p wCr1 216,p wCa1 168,p wCa2 168,p wYr 336],lf [m eC0 208,m eC3 48,m eC5 6,p eLm 222,m eNy 604,m eNhw 894,p eUf3 12,m eTd3 94,m eTd0 70,m eQ3 24,p eQm 58,p eUo0 6,p eTdY 64,m eFy 6,p eW51 1,p uR33 36,p uPy8 12,p uP66 6,p uU04 32,p uU13 23,p uWuf 82,p uMpd 96,p wRc0 36,p wCr6 319,p wYr 30,p wYra 6],lf [m eC0 207831,m eC1 21826,m eC3 334048,m eC4 134758,m eC5 37011,p eLm 202137,m eNy 438438,m eNhw 585533,m eYa0 64532,p eUf3 5694,m eTd3 38909,m eTd0 65481,p eQm 59787,p eUo3 17082,p eUo0 54093,p eTdY 28470,p eUoY 5694,p eAc 5694,p eRed 34164,m eFy 59787,m eW51 12337,p uR31 68328,p uR33 20878,p uR01 34164,p uCy 22776,p uPy8 51246,p uP66 25623,p uU04 10914,p uU13 4745,p uLo1 45552,p uWuf 33215,p uNy1 45552,p uMpd 59787,p wRc0 55042,p wCr1 14235,p wCa1 29419,p wYr 29419,p wYra 59787],lf [m eC0 1203,m eC1 45,m eC3 3507,m eC4 1158,m eC5 146,p eLm 1653,m eNy 3080,m eNhw 3430,m eYa0 782,p eUf3 180,m eTd3 180,m eTd0 371,m eQ3 360,p eQm 191,p eUo3 135,p eUo0 281,p eTdY 225,p eUoY 135,p eRed 343,m eFy 421,m eW1 370,p uR31 686,p uR01 388,p uLp1 90,p uCy 270,p uC02 28,p uPy8 156,p uP66 78,p uU04 15,p uLo1 416,p uNy1 416,p uMpd 371,p wRc0 298,p wCr2 90,p wYr 180,p wYra 506],lf [m eC0 1632,m eC1 42,m eC3 234,m eC4 807,m eC5 120,p eLm 933,m eNy 2484,m eWa0 312,m eYa0 474,p eUf3 371,m eTd3 371,m eTd0 440,p eQm 297,p eUo3 329,p eUo0 398,p eTdY 278,m eUoY 236,p eAc 257,p eRed 72,m eFy 318,p ePy1 348,m eW0 3441,p uTo3 42,p uCo3 42,p uWto 42,p uR31 42,p uR01 84,p uCy 42,p uC01 12,p uPy8 492,p uP66 246,p uU04 84,p uLo1 102,p uNy1 102,p uL0 102,p uMpd 453,p wPc1 348,p wPc2 348,p wPc6 348,p wP0 228,p wCr0 21,p wCa0 348,p wYra 84]]
private lemma ok_0_9_3_2_6 : checkC0Child 0 9 3 2 1 5 t_0_9_3_2_6 = true := by decide +kernel
private def t_0_9_3_2_7 : CertTree := lf [m eNhw 2,p eYa0 3,p eQm 2,m eFy 1,m eTdH 2,p uTo1 2,p uTfc 2,p uP55 1,p uP66 1]
private lemma ok_0_9_3_2_7 : checkC0Child 0 9 3 2 2 0 t_0_9_3_2_7 = true := by decide +kernel
private def t_0_9_3_2_8 : CertTree := lf [m eC0 450,m eC3 1321,m eC4 674,m eC5 132,p eLm 674,m eNy 948,m eNhw 176,m eWa0 42,m eYa0 108,p eUf3 157,m eTd3 136,m eTd0 136,m eQ3 79,p eQm 179,p eUo3 73,p eUo0 94,p eTdY 52,m eUoY 28,p eAc 28,p eRed 60,m eFy 184,p ePy1 204,m eTdH 80,p uTo1 122,p uTo3 21,p uCo2 21,p uTfc 80,p uCrL 21,p uR31 21,p uFo1 63,p uFo3 24,p uLp1 120,p uPw1 120,p uPw2 160,p uPw3 120,p uPw4 204,p uPy6 44,p uPy8 40,p uPy9 84,p uP55 12,p uP66 76,p uU04 21,p uLo1 168,p uNy1 216,p uL0 120,p uHiy 48,p uMpd 108]
private lemma ok_0_9_3_2_8 : checkC0Child 0 9 3 2 2 2 t_0_9_3_2_8 = true := by decide +kernel
private def t_0_9_3_2_9 : CertTree := lf [m eC2 6,m eC3 174,m eC4 114,m eC5 36,p eLm 114,m eNy 144,m eNhw 78,m eWa0 42,m eYa0 18,p eUf3 14,m eTd3 14,m eTd0 14,p eQm 42,p eUo3 14,p eUo0 14,p eTdY 14,p eUoY 4,m eAc 4,m eFy 21,m eTdH 42,p uTo1 42,p uTfc 42,p uFo3 18,p uPy8 6,p uP66 3,p uLo1 18,p uNy1 36,p uHiy 18,p uMpd 18]
private lemma ok_0_9_3_2_9 : checkC0Child 0 9 3 2 2 4 t_0_9_3_2_9 = true := by decide +kernel
private def t_0_9_3_2_10 : CertTree := lf [p eC0 1101020940,p eC1 5240,p eC2 1394889426,m eC4 1010895560,p eLm 1010898180,m eNy 2010041730,m eNhw 2403821835,m eWa0 2668301010,m eYa0 2115833400,p eUf3 357863180,m eTd3 357863180,m eTd0 357863180,m eQ3 470185200,p eQm 23509260,p eUo3 357863180,p eUo0 111014640,p eTdY 322597296,m eUoY 111014640,p eAc 111014640,m eFy 47018520,p ePy1 35263890,m eTdH 23509260,p uTo1 270356490,p uTo3 246847230,p uTfc 23509260,p uFo3 211583340,p uC02 229215285,p uPw2 35263890,p uPw4 35263890,p uPy8 94037040,p uPy9 35263890,p uP66 47018520,p uU13 17631945,p uMpd 246847230]
private lemma ok_0_9_3_2_10 : checkC0Child 0 9 3 2 2 6 t_0_9_3_2_10 = true := by decide +kernel
private def t_0_9_3_2_11 : CertTree := lf [p eC0 8,m eC2 1000,m eC3 10300,m eC4 7750,m eC5 200,p eLm 7750,m eNy 8400,m eNhw 7100,m eWa0 6000,m eYa0 1200,p eUf3 1250,m eTd3 1200,m eTd0 1200,p eQm 3000,p eUo3 1050,p eTdY 1100,p eRed 100,m eFy 1575,p ePy1 100,m eTdH 3000,p uTo1 4150,p uTo3 1150,p uTfq 3000,p uFo1 150,p uFo3 1100,p uLp1 150,p uLp3 50,p uEp 18,p uC02 175,p uC04 18,p uPw2 100,p uPw4 100,p uPy8 100,p uPy9 100,p uP55 500,p uP66 550,p uU04 50,p uLo1 1125,p uNy1 2050,p uL0 150,p uHiy 925,p uMpd 1200]
private lemma ok_0_9_3_2_11 : checkC0Child 0 9 3 2 3 1 t_0_9_3_2_11 = true := by decide +kernel
private def t_0_9_3_2_12 : CertTree := lf [m eC0 82,m eC3 442,m eC4 282,p eLm 282,m eNy 408,m eNhw 226,m eWa0 184,m eYa0 48,p eUf3 66,m eTd3 54,m eTd0 54,m eQ3 30,p eQm 74,p eUo3 18,p eUo0 2,p eTdY 30,m eUoY 6,p eAc 6,p eRed 6,m eFy 65,p ePy1 24,m eTdH 82,p uTo1 130,p uTo3 44,p uCo2 4,p uTfc 82,p uCrL 4,p uR31 4,p uFo1 36,p uFo3 24,p uLp1 12,p uLp3 4,p uC02 3,p uPw2 8,p uPw4 24,p uPy6 16,p uPy8 8,p uPy9 24,p uP66 20,p uU04 12,p uLo1 51,p uNy1 90,p uL0 8,p uHiy 39,p uMpd 48]
private lemma ok_0_9_3_2_12 : checkC0Child 0 9 3 2 3 3 t_0_9_3_2_12 = true := by decide +kernel
private def t_0_9_3_2_13 : CertTree := lf [p eC0 214,p eC2 264,m eC4 132,p eLm 132,m eNy 342,m eNhw 409,m eWa0 454,m eYa0 360,p eUf3 12,m eTd3 12,m eTd0 52,p eQm 44,p eUo3 12,p eUo0 10,p eTdY 46,m eUoY 10,p eAc 10,m eFy 8,p ePy1 6,m eTdH 4,p uTo1 46,p uTo3 42,p uTfc 4,p uFo3 36,p uC02 39,p uPw2 6,p uPw4 6,p uPy8 16,p uPy9 6,p uP66 8,p uU13 3,p uMpd 42]
private lemma ok_0_9_3_2_13 : checkC0Child 0 9 3 2 3 5 t_0_9_3_2_13 = true := by decide +kernel
private def t_0_9_3_2 : CertTree := CertTree.c0 [t_0_9_3_2_0,t_0_9_3_2_1,t_0_9_3_2_2,t_0_9_3_2_3,t_0_9_3_2_4,t_0_9_3_2_5,t_0_9_3_2_6,t_0_9_3_2_7,t_0_9_3_2_8,t_0_9_3_2_9,t_0_9_3_2_10,t_0_9_3_2_11,t_0_9_3_2_12,t_0_9_3_2_13]
private lemma ok_0_9_3_2 : checkBucket 0 9 3 2 t_0_9_3_2 = true := checkBucket_c0_14 0 9 3 2 t_0_9_3_2_0 t_0_9_3_2_1 t_0_9_3_2_2 t_0_9_3_2_3 t_0_9_3_2_4 t_0_9_3_2_5 t_0_9_3_2_6 t_0_9_3_2_7 t_0_9_3_2_8 t_0_9_3_2_9 t_0_9_3_2_10 t_0_9_3_2_11 t_0_9_3_2_12 t_0_9_3_2_13 ok_0_9_3_2_0 ok_0_9_3_2_1 ok_0_9_3_2_2 ok_0_9_3_2_3 ok_0_9_3_2_4 ok_0_9_3_2_5 ok_0_9_3_2_6 ok_0_9_3_2_7 ok_0_9_3_2_8 ok_0_9_3_2_9 ok_0_9_3_2_10 ok_0_9_3_2_11 ok_0_9_3_2_12 ok_0_9_3_2_13
private def t_0_9_3_3 : CertTree := lf [m eC0 30,p eC2 6,m eC4 18,p eLm 18,m eNy 144,m eNhw 144,p eUf3 22,m eTd3 22,m eTd0 4,m eQ3 18,p eUo3 22,p eUo0 4,p eTdY 4,m eUoY 4,p eAc 4,p eRed 18,p uRu4 9,p uMpd 18]
private lemma ok_0_9_3_3 : checkBucket 0 9 3 3 t_0_9_3_3 = true := by decide +kernel
private def t_0_9_4_0 : CertTree := lf [m eC0 468,p eC1 84,m eC3 813,m eC4 425,p eLm 476,m eNy 936,p eWaU 6,p eUf3 166,m eTd3 115,m eTd0 130,p eQm 204,p eUo3 46,p eUo0 52,p eTdY 46,m eUoY 46,p eAc 46,p eRed 30,m eFy 136,p uTo1 42,p uTo3 42,p uFo1 54,p uLp1 36,p uC01 3,p uPy6 36,p uPy8 8,p uP66 40,p uU04 21,p uRu4 15,p uLo1 96,p uNy1 192,p uHiy 96,p uMpd 84]
private lemma ok_0_9_4_0 : checkBucket 0 9 4 0 t_0_9_4_0 = true := by decide +kernel
private def t_0_9_4_1 : CertTree := CertTree.c0 [lf [m eNy 1,p eYa0 1],lf [m eNhw 1,p eWa0 1],lf [m eC0 5343,p eC1 258,m eC3 12105,m eC4 5976,p eLm 5976,m eNy 11064,m eNhw 2028,p eWa0 1080,m eYa0 1440,p eUf3 1997,m eTd3 1637,m eTd0 1781,p eQm 2622,p eUo3 815,p eUo0 1781,p eTdY 341,m eUoY 341,p eAc 578,p eRed 1383,m eFy 2151,p ePy1 1914,p uFo1 822,p uCy 474,p uC01 108,p uC03 2190,p uPw1 618,p uPw2 1242,p uPw3 618,p uPw4 1914,p uPy6 672,p uPy8 768,p uPy9 1296,p uP66 1056,p uU13 72,p uRu4 144,p uLo1 2190,p uNy1 1716,p uL0 2190,p uMpd 1203],lf [m eC0 103299825204,p eC1 32553015300,p eC2 232646047668,p eC3 26159,m eC4 82033156341,p eLm 82033598556,m eNy 171879920784,m eNhw 23438171016,m eYa0 289070775864,p eUf3 43548700468,m eTd3 30527770455,m eTd0 31830071364,p eQm 27344532852,p eUo3 24016725180,p eUo0 31830071364,p eTdY 24016725180,m eUoY 24016725180,p eAc 24016725180,m eFy 27344532852,p uFo1 6510603060,p uFp0 39063618360,p uC02 15625447344,p uPy8 54689065704,p uP66 27344532852,p uU13 7812723672,p uMpd 15625447344],lf [m eC3 6,m eC4 2,p eLm 2,p eYa0 3,p eQm 2,m eFy 1,p uFp0 2,p uP55 1,p uP66 1],lf [m eC0 741,m eC3 2143,m eC4 977,m eC5 135,p eLm 977,m eNy 1620,m eNhw 773,p eWa0 45,m eYa0 180,p eUf3 273,m eTd3 228,m eTd0 232,p eQm 401,p eUo3 93,p eUo0 187,p eTdY 52,m eUoY 52,p eAc 52,p eRed 204,m eFy 288,p ePy1 288,p uTo1 45,p uTo3 45,p uR31 108,p uR01 108,p uWy1 108,p uFo1 135,p uLp1 216,p uC01 3,p uPw1 128,p uPw2 196,p uPw3 128,p uPw4 288,p uPy6 92,p uPy8 68,p uPy9 160,p uP66 126,p uU04 18,p uRu4 21,p uLo1 324,p uNy1 324,p uL0 216,p uMpd 180],lf [m eC0 5860456423,p eC1 57824,m eC3 3467031418,m eC4 5143328040,m eC5 721423900,p eLm 4820809120,m eNy 8105409700,m eNhw 1854483790,m eYa0 2087885640,p eUf3 1953519205,m eTd3 1953519205,m eTd0 1953519205,p eQm 2087885640,p eUo3 1953519205,p eUo0 1953519205,p eTdY 909561972,m eUoY 909561972,p eAc 1070821389,p eRed 80629730,m eFy 1688980660,p ePy1 560164440,p eTdH 322518920,p uCo2 322518920,p uCrL 322518920,p uR31 483778380,p uR01 161259460,p uWy1 161259460,p uCy 322518920,p uFp0 645037840,p uPw4 560164440,p uPy6 560164440,p uPy8 695961880,p uPy9 560164440,p uP66 908145380,p uU13 101848080,p uLo1 538946090,p uNy1 1239151640,p uHiy 700205550,p uMpd 882683360],lf [m eC3 2,p eYa0 3,p eQm 2,m eFy 1,p uFp0 2,p uP55 1,p uP66 1],lf [m eC0 637,p eC1 5,m eC3 2091,m eC4 909,m eC5 174,p eLm 911,m eNy 1452,m eNhw 748,m eWa0 3,m eYa0 156,p eUf3 243,m eTd3 192,m eTd0 200,p eQm 371,p eUo3 44,p eUo0 131,p eTdY 44,m eUoY 44,p eAc 44,p eRed 180,m eFy 270,p ePy1 256,p uTo1 67,p uTo3 51,p uCo2 16,p uCfC 16,p uR31 114,p uR01 114,p uWy1 98,p uWy2 16,p uFo1 148,p uLp1 230,p uFp0 14,p uCr4 16,p uPw1 116,p uPw2 168,p uPw3 116,p uPw4 256,p uPy6 88,p uPy8 52,p uPy9 140,p uP66 114,p uU04 27,p uRu4 12,p uLo1 312,p uNy1 312,p uL0 214,p uMpd 156],lf [m eC0 768,m eC3 3436,m eC4 1782,m eC5 504,p eLm 1782,m eNy 2400,m eNhw 312,m eWa0 36,m eYa0 288,p eUf3 270,m eTd3 246,m eTd0 244,p eQm 598,p eUo3 174,p eUo0 216,p eTdY 192,p eUoY 36,m eAc 36,m eFy 364,p ePy1 28,m eTdH 8,p uTo1 36,p uTo3 16,p uCo2 12,p uTfq 8,p uCrL 12,p uR31 12,p uFo1 72,p uFo3 228,p uFp0 636,p uPw4 28,p uPy6 28,p uPy8 96,p uPy9 28,p uP66 76,p uU04 15,p uU13 9,p uLo1 288,p uNy1 576,p uHiy 288,p uMpd 288],lf [m eC0 12,p eC2 22,m eC4 8,m eC5 4,p eLm 8,m eNy 18,m eNhw 5,m eYa0 26,p eUf3 2,m eTd3 2,m eTd0 4,p eQm 4,p eUo3 2,p eUo0 4,p eTdY 2,m eUoY 2,p eAc 2,m eFy 3,p uFp0 2,p uC02 1,p uPy8 6,p uP66 3,p uU13 1,p uMpd 2],lf [p eC1 11,m eC3 390,m eC4 170,m eC5 49,p eLm 170,m eNy 264,m eNhw 169,m eWa0 129,p eUf3 37,m eTd3 25,m eTd0 27,p eQm 76,p eUo0 3,p eTdY 9,p eRed 27,m eFy 38,p ePy1 11,p uTo1 39,p uTo3 12,p uCo2 27,p uCfC 15,p uCrL 12,p uR31 32,p uR01 20,p uWy1 5,p uWy2 15,p uFo1 25,p uFo3 9,p uLp1 40,p uFp0 12,p uPw4 11,p uPy6 11,p uPy9 11,p uP66 11,p uU04 9,p uU13 3,p uLo1 54,p uNy1 54,p uL0 34,p uMpd 27],lf [m eC0 291,m eC3 512,m eC4 400,m eC5 144,p eLm 400,m eNy 804,m eNhw 243,m eWa0 153,m eYa0 90,p eUf3 139,m eTd3 118,m eTd0 120,p eQm 220,p eUo3 55,p eUo0 78,p eTdY 48,m eUoY 30,p eAc 30,p eRed 36,m eFy 72,p ePy1 30,m eTdH 21,p uTo1 63,p uTo3 21,p uCo2 21,p uTfq 21,p uCrL 21,p uR31 21,p uFo1 63,p uFo3 18,p uFp0 21,p uPw2 30,p uPw4 30,p uPy8 30,p uPy9 30,p uP66 15,p uU13 18,p uRu4 18,p uLo1 57,p uNy1 114,p uHiy 57,p uMpd 90],lf [p eC0 126,p eC2 168,m eC4 120,p eLm 120,m eNy 246,m eNhw 285,m eWa0 318,m eYa0 252,p eUf3 44,m eTd3 44,m eTd0 44,p eQm 60,p eUo3 44,p eUo0 14,p eTdY 38,m eUoY 14,p eAc 14,m eFy 6,p ePy1 6,p uTo1 30,p uTo3 30,p uFo3 24,p uC02 27,p uPw2 6,p uPw4 6,p uPy8 12,p uPy9 6,p uP66 6,p uU13 3,p uMpd 30]]
private lemma ok_0_9_4_1 : checkBucket 0 9 4 1 t_0_9_4_1 = true := by decide +kernel
private def t_0_9_4_2 : CertTree := lf [m eC0 30,p eC2 6,m eC4 18,p eLm 18,m eNy 144,m eNhw 144,p eUf3 22,m eTd3 22,m eTd0 4,m eQ3 18,p eUo3 22,p eUo0 4,p eTdY 4,m eUoY 4,p eAc 4,p eRed 18,p uRu4 9,p uMpd 18]
private lemma ok_0_9_4_2 : checkBucket 0 9 4 2 t_0_9_4_2 = true := by decide +kernel
private def t_0_9_4_3 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_9_4_3 : checkBucket 0 9 4 3 t_0_9_4_3 = true := by decide +kernel
private def t_0_9_5_0 : CertTree := lf [m eC0 684,p eC1 280,m eC3 1000,m eC4 602,p eLm 602,m eNy 1680,p eUf3 326,m eTd3 200,m eTd0 186,p eQm 350,p eUo3 102,p eUo0 102,p eTdY 60,m eUoY 60,p eAc 81,p eRed 114,m eFy 168,p eTdH 84,p uTo3 84,p uFo1 98,p uCy 42,p uPy6 36,p uP66 36,p uU04 27,p uRu4 57,p uLo1 90,p uNy1 222,p uHiy 132,p uMpd 147]
private lemma ok_0_9_5_0 : checkBucket 0 9 5 0 t_0_9_5_0 = true := by decide +kernel
private def t_0_9_5_1 : CertTree := lf [m eC0 27,p eC1 3,m eC3 21,m eC4 21,p eLm 21,m eNy 60,m eNhw 15,p eWaU 3,p eUf3 11,m eTd3 8,m eTd0 8,m eQ0 3,m eQ3 9,p eUo3 2,p eUo0 5,p eTdY 2,m eUoY 2,p eAc 2,p eRed 6,m eFy 3,p eTdH 3,p uTo3 3,p uFo1 6,p uRu4 3,p uLo1 3,p uNy1 6,p uHiy 3,p uMpd 6]
private lemma ok_0_9_5_1 : checkBucket 0 9 5 1 t_0_9_5_1 = true := by decide +kernel
private def t_0_9_5_2 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_9_5_2 : checkBucket 0 9 5 2 t_0_9_5_2 = true := by decide +kernel
private def t_0_9_5_3 : CertTree := lf [p eC2 2,m eNy 16,m eNhw 18,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_9_5_3 : checkBucket 0 9 5 3 t_0_9_5_3 = true := by decide +kernel
private def t_0_9_6_0 : CertTree := lf [m eC0 925493043,p eC3 1,p eLm 573939246,m eNy 6768714168,m eTd3 521338821,m eTd0 369849597,m eQ0 168641536,p eUo3 369849597,p eUo0 369849597,p eTdY 277821723,p eUoY 236656173,p eAc 66596712,p eRed 303252885,m eFy 303252885,p uCy 606505770,p uCr3 92027874,p uU04 277730244,p uU13 277730244,p uY35 58912476,p uWuf 571835229,p uMpd 656727741]
private lemma ok_0_9_6_0 : checkBucket 0 9 6 0 t_0_9_6_0 = true := by decide +kernel
private def t_0_9_6_1 : CertTree := lf [m eC0 174,p eLm 60,m eNy 1392,m eNhw 594,p eUf3 40,m eTd3 40,m eTd0 40,p eUo3 40,p eUo0 40,p eTdY 40,p eUoY 20,p eAc 10,p eRed 156,m eFy 30,p uCy 60,p uEp 18,p uRu4 63,p uY35 12,p uMpd 156]
private lemma ok_0_9_6_1 : checkBucket 0 9 6 1 t_0_9_6_1 = true := by decide +kernel
private def t_0_9_6_2 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_9_6_2 : checkBucket 0 9 6 2 t_0_9_6_2 = true := by decide +kernel
private def t_0_9_6_3 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_9_6_3 : checkBucket 0 9 6 3 t_0_9_6_3 = true := by decide +kernel
private def t_0_11_0_0 : CertTree := lf [m eC3 1,p eQm 1]
private lemma ok_0_11_0_0 : checkBucket 0 11 0 0 t_0_11_0_0 = true := by decide +kernel
private def t_0_11_0_1 : CertTree := lf [m eC3 1,p eQm 1,p uFp0 1]
private lemma ok_0_11_0_1 : checkBucket 0 11 0 1 t_0_11_0_1 = true := by decide +kernel
private def t_0_11_0_2 : CertTree := CertTree.c0 [lf [m eNhw 1,p eWa0 1],lf [m eNhw 1,p eWa0 1],lf [m eC3 16,p eWa0 1,p eQm 14,p ePy1 7,m eTdH 6,p uTo1 6,p uTfc 6,p uR32 1,p uR01 1,p uWy2 1,p uLp1 2,p uFp0 6,p uPw1 7,p uPw2 7,p uPw3 7,p uPw4 7],lf [m eC0 12,p eC2 6,m eNhw 90,m eYa0 9,m eTd0 4,p eQm 9,p eUo0 4,p eTdY 4,p eUoY 5,m eAc 5,p uFo3 9,p uLp6 9,p uC03 18,p uLo1 9,p uL0 9,p uMpd 9],lf [m eNhw 1,p eWa0 1],lf [m eC3 2,p eNhw 1,p eQm 2,p ePy1 1,m eTdH 1,p uTo1 1,p uTfq 1,p uFp0 1,p uPw1 1,p uPw2 1,p uPw3 1,p uPw4 1],lf [m eC0 12,p eC2 6,m eC5 9,m eNhw 90,m eYa0 9,m eTd0 4,p eQm 94,p eUo0 4,p eTdY 4,p eUoY 5,m eAc 5,m eTdH 90,p uTo1 90,p uTfc 90,p uFo3 9,p uC01 9,p uMpd 9],lf [m eNhw 1,p eQm 1,m eTdH 1,p uTo1 1,p uTfc 1],lf [p eC0 3,m eC2 6,m eWa0 9,p eUf3 2,m eTd3 2,m eTd0 2,p eQm 27,p eUo3 2,p eUo0 2,p eTdY 2,m eUoY 2,p eAc 2,p ePy1 9,m eTdH 18,p uTo1 18,p uTfq 18,p uFp0 9,p uPw1 9,p uPw2 9,p uPw3 9,p uPw4 9],lf [p eC0 1,m eNhw 1,m eWa0 1,p eQm 1,m eTdH 1,p uTo1 1,p uTfq 1],lf [p eC0 1,m eNhw 1,m eWa0 1,p eQm 1,m eTdH 1,p uTo1 1,p uTfc 1],lf [p eC0 1,m eNhw 1,m eWa0 1,p eQm 1,m eTdH 1,p uTo1 1,p uTfq 1],lf [p eC0 1,m eNhw 1,m eWa0 1,p eQm 1,m eTdH 1,p uTo1 1,p uTfq 1],lf [p eC0 1,m eNhw 1,m eWa0 1,p eQm 1,m eTdH 1,p uTo1 1,p uTfc 1]]
private lemma ok_0_11_0_2 : checkBucket 0 11 0 2 t_0_11_0_2 = true := by decide +kernel
private def t_0_11_0_3 : CertTree := lf [m eC0 148050,p eC2 56960,p eC3 582,m eNhw 1025280,p eWaU 128160,p eYaU 61677,m eTd0 66528,p eQm 149520,p eUo0 66528,p eTdY 66528,m eAc 61677,p ePy1 42720,p uFo3 66528,p uLp1 42720,p uEp 102528,p uCr5 123888,p uC01 4272,p uPw3 42720,p uPw4 42720,p uPy2 42720,p uPy3 42720,p uLo1 123888,p uL0 123888,p uMpd 128160]
private lemma ok_0_11_0_3 : checkBucket 0 11 0 3 t_0_11_0_3 = true := by decide +kernel
private def t_0_11_1_0 : CertTree := lf [m eC3 1,p eQm 1]
private lemma ok_0_11_1_0 : checkBucket 0 11 1 0 t_0_11_1_0 = true := by decide +kernel
private def t_0_11_1_1 : CertTree := lf [m eC3 1,p eQm 1,p uFp0 1]
private lemma ok_0_11_1_1 : checkBucket 0 11 1 1 t_0_11_1_1 = true := by decide +kernel
private def t_0_11_1_2 : CertTree := lf [m eC0 3,m eC3 15,m eNy 72,m eNhw 78,p eWaU 9,p eYaU 6,m eTd0 3,p eQm 78,p eUo0 3,p eTdY 3,m eAc 6,p eRed 9,p ePy1 3,m eTdH 72,p uTo1 72,p uTfc 72,p uFo3 3,p uLp1 3,p uC06 15,p uPw3 3,p uPw4 3,p uPy2 2,p uPy3 3,p uPy6 1,p uLo1 18,p uNy1 18,p uL0 18,p uMpd 9]
private lemma ok_0_11_1_2 : checkBucket 0 11 1 2 t_0_11_1_2 = true := by decide +kernel
private def t_0_11_1_3 : CertTree := lf [p eC0 1068,p eC2 712,m eNy 676400,m eNhw 1082240,p eWaU 84550,p eYaU 56604,m eTd0 28302,p eQm 126825,p eUo0 28302,p eTdY 70490,m eAc 56604,p eRed 42275,p ePy1 42275,p uFo3 70490,p uLp1 84550,p uLp6 67640,p uEp 67640,p uPw3 42275,p uPw4 42275,p uPy2 42275,p uPy3 42275,p uU13 16910,p uLo1 152190,p uNy1 84550,p uL0 152190,p uMpd 126825]
private lemma ok_0_11_1_3 : checkBucket 0 11 1 3 t_0_11_1_3 = true := by decide +kernel
private def t_0_11_2_0 : CertTree := lf [m eC3 2,p eQm 2,m eFy 1,p uNy1 2]
private lemma ok_0_11_2_0 : checkBucket 0 11 2 0 t_0_11_2_0 = true := by decide +kernel
private def t_0_11_2_1 : CertTree := lf [m eC3 2,p eQm 2,m eFy 1,p uFp0 2,p uNy1 2]
private lemma ok_0_11_2_1 : checkBucket 0 11 2 1 t_0_11_2_1 = true := by decide +kernel
private def t_0_11_2_2 : CertTree := lf [m eC0 930,m eC2 417,m eNy 4104,m eNhw 3672,p eWaU 513,m eTd0 310,p eQm 1678,p eUo0 310,p eTdY 310,p eUoY 203,m eAc 203,p eRed 513,m eFy 684,p ePy1 171,m eTdH 999,p uTo1 999,p uTfq 999,p uR31 198,p uR02 198,p uWy1 198,p uFo3 513,p uLp1 396,p uC06 234,p uPw3 171,p uPw4 171,p uPy3 171,p uPy6 171,p uP66 171,p uLo1 1026,p uNy1 1026,p uL0 828,p uMpd 513]
private lemma ok_0_11_2_2 : checkBucket 0 11 2 2 t_0_11_2_2 = true := by decide +kernel
private def t_0_11_2_3 : CertTree := lf [p eC2 4122011,p eC4 3500,m eNy 29828400,m eNhw 49003800,p eTd0 1775500,p eQm 2485700,m eUo0 1775500,p eTdY 2305500,p eUoY 1775500,m eAc 1775500,p ePy1 308937,p uFo3 4080300,p uLp1 4261200,p uLp6 3195900,p uEp 1065300,p uPyA 308937,p uU13 2130600,p uLo1 3195900,p uL0 3195900,p uMpd 5326500]
private lemma ok_0_11_2_3 : checkBucket 0 11 2 3 t_0_11_2_3 = true := by decide +kernel
private def t_0_11_3_0 : CertTree := lf [m eC0 17852688,m eC2 1576368,p eC3 3000,p eC4 21360,m eNy 73301112,p eWaU 6108426,m eTd0 5959440,p eQm 26996040,p eUo0 5959440,p eTdY 5959440,p eUoY 2189400,m eAc 2189400,m eFy 10520067,p uFo3 8144568,p uC01 1018071,p uPy8 2714856,p uP66 1357428,p uLo1 9162639,p uWpd 2036142,p uNy1 18325278,p uHiy 9162639,p uMpd 8144568]
private lemma ok_0_11_3_0 : checkBucket 0 11 3 0 t_0_11_3_0 = true := by decide +kernel
private def t_0_11_3_1 : CertTree := lf [m eC0 14143114779,p eC1 451970142,m eC2 373403277,p eC4 15862080,m eNy 57852178176,m eNhw 13559104260,p eWaU 6327581988,p eUf3 451970142,m eTd0 5023821963,p eQm 17680294372,m eUo3 903940284,p eUo0 5023821963,p eTdY 4118985624,p eUoY 1307828496,m eAc 1307828496,p eRed 677955213,m eFy 7457507343,p ePy1 903940284,p uFo3 5423641704,p uLp4 451970142,p uFp0 13107134118,p uCr2 451970142,p uC01 677955213,p uC06 451970142,p uPw2 903940284,p uPw4 903940284,p uPy8 1807880568,p uPy9 903940284,p uP66 903940284,p uU04 451970142,p uU13 451970142,p uLo1 7231522272,p uNy1 13107134118,p uL0 903940284,p uHiy 5875611846,p uMpd 6327581988]
private lemma ok_0_11_3_1 : checkBucket 0 11 3 1 t_0_11_3_1 = true := by decide +kernel
private def t_0_11_3_2 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_11_3_2 : checkBucket 0 11 3 2 t_0_11_3_2 = true := by decide +kernel
private def t_0_11_3_3 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_11_3_3 : checkBucket 0 11 3 3 t_0_11_3_3 = true := by decide +kernel
private def t_0_11_4_0 : CertTree := lf [m eC0 2481,p eC1 999,p eC2 516,m eNy 7524,p eWaU 333,m eTd0 716,p eQm 774,p eUo0 383,p eTdY 158,p eUoY 58,m eAc 58,p eRed 558,m eFy 558,p uTo1 333,p uTo3 333,p uFo3 216,p uC01 27,p uPy8 72,p uP66 36,p uRu4 279,p uLo1 522,p uWuf 333,p uNy1 1044,p uHiy 522,p uMpd 774]
private lemma ok_0_11_4_0 : checkBucket 0 11 4 0 t_0_11_4_0 = true := by decide +kernel
private def t_0_11_4_1 : CertTree := lf [m eC0 182438875,p eC2 67865882,p eC3 66216,m eNy 761395712,m eNhw 345007432,m eTd0 56813328,p eQm 83277656,p eUo0 56813328,p eTdY 21089796,p eUoY 26362245,m eAc 26362245,p eRed 59484040,m eFy 35690424,p uFo3 47587232,p uEp 11896808,p uU13 11896808,p uRu4 23793616,p uLo1 47587232,p uNy1 71380848,p uL0 23793616,p uHiy 23793616,p uMpd 95174464]
private lemma ok_0_11_4_1 : checkBucket 0 11 4 1 t_0_11_4_1 = true := by decide +kernel
private def t_0_11_4_2 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_11_4_2 : checkBucket 0 11 4 2 t_0_11_4_2 = true := by decide +kernel
private def t_0_11_4_3 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_11_4_3 : checkBucket 0 11 4 3 t_0_11_4_3 = true := by decide +kernel
private def t_0_11_5_0 : CertTree := lf [m eC0 6918,p eLm 1620,m eNy 35424,p eUf3 602,m eTd3 602,m eTd0 2564,m eQ0 1620,p eQm 342,p eUo3 602,p eUo0 2564,p eTdY 2186,p eUoY 1018,m eAc 208,p eRed 354,m eFy 1998,p uFo3 1584,p uCy 1620,p uU04 597,p uU13 993,p uRu4 177,p uY35 324,p uLo1 378,p uNy1 2376,p uHiy 1998,p uMpd 3942]
private lemma ok_0_11_5_0 : checkBucket 0 11 5 0 t_0_11_5_0 = true := by decide +kernel
private def t_0_11_5_1 : CertTree := lf [m eC0 6,p eC2 6,m eNy 48,m eNhw 42,p eRed 6,p uEp 2,p uRu4 3,p uMpd 6]
private lemma ok_0_11_5_1 : checkBucket 0 11 5 1 t_0_11_5_1 = true := by decide +kernel
private def t_0_11_5_2 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_11_5_2 : checkBucket 0 11 5 2 t_0_11_5_2 = true := by decide +kernel
private def t_0_11_5_3 : CertTree := lf [p eC2 2,m eNy 16,m eNhw 18,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_11_5_3 : checkBucket 0 11 5 3 t_0_11_5_3 = true := by decide +kernel
private def t_0_11_6_0 : CertTree := lf [p eC0 578534736,p eC1 131023425,p eC2 220021632,p eC3 47176668,p eC4 32564301,p eC5 82920838,m eNy 4245040800,m eWaU 75715640,p eYaU 75715640,m eTd3 85180095,p eUo3 109909800,p eUo0 109909800,p eTdY 131046300,p eAc 68144076,p eRed 412994400,m eFy 141966825,p uCy 283933650,p uCr3 68144076,p uRu4 136288152,p uY35 68144076,p uWuf 109909800,p uMpd 405619500]
private lemma ok_0_11_6_0 : checkBucket 0 11 6 0 t_0_11_6_0 = true := by decide +kernel
private def t_0_11_6_1 : CertTree := lf [p eC0 6333405546,p eC2 1843035264,p eC5 810147492,m eNy 46674527900,p eYaU 763765002,m eTd3 867914775,m eTd0 1157219700,p eUo3 867914775,p eUo0 2213811600,p eTdY 1157219700,p eUoY 979185900,p eRed 5207488650,m eFy 1607926320,p uLp4 763765002,p uCy 3215852640,p uEp 763765002,p uCr4 763765002,p uRu4 1818488100,p uY35 763765002,p uWuf 867914775,p uMpd 4724319600]
private lemma ok_0_11_6_1 : checkBucket 0 11 6 1 t_0_11_6_1 = true := by decide +kernel
private def t_0_11_6_2 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_11_6_2 : checkBucket 0 11 6 2 t_0_11_6_2 = true := by decide +kernel
private def t_0_11_6_3 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_11_6_3 : checkBucket 0 11 6 3 t_0_11_6_3 = true := by decide +kernel
private def t_0_12_0_0 : CertTree := lf [m eC3 1,p eQm 1]
private lemma ok_0_12_0_0 : checkBucket 0 12 0 0 t_0_12_0_0 = true := by decide +kernel
private def t_0_12_0_1 : CertTree := lf [m eC3 1,p eQm 1,p uFp0 1]
private lemma ok_0_12_0_1 : checkBucket 0 12 0 1 t_0_12_0_1 = true := by decide +kernel
private def t_0_12_0_2 : CertTree := lf [m eC0 168,p eC2 72,m eNhw 1284,p eWaU 120,p eYaU 64,m eTd0 56,p eQm 1392,p eUo0 56,p eTdY 56,m eAc 64,p ePy1 12,m eTdH 1324,p uTo1 1324,p uTfc 1324,p uFo3 56,p uLp1 12,p uCr1 28,p uC01 134,p uC06 16,p uPw3 12,p uPw4 12,p uPy3 12,p uPy6 12,p uLo1 14,p uLo2 7,p uL0 7,p uL3 7,p uMpd 120]
private lemma ok_0_12_0_2 : checkBucket 0 12 0 2 t_0_12_0_2 = true := by decide +kernel
private def t_0_12_0_3 : CertTree := lf [m eC0 803,p eC2 539,m eNhw 9975,p eWaU 1200,p eYaU 388,m eTd0 462,p eQm 1173,m eUo3 108,p eUo0 462,p eTdY 587,m eAc 563,p ePy1 225,p uFo3 587,p uLp1 350,p uLp4 54,p uEp 1000,p uCr4 54,p uCr5 1271,p uC01 75,p uPw3 225,p uPw4 225,p uPy2 225,p uPy3 225,p uU13 2,p uRu4 48,p uLo1 1079,p uWuf 36,p uL0 1079,p uMpd 1150]
private lemma ok_0_12_0_3 : checkBucket 0 12 0 3 t_0_12_0_3 = true := by decide +kernel
private def t_0_12_1_0 : CertTree := lf [m eC3 1,p eQm 1]
private lemma ok_0_12_1_0 : checkBucket 0 12 1 0 t_0_12_1_0 = true := by decide +kernel
private def t_0_12_1_1 : CertTree := lf [m eC3 1,p eQm 1,p uFp0 1]
private lemma ok_0_12_1_1 : checkBucket 0 12 1 1 t_0_12_1_1 = true := by decide +kernel
private def t_0_12_1_2 : CertTree := lf [m eC0 6,m eC3 15,m eNy 72,m eNhw 69,p eWaU 9,p eYaU 6,m eTd0 3,p eQm 48,p eUo0 3,p eTdY 3,m eAc 6,p eRed 9,p ePy1 3,m eTdH 42,p uTo1 42,p uTfq 42,p uFo3 3,p uLp1 3,p uE2 3,p uC06 9,p uPw3 3,p uPw4 3,p uPy2 2,p uPy3 3,p uPy6 1,p uLo1 18,p uNy1 18,p uL0 18,p uMpd 9]
private lemma ok_0_12_1_2 : checkBucket 0 12 1 2 t_0_12_1_2 = true := by decide +kernel
private def t_0_12_1_3 : CertTree := lf [p eC2 50,m eNy 556,m eNhw 1347,p eWaU 120,p eYaU 10,p eQm 120,p eTdY 80,m eAc 65,p ePy1 30,p uFo3 80,p uLp1 110,p uLp6 107,p uEp 52,p uC01 6,p uPw3 30,p uPw4 30,p uPy2 30,p uPy3 30,p uU13 32,p uLo1 107,p uL0 107,p uMpd 145]
private lemma ok_0_12_1_3 : checkBucket 0 12 1 3 t_0_12_1_3 = true := by decide +kernel
private def t_0_12_2_0 : CertTree := lf [m eC3 2,p eQm 2,m eFy 1,p uNy1 2]
private lemma ok_0_12_2_0 : checkBucket 0 12 2 0 t_0_12_2_0 = true := by decide +kernel
private def t_0_12_2_1 : CertTree := lf [m eC3 2,p eQm 2,m eFy 1,p uFp0 2,p uNy1 2]
private lemma ok_0_12_2_1 : checkBucket 0 12 2 1 t_0_12_2_1 = true := by decide +kernel
private def t_0_12_2_2 : CertTree := lf [m eC0 354,p eC2 24,m eNy 1980,m eNhw 1485,p eWaU 270,p eYaU 158,m eTd0 112,p eQm 279,p eUo0 112,p eTdY 130,m eAc 158,p eRed 162,p uFo3 130,p uLp1 18,p uE2 153,p uC01 27,p uU13 18,p uLo1 324,p uNy1 324,p uL0 324,p uMpd 288]
private lemma ok_0_12_2_2 : checkBucket 0 12 2 2 t_0_12_2_2 = true := by decide +kernel
private def t_0_12_2_3 : CertTree := lf [m eC0 1,p eC2 10,m eNy 96,m eNhw 159,p eWaU 10,p eYaU 8,p eQm 15,p eTdY 10,p eUoY 2,m eAc 10,p uFo3 12,p uLp1 10,p uLp6 15,p uEp 10,p uC01 1,p uU13 4,p uLo1 15,p uL0 15,p uMpd 20]
private lemma ok_0_12_2_3 : checkBucket 0 12 2 3 t_0_12_2_3 = true := by decide +kernel
private def t_0_12_3_0 : CertTree := lf [m eC0 1860,m eC2 184,p eC3 4,m eNy 6696,m eTd0 620,p eQm 2852,p eUo0 620,p eTdY 620,p eUoY 216,m eAc 216,m eFy 1116,p uFo3 837,p uPy6 279,p uP66 279,p uLo1 837,p uNy1 1674,p uHiy 837,p uMpd 837]
private lemma ok_0_12_3_0 : checkBucket 0 12 3 0 t_0_12_3_0 = true := by decide +kernel
private def t_0_12_3_1 : CertTree := lf [m eC0 8078224,p eC2 734384,p eC3 19140,m eNy 35250432,m eNhw 12117336,m eTd0 2694216,p eQm 9300648,p eUo0 2694216,p eTdY 2694216,p eUoY 1711377,m eAc 1711377,m eFy 3304728,p uFo3 4406304,p uFp0 6609456,p uU13 1101576,p uLo1 3304728,p uNy1 6609456,p uHiy 3304728,p uMpd 4406304]
private lemma ok_0_12_3_1 : checkBucket 0 12 3 1 t_0_12_3_1 = true := by decide +kernel
private def t_0_12_3_2 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_12_3_2 : checkBucket 0 12 3 2 t_0_12_3_2 = true := by decide +kernel
private def t_0_12_3_3 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_12_3_3 : checkBucket 0 12 3 3 t_0_12_3_3 = true := by decide +kernel
private def t_0_12_4_0 : CertTree := lf [m eC0 21903,p eC2 2919,m eNy 73476,p eWaU 1836,m eTd0 6851,m eQ0 810,p eQm 7173,m eUo3 405,p eUo0 5015,p eTdY 3179,p eUoY 1942,m eAc 1537,p eRed 4077,m eFy 4887,p uTo1 1836,p uTo3 1836,p uFo3 4716,p uLp1 405,p uLp4 810,p uCy 810,p uU13 1179,p uRu4 1836,p uY35 81,p uLo1 4482,p uWuf 135,p uNy1 8964,p uHiy 4482,p uMpd 8388]
private lemma ok_0_12_4_0 : checkBucket 0 12 4 0 t_0_12_4_0 = true := by decide +kernel
private def t_0_12_4_1 : CertTree := lf [m eC0 42041470051,p eC1 1716539097,p eC2 23559956700,p eC3 113244600,m eNy 211266350400,m eNhw 118837322100,m eTd0 10529889300,p eQm 15404838050,p eUo0 10529889300,p eTdY 3905451900,p eUoY 4864685700,m eAc 4864685700,p eRed 17605529200,m eFy 6602073450,p uFo3 8802764600,p uEp 6602073450,p uU13 2772870849,p uRu4 8802764600,p uLo1 6602073450,p uNy1 13204146900,p uHiy 6602073450,p uMpd 26408293800]
private lemma ok_0_12_4_1 : checkBucket 0 12 4 1 t_0_12_4_1 = true := by decide +kernel
private def t_0_12_4_2 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_12_4_2 : checkBucket 0 12 4 2 t_0_12_4_2 = true := by decide +kernel
private def t_0_12_4_3 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_12_4_3 : checkBucket 0 12 4 3 t_0_12_4_3 = true := by decide +kernel
private def t_0_12_5_0 : CertTree := lf [m eC0 261164862,p eC2 8,m eNy 5751328296,p eYaU 106717240,m eTd3 25948370,m eTd0 99773310,m eQ0 25948370,p eUo3 25948370,p eUo0 195526450,p eTdY 195160980,p eAc 36912470,p eRed 574665028,m eFy 191871750,p uFo3 3654700,p uLp4 47876570,p uCy 287259420,p uCr4 47876570,p uC01 13339655,p uU13 913675,p uRu4 239638680,p uY35 38301256,p uWuf 25948370,p uNy1 96484080,p uHiy 96484080,p uMpd 637525868]
private lemma ok_0_12_5_0 : checkBucket 0 12 5 0 t_0_12_5_0 = true := by decide +kernel
private def t_0_12_5_1 : CertTree := lf [m eC0 6,p eC2 6,m eNy 48,m eNhw 42,p eRed 6,p uEp 2,p uRu4 3,p uMpd 6]
private lemma ok_0_12_5_1 : checkBucket 0 12 5 1 t_0_12_5_1 = true := by decide +kernel
private def t_0_12_5_2 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_12_5_2 : checkBucket 0 12 5 2 t_0_12_5_2 = true := by decide +kernel
private def t_0_12_5_3 : CertTree := lf [p eC2 2,m eNy 16,m eNhw 18,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_12_5_3 : checkBucket 0 12 5 3 t_0_12_5_3 = true := by decide +kernel
private def t_0_12_6_0 : CertTree := lf [p eC2 180191375,m eNy 1640864225,p eYaU 35800674,p eUo0 47734232,p eTdY 52648050,p eRed 185175900,m eFy 39341400,p uLp4 35800674,p uCy 78682800,p uRu4 73062600,p uMpd 188424600]
private lemma ok_0_12_6_0 : checkBucket 0 12 6 0 t_0_12_6_0 = true := by decide +kernel
private def t_0_12_6_1 : CertTree := lf [m eC0 6,p eC2 6,m eNy 48,p eRed 6,p uEp 2,p uRu4 3,p uMpd 6]
private lemma ok_0_12_6_1 : checkBucket 0 12 6 1 t_0_12_6_1 = true := by decide +kernel
private def t_0_12_6_2 : CertTree := lf [m eC0 6,p eC2 6,m eNy 48,m eNhw 42,p eRed 6,p uEp 2,p uRu4 3,p uMpd 6]
private lemma ok_0_12_6_2 : checkBucket 0 12 6 2 t_0_12_6_2 = true := by decide +kernel
private def t_0_12_6_3 : CertTree := lf [m eC0 2,p eC2 2,m eNy 16,m eNhw 16,p eRed 2,p uRu4 1,p uMpd 2]
private lemma ok_0_12_6_3 : checkBucket 0 12 6 3 t_0_12_6_3 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro qM Lm ny nhw hslice hval
  rcases hval with ⟨hqM, hLm1, hLm2, hny, hnhw⟩
  rcases hslice with ⟨rfl, hne⟩
  simp only [ite_true] at hLm2
  have hLc : Lm = 8 ∨ Lm = 9 ∨ Lm = 11 ∨ Lm = 12 := by omega
  rcases hLc with rfl | rfl | rfl | rfl
  · interval_cases ny <;> interval_cases nhw
    · exact ⟨t_0_8_0_0, ok_0_8_0_0⟩
    · exact ⟨t_0_8_0_1, ok_0_8_0_1⟩
    · exact ⟨t_0_8_0_2, ok_0_8_0_2⟩
    · exact ⟨t_0_8_0_3, ok_0_8_0_3⟩
    · exact ⟨t_0_8_1_0, ok_0_8_1_0⟩
    · exact ⟨t_0_8_1_1, ok_0_8_1_1⟩
    · exact ⟨t_0_8_1_2, ok_0_8_1_2⟩
    · exact ⟨t_0_8_1_3, ok_0_8_1_3⟩
    · exact ⟨t_0_8_2_0, ok_0_8_2_0⟩
    · exact ⟨t_0_8_2_1, ok_0_8_2_1⟩
    · exact ⟨t_0_8_2_2, ok_0_8_2_2⟩
    · exact ⟨t_0_8_2_3, ok_0_8_2_3⟩
    · exact ⟨t_0_8_3_0, ok_0_8_3_0⟩
    · exact ⟨t_0_8_3_1, ok_0_8_3_1⟩
    · exact ⟨t_0_8_3_2, ok_0_8_3_2⟩
    · exact ⟨t_0_8_3_3, ok_0_8_3_3⟩
    · exact ⟨t_0_8_4_0, ok_0_8_4_0⟩
    · exact ⟨t_0_8_4_1, ok_0_8_4_1⟩
    · exact ⟨t_0_8_4_2, ok_0_8_4_2⟩
    · exact ⟨t_0_8_4_3, ok_0_8_4_3⟩
    · exact ⟨t_0_8_5_0, ok_0_8_5_0⟩
    · exact ⟨t_0_8_5_1, ok_0_8_5_1⟩
    · exact ⟨t_0_8_5_2, ok_0_8_5_2⟩
    · exact ⟨t_0_8_5_3, ok_0_8_5_3⟩
    · exact ⟨t_0_8_6_0, ok_0_8_6_0⟩
    · exact ⟨t_0_8_6_1, ok_0_8_6_1⟩
    · exact ⟨t_0_8_6_2, ok_0_8_6_2⟩
    · exact ⟨t_0_8_6_3, ok_0_8_6_3⟩
  · interval_cases ny <;> interval_cases nhw
    · exact ⟨t_0_9_0_0, ok_0_9_0_0⟩
    · exact ⟨t_0_9_0_1, ok_0_9_0_1⟩
    · exact ⟨t_0_9_0_2, ok_0_9_0_2⟩
    · exact ⟨t_0_9_0_3, ok_0_9_0_3⟩
    · exact ⟨t_0_9_1_0, ok_0_9_1_0⟩
    · exact ⟨t_0_9_1_1, ok_0_9_1_1⟩
    · exact ⟨t_0_9_1_2, ok_0_9_1_2⟩
    · exact ⟨t_0_9_1_3, ok_0_9_1_3⟩
    · exact ⟨t_0_9_2_0, ok_0_9_2_0⟩
    · exact ⟨t_0_9_2_1, ok_0_9_2_1⟩
    · exact ⟨t_0_9_2_2, ok_0_9_2_2⟩
    · exact ⟨t_0_9_2_3, ok_0_9_2_3⟩
    · exact ⟨t_0_9_3_0, ok_0_9_3_0⟩
    · exact ⟨t_0_9_3_1, ok_0_9_3_1⟩
    · exact ⟨t_0_9_3_2, ok_0_9_3_2⟩
    · exact ⟨t_0_9_3_3, ok_0_9_3_3⟩
    · exact ⟨t_0_9_4_0, ok_0_9_4_0⟩
    · exact ⟨t_0_9_4_1, ok_0_9_4_1⟩
    · exact ⟨t_0_9_4_2, ok_0_9_4_2⟩
    · exact ⟨t_0_9_4_3, ok_0_9_4_3⟩
    · exact ⟨t_0_9_5_0, ok_0_9_5_0⟩
    · exact ⟨t_0_9_5_1, ok_0_9_5_1⟩
    · exact ⟨t_0_9_5_2, ok_0_9_5_2⟩
    · exact ⟨t_0_9_5_3, ok_0_9_5_3⟩
    · exact ⟨t_0_9_6_0, ok_0_9_6_0⟩
    · exact ⟨t_0_9_6_1, ok_0_9_6_1⟩
    · exact ⟨t_0_9_6_2, ok_0_9_6_2⟩
    · exact ⟨t_0_9_6_3, ok_0_9_6_3⟩
  · interval_cases ny <;> interval_cases nhw
    · exact ⟨t_0_11_0_0, ok_0_11_0_0⟩
    · exact ⟨t_0_11_0_1, ok_0_11_0_1⟩
    · exact ⟨t_0_11_0_2, ok_0_11_0_2⟩
    · exact ⟨t_0_11_0_3, ok_0_11_0_3⟩
    · exact ⟨t_0_11_1_0, ok_0_11_1_0⟩
    · exact ⟨t_0_11_1_1, ok_0_11_1_1⟩
    · exact ⟨t_0_11_1_2, ok_0_11_1_2⟩
    · exact ⟨t_0_11_1_3, ok_0_11_1_3⟩
    · exact ⟨t_0_11_2_0, ok_0_11_2_0⟩
    · exact ⟨t_0_11_2_1, ok_0_11_2_1⟩
    · exact ⟨t_0_11_2_2, ok_0_11_2_2⟩
    · exact ⟨t_0_11_2_3, ok_0_11_2_3⟩
    · exact ⟨t_0_11_3_0, ok_0_11_3_0⟩
    · exact ⟨t_0_11_3_1, ok_0_11_3_1⟩
    · exact ⟨t_0_11_3_2, ok_0_11_3_2⟩
    · exact ⟨t_0_11_3_3, ok_0_11_3_3⟩
    · exact ⟨t_0_11_4_0, ok_0_11_4_0⟩
    · exact ⟨t_0_11_4_1, ok_0_11_4_1⟩
    · exact ⟨t_0_11_4_2, ok_0_11_4_2⟩
    · exact ⟨t_0_11_4_3, ok_0_11_4_3⟩
    · exact ⟨t_0_11_5_0, ok_0_11_5_0⟩
    · exact ⟨t_0_11_5_1, ok_0_11_5_1⟩
    · exact ⟨t_0_11_5_2, ok_0_11_5_2⟩
    · exact ⟨t_0_11_5_3, ok_0_11_5_3⟩
    · exact ⟨t_0_11_6_0, ok_0_11_6_0⟩
    · exact ⟨t_0_11_6_1, ok_0_11_6_1⟩
    · exact ⟨t_0_11_6_2, ok_0_11_6_2⟩
    · exact ⟨t_0_11_6_3, ok_0_11_6_3⟩
  · interval_cases ny <;> interval_cases nhw
    · exact ⟨t_0_12_0_0, ok_0_12_0_0⟩
    · exact ⟨t_0_12_0_1, ok_0_12_0_1⟩
    · exact ⟨t_0_12_0_2, ok_0_12_0_2⟩
    · exact ⟨t_0_12_0_3, ok_0_12_0_3⟩
    · exact ⟨t_0_12_1_0, ok_0_12_1_0⟩
    · exact ⟨t_0_12_1_1, ok_0_12_1_1⟩
    · exact ⟨t_0_12_1_2, ok_0_12_1_2⟩
    · exact ⟨t_0_12_1_3, ok_0_12_1_3⟩
    · exact ⟨t_0_12_2_0, ok_0_12_2_0⟩
    · exact ⟨t_0_12_2_1, ok_0_12_2_1⟩
    · exact ⟨t_0_12_2_2, ok_0_12_2_2⟩
    · exact ⟨t_0_12_2_3, ok_0_12_2_3⟩
    · exact ⟨t_0_12_3_0, ok_0_12_3_0⟩
    · exact ⟨t_0_12_3_1, ok_0_12_3_1⟩
    · exact ⟨t_0_12_3_2, ok_0_12_3_2⟩
    · exact ⟨t_0_12_3_3, ok_0_12_3_3⟩
    · exact ⟨t_0_12_4_0, ok_0_12_4_0⟩
    · exact ⟨t_0_12_4_1, ok_0_12_4_1⟩
    · exact ⟨t_0_12_4_2, ok_0_12_4_2⟩
    · exact ⟨t_0_12_4_3, ok_0_12_4_3⟩
    · exact ⟨t_0_12_5_0, ok_0_12_5_0⟩
    · exact ⟨t_0_12_5_1, ok_0_12_5_1⟩
    · exact ⟨t_0_12_5_2, ok_0_12_5_2⟩
    · exact ⟨t_0_12_5_3, ok_0_12_5_3⟩
    · exact ⟨t_0_12_6_0, ok_0_12_6_0⟩
    · exact ⟨t_0_12_6_1, ok_0_12_6_1⟩
    · exact ⟨t_0_12_6_2, ok_0_12_6_2⟩
    · exact ⟨t_0_12_6_3, ok_0_12_6_3⟩
