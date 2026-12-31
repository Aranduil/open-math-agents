import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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


private def t_1_11_0_0 : CertTree := lf [m eC3 3,p uK6 1]
private lemma ok_1_11_0_0 : checkBucket 1 11 0 0 t_1_11_0_0 = true := by decide +kernel
private def t_1_11_0_1 : CertTree := lf [m eC3 1,p eQm 1,p uFp0 1]
private lemma ok_1_11_0_1 : checkBucket 1 11 0 1 t_1_11_0_1 = true := by decide +kernel
private def t_1_11_0_3_0 : CertTree := lf [m eNhw 1,p eWa0 1]
private lemma ok_1_11_0_3_0 : checkC0Child 1 11 0 3 0 0 t_1_11_0_3_0 = true := by decide +kernel
private def t_1_11_0_3_1 : CertTree := lf [m eNhw 1,p eWa0 1]
private lemma ok_1_11_0_3_1 : checkC0Child 1 11 0 3 0 2 t_1_11_0_3_1 = true := by decide +kernel
private def t_1_11_0_3_2 : CertTree := lf [p eC0 6,p eC2 40,p eC3 1,m eC4 1,m eC5 12,m eLm 4,m eNhw 296,p eWa0 33,m eYa0 10,p eUf3 4,m eTd3 2,m eQ0 8,p eQ3 7,m eQs 7,m eUo3 5,m eUo0 2,p eTdY 3,m eAc 2,p ePy1 2,p uWto 7,p uCrL 7,p uFo3 10,p uLp2 7,p uLp4 2,p uCy 2,p uCr3 1,p uCr5 23,p uC01 3,p uC03 53,p uPw2 2,p uPw3 2,p uPw4 2,p uPy1 2,p uU13 1,p uRu4 5,p uLo1 16,p uL0 16,p uMpd 17]
private lemma ok_1_11_0_3_2 : checkC0Child 1 11 0 3 0 4 t_1_11_0_3_2 = true := by decide +kernel
private def t_1_11_0_3_3 : CertTree := lf [p eC0 4,p eC2 12,p eC3 5,m eLm 1,m eNhw 219,m eYa0 17,p eUf3 2,m eTd0 1,m eQ0 6,p eQ3 4,m eQs 4,m eUo3 2,p eTdY 7,p eUoY 5,m eAc 3,p uWto 5,p uCrL 5,p uFo3 13,p uLp3 1,p uLp4 1,p uLp6 18,p uCy 4,p uCr4 4,p uCr5 1,p uC03 41,p uU13 1,p uRu4 3,p uLo1 13,p uL0 13,p uMpd 14,p uMru 1]
private lemma ok_1_11_0_3_3 : checkC0Child 1 11 0 3 0 6 t_1_11_0_3_3 = true := by decide +kernel
private def t_1_11_0_3_4 : CertTree := lf [m eNhw 1,p eWa0 1]
private lemma ok_1_11_0_3_4 : checkC0Child 1 11 0 3 1 1 t_1_11_0_3_4 = true := by decide +kernel
private def t_1_11_0_3_5 : CertTree := wS [lf [p eC2 13314,m eNhw 75960,p eWa0 586,m eTd3 5068,m eTd0 788,m eQm 1736,m eUo3 2564,p eUo0 424,m eUoY 626,p eAc 626,p eW0 586,p eW51 15192,p uR31 586,p uLp1 404,p uLp2 3978,p uLp3 202,p uLp4 3190,p uWuf 8222,p uMpd 6970,p uMru 626,p wRc0 586,p wCr6 21909,p wYra 586],lf [p eC1 6,p eC2 14,m eLm 6,m eNhw 186,p eWa0 20,p eYa0 46,m eTd3 10,m eTd0 10,p eQm 3,m eUo3 8,p eUo0 2,m eUoY 2,p eAc 2,p ePy1 10,p eW0 10,p eW51 10,p uTo1 10,p uTo3 10,p uR33 20,p uLp4 10,p uCr4 10,p uPw3 10,p uPw4 10,p uWuf 12,p uMpd 8,p uMru 2,p wRc0 20,p wPc0 10,p wCa1 10,p wCr6 56,p wYr 20],lf [p eC0 3858300,p eC1 3153150,p eC2 36867600,p eC4 1986600,m eLm 243115950,m eNhw 1493426550,p eYa0 555693600,p eUf3 115769500,m eTd3 138923400,m eTd0 138923400,p eQm 92615600,m eUo3 58004100,p eUo0 80665200,m eUoY 80665200,p eAc 80665200,p ePy1 347308500,m eW51 277846800,p uTo1 138923400,p uTo3 138923400,p uLp2 18754659,p uLp4 138923400,p uCr4 121783500,p uPw2 138923400,p uPw3 208385100,p uLo1 104192550,p uWuf 104192550,p uL0 104192550,p uMpd 58004100,p uMru 80665200,p wPc0 208385100,p wPc6 347308500,p wP0 208385100,p wCr1 173654250,p wCa1 347308500,p wCa2 138923400,p wN3 104192550],lf [p eC2 291,m eNhw 2277,p eWa0 214,p eYa0 244,m eTd3 110,m eTd0 10,p eQ3 100,m eQs 107,m eUo3 90,p eUo0 10,p eTdY 10,m eUoY 10,p eAc 10,p eW0 214,p eW51 428,p uLp2 100,p uLp4 100,p uWuf 124,p uMpd 107,p wRc0 214,p wCr6 565,p wYr 214,p wW3c 214],lf [p eC2 33,m eLm 195,m eNhw 804,p eWa0 66,p eYa0 117,p eUf3 122,m eTd3 60,p eQ3 60,m eQs 66,p eQm 52,p eUo3 5,p eUo0 65,m eUoY 65,p eAc 65,p ePy1 234,m eW0 15,m eW51 183,p uR33 66,p uR01 66,p uLp4 60,p uLp6 51,p uCr4 60,p uPw2 234,p uPw3 183,p uLo1 51,p uL0 51,p uMpd 1,p uMru 50,p wPc6 234,p wP0 234,p wCa1 234,p wCa2 51,p wYr 66],lf [m eLm 942,m eNhw 4753,p eUf3 783,m eTd3 485,m eTd0 132,m eQ0 94,p eQ3 259,m eQs 259,p eUo3 93,p eUo0 446,p eTdY 226,m eUoY 352,p eAc 446,p ePy1 1380,m eW0 552,p uR01 184,p uLp3 94,p uLp4 447,p uLp6 600,p uCy 188,p uCr4 353,p uPw2 966,p uPw3 690,p uLo1 412,p uL0 412,p uMpd 177,p uMru 160,p wPc1 1380,p wPc6 1380,p wP0 1380,p wCa0 414,p wCa2 690,p wYr 184,p wW3c 184]]
private lemma ok_1_11_0_3_5 : checkC0Child 1 11 0 3 1 3 t_1_11_0_3_5 = true := by decide +kernel
private def t_1_11_0_3_6 : CertTree := lf [p eC2 54,m eC5 99,m eLm 72,m eNhw 990,m eYa0 99,m eTd0 28,m eQ0 12,p eQm 27,p eUo0 52,p eTdY 40,p eUoY 59,m eAc 47,p uFo3 99,p uLp3 12,p uLp4 24,p uLp6 111,p uCy 24,p uCr4 12,p uC03 198,p uLo1 87,p uL0 87,p uMpd 87]
private lemma ok_1_11_0_3_6 : checkC0Child 1 11 0 3 1 5 t_1_11_0_3_6 = true := by decide +kernel
private def t_1_11_0_3_7 : CertTree := lf [m eNhw 1,p eWa0 1]
private lemma ok_1_11_0_3_7 : checkC0Child 1 11 0 3 2 0 t_1_11_0_3_7 = true := by decide +kernel
private def t_1_11_0_3_8 : CertTree := wS [lf [p eC1 1,p eWa0 1,p eYa0 1,m eW1 1,p wCr6 1],lf [p eC2 5481033,p eC3 1964,m eLm 8536035,m eNhw 63076806,p eWa0 2695590,p eYa0 14017068,p eUf3 3294610,m eTd3 4672356,p eQ3 4672356,m eQs 4672356,p eQm 2276276,m eUo3 1826706,p eUo0 2845836,m eUoY 2845836,p eAc 2845836,p ePy1 10243242,m eW51 3773826,p uR33 449265,p uR01 449265,p uLp2 4672356,p uLp4 4672356,p uPw3 7907064,p uLo1 4672356,p uWuf 4223091,p uL0 4672356,p uMpd 1826706,p uMru 2845836,p wPc0 10243242,p wPc6 10243242,p wP0 10243242,p wCa1 23361780,p wCr2 4223091,p wCa2 2336178,p wN3 4672356,p wYr 449265],lf [p eC4 7602,m eC5 30408,m eLm 3429,m eNhw 106149,p eYa0 1116,p eUf3 13033,m eTd3 6520,m eTd0 1291,m eQ0 4602,p eQ3 4545,m eQs 4545,p eUo3 8461,p eUo0 11863,p eTdY 3118,m eUoY 11863,p eAc 4261,p ePy1 11403,m eW1 64644,p uR01 771,p uLp4 3402,p uLp6 8772,p uCr4 3402,p uC04 483,p uPw2 5343,p uLo1 8772,p uL0 8772,p uMpd 3402,p uMru 5370,p wP0 18603,p wCa0 6060,p wCr2 4173,p wYra 771,p wW3c 771,p wC2 3801]]
private lemma ok_1_11_0_3_8 : checkC0Child 1 11 0 3 2 2 t_1_11_0_3_8 = true := by decide +kernel
private def t_1_11_0_3_9 : CertTree := lf [p eC2 9,m eNhw 84,m eWa0 6,m eYa0 6,m eTd0 6,p eQm 6,p eTdY 1,p ePy1 5,p uTo1 6,p uTo3 6,p uFo3 1,p uCr5 6,p uC04 12,p uPyA 5,p uLo1 6,p uL0 6,p uMpd 6]
private lemma ok_1_11_0_3_9 : checkC0Child 1 11 0 3 2 4 t_1_11_0_3_9 = true := by decide +kernel
private def t_1_11_0_3_10 : CertTree := lf [p eC2 9,m eNhw 84,m eWa0 6,m eYa0 6,m eTd0 6,p eQm 6,p eTdY 1,p ePy1 5,p uTo1 6,p uTo3 6,p uFo3 1,p uLp6 6,p uC04 12,p uPyA 5,p uLo1 6,p uL0 6,p uMpd 6]
private lemma ok_1_11_0_3_10 : checkC0Child 1 11 0 3 2 6 t_1_11_0_3_10 = true := by decide +kernel
private def t_1_11_0_3_11 : CertTree := lf [p eC0 54,m eC5 9,m eNhw 129,m eWa0 15,p eUf3 2,m eTd3 2,m eTd0 8,p eUo3 2,m eUo0 1,p eTdY 2,m eUoY 2,m eAc 1,m eTdH 12,p uTo1 15,p uTo3 3,p uTfq 12,p uLp2 6,p uLp3 6,p uCr5 3,p uC04 18,p uLo1 3,p uL0 3,p uMpd 3]
private lemma ok_1_11_0_3_11 : checkC0Child 1 11 0 3 3 1 t_1_11_0_3_11 = true := by decide +kernel
private def t_1_11_0_3_12 : CertTree := lf [p eC0 12,p eC2 9,m eNhw 96,m eWa0 6,m eYa0 6,m eTd0 6,p eQm 6,p eTdY 1,p ePy1 5,p uTo1 6,p uTo3 6,p uFo3 1,p uCr5 6,p uC04 12,p uPyA 5,p uLo1 6,p uL0 6,p uMpd 6]
private lemma ok_1_11_0_3_12 : checkC0Child 1 11 0 3 3 3 t_1_11_0_3_12 = true := by decide +kernel
private def t_1_11_0_3_13 : CertTree := lf [p eC0 12,p eC2 9,m eNhw 96,m eWa0 6,m eYa0 6,m eTd0 6,p eQm 6,p eTdY 1,p ePy1 5,p uTo1 6,p uTo3 6,p uFo3 1,p uLp6 6,p uC04 12,p uPyA 5,p uLo1 6,p uL0 6,p uMpd 6]
private lemma ok_1_11_0_3_13 : checkC0Child 1 11 0 3 3 5 t_1_11_0_3_13 = true := by decide +kernel
private def t_1_11_0_3 : CertTree := CertTree.c0 [t_1_11_0_3_0,t_1_11_0_3_1,t_1_11_0_3_2,t_1_11_0_3_3,t_1_11_0_3_4,t_1_11_0_3_5,t_1_11_0_3_6,t_1_11_0_3_7,t_1_11_0_3_8,t_1_11_0_3_9,t_1_11_0_3_10,t_1_11_0_3_11,t_1_11_0_3_12,t_1_11_0_3_13]
private lemma ok_1_11_0_3 : checkBucket 1 11 0 3 t_1_11_0_3 = true := checkBucket_c0_14 1 11 0 3 t_1_11_0_3_0 t_1_11_0_3_1 t_1_11_0_3_2 t_1_11_0_3_3 t_1_11_0_3_4 t_1_11_0_3_5 t_1_11_0_3_6 t_1_11_0_3_7 t_1_11_0_3_8 t_1_11_0_3_9 t_1_11_0_3_10 t_1_11_0_3_11 t_1_11_0_3_12 t_1_11_0_3_13 ok_1_11_0_3_0 ok_1_11_0_3_1 ok_1_11_0_3_2 ok_1_11_0_3_3 ok_1_11_0_3_4 ok_1_11_0_3_5 ok_1_11_0_3_6 ok_1_11_0_3_7 ok_1_11_0_3_8 ok_1_11_0_3_9 ok_1_11_0_3_10 ok_1_11_0_3_11 ok_1_11_0_3_12 ok_1_11_0_3_13

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro qM Lm ny nhw hslice hval
  rcases hval with ⟨_, _, _, _, hnhw⟩
  rcases hslice with ⟨rfl, rfl, rfl, hne⟩
  have hwc : nhw = 0 ∨ nhw = 1 ∨ nhw = 3 := by omega
  rcases hwc with rfl | rfl | rfl
  · exact ⟨t_1_11_0_0, ok_1_11_0_0⟩
  · exact ⟨t_1_11_0_1, ok_1_11_0_1⟩
  · exact ⟨t_1_11_0_3, ok_1_11_0_3⟩
