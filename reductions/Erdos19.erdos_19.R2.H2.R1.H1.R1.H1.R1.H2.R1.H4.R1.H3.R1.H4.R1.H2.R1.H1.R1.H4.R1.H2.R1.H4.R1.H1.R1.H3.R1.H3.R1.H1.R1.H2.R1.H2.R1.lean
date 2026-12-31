import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1

/-! SubA2 c0=1 Tier 4: full Farkas dispatch (Dispatch..Dispatch2) -> 4 compact certificate leaves. -/

open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.conflict QuadCore.endpoints
  QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi phi2 cblk csz balScore nb cover
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

open private
  pnVal evalOrZero farkas_contra_of_nat genV0 genV1 genV2 vFAll vOAll vC0All initCtx p m tagAllowed
  eval0 eval1 eval2 eval3 eval4 eval5 evalS evalRhs c0PairsList wSplits ySplits n1RSplits n1DSplits
  n2ModeSplits n2SameBCSplits co2Splits n2ConnRSplits n2ConnDSplits n2MO1RSplits n3HallSplits
  checkCertFast_sound checkTree checkTreeList_mem checkTreeC0_mem checkBucket suba2_edge_cov suba2_lm_le_13
  suba2_extract_frame c2 suba2_used_x suba2_c01_lm_ge_8 suba2_pairs_summary uOOf ApNoX dbl_count_mem
  V0Rec V0Rec.mk V0Rec.r V0Rec.td V0Rec.uc0 V1Rec V1Rec.mk V1Rec.r V1Rec.td V1Rec.uF V2Rec V2Rec.mk
  V2Rec.r V2Rec.uO V2Rec.uc0 V3Rec V3Rec.mk V3Rec.b V3Rec.cw012 V3Rec.py1 V3Rec.py3 V3Rec.cw012t
  V3Rec.cwCrt V4Rec V4Rec.mk V4Rec.cw012t V4Rec.cwCrt V5Rec V5Rec.mk V5Rec.wA V5Rec.yA Ctx Ctx.mk
  Ctx.qM Ctx.Lm Ctx.ny Ctx.nhw Ctx.c0Fixed Ctx.wA0 Ctx.yA0 Ctx.wFixed Ctx.nw52c0 Ctx.nw52c1 Ctx.nw51
  Ctx.yFixed Ctx.n52c0 Ctx.n52c1 Ctx.n6 Ctx.br SubA2Frame SubA2Frame.mk SubA2Frame.w3 SubA2Frame.w4
  SubA2Frame.i3 SubA2Frame.Tx SubA2Frame.hTx_eq SubA2Frame.hTxc SubA2State SubA2State.mk SubA2State.M
  SubA2State.hL SubA2State.hM SubA2State.c SubA2State.hc SubA2State.A SubA2State.hA SubA2State.hmin
  SubA2State.x SubA2State.hacx SubA2State.htdx SubA2State.F SubA2State.hcsz1 Branch Branch.none
  Branch.n1R Branch.n1D Branch.n2Mode n2Mode Branch.n2SamePre n2SamePre Branch.n2SameBC n2SameBC
  Branch.n2DiffPre n2DiffPre Branch.n2CO2 n2CO2 Branch.n2ConnR n2ConnR Branch.n2ConnD n2ConnD
  Branch.n2MO1 n2MO1 Branch.n2MO1R n2MO1R Branch.n3CO2 n3CO2 Branch.n3E1 n3E1 Branch.n3Hall n3Hall
  RowTag RowTag.eAc eAc RowTag.eC0 eC0 RowTag.eC1 eC1 RowTag.eC2 eC2 RowTag.eC3 eC3 RowTag.eC4
  eC4 RowTag.eC5 eC5 RowTag.eD0 eD0 RowTag.eD0s eD0s RowTag.eD1 eD1 RowTag.eD1v eD1v RowTag.eDyv
  eDyv RowTag.eE2 eE2 RowTag.eFy eFy RowTag.eLm eLm RowTag.eNhw eNhw RowTag.eNy eNy RowTag.ePy1
  ePy1 RowTag.eQ0 eQ0 RowTag.eQ3 eQ3 RowTag.eQm eQm RowTag.eQs eQs RowTag.eR1s eR1s RowTag.eR1v
  eR1v RowTag.eR2s eR2s RowTag.eR2v eR2v RowTag.eRed eRed RowTag.eTd0 eTd0 RowTag.eTd3 eTd3 RowTag.eTdH
  eTdH RowTag.eTdY eTdY RowTag.eUf3 eUf3 RowTag.eUo0 eUo0 RowTag.eUo3 eUo3 RowTag.eUoY eUoY RowTag.eW51
  eW51 RowTag.eW0 eW0 RowTag.eW1 eW1 RowTag.eWa0 eWa0 RowTag.eWaU eWaU RowTag.eY0 eY0 RowTag.eY1
  eY1 RowTag.eY6 eY6 RowTag.eYa0 eYa0 RowTag.eYaU eYaU RowTag.uC01 uC01 RowTag.uC02 uC02 RowTag.uC03
  uC03 RowTag.uC04 uC04 RowTag.uC05 uC05 RowTag.uC06 uC06 RowTag.uC2q uC2q RowTag.uCr1 uCr1 RowTag.uCr2
  uCr2 RowTag.uCr3 uCr3 RowTag.uCr4 uCr4 RowTag.uCr5 uCr5 RowTag.uCrL uCrL RowTag.uCf1 uCf1 RowTag.uCf2
  uCf2 RowTag.uCfC uCfC RowTag.uCo2 uCo2 RowTag.uCo3 uCo3 RowTag.uCy uCy RowTag.uE2 uE2 RowTag.uEn1
  uEn1 RowTag.uEp uEp RowTag.uFo1 uFo1 RowTag.uFo3 uFo3 RowTag.uFo4 uFo4 RowTag.uFo5 uFo5 RowTag.uFp0
  uFp0 RowTag.uFlc uFlc RowTag.uHiy uHiy RowTag.uK6 uK6 RowTag.uL0 uL0 RowTag.uLo1 uLo1 RowTag.uLo2
  uLo2 RowTag.uL3 uL3 RowTag.uLp1 uLp1 RowTag.uLp2 uLp2 RowTag.uLp3 uLp3 RowTag.uLp4 uLp4 RowTag.uLp6
  uLp6 RowTag.uMpd uMpd RowTag.uMru uMru RowTag.uN1c uN1c RowTag.uNy1 uNy1 RowTag.uNy2 uNy2 RowTag.uPw1
  uPw1 RowTag.uPw2 uPw2 RowTag.uPw3 uPw3 RowTag.uPw4 uPw4 RowTag.uPy1 uPy1 RowTag.uPy2 uPy2 RowTag.uPy3
  uPy3 RowTag.uPy4 uPy4 RowTag.uPy5 uPy5 RowTag.uPy6 uPy6 RowTag.uPy7 uPy7 RowTag.uPy8 uPy8 RowTag.uPy9
  uPy9 RowTag.uPyA uPyA RowTag.uP55 uP55 RowTag.uP66 uP66 RowTag.uRu4 uRu4 RowTag.uR01 uR01 RowTag.uR02
  uR02 RowTag.uR03 uR03 RowTag.uR04 uR04 RowTag.uR05 uR05 RowTag.uR31 uR31 RowTag.uR32 uR32 RowTag.uR33
  uR33 RowTag.uR34 uR34 RowTag.uR35 uR35 RowTag.uS2 uS2 RowTag.uTc uTc RowTag.uTf1 uTf1 RowTag.uTf2
  uTf2 RowTag.uTf3 uTf3 RowTag.uTf4 uTf4 RowTag.uTfn uTfn RowTag.uTfc uTfc RowTag.uTfq uTfq RowTag.uTo1
  uTo1 RowTag.uTo2 uTo2 RowTag.uTo3 uTo3 RowTag.uToq uToq RowTag.uU04 uU04 RowTag.uU13 uU13 RowTag.uWpd
  uWpd RowTag.uWtd uWtd RowTag.uWto uWto RowTag.uWuf uWuf RowTag.uWy1 uWy1 RowTag.uWy2 uWy2 RowTag.uY35
  uY35 RowTag.wC2 wC2 RowTag.wCa1 wCa1 RowTag.wCa0 wCa0 RowTag.wCa2 wCa2 RowTag.wCr1 wCr1 RowTag.wCr0
  wCr0 RowTag.wCr2 wCr2 RowTag.wCr6 wCr6 RowTag.wCy0 wCy0 RowTag.wLc0 wLc0 RowTag.wLin wLin RowTag.wM2
  wM2 RowTag.wN3 wN3 RowTag.wNo2 wNo2 RowTag.wP0 wP0 RowTag.wPc1 wPc1 RowTag.wPc0 wPc0 RowTag.wPc2
  wPc2 RowTag.wPc6 wPc6 RowTag.wRc0 wRc0 RowTag.wTf0 wTf0 RowTag.wTf1 wTf1 RowTag.wW0c wW0c RowTag.wW3c
  wW3c RowTag.wYr wYr RowTag.wYra wYra RowTag.yP55 yP55 RowTag.yP66 yP66 RowTag.yPy0 yPy0 RowTag.yPy1
  yPy1 RowTag.yS2 yS2 RowTag.b1Fb b1Fb RowTag.m0Cr m0Cr RowTag.m0Co m0Co RowTag.m0E2 m0E2 RowTag.m0Ln
  m0Ln RowTag.m0R1 m0R1 RowTag.m0R2 m0R2 RowTag.m0To m0To RowTag.m0V1 m0V1 RowTag.m1Dc m1Dc RowTag.m1Dy
  m1Dy RowTag.m1E1 m1E1 RowTag.m1No m1No RowTag.m1R1 m1R1 RowTag.m1R2 m1R2 RowTag.sB1 sB1 RowTag.sE0
  sE0 RowTag.sS2 sS2 RowTag.sSy sSy RowTag.sU0b sU0b RowTag.dC2o dC2o RowTag.dCo2 dCo2 RowTag.dD3y
  dD3y RowTag.dDyo dDyo RowTag.hC0 hC0 RowTag.hC1 hC1 RowTag.hSu hSu RowTag.oFb oFb RowTag.oMo
  oMo RowTag.tCo2 tCo2 RowTag.tE1 tE1 RowTag.tW0b tW0b RowTag.tWco tWco RowTag.b1Cov b1Cov RowTag.sEx
  sEx RowTag.dHic dHic RowTag.dLoc dLoc RowTag.hS0 hS0 RowTag.hS1 hS1 RowTag.oEx oEx RowTag.tHic
  tHic RowTag.tLoc tLoc RowTag.tS0 tS0 RowTag.tS1 tS1 CertTree CertTree.lf lf CertTree.ef ef CertTree.c0
  CertTree.wS wS CertTree.yS yS CertTree.n1R CertTree.n1D CertTree.n2M n2M CertTree.n2SD n2SD
  CertTree.n2SB n2SB CertTree.n2C n2C CertTree.n2CR n2CR CertTree.n2CD n2CD CertTree.n2O n2O CertTree.n2OR
  n2OR CertTree.n3C n3C CertTree.n3E n3E V0Rec.uO V0Rec.isHi V0Rec.pyw V0Rec.isW52c0 V0Rec.isW52c1
  V0Rec.isW52 V0Rec.isW51 V0Rec.isW6 V0Rec.isM2 V1Rec.uO V2Rec.isHi V2Rec.isY52 V2Rec.isY52c0
  V2Rec.isY52c1 V2Rec.isY6 V2Rec.fcap V2Rec.pyy55cap V3Rec.w012t V3Rec.yP V4Rec.w012u V4Rec.w34u
  V4Rec.yO V4Rec.covO V4Rec.yMissPos V4Rec.cMissPos Ctx.Nc0 Ctx.nw6 Ctx.nhi1 Ctx.nm2 Ctx.rW012Cap
  Ctx.qL Ctx.LL Ctx.maxPd Ctx.maxRu Ctx.setC0 Ctx.setW Ctx.setY Ctx.setBr RowTag.isUb W012 W34
  Y O_cols F_cols SubA2State.c0 SubA2State.qM SubA2State.Lm v0Of v1Of v2Of W012_hi W51 W52c0 W52c1
  W52 W6 Y_hi Y52 Y52c0 Y52c1 Y6 SubA2State.nhw SubA2State.ny SubA2State.wA0 SubA2State.yA0 SubA2State.Nc0
  v3Of v4Of v5Of g0 g1 g2 g3 g4 g5 sc SubA2State.card_W012 SubA2State.card_W34 SubA2State.card_Y
  SubA2State.card_O SubA2State.card_F SubA2State.v3Of_spec SubA2State.v5Of_spec SubA2State.hg0_mem
  SubA2State.hg1_mem SubA2State.hg2_mem
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

open private
  W012_lo EnoX SubA2State.sum_g0 SubA2State.sum_g1 SubA2State.sum_g2 SubA2State.sum_g3 SubA2State.sum_g4
  SubA2State.sum_g5 SubA2State.wy_f_pair_props SubA2State.hg3_mem SubA2State.hg4_mem SubA2State.hg5_mem
  SubA2State.v5_wA_yA_eq sum_fin21_expand sum_pn_int SubA2State.w012_hi_part SubA2State.eq_lm_sound
  SubA2State.eq_uf34_sound SubA2State.eq_td34_sound SubA2State.eq_td012_sound SubA2State.eq_q012_sound
  SubA2State.eq_q34_sound SubA2State.eq_qsum_sound SubA2State.eq_qm_sound SubA2State.eq_uo34_sound
  SubA2State.eq_uo012_sound SubA2State.eq_tdy_sound SubA2State.eq_uoy_sound SubA2State.eq_ac_sound
  SubA2State.eq_red_sound SubA2State.eq_fy_sound SubA2State.eq_py1_sound SubA2State.eq_tdhi_sound
  SubA2State.ub_lp1_sound SubA2State.ub_lp2_sound SubA2State.ub_lp3_sound SubA2State.ub_lp4_sound
  SubA2State.ub_k6_sound SubA2State.ub_cy_sound SubA2State.ub_c2qd_sound SubA2State.ub_tc_sound
  SubA2State.ub_maxpd_maxru_sound SubA2State.ub_y35_sound SubA2State.ub_w34_basic_sound SubA2State.disj_W012_W34
  SubA2State.disj_W012_Y SubA2State.x_not_W012 SubA2State.x_not_W34 SubA2State.c0_not_F SubA2State.c0_not_O
  SubA2State.triple_le1_W34 SubA2State.W012_hi_sub SubA2State.pc_card_eq_ac SubA2State.ub_fo_sound
  SubA2State.ub_td_hi_sound SubA2State.ub_cw_cap_sound SubA2State.sc20_eq_sum_W34 SubA2State.ub_w34_tdo_sound
  SubA2State.ub_rw_cr_sound SubA2State.ub_whi_y_sound SubA2State.ub_nhw_guarded_sound subset_of_card_inter_eq
  SubA2State.degNoX_W012 SubA2State.degNoX_W34 SubA2State.enox_uO_sum SubA2State.uO_W012 SubA2State.uO_W34
  SubA2State.ub_c0_s2_u_ru4_sound SubA2State.ub_pyw_pyy_sound SubA2State.ub_lo_ny_hiy_sound
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1

open private
  nw52c0 nw52c1 nw51 nw6 nhi1 nm2 Wm2 n52c0 n52c1 n6 py1Of SubA2State.f_pair_cov_univ SubA2State.w6_props
  SubA2State.w51_props SubA2State.w52c0_props SubA2State.w52c1_props SubA2State.w012_own_o SubA2State.wm2_used_O_eq
  SubA2State.wSplits_mem SubA2State.ySplits_mem SubA2State.uw_basic_sound SubA2State.w012_degNoX_split
  SubA2State.uw_compat_caps_sound SubA2State.uw_m2_c2_no2a_sound SubA2State.uy_sound SubA2State.o_counts_eq
  SubA2State.o_miss_stats SubA2State.w012_hi_miss_O SubA2State.fb2_of_r2_eq_2 SubA2State.n2_mode0_sound
  SubA2State.n2_mode1_sound SubA2State.n2_same_e0o_sound SubA2State.n3_wco_sound SubA2State.exists_co2_median
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1

/- === SubA2SoundBr2 === -/

/- Remaining branch witness lemmas (`n1`, `n2Same`, `n2Diff`, `n2Conn`, `n2MO1`, `n3Hall`)
    for SubA2 c0=1. -/



namespace SubA2Setup

open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 SubA2Farkas

namespace SubA2State

variable (D : SubA2State)

/- ### 1. Shared branch helpers -/

/-- Sum of `py1Of w` over `W012_hi` equals `∑ f ∈ F_cols, (v3Of f).py1`. -/
private lemma sum_py1Of_W012_hi :
    ∑ w ∈ (W012_hi D), (py1Of D) w = ∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f)) := by
  have hS : ∀ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f)) =
      ((SubA2State.A D).filter fun p => p.2 = f ∧ (p.1 ∩ (W012_hi D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card := fun f hf => by
    have hs := ((SubA2State.v3Of_spec D) hf).2
    have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
    have hPs : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter fun p => p.2 = f := by
      ext p; simp only [ApNoX, mem_filter]
      exact ⟨fun ⟨a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, a, hx, b⟩))⟩⟩
    have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) f) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
    rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    change ((ApNoX (SubA2State.A D) (SubA2State.x D) f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card = _
    rw [hPs]; congr 1; ext p; simp only [mem_filter]
    refine ⟨fun ⟨⟨hpA, hpf⟩, hw1, hy1⟩ => ⟨hpA, hpf, ?_, hy1⟩, fun ⟨hpA, hpf, hw1, hy1⟩ => ⟨⟨hpA, hpf⟩, ?_, hy1⟩⟩
    · obtain ⟨w, hw⟩ := card_eq_one.mp hw1; obtain ⟨y, hy⟩ := card_eq_one.mp hy1
      have hwW : w ∈ (W012 D) := (mem_inter.mp (by rw [hw]; simp)).2
      have hwp : w ∈ p.1 := (mem_inter.mp (by rw [hw]; simp)).1
      have hyY : y ∈ (Y D) := (mem_inter.mp (by rw [hy]; simp)).2
      have hyp : y ∈ p.1 := (mem_inter.mp (by rw [hy]; simp)).1
      have hne : w ≠ y := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) hwW (e ▸ hyY)
      have hpeq : p.1 = {w, y} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = y by simpa using hz) with rfl | rfl; exact hwp; exact hyp)
        (by rw [card_pair hne, pair2 ((SubA2State.hA D).1 p hpA).1])).symm
      have hwhi : w ∈ (W012_hi D) := mem_filter.mpr ⟨hwW, ((SubA2State.wy_f_pair_props D) hwW hyY hf (hpf ▸ hpeq ▸ hpA)).1⟩
      have heq : p.1 ∩ (W012_hi D) = {w} := by
        ext z; simp only [mem_inter, mem_singleton]
        exact ⟨fun ⟨a, b⟩ => mem_singleton.mp (hw ▸ mem_inter.mpr ⟨a, (SubA2State.W012_hi_sub D) b⟩), fun e => ⟨e ▸ hwp, e ▸ hwhi⟩⟩
      rw [heq, card_singleton]
    · have h2p := pair2 ((SubA2State.hA D).1 p hpA).1
      have hge1 : 1 ≤ (p.1 ∩ (W012 D)).card := (Nat.le_of_eq hw1.symm).trans (card_le_card (inter_subset_inter_left (SubA2State.W012_hi_sub D)))
      have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W012 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
      rw [card_union_of_disjoint ((SubA2State.disj_W012_Y D).mono inter_subset_right inter_subset_right)] at hu; omega
  rw [sum_congr rfl hS]
  let S := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W012_hi D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1
  have hR : ∑ f ∈ (F_cols D), ((SubA2State.A D).filter fun p => p.2 = f ∧ (p.1 ∩ (W012_hi D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card = S.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := S) (t := (F_cols D)) (f := Prod.snd) (fun p hp => (mem_filter.mp hp).2.1)
    rw [hfib]; refine sum_congr rfl fun f hf => ?_; congr 1; ext p; simp only [S, mem_filter]
    exact ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b ▸ hf, c, d⟩, b⟩, fun ⟨⟨a, _, c, d⟩, b⟩ => ⟨a, b, c, d⟩⟩
  rw [hR]
  have hL : S.card = ∑ w ∈ (W012_hi D), (S.filter fun p => w ∈ p.1).card := by
    calc S.card = ∑ p ∈ S, (p.1 ∩ (W012_hi D)).card := by rw [card_eq_sum_ones]; exact sum_congr rfl fun p hp => (mem_filter.mp hp).2.2.1.symm
      _ = ∑ w ∈ (W012_hi D), (S.filter fun p => w ∈ p.1).card := (dbl_count_mem S (W012_hi D) Prod.fst).symm
  rw [hL]; refine sum_congr rfl fun w hw => ?_
  unfold py1Of; congr 1; ext p; simp only [S, mem_filter]
  refine ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b, ?_, d⟩, c⟩, fun ⟨⟨a, b, _, d⟩, c⟩ => ⟨a, b, c, d⟩⟩
  have h2p := pair2 ((SubA2State.hA D).1 p a).1; have hge1 : 1 ≤ (p.1 ∩ (W012_hi D)).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨c, hw⟩⟩
  have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W012_hi D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
  rw [card_union_of_disjoint (((SubA2State.disj_W012_Y D).mono_left (SubA2State.W012_hi_sub D)).mono inter_subset_right inter_subset_right)] at hu; omega

/-- Helper: `py1Of w ≤ 3` for any `w ∈ W012`, and `py1Of w ≤ 2` for `w ∈ W52c1`. -/
private lemma py1Of_le {w : V} (hw : w ∈ (W012 D)) :
    (py1Of D) w ≤ 3 ∧ (w ∈ (W52c1 D) → (py1Of D) w ≤ 2) := by
  let S := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ w ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1
  have hinj : Set.InjOn Prod.snd (S : Set Entry) := fun p1 h1 p2 h2 heq => by
    by_contra hne; exact disjoint_left.mp (((SubA2State.hA D).2 p1 (mem_filter.mp (mem_coe.mp h1)).1 p2 (mem_filter.mp (mem_coe.mp h2)).1 hne).2 heq)
      (mem_filter.mp (mem_coe.mp h1)).2.2.1 (mem_filter.mp (mem_coe.mp h2)).2.2.1
  have hle3 : (py1Of D) w ≤ 3 := by
    have hsub : S.image Prod.snd ⊆ (F_cols D) := fun f hf => by obtain ⟨p, hp, rfl⟩ := mem_image.mp hf; exact (mem_filter.mp hp).2.1
    calc (py1Of D) w = (S.image Prod.snd).card := (card_image_of_injOn hinj).symm
      _ ≤ (F_cols D).card := card_le_card hsub
      _ = 3 := (SubA2State.card_F D)
  refine ⟨hle3, fun hw1 => ?_⟩
  have hprops := (SubA2State.w52c1_props D) hw1
  obtain ⟨ow, howO, hpow, _⟩ := (SubA2State.w012_own_o D) hw
  have how_pc : ow ∈ pc (SubA2State.A D) w := mem_pc.mpr ⟨_, hpow, by simp, rfl⟩
  have hc0_in : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w := by have := hprops.2.2; unfold v0Of at this; by_contra c; simp [c] at this
  have hc0_not_tc : (SubA2State.c0 D) ∉ tc (SubA2State.c D) w := fun h => by
    obtain ⟨T, hwT, hTc⟩ := mem_tc.mp h
    have hTeq : T = (SubA2Frame.Tx (SubA2State.F D)) := by
      have h1 : (cblk (SubA2State.c D) (SubA2State.c0 D)).card = 1 := (SubA2State.hcsz1 D)
      exact card_le_one.mp (Nat.le_of_eq h1) T (mem_filter.mpr ⟨mem_attach _ _, hTc⟩) (SubA2Frame.Tx (SubA2State.F D)) (mem_filter.mpr ⟨mem_attach _ _, (SubA2Frame.hTxc (SubA2State.F D))⟩)
    rw [hTeq, (SubA2Frame.hTx_eq (SubA2State.F D))] at hwT
    rcases (show w = (SubA2State.x D) ∨ w = (SubA2Frame.w3 (SubA2State.F D)) ∨ w = (SubA2Frame.w4 (SubA2State.F D)) by simpa using hwT) with rfl | rfl | rfl
    · exact (SubA2State.x_not_W012 D) hw
    · exact disjoint_left.mp (SubA2State.disj_W012_W34 D) hw (by simp [W34])
    · exact disjoint_left.mp (SubA2State.disj_W012_W34 D) hw (by simp [W34])
  have hc0_pc : (SubA2State.c0 D) ∈ pc (SubA2State.A D) w := (mem_union.mp hc0_in).resolve_left hc0_not_tc
  have hne_oc : ow ≠ (SubA2State.c0 D) := fun e => (SubA2State.c0_not_O D) (e ▸ howO)
  have hdisj : Disjoint (S.image Prod.snd) ({ow, (SubA2State.c0 D)} : Finset I) := by
    rw [disjoint_left]; intro j h1 h2; obtain ⟨p, hp, rfl⟩ := mem_image.mp h1
    rcases (show p.2 = ow ∨ p.2 = (SubA2State.c0 D) by simpa using h2) with e | e
    · exact (mem_sdiff.mp (mem_filter.mp hp).2.1).2 (by simp [O_cols] at howO; rcases howO with rfl | rfl | rfl <;> simp [e])
    · exact (SubA2State.c0_not_F D) (e ▸ (mem_filter.mp hp).2.1)
  have hsub : S.image Prod.snd ∪ {ow, (SubA2State.c0 D)} ⊆ pc (SubA2State.A D) w := union_subset (fun j hj => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj; exact mem_pc.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1, rfl⟩)
    (by intro j hj; rcases (show j = ow ∨ j = (SubA2State.c0 D) by simpa using hj) with rfl | rfl; exact how_pc; exact hc0_pc)
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj, card_pair hne_oc, (SubA2State.pc_card_eq_ac D) w] at hle
  -- Also ac w ≤ 4 because ac + td = 5 and? Wait: if td = 0, then r = 5, ac = 5 -> uO = 2, F = 3, r + ac = 10 > 9! Impossible!
  have hpd_le9 : (V0Rec.r ((v0Of D) w)) + ac (SubA2State.A D) w ≤ 9 := by
    have hup := QuadCore.upper (SubA2State.hM D) w; have hsp := residual_split (SubA2State.hA D) w
    have hpd : pd (SubA2State.M D) w = pairDegree (SubA2State.M D) w := by simp only [pd, PairDegree, Pairs, pairDegree, filter_filter]
    change rdeg (SubA2State.M D) (SubA2State.A D) w + ac (SubA2State.A D) w ≤ 9; omega
  have hr5 := hprops.1
  change (py1Of D) w + 2 ≤ ac (SubA2State.A D) w at hle
  change (V0Rec.r ((v0Of D) w)) + ac (SubA2State.A D) w ≤ 9 at hpd_le9
  omega

/-- Every `w ∈ Wm2` lies in ZERO `O`-blocks! -/
private lemma wm2_no_O_blk {w : V} (hw : w ∈ (Wm2 D)) {o : I} (ho : o ∈ (O_cols D))
    {T : ↑(Triples (SubA2State.M D))} (hT : T ∈ cblk (SubA2State.c D) o) : w ∉ T.1 := by
  intro hwT
  obtain ⟨ow, howO, hpow, _⟩ := (SubA2State.w012_own_o D) (filter_subset _ _ hw)
  obtain ⟨ow', _, _, hOeq⟩ := (SubA2State.wm2_used_O_eq D) hw
  have ho_eq_ow : o = ow := by
    have h1 : o ∈ used (SubA2State.c D) (SubA2State.A D) w ∩ (O_cols D) := mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨T, hwT, (mem_filter.mp hT).2⟩), ho⟩
    have h2 : ow ∈ used (SubA2State.c D) (SubA2State.A D) w ∩ (O_cols D) := mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hpow, by simp, rfl⟩), howO⟩
    rw [hOeq, mem_singleton] at h1 h2; exact h1.trans h2.symm
  exact disjoint_left.mp (((SubA2State.hA D).1 _ hpow).2 T ((mem_filter.mp hT).2.trans ho_eq_ow)) hwT (by simp)

/-- For any `w ∈ W012`, `(nb EnoX w ∩ W34).card + ∑_{C} ∑_{T ∈ cblk c j, w ∈ T} (T ∩ W34).card ≤ 2`
    (for `C = O_cols` or `C = F_cols`), by linearity on pairs `{w, u}` (`u ∈ W34`). -/
private lemma w012_r2_add_cwCrt_le2 {w : V} (hw : w ∈ (W012 D)) (C : Finset I) (hc0C : (SubA2State.c0 D) ∉ C) :
    (nb (EnoX D) w ∩ (W34 D)).card +
      (∑ j ∈ C, ∑ T ∈ cblk (SubA2State.c D) j, if w ∈ T.1 then (T.1 ∩ (W34 D)).card else 0) ≤ 2 := by
  -- Map each `(T, u)` with `w ∈ T, u ∈ T ∩ W34, c T ∈ C` to `u ∈ W34`: injective & disjoint from `nb EnoX w ∩ W34`!
  let S_blk := ((Triples (SubA2State.M D)).attach.filter fun T => (SubA2State.c D) T ∈ C ∧ w ∈ T.1)
  have hsum_blk : (∑ j ∈ C, ∑ T ∈ cblk (SubA2State.c D) j, if w ∈ T.1 then (T.1 ∩ (W34 D)).card else 0) =
      ∑ T ∈ S_blk, (T.1 ∩ (W34 D)).card := by
    have h1 : ∀ j ∈ C, (∑ T ∈ cblk (SubA2State.c D) j, if w ∈ T.1 then (T.1 ∩ (W34 D)).card else 0) =
        ∑ T ∈ S_blk.filter (fun T => (SubA2State.c D) T = j), (T.1 ∩ (W34 D)).card := fun j hj => by
      rw [← sum_filter]; congr 1; ext T; simp only [S_blk, cblk, mem_filter, mem_attach, true_and]
      exact ⟨fun ⟨a, b⟩ => ⟨⟨a ▸ hj, b⟩, a⟩, fun ⟨⟨_, b⟩, a⟩ => ⟨a, b⟩⟩
    rw [sum_congr rfl h1]
    exact Finset.sum_fiberwise_of_maps_to (s := S_blk) (t := C) (g := (SubA2State.c D)) (fun T hT => (mem_filter.mp hT).2.1) _
  rw [hsum_blk]
  have hd_blk : Set.PairwiseDisjoint (S_blk : Set ↑(Triples (SubA2State.M D))) (fun T => T.1 ∩ (W34 D)) := fun T1 h1 T2 h2 hne => by
    change Disjoint _ _; rw [disjoint_left]; intro u hu1 hu2
    have hw1 : w ∈ T1.1 := (mem_filter.mp h1).2.2; have hw2 : w ∈ T2.1 := (mem_filter.mp h2).2.2
    have hwu : w ≠ u := fun e => disjoint_left.mp (SubA2State.disj_W012_W34 D) hw (e ▸ (mem_inter.mp hu1).2)
    have hlin := QuadFrame.linear (SubA2State.hL D) T1.1 (QuadCore.subset (SubA2State.hM D) (mem_filter.mp T1.2).1)
      T2.1 (QuadCore.subset (SubA2State.hM D) (mem_filter.mp T2.2).1) (fun e => hne (Subtype.ext e))
    have hsub : ({w, u} : B) ⊆ T1.1 ∩ T2.1 := insert_subset (mem_inter.mpr ⟨hw1, hw2⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hu1).1, (mem_inter.mp hu2).1⟩))
    have := card_le_card hsub; rw [card_pair hwu] at this; omega
  have hd_rem : Disjoint (nb (EnoX D) w ∩ (W34 D)) (S_blk.biUnion fun T => T.1 ∩ (W34 D)) := by
    rw [disjoint_left]; intro u huR huB
    obtain ⟨T, hT, huT⟩ := mem_biUnion.mp huB
    have hwT : w ∈ T.1 := (mem_filter.mp hT).2.2
    have hwu : w ≠ u := fun e => disjoint_left.mp (SubA2State.disj_W012_W34 D) hw (e ▸ (mem_inter.mp huR).2)
    have heP : ({w, u} : B) ∈ Pairs (SubA2State.M D) := (mem_sdiff.mp (mem_filter.mp (mem_nb.mp (mem_inter.mp huR).1)).1).1
    exact E19H4Absorb7Pd9H1.lin_disj_pair_triple (SubA2State.hL D) (SubA2State.hM D) (T := T) hwu hwT (mem_inter.mp huT).1 heP
  have hsub : (nb (EnoX D) w ∩ (W34 D)) ∪ (S_blk.biUnion fun T => T.1 ∩ (W34 D)) ⊆ (W34 D) :=
    union_subset inter_subset_right (biUnion_subset.mpr fun _ _ => inter_subset_right)
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hd_rem, card_biUnion hd_blk, (SubA2State.card_W34 D)] at hle; exact hle

/-- Helper: `c0 ∉ used w` implies `(nb EnoX w ∩ Y).card + py1Of w ≤ min 6 yA0`. -/
private lemma y_deg_le_yA0_of_uc0_zero {w : V} (hw : w ∈ (W012 D)) (hnot : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w) :
    (nb (EnoX D) w ∩ (Y D)).card + (py1Of D) w ≤ min 6 (SubA2State.yA0 D) := by
  let Sp := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ w ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1
  let Sy := Sp.image fun p => if h : (p.1 ∩ (Y D)).Nonempty then Classical.choose h else (SubA2State.x D)
  have hSy_card : Sp.card = Sy.card := by
    symm; refine card_image_of_injOn fun p1 h1 p2 h2 heq => ?_
    have hmk : ∀ p ∈ Sp, ∃ hn : (p.1 ∩ (Y D)).Nonempty, p.1 = {w, Classical.choose hn} := fun p hp => by
      have hn : (p.1 ∩ (Y D)).Nonempty := card_pos.mp (by have := (mem_filter.mp hp).2.2.2; omega)
      have hwy : w ≠ Classical.choose hn := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) hw (e ▸ (mem_inter.mp (Classical.choose_spec hn)).2)
      exact ⟨hn, (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = _ by simpa using hz) with rfl | rfl; exact (mem_filter.mp hp).2.2.1; exact (mem_inter.mp (Classical.choose_spec hn)).1)
        (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p (mem_filter.mp hp).1).1])).symm⟩
    obtain ⟨hn1, he1⟩ := hmk p1 (mem_coe.mp h1); obtain ⟨hn2, he2⟩ := hmk p2 (mem_coe.mp h2)
    rw [dif_pos hn1, dif_pos hn2] at heq
    by_contra hne; exact ((SubA2State.hA D).2 p1 (mem_filter.mp (mem_coe.mp h1)).1 p2 (mem_filter.mp (mem_coe.mp h2)).1 hne).1 (he1.trans (heq ▸ he2.symm))
  have hd : Disjoint (nb (EnoX D) w ∩ (Y D)) Sy := by
    rw [disjoint_left]; intro y h1 h2; obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
    have hn : (p.1 ∩ (Y D)).Nonempty := card_pos.mp (by have := (mem_filter.mp hp).2.2.2; omega)
    rw [dif_pos hn] at h1
    have hwy : w ≠ Classical.choose hn := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) hw (e ▸ (mem_inter.mp (Classical.choose_spec hn)).2)
    have hpeq : p.1 = {w, Classical.choose hn} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = _ by simpa using hz) with rfl | rfl; exact (mem_filter.mp hp).2.2.1; exact (mem_inter.mp (Classical.choose_spec hn)).1)
      (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p (mem_filter.mp hp).1).1])).symm
    exact (mem_sdiff.mp (mem_filter.mp (mem_nb.mp (mem_inter.mp h1).1)).1).2 (mem_image.mpr ⟨p, (mem_filter.mp hp).1, hpeq⟩)
  have hsub : (nb (EnoX D) w ∩ (Y D)) ∪ Sy ⊆ (Y D).filter fun y => (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y := union_subset
    (fun y hy => mem_filter.mpr ⟨(mem_inter.mp hy).2,
      (suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) (mem_filter.mp (mem_nb.mp (mem_inter.mp hy).1)).1 (SubA2State.c0 D)).resolve_left hnot⟩)
    (fun y hy => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hy; obtain ⟨hpA, hpF, hwp, hy1⟩ := mem_filter.mp hp
      have hn : (p.1 ∩ (Y D)).Nonempty := card_pos.mp (by omega); rw [dif_pos hn]; have hys := Classical.choose_spec hn
      have hwy : w ≠ Classical.choose hn := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) hw (e ▸ (mem_inter.mp hys).2)
      have hpeq : p.1 = {w, Classical.choose hn} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = _ by simpa using hz) with rfl | rfl; exact hwp; exact (mem_inter.mp hys).1)
        (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p hpA).1])).symm
      exact mem_filter.mpr ⟨(mem_inter.mp hys).2,
        (mem_union.mp (((SubA2State.f_pair_cov_univ D) hpA hpF hpeq (mem_inter.mp hys).2).symm ▸ mem_univ (SubA2State.c0 D))).resolve_left hnot⟩)
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hd, ← hSy_card] at hle
  have hy6 : (SubA2State.yA0 D) ≤ 6 := (card_filter_le _ _).trans (Nat.le_of_eq (SubA2State.card_Y D))
  exact le_min (hle.trans hy6) hle

/- ### 2. Branch `nhw = 1` (`n1R`, `n1D`) -/

private lemma n1_witness (hnhw1 : (SubA2State.nhw D) = 1) :
    ∃ r1v r2v dYv : Nat,
      (r1v, r2v) ∈ n1RSplits (((SubA2State.nhw D) - (nw52c1 D)) * min 2 (SubA2State.wA0 D) + (nw52c1 D) * 2) ∧
      dYv ∈ n1DSplits (nw6 D) r1v r2v ∧
      (sc D) 19 = r1v ∧ (sc D) 20 = r2v ∧
      (∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w))) + (∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f))) = r1v + r2v + dYv ∧
      ((nw6 D) = 0 → r2v = 2 → ((F_cols D).filter fun f => (V3Rec.py1 ((v3Of D) f)) = 1 ∧ (V3Rec.b ((v3Of D) f)) < 2).card = 0) ∧
      (if (nm2 D) = 1 then 2 else 1) ≤
        ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1v ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧
          r2v ≤ (V4Rec.w34u ((v4Of D) o)) ∧ dYv ≤ (V4Rec.yO ((v4Of D) o))).card := by
  obtain ⟨w, hhi_eq⟩ := card_eq_one.mp hnhw1
  have hw_hi : w ∈ (W012_hi D) := by rw [hhi_eq]; simp
  have hw : w ∈ (W012 D) := (SubA2State.W012_hi_sub D) hw_hi
  let r1v := (nb (EnoX D) w ∩ (W012 D)).card
  let r2v := (nb (EnoX D) w ∩ (W34 D)).card
  let dYv := (nb (EnoX D) w ∩ (Y D)).card + (py1Of D) w
  have hsc19 : (sc D) 19 = r1v := by
    have h1 := (SubA2State.w012_degNoX_split D) hw
    change ∑ u ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) u ∩ (W012 D)).card = r1v
    rw [hhi_eq, sum_singleton]; congr 1; ext z; simp only [mem_inter, mem_nb, EnoX, mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨⟨a, fun hx => (show (SubA2State.x D) = w ∨ (SubA2State.x D) = z by simpa using hx).elim (fun e => (SubA2State.x_not_W012 D) (e ▸ hw)) (fun e => (SubA2State.x_not_W012 D) (e ▸ b))⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩
  have hsc20 : (sc D) 20 = r2v := by
    change ∑ u ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) u ∩ (W34 D)).card = r2v
    rw [hhi_eq, sum_singleton]; congr 1; ext z; simp only [mem_inter, mem_nb, EnoX, mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨⟨a, fun hx => (show (SubA2State.x D) = w ∨ (SubA2State.x D) = z by simpa using hx).elim (fun e => (SubA2State.x_not_W012 D) (e ▸ hw)) (fun e => (SubA2State.x_not_W34 D) (e ▸ b))⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩
  have hr_sum : (V0Rec.r ((v0Of D) w)) = r1v + r2v + (nb (EnoX D) w ∩ (Y D)).card := by
    have := (SubA2State.w012_degNoX_split D) hw; have := (SubA2State.degNoX_W012 D) hw; omega
  have hdy_eq : (∑ u ∈ (W012_hi D), (V0Rec.r ((v0Of D) u))) + (∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f))) = r1v + r2v + dYv := by
    rw [← (SubA2State.sum_py1Of_W012_hi D), hhi_eq, sum_singleton, sum_singleton]; omega
  have hr1_le2 : r1v ≤ 2 := by
    have hsub : nb (EnoX D) w ∩ (W012 D) ⊆ (W012 D).erase w := fun z hz =>
      mem_erase.mpr ⟨fun e => mem_pair_ne (mem_sdiff.mp (mem_filter.mp (mem_nb.mp (mem_inter.mp hz).1)).1).1 e.symm, (mem_inter.mp hz).2⟩
    have := card_le_card hsub; rw [card_erase_of_mem hw, (SubA2State.card_W012 D)] at this; exact this
  have hr1_cap : r1v ≤ ((SubA2State.nhw D) - (nw52c1 D)) * min 2 (SubA2State.wA0 D) + (nw52c1 D) * 2 := hsc19 ▸ (SubA2State.uw_basic_sound D).1
  have hr2_le2 : r2v ≤ 2 := (card_le_card inter_subset_right).trans (Nat.le_of_eq (SubA2State.card_W34 D))
  have hmemR : (r1v, r2v) ∈ n1RSplits (((SubA2State.nhw D) - (nw52c1 D)) * min 2 (SubA2State.wA0 D) + (nw52c1 D) * 2) := by
    unfold n1RSplits; simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨r1v, by omega, r2v, by interval_cases r2v <;> simp, rfl⟩
  have hr_val : (V0Rec.r ((v0Of D) w)) = if (nw6 D) = 1 then 6 else 5 := by
    rcases (SubA2State.w012_hi_part D) w hw (mem_filter.mp hw_hi).2 with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · have hw6 : (nw6 D) = 0 := by
        change (W6 D).card = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro u hu
        have hu1 : u ∈ (W012_hi D) := mem_filter.mpr ⟨(mem_filter.mp hu).1, by have hu6 := (mem_filter.mp hu).2; unfold V0Rec.isW6 at hu6; simp at hu6; exact hu6.2⟩
        rw [hhi_eq, mem_singleton] at hu1; subst hu1; have := (mem_filter.mp hu).2; simp [d] at this
      rw [if_neg (by omega)]; exact ((SubA2State.w51_props D) (mem_filter.mpr ⟨hw, a⟩)).1
    · have hw6 : (nw6 D) = 0 := by
        change (W6 D).card = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro u hu
        have hu1 : u ∈ (W012_hi D) := mem_filter.mpr ⟨(mem_filter.mp hu).1, by have hu6 := (mem_filter.mp hu).2; unfold V0Rec.isW6 at hu6; simp at hu6; exact hu6.2⟩
        rw [hhi_eq, mem_singleton] at hu1; subst hu1; have := (mem_filter.mp hu).2; simp [d] at this
      rw [if_neg (by omega)]; exact ((SubA2State.w52c0_props D) (mem_filter.mpr ⟨hw, b⟩)).1
    · have hw6 : (nw6 D) = 0 := by
        change (W6 D).card = 0; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro u hu
        have hu1 : u ∈ (W012_hi D) := mem_filter.mpr ⟨(mem_filter.mp hu).1, by have hu6 := (mem_filter.mp hu).2; unfold V0Rec.isW6 at hu6; simp at hu6; exact hu6.2⟩
        rw [hhi_eq, mem_singleton] at hu1; subst hu1; have := (mem_filter.mp hu).2; simp [d] at this
      rw [if_neg (by omega)]; exact ((SubA2State.w52c1_props D) (mem_filter.mpr ⟨hw, c⟩)).1
    · have hw6 : (nw6 D) = 1 := by
        change (W6 D).card = 1; have : (W6 D) = {w} := by
          ext u; simp only [W6, mem_filter, mem_singleton]
          exact ⟨fun ⟨huW, hu6⟩ => mem_singleton.mp (hhi_eq ▸ mem_filter.mpr ⟨huW, by unfold V0Rec.isW6 at hu6; simp at hu6; exact hu6.2⟩),
                 fun e => e ▸ ⟨hw, d⟩⟩
        rw [this, card_singleton]
      rw [if_pos hw6]; exact ((SubA2State.w6_props D) (mem_filter.mpr ⟨hw, d⟩)).1
  have hmiss_card := (SubA2State.w012_hi_miss_O D) hw_hi
  have hmiss_pos : 0 < ((O_cols D).filter fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) w).card := by rw [hmiss_card]; split_ifs <;> omega
  obtain ⟨o0, ho0⟩ := card_pos.mp hmiss_pos
  have hdY_le6 : dYv ≤ 6 := ((SubA2State.o_miss_stats D) hw (mem_filter.mp ho0).1 (mem_filter.mp ho0).2).2.2.2.2.2
  have hmemD : dYv ∈ n1DSplits (nw6 D) r1v r2v := by
    unfold n1DSplits; simp only [List.mem_map, List.mem_range]
    refine ⟨dYv - ((if (nw6 D) == 1 then 6 else 5) - r1v - r2v), ?_, ?_⟩ <;> (by_cases h6 : (nw6 D) = 1 <;> simp [h6] at hr_val ⊢ <;> omega)
  have hfb : (nw6 D) = 0 → r2v = 2 → ((F_cols D).filter fun f => (V3Rec.py1 ((v3Of D) f)) = 1 ∧ (V3Rec.b ((v3Of D) f)) < 2).card = 0 := by
    intro h6 hr2
    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro f hf; obtain ⟨hfF, hpy1, hb2⟩ := mem_filter.mp hf
    have hpy_pos : 0 < ((SubA2State.A D).filter fun p => p.2 = f ∧ (p.1 ∩ (W012_hi D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card := by
      -- Since (v3Of f).py1 = 1, there is a pair ({w, y}, f) ∈ A!
      have hs := ((SubA2State.v3Of_spec D) hfF).2
      have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hfF).2
      have hPs : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter fun p => p.2 = f := by
        ext p; simp only [ApNoX, mem_filter]
        exact ⟨fun ⟨a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, a, hx, b⟩))⟩⟩
      have h1 : (((SubA2State.A D).filter fun p => p.2 = f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card = 1 := by
        rw [← hPs]; exact hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hpy1
      obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < (((SubA2State.A D).filter fun p => p.2 = f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card)
      obtain ⟨⟨hpA, hpf⟩, hw1, hy1⟩ := by simpa [mem_filter] using hp
      obtain ⟨w', hw'⟩ := card_eq_one.mp hw1; obtain ⟨y', hy'⟩ := card_eq_one.mp hy1
      have hw'W : w' ∈ (W012 D) := (mem_inter.mp (by rw [hw']; simp)).2; have hy'Y : y' ∈ (Y D) := (mem_inter.mp (by rw [hy']; simp)).2
      have hne : w' ≠ y' := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) hw'W (e ▸ hy'Y)
      have hpeq : p.1 = {w', y'} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w' ∨ z = y' by simpa using hz) with rfl | rfl; exact (mem_inter.mp (by rw [hw']; simp)).1; exact (mem_inter.mp (by rw [hy']; simp)).1)
        (by rw [card_pair hne, pair2 ((SubA2State.hA D).1 p hpA).1])).symm
      have hw'hi : w' ∈ (W012_hi D) := mem_filter.mpr ⟨hw'W, ((SubA2State.wy_f_pair_props D) hw'W hy'Y hfF (hpf ▸ hpeq ▸ hpA)).1⟩
      have heq_w : w' = w := mem_singleton.mp (hhi_eq ▸ hw'hi)
      exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hpA, hpf, by rw [hhi_eq, ← heq_w, show p.1 ∩ {w'} = {w'} by ext z; simp only [mem_inter, mem_singleton]; exact ⟨fun h => h.2, fun e => ⟨e ▸ (hpeq ▸ by simp), e⟩⟩, card_singleton], hy1⟩⟩
    obtain ⟨p, hp⟩ := card_pos.mp hpy_pos; obtain ⟨hpA, hpf, hw1, hy1⟩ := mem_filter.mp hp
    obtain ⟨y, hy⟩ := card_eq_one.mp hy1; have hyY : y ∈ (Y D) := (mem_inter.mp (by rw [hy]; simp)).2
    have hwp : w ∈ p.1 := by obtain ⟨u, hu⟩ := card_eq_one.mp hw1; have hu1 := mem_inter.mp (show u ∈ p.1 ∩ (W012_hi D) by rw [hu]; simp); rw [hhi_eq, mem_singleton] at hu1; exact hu1.2 ▸ hu1.1
    have hwy : w ≠ y := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) hw (e ▸ hyY)
    have hpeq : p.1 = {w, y} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = y by simpa using hz) with rfl | rfl; exact hwp; exact (mem_inter.mp (by rw [hy]; simp)).1)
      (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p hpA).1])).symm
    have hr5 : (V0Rec.r ((v0Of D) w)) = 5 := by rw [hr_val, if_neg (by omega)]
    have := (SubA2State.fb2_of_r2_eq_2 D) hw hyY hfF hr5 hr2 (hpf ▸ hpeq ▸ hpA); omega
  have hcov : (if (nm2 D) = 1 then 2 else 1) ≤
      ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1v ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧
        r2v ≤ (V4Rec.w34u ((v4Of D) o)) ∧ dYv ≤ (V4Rec.yO ((v4Of D) o))).card := by
    have hsub : (O_cols D).filter (fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) w) ⊆
        (O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1v ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧
          r2v ≤ (V4Rec.w34u ((v4Of D) o)) ∧ dYv ≤ (V4Rec.yO ((v4Of D) o)) := fun o ho => by
      obtain ⟨hoO, hnot⟩ := mem_filter.mp ho; have hs := (SubA2State.o_miss_stats D) hw hoO hnot
      exact mem_filter.mpr ⟨hoO, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
    have hle := card_le_card hsub; rw [hmiss_card] at hle
    have hnm_iff : (nm2 D) = 1 ↔ w ∈ (Wm2 D) := by
      have hsubM : (Wm2 D) ⊆ (W012_hi D) := fun u hu => by
        obtain ⟨huW, huM⟩ := mem_filter.mp hu; unfold V0Rec.isM2 at huM; simp only [Bool.or_eq_true] at huM
        refine mem_filter.mpr ⟨huW, ?_⟩
        rcases huM with (a | b) | c
        · unfold V0Rec.isW51 at a; simp at a; exact a.2
        · unfold V0Rec.isW6 at b; simp at b; exact b.2
        · unfold V0Rec.isW52c1 at c; simp at c; exact c.1.2
      have hcardM : (Wm2 D).card = (nm2 D) := by
        have hd1 : Disjoint (W51 D) (W6 D) := by rw [disjoint_left]; intro u a b; have := ((SubA2State.w51_props D) a).1; have := ((SubA2State.w6_props D) b).1; omega
        have hd2 : Disjoint ((W51 D) ∪ (W6 D)) (W52c1 D) := disjoint_union_left.mpr ⟨by rw [disjoint_left]; intro u a b; have := ((SubA2State.w51_props D) a).2.1; have := ((SubA2State.w52c1_props D) b).2.1; omega,
          by rw [disjoint_left]; intro u a b; have := ((SubA2State.w6_props D) a).1; have := ((SubA2State.w52c1_props D) b).1; omega⟩
        have heq : (Wm2 D) = (W51 D) ∪ (W6 D) ∪ (W52c1 D) := by ext u; simp only [Wm2, W51, W6, W52c1, V0Rec.isM2, mem_filter, mem_union, Bool.or_eq_true]; exact ⟨fun ⟨a, b⟩ => by rcases b with (h | h) | h; exact Or.inl (Or.inl ⟨a, h⟩); exact Or.inl (Or.inr ⟨a, h⟩); exact Or.inr ⟨a, h⟩, fun h => by rcases h with (⟨a, h⟩ | ⟨a, h⟩) | ⟨a, h⟩; exact ⟨a, Or.inl (Or.inl h)⟩; exact ⟨a, Or.inl (Or.inr h)⟩; exact ⟨a, Or.inr h⟩⟩
        rw [heq, card_union_of_disjoint hd2, card_union_of_disjoint hd1]; rfl
      rw [← hcardM]; constructor
      · intro h1; obtain ⟨u, hu⟩ := card_eq_one.mp h1; have hu1 := hsubM (show u ∈ (Wm2 D) by rw [hu]; simp); rw [hhi_eq, mem_singleton] at hu1; rw [← hu1, hu]; simp
      · intro hm; have heq : (Wm2 D) = {w} := eq_of_subset_of_card_le (hhi_eq ▸ hsubM) (by rw [card_singleton]; exact card_pos.mpr ⟨w, hm⟩)
        rw [heq, card_singleton]
    by_cases hm : w ∈ (Wm2 D) <;> simp [hnm_iff, hm] at hle ⊢ <;> exact hle
  exact ⟨r1v, r2v, dYv, hmemR, hmemD, hsc19, hsc20, hdy_eq, hfb, hcov⟩

/- ### 3. Branch `nhw = 2`: mode split, `same_o` / `diff_o`, `n2Conn`, `n2MO1` -/

private lemma n2_mode_split (hnhw2 : (SubA2State.nhw D) = 2) :
    (∀ w1 ∈ (W012_hi D), ∀ w2 ∈ (W012_hi D), ({w1, w2} : B) ∉ remaining (SubA2State.M D) (SubA2State.A D)) ∨
    ((nw52c0 D) = 1 ∧ (nw52c1 D) = 1 ∧ ∃ w0 ∈ (W52c0 D), ∃ w1 ∈ (W52c1 D), ({w0, w1} : B) ∈ remaining (SubA2State.M D) (SubA2State.A D)) := by
  by_cases hno : ∀ w1 ∈ (W012_hi D), ∀ w2 ∈ (W012_hi D), ({w1, w2} : B) ∉ remaining (SubA2State.M D) (SubA2State.A D)
  · exact Or.inl hno
  · right; push_neg at hno; obtain ⟨u1, hu1, u2, hu2, hedge⟩ := hno
    have hne : u1 ≠ u2 := mem_pair_ne (mem_sdiff.mp hedge).1
    have hhi_eq : (W012_hi D) = {u1, u2} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = u1 ∨ z = u2 by simpa using hz) with rfl | rfl; exact hu1; exact hu2)
      (by change (W012_hi D).card ≤ _; rw [card_pair hne]; exact Nat.le_of_eq hnhw2)).symm
    have heE : ({u1, u2} : B) ∈ (EnoX D) := mem_filter.mpr ⟨hedge, fun hx => (show (SubA2State.x D) = u1 ∨ (SubA2State.x D) = u2 by simpa using hx).elim (fun e => (SubA2State.x_not_W012 D) (e ▸ (SubA2State.W012_hi_sub D) hu1)) (fun e => (SubA2State.x_not_W012 D) (e ▸ (SubA2State.W012_hi_sub D) hu2))⟩
    have hcompat := (SubA2State.enox_uO_sum D) heE
    rw [(SubA2State.uO_W012 D) ((SubA2State.W012_hi_sub D) hu1), (SubA2State.uO_W012 D) ((SubA2State.W012_hi_sub D) hu2)] at hcompat
    have hc0 : (V0Rec.uc0 ((v0Of D) u1)) = 1 ∨ (V0Rec.uc0 ((v0Of D) u2)) = 1 := by
      rcases suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) hedge (SubA2State.c0 D) with h | h
      · left; unfold v0Of; simp [h]
      · right; unfold v0Of; simp [h]
    have hpair_52 : ∀ a b, a ∈ (W012_hi D) → b ∈ (W012_hi D) → a ≠ b →
        (V0Rec.uO ((v0Of D) a)) + (V0Rec.uO ((v0Of D) b)) ≥ 4 → (V0Rec.uc0 ((v0Of D) a)) = 0 → (V0Rec.uc0 ((v0Of D) b)) = 1 →
        a ∈ (W52c0 D) ∧ b ∈ (W52c1 D) := fun a b ha hb _ hsum ha0 hb1 => by
      have haW := (SubA2State.W012_hi_sub D) ha; have hbW := (SubA2State.W012_hi_sub D) hb
      have hpa : a ∈ (W52c0 D) := by
        rcases (SubA2State.w012_hi_part D) a haW (mem_filter.mp ha).2 with ⟨p, _, _, _⟩ | ⟨_, p, _, _⟩ | ⟨_, _, p, _⟩ | ⟨_, _, _, p⟩
        · have := ((SubA2State.w51_props D) (mem_filter.mpr ⟨haW, p⟩)).2.1; have : (V0Rec.uO ((v0Of D) b)) ≤ 2 := by
            rcases (SubA2State.w012_hi_part D) b hbW (mem_filter.mp hb).2 with ⟨q, _, _, _⟩ | ⟨_, q, _, _⟩ | ⟨_, _, q, _⟩ | ⟨_, _, _, q⟩
            · exact le_of_lt (by have := ((SubA2State.w51_props D) (mem_filter.mpr ⟨hbW, q⟩)).2.1; omega)
            · exact Nat.le_of_eq ((SubA2State.w52c0_props D) (mem_filter.mpr ⟨hbW, q⟩)).2.1
            · exact Nat.le_of_eq ((SubA2State.w52c1_props D) (mem_filter.mpr ⟨hbW, q⟩)).2.1
            · exact le_of_lt (by have := ((SubA2State.w6_props D) (mem_filter.mpr ⟨hbW, q⟩)).2.1; omega)
          omega
        · exact mem_filter.mpr ⟨haW, p⟩
        · have := ((SubA2State.w52c1_props D) (mem_filter.mpr ⟨haW, p⟩)).2.2; omega
        · have := ((SubA2State.w6_props D) (mem_filter.mpr ⟨haW, p⟩)).2.1; have : (V0Rec.uO ((v0Of D) b)) ≤ 2 := by
            rcases (SubA2State.w012_hi_part D) b hbW (mem_filter.mp hb).2 with ⟨q, _, _, _⟩ | ⟨_, q, _, _⟩ | ⟨_, _, q, _⟩ | ⟨_, _, _, q⟩
            · exact le_of_lt (by have := ((SubA2State.w51_props D) (mem_filter.mpr ⟨hbW, q⟩)).2.1; omega)
            · exact Nat.le_of_eq ((SubA2State.w52c0_props D) (mem_filter.mpr ⟨hbW, q⟩)).2.1
            · exact Nat.le_of_eq ((SubA2State.w52c1_props D) (mem_filter.mpr ⟨hbW, q⟩)).2.1
            · exact le_of_lt (by have := ((SubA2State.w6_props D) (mem_filter.mpr ⟨hbW, q⟩)).2.1; omega)
          omega
      have hpb : b ∈ (W52c1 D) := by
        rcases (SubA2State.w012_hi_part D) b hbW (mem_filter.mp hb).2 with ⟨q, _, _, _⟩ | ⟨_, q, _, _⟩ | ⟨_, _, q, _⟩ | ⟨_, _, _, q⟩
        · have := ((SubA2State.w51_props D) (mem_filter.mpr ⟨hbW, q⟩)).2.2; omega
        · have := ((SubA2State.w52c0_props D) (mem_filter.mpr ⟨hbW, q⟩)).2.2; omega
        · exact mem_filter.mpr ⟨hbW, q⟩
        · have := ((SubA2State.w6_props D) (mem_filter.mpr ⟨hbW, q⟩)).2.2; omega
      exact ⟨hpa, hpb⟩
    have hnot_both_c1 : ¬((V0Rec.uc0 ((v0Of D) u1)) = 1 ∧ (V0Rec.uc0 ((v0Of D) u2)) = 1) := fun ⟨h1, h2⟩ => by
      -- Both in W52c1 => both in Wm2 => each uses only 1 O-color => at most 2 O-colors covered < 3!
      have hm1 : u1 ∈ (W52c1 D) := by
        rcases (SubA2State.w012_hi_part D) u1 ((SubA2State.W012_hi_sub D) hu1) (mem_filter.mp hu1).2 with ⟨q, _, _, _⟩ | ⟨_, q, _, _⟩ | ⟨_, _, q, _⟩ | ⟨_, _, _, q⟩
        · have := ((SubA2State.w51_props D) (mem_filter.mpr ⟨(SubA2State.W012_hi_sub D) hu1, q⟩)).2.2; omega
        · have := ((SubA2State.w52c0_props D) (mem_filter.mpr ⟨(SubA2State.W012_hi_sub D) hu1, q⟩)).2.2; omega
        · exact mem_filter.mpr ⟨(SubA2State.W012_hi_sub D) hu1, q⟩
        · have := ((SubA2State.w6_props D) (mem_filter.mpr ⟨(SubA2State.W012_hi_sub D) hu1, q⟩)).2.2; omega
      have hm2 : u2 ∈ (W52c1 D) := by
        rcases (SubA2State.w012_hi_part D) u2 ((SubA2State.W012_hi_sub D) hu2) (mem_filter.mp hu2).2 with ⟨q, _, _, _⟩ | ⟨_, q, _, _⟩ | ⟨_, _, q, _⟩ | ⟨_, _, _, q⟩
        · have := ((SubA2State.w51_props D) (mem_filter.mpr ⟨(SubA2State.W012_hi_sub D) hu2, q⟩)).2.2; omega
        · have := ((SubA2State.w52c0_props D) (mem_filter.mpr ⟨(SubA2State.W012_hi_sub D) hu2, q⟩)).2.2; omega
        · exact mem_filter.mpr ⟨(SubA2State.W012_hi_sub D) hu2, q⟩
        · have := ((SubA2State.w6_props D) (mem_filter.mpr ⟨(SubA2State.W012_hi_sub D) hu2, q⟩)).2.2; omega
      obtain ⟨o1, _, _, hO1⟩ := (SubA2State.wm2_used_O_eq D) (mem_filter.mpr ⟨(mem_filter.mp hm1).1, by unfold V0Rec.isM2; simp [(mem_filter.mp hm1).2]⟩)
      obtain ⟨o2, _, _, hO2⟩ := (SubA2State.wm2_used_O_eq D) (mem_filter.mpr ⟨(mem_filter.mp hm2).1, by unfold V0Rec.isM2; simp [(mem_filter.mp hm2).2]⟩)
      have hsub : (O_cols D) ⊆ {o1, o2} := fun o ho => by
        rcases suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) hedge o with h | h
        · exact mem_insert.mpr (Or.inl (mem_singleton.mp (hO1 ▸ mem_inter.mpr ⟨h, ho⟩)))
        · exact mem_insert_of_mem (mem_singleton.mpr (mem_singleton.mp (hO2 ▸ mem_inter.mpr ⟨h, ho⟩)))
      have := (card_le_card hsub).trans (card_le_two); rw [(SubA2State.card_O D)] at this; omega
    have hfinish : ∀ a b, a ∈ (W52c0 D) → b ∈ (W52c1 D) → (W012_hi D) = {a, b} → ({a, b} : B) ∈ remaining (SubA2State.M D) (SubA2State.A D) →
        (nw52c0 D) = 1 ∧ (nw52c1 D) = 1 ∧ ∃ w0 ∈ (W52c0 D), ∃ w1 ∈ (W52c1 D), ({w0, w1} : B) ∈ remaining (SubA2State.M D) (SubA2State.A D) := fun a b ha hb hEq hE => by
      have ha_ne_b : a ≠ b := fun e => by have := ((SubA2State.w52c0_props D) ha).2.2; have := ((SubA2State.w52c1_props D) hb).2.2; subst e; omega
      have h0eq : (W52c0 D) = {a} := by
        ext z; simp only [mem_singleton]
        exact ⟨fun hz => by
          have hz1 : z ∈ (W012_hi D) := mem_filter.mpr ⟨(mem_filter.mp hz).1, by have := (mem_filter.mp hz).2; unfold V0Rec.isW52c0 at this; simp at this; exact this.1.2⟩
          rw [hEq, mem_insert, mem_singleton] at hz1
          exact hz1.resolve_right fun e => by have := ((SubA2State.w52c0_props D) hz).2.2; have := ((SubA2State.w52c1_props D) hb).2.2; subst e; omega,
          fun e => e ▸ ha⟩
      have h1eq : (W52c1 D) = {b} := by
        ext z; simp only [mem_singleton]
        exact ⟨fun hz => by
          have hz1 : z ∈ (W012_hi D) := mem_filter.mpr ⟨(mem_filter.mp hz).1, by have := (mem_filter.mp hz).2; unfold V0Rec.isW52c1 at this; simp at this; exact this.1.2⟩
          rw [hEq, mem_insert, mem_singleton] at hz1
          exact hz1.resolve_left fun e => by have := ((SubA2State.w52c1_props D) hz).2.2; have := ((SubA2State.w52c0_props D) ha).2.2; subst e; omega,
          fun e => e ▸ hb⟩
      exact ⟨by change (W52c0 D).card = 1; rw [h0eq, card_singleton], by change (W52c1 D).card = 1; rw [h1eq, card_singleton], a, ha, b, hb, hE⟩
    have huc_01 : ∀ w, (V0Rec.uc0 ((v0Of D) w)) = 0 ∨ (V0Rec.uc0 ((v0Of D) w)) = 1 := fun w => by unfold v0Of; split_ifs <;> simp
    rcases hc0 with h1 | h2
    · have h20 : (V0Rec.uc0 ((v0Of D) u2)) = 0 := (huc_01 u2).resolve_right fun h => hnot_both_c1 ⟨h1, h⟩
      obtain ⟨ha, hb⟩ := hpair_52 u2 u1 hu2 hu1 hne.symm (by omega) h20 h1
      exact hfinish u2 u1 ha hb (hhi_eq.trans (Finset.pair_comm u1 u2)) (Finset.pair_comm u1 u2 ▸ hedge)
    · have h10 : (V0Rec.uc0 ((v0Of D) u1)) = 0 := (huc_01 u1).resolve_right fun h => hnot_both_c1 ⟨h, h2⟩
      obtain ⟨ha, hb⟩ := hpair_52 u1 u2 hu1 hu2 hne (by omega) h10 h2
      exact hfinish u1 u2 ha hb hhi_eq hedge

/-- `nhw = 2` `same_o` / `diff_o` dichotomy + `sU0b/sEx/sS2/sSy/sB1` and `dC2o/dDyo/dD3y`! -/
private lemma n2_sd_witness (hnhw2 : (SubA2State.nhw D) = 2) :
    ((nm2 D) = 0 ∧ ∃ w1 ∈ (W52c0 D), ∃ w2 ∈ (W52c0 D), w1 ≠ w2 ∧ ∃ os ∈ (O_cols D),
      os ∉ used (SubA2State.c D) (SubA2State.A D) w1 ∧ os ∉ used (SubA2State.c D) (SubA2State.A D) w2 ∧
      1 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) = 0).card ∧
      ∃ bv cv : Nat, (bv, cv) ∈ n2SameBCSplits ∧
        1 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) = 0 ∧ (V4Rec.w34u ((v4Of D) o)) = bv ∧ (V4Rec.yO ((v4Of D) o)) = cv).card ∧
        (sc D) 20 ≤ 2 * bv ∧
        (∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w))) + (∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f))) ≤ (sc D) 19 + (sc D) 20 + 2 * cv ∧
        (bv = 1 → (sc D) 20 ≤ 1 + ((W34 D).filter fun u => 2 ≤ (V1Rec.r ((v1Of D) u)) ∧ 2 ≤ (V1Rec.uO ((v1Of D) u))).card)) ∨
    (∃ w1 ∈ (W012_hi D), ∃ w2 ∈ (W012_hi D), w1 ≠ w2 ∧ ∃ o1 ∈ (O_cols D), ∃ o2 ∈ (O_cols D), o1 ≠ o2 ∧
      o1 ∉ used (SubA2State.c D) (SubA2State.A D) w1 ∧ o2 ∉ used (SubA2State.c D) (SubA2State.A D) w2 ∧
      2 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1).card ∧
      (∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w))) + (∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f))) ≤
        (sc D) 19 + (sc D) 20 + ∑ o ∈ (O_cols D), (if (V4Rec.w012u ((v4Of D) o)) ≤ 1 then (V4Rec.yO ((v4Of D) o)) else 0) ∧
      (∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w))) + (∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f))) ≤
        (sc D) 19 + ∑ o ∈ (O_cols D), (if (V4Rec.w012u ((v4Of D) o)) ≤ 1 then (V4Rec.w34u ((v4Of D) o)) + (V4Rec.yO ((v4Of D) o)) else 0)) := by
  obtain ⟨w1, w2, hw12, hhi_eq⟩ := card_eq_two.mp hnhw2
  have hw1_hi : w1 ∈ (W012_hi D) := by rw [hhi_eq]; simp
  have hw2_hi : w2 ∈ (W012_hi D) := by rw [hhi_eq]; simp
  have hw1 : w1 ∈ (W012 D) := (SubA2State.W012_hi_sub D) hw1_hi
  have hw2 : w2 ∈ (W012 D) := (SubA2State.W012_hi_sub D) hw2_hi
  have hsc19_eq : (sc D) 19 = (nb (EnoX D) w1 ∩ (W012 D)).card + (nb (EnoX D) w2 ∩ (W012 D)).card := by
    change ∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card = _
    rw [hhi_eq, sum_pair hw12]; congr 1 <;> (congr 1; ext z; simp only [mem_inter, mem_nb, EnoX, mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨⟨a, fun hx => (show (SubA2State.x D) = _ ∨ (SubA2State.x D) = z by simpa using hx).elim (fun e => (SubA2State.x_not_W012 D) (e ▸ by assumption)) (fun e => (SubA2State.x_not_W012 D) (e ▸ b))⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩)
  have hsc20_eq : (sc D) 20 = (nb (EnoX D) w1 ∩ (W34 D)).card + (nb (EnoX D) w2 ∩ (W34 D)).card := by
    change ∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card = _
    rw [hhi_eq, sum_pair hw12]; congr 1 <;> (congr 1; ext z; simp only [mem_inter, mem_nb, EnoX, mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨⟨a, fun hx => (show (SubA2State.x D) = _ ∨ (SubA2State.x D) = z by simpa using hx).elim (fun e => (SubA2State.x_not_W012 D) (e ▸ by assumption)) (fun e => (SubA2State.x_not_W34 D) (e ▸ b))⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩)
  have hr_sum_eq : (∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w))) + (∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f))) =
      (sc D) 19 + (sc D) 20 + ((nb (EnoX D) w1 ∩ (Y D)).card + (py1Of D) w1) + ((nb (EnoX D) w2 ∩ (Y D)).card + (py1Of D) w2) := by
    rw [← (SubA2State.sum_py1Of_W012_hi D), hhi_eq, sum_pair hw12, sum_pair hw12, hsc19_eq, hsc20_eq]
    have h1 := (SubA2State.w012_degNoX_split D) hw1; have h2 := (SubA2State.w012_degNoX_split D) hw2
    omega
  have hdiff_of : ∀ (a b : V) (ha : a ∈ (W012_hi D)) (hb : b ∈ (W012_hi D)) (hab : a ≠ b)
      (o1 o2 : I) (ho1 : o1 ∈ (O_cols D)) (ho2 : o2 ∈ (O_cols D)) (ho12 : o1 ≠ o2)
      (hn1 : o1 ∉ used (SubA2State.c D) (SubA2State.A D) a) (hn2 : o2 ∉ used (SubA2State.c D) (SubA2State.A D) b),
      (∃ u1 ∈ (W012_hi D), ∃ u2 ∈ (W012_hi D), u1 ≠ u2 ∧ ∃ j1 ∈ (O_cols D), ∃ j2 ∈ (O_cols D), j1 ≠ j2 ∧
        j1 ∉ used (SubA2State.c D) (SubA2State.A D) u1 ∧ j2 ∉ used (SubA2State.c D) (SubA2State.A D) u2 ∧
        2 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1).card ∧
        (∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w))) + (∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f))) ≤
          (sc D) 19 + (sc D) 20 + ∑ o ∈ (O_cols D), (if (V4Rec.w012u ((v4Of D) o)) ≤ 1 then (V4Rec.yO ((v4Of D) o)) else 0) ∧
        (∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w))) + (∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f))) ≤
          (sc D) 19 + ∑ o ∈ (O_cols D), (if (V4Rec.w012u ((v4Of D) o)) ≤ 1 then (V4Rec.w34u ((v4Of D) o)) + (V4Rec.yO ((v4Of D) o)) else 0)) := by
    intro a b ha hb hab o1 o2 ho1 ho2 ho12 hn1 hn2
    have hs1 := (SubA2State.o_miss_stats D) ((SubA2State.W012_hi_sub D) ha) ho1 hn1
    have hs2 := (SubA2State.o_miss_stats D) ((SubA2State.W012_hi_sub D) hb) ho2 hn2
    have hhi_ab : (W012_hi D) = {a, b} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = a ∨ z = b by simpa using hz) with rfl | rfl; exact ha; exact hb)
      (by change (W012_hi D).card ≤ _; rw [card_pair hab]; exact Nat.le_of_eq hnhw2)).symm
    have hpair_sub : ({o1, o2} : Finset I) ⊆ (O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1 := fun o ho => by
      rcases (show o = o1 ∨ o = o2 by simpa using ho) with rfl | rfl
      · exact mem_filter.mpr ⟨ho1, hs1.1⟩
      · exact mem_filter.mpr ⟨ho2, hs2.1⟩
    have hc2 : 2 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1).card := by
      rw [← card_pair ho12]; exact card_le_card hpair_sub
    have hsum_ab : (∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w))) + (∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f))) =
        (sc D) 19 + (sc D) 20 + ((nb (EnoX D) a ∩ (Y D)).card + (py1Of D) a) + ((nb (EnoX D) b ∩ (Y D)).card + (py1Of D) b) := by
      have ha19 : (sc D) 19 = (nb (EnoX D) a ∩ (W012 D)).card + (nb (EnoX D) b ∩ (W012 D)).card := by
        change ∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card = _
        rw [hhi_ab, sum_pair hab]; congr 1 <;> (congr 1; ext z; simp only [mem_inter, mem_nb, EnoX, mem_filter]; exact ⟨fun ⟨x, y⟩ => ⟨⟨x, fun hx => (show (SubA2State.x D) = _ ∨ (SubA2State.x D) = z by simpa using hx).elim (fun e => (SubA2State.x_not_W012 D) (e ▸ (SubA2State.W012_hi_sub D) (by assumption))) (fun e => (SubA2State.x_not_W012 D) (e ▸ y))⟩, y⟩, fun ⟨⟨x, _⟩, y⟩ => ⟨x, y⟩⟩)
      have ha20 : (sc D) 20 = (nb (EnoX D) a ∩ (W34 D)).card + (nb (EnoX D) b ∩ (W34 D)).card := by
        change ∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card = _
        rw [hhi_ab, sum_pair hab]; congr 1 <;> (congr 1; ext z; simp only [mem_inter, mem_nb, EnoX, mem_filter]; exact ⟨fun ⟨x, y⟩ => ⟨⟨x, fun hx => (show (SubA2State.x D) = _ ∨ (SubA2State.x D) = z by simpa using hx).elim (fun e => (SubA2State.x_not_W012 D) (e ▸ (SubA2State.W012_hi_sub D) (by assumption))) (fun e => (SubA2State.x_not_W34 D) (e ▸ y))⟩, y⟩, fun ⟨⟨x, _⟩, y⟩ => ⟨x, y⟩⟩)
      rw [← (SubA2State.sum_py1Of_W012_hi D), hhi_ab, sum_pair hab, sum_pair hab, ha19, ha20]
      have h1 := (SubA2State.w012_degNoX_split D) ((SubA2State.W012_hi_sub D) ha); have h2 := (SubA2State.w012_degNoX_split D) ((SubA2State.W012_hi_sub D) hb)
      omega
    have hsum_yO : (V4Rec.yO ((v4Of D) o1)) + (V4Rec.yO ((v4Of D) o2)) ≤ ∑ o ∈ (O_cols D), (if (V4Rec.w012u ((v4Of D) o)) ≤ 1 then (V4Rec.yO ((v4Of D) o)) else 0) := by
      rw [← sum_pair ho12 (f := fun o => (V4Rec.yO ((v4Of D) o))), ← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg hpair_sub (fun _ _ _ => Nat.zero_le _)
    have hsum_3y : ((V4Rec.w34u ((v4Of D) o1)) + (V4Rec.yO ((v4Of D) o1))) + ((V4Rec.w34u ((v4Of D) o2)) + (V4Rec.yO ((v4Of D) o2))) ≤
        ∑ o ∈ (O_cols D), (if (V4Rec.w012u ((v4Of D) o)) ≤ 1 then (V4Rec.w34u ((v4Of D) o)) + (V4Rec.yO ((v4Of D) o)) else 0) := by
      rw [← sum_pair ho12 (f := fun o => (V4Rec.w34u ((v4Of D) o)) + (V4Rec.yO ((v4Of D) o))), ← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg hpair_sub (fun _ _ _ => Nat.zero_le _)
    have ha20 : (sc D) 20 = (nb (EnoX D) a ∩ (W34 D)).card + (nb (EnoX D) b ∩ (W34 D)).card := by
      change ∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card = _
      rw [hhi_ab, sum_pair hab]; congr 1 <;> (congr 1; ext z; simp only [mem_inter, mem_nb, EnoX, mem_filter]; exact ⟨fun ⟨x, y⟩ => ⟨⟨x, fun hx => (show (SubA2State.x D) = _ ∨ (SubA2State.x D) = z by simpa using hx).elim (fun e => (SubA2State.x_not_W012 D) (e ▸ (SubA2State.W012_hi_sub D) (by assumption))) (fun e => (SubA2State.x_not_W34 D) (e ▸ y))⟩, y⟩, fun ⟨⟨x, _⟩, y⟩ => ⟨x, y⟩⟩)
    exact ⟨a, ha, b, hb, hab, o1, ho1, o2, ho2, ho12, hn1, hn2, hc2, by omega, by omega⟩
  by_cases hnm : (nm2 D) = 0
  · -- Both w1, w2 ∈ W52c0, each misses 1 O-color
    have hmiss1 : ((O_cols D).filter fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) w1).card = 1 := by
      have hm := (SubA2State.w012_hi_miss_O D) hw1_hi; have hn1 : w1 ∉ (Wm2 D) := fun h => by
        have hcardM : (Wm2 D).card = (nm2 D) := by
          have hd1 : Disjoint (W51 D) (W6 D) := by rw [disjoint_left]; intro u a b; have := ((SubA2State.w51_props D) a).1; have := ((SubA2State.w6_props D) b).1; omega
          have hd2 : Disjoint ((W51 D) ∪ (W6 D)) (W52c1 D) := disjoint_union_left.mpr ⟨by rw [disjoint_left]; intro u a b; have := ((SubA2State.w51_props D) a).2.1; have := ((SubA2State.w52c1_props D) b).2.1; omega,
            by rw [disjoint_left]; intro u a b; have := ((SubA2State.w6_props D) a).1; have := ((SubA2State.w52c1_props D) b).1; omega⟩
          have heq : (Wm2 D) = (W51 D) ∪ (W6 D) ∪ (W52c1 D) := by ext u; simp only [Wm2, W51, W6, W52c1, V0Rec.isM2, mem_filter, mem_union, Bool.or_eq_true]; exact ⟨fun ⟨a, b⟩ => by rcases b with (h | h) | h; exact Or.inl (Or.inl ⟨a, h⟩); exact Or.inl (Or.inr ⟨a, h⟩); exact Or.inr ⟨a, h⟩, fun h => by rcases h with (⟨a, h⟩ | ⟨a, h⟩) | ⟨a, h⟩; exact ⟨a, Or.inl (Or.inl h)⟩; exact ⟨a, Or.inl (Or.inr h)⟩; exact ⟨a, Or.inr h⟩⟩
          rw [heq, card_union_of_disjoint hd2, card_union_of_disjoint hd1]; rfl
        have := card_pos.mpr ⟨w1, h⟩; omega
      rw [if_neg hn1] at hm; exact hm
    have hmiss2 : ((O_cols D).filter fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) w2).card = 1 := by
      have hm := (SubA2State.w012_hi_miss_O D) hw2_hi; have hn2 : w2 ∉ (Wm2 D) := fun h => by
        have hcardM : (Wm2 D).card = (nm2 D) := by
          have hd1 : Disjoint (W51 D) (W6 D) := by rw [disjoint_left]; intro u a b; have := ((SubA2State.w51_props D) a).1; have := ((SubA2State.w6_props D) b).1; omega
          have hd2 : Disjoint ((W51 D) ∪ (W6 D)) (W52c1 D) := disjoint_union_left.mpr ⟨by rw [disjoint_left]; intro u a b; have := ((SubA2State.w51_props D) a).2.1; have := ((SubA2State.w52c1_props D) b).2.1; omega,
            by rw [disjoint_left]; intro u a b; have := ((SubA2State.w6_props D) a).1; have := ((SubA2State.w52c1_props D) b).1; omega⟩
          have heq : (Wm2 D) = (W51 D) ∪ (W6 D) ∪ (W52c1 D) := by ext u; simp only [Wm2, W51, W6, W52c1, V0Rec.isM2, mem_filter, mem_union, Bool.or_eq_true]; exact ⟨fun ⟨a, b⟩ => by rcases b with (h | h) | h; exact Or.inl (Or.inl ⟨a, h⟩); exact Or.inl (Or.inr ⟨a, h⟩); exact Or.inr ⟨a, h⟩, fun h => by rcases h with (⟨a, h⟩ | ⟨a, h⟩) | ⟨a, h⟩; exact ⟨a, Or.inl (Or.inl h)⟩; exact ⟨a, Or.inl (Or.inr h)⟩; exact ⟨a, Or.inr h⟩⟩
          rw [heq, card_union_of_disjoint hd2, card_union_of_disjoint hd1]; rfl
        have := card_pos.mpr ⟨w2, h⟩; omega
      rw [if_neg hn2] at hm; exact hm
    obtain ⟨o1, ho1_eq⟩ := card_eq_one.mp hmiss1; obtain ⟨o2, ho2_eq⟩ := card_eq_one.mp hmiss2
    obtain ⟨ho1, hn1⟩ := mem_filter.mp (show o1 ∈ (O_cols D).filter (fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) w1) by rw [ho1_eq]; simp)
    obtain ⟨ho2, hn2⟩ := mem_filter.mp (show o2 ∈ (O_cols D).filter (fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) w2) by rw [ho2_eq]; simp)
    by_cases hsame : o1 = o2
    · left; subst hsame
      have hw1_520 : w1 ∈ (W52c0 D) := by
        rcases (SubA2State.w012_hi_part D) w1 hw1 (mem_filter.mp hw1_hi).2 with ⟨a, _, _, _⟩ | ⟨_, b, _, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, _, d⟩
        · have : 0 < (nm2 D) := (by unfold nm2 nw51; exact Nat.add_pos_left (Nat.add_pos_left (card_pos.mpr ⟨w1, mem_filter.mpr ⟨hw1, a⟩⟩) _) _); omega
        · exact mem_filter.mpr ⟨hw1, b⟩
        · have : 0 < (nm2 D) := (by unfold nm2 nw52c1; exact Nat.add_pos_right _ (card_pos.mpr ⟨w1, mem_filter.mpr ⟨hw1, c⟩⟩)); omega
        · have : 0 < (nm2 D) := (by unfold nm2 nw6; exact Nat.add_pos_left (Nat.add_pos_right _ (card_pos.mpr ⟨w1, mem_filter.mpr ⟨hw1, d⟩⟩)) _); omega
      have hw2_520 : w2 ∈ (W52c0 D) := by
        rcases (SubA2State.w012_hi_part D) w2 hw2 (mem_filter.mp hw2_hi).2 with ⟨a, _, _, _⟩ | ⟨_, b, _, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, _, d⟩
        · have : 0 < (nm2 D) := (by unfold nm2 nw51; exact Nat.add_pos_left (Nat.add_pos_left (card_pos.mpr ⟨w2, mem_filter.mpr ⟨hw2, a⟩⟩) _) _); omega
        · exact mem_filter.mpr ⟨hw2, b⟩
        · have : 0 < (nm2 D) := (by unfold nm2 nw52c1; exact Nat.add_pos_right _ (card_pos.mpr ⟨w2, mem_filter.mpr ⟨hw2, c⟩⟩)); omega
        · have : 0 < (nm2 D) := (by unfold nm2 nw6; exact Nat.add_pos_left (Nat.add_pos_right _ (card_pos.mpr ⟨w2, mem_filter.mpr ⟨hw2, d⟩⟩)) _); omega
      have hcnt := (SubA2State.o_counts_eq D) ho1
      have hw012u_0 : (V4Rec.w012u ((v4Of D) o1)) = 0 := by
        have hsub : (W012 D).filter (fun u => o1 ∈ used (SubA2State.c D) (SubA2State.A D) u) ⊆ (W012 D) \ {w1, w2} := fun u hu =>
          mem_sdiff.mpr ⟨(mem_filter.mp hu).1, fun h => (show u = w1 ∨ u = w2 by simpa using h).elim (fun e => hn1 (e ▸ (mem_filter.mp hu).2)) (fun e => hn2 (e ▸ (mem_filter.mp hu).2))⟩
        have hle := card_le_card hsub
        rw [card_sdiff_of_subset (by intro z hz; rcases (show z = w1 ∨ z = w2 by simpa using hz) with rfl | rfl; exact hw1; exact hw2), (SubA2State.card_W012 D), card_pair hw12] at hle
        omega
      let bv := (V4Rec.w34u ((v4Of D) o1)); let cv := (V4Rec.yO ((v4Of D) o1))
      have hbc_mem : (bv, cv) ∈ n2SameBCSplits := by
        unfold n2SameBCSplits; simp only [List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨bv, by have hbv1 : 1 ≤ bv := hcnt.2.2.2.2.1; have hbv2 : bv ≤ 2 := hcnt.2.2.2.2.2.1; interval_cases bv <;> simp, cv, by have := hcnt.2.2.2.2.2.2; omega, rfl⟩
      have hs1 := (SubA2State.o_miss_stats D) hw1 ho1 hn1; have hs2 := (SubA2State.o_miss_stats D) hw2 ho1 hn2
      have hb1 : bv = 1 → (sc D) 20 ≤ 1 + ((W34 D).filter fun u => 2 ≤ (V1Rec.r ((v1Of D) u)) ∧ 2 ≤ (V1Rec.uO ((v1Of D) u))).card := fun hbv1 => by
        obtain ⟨u0, hu0_eq⟩ := card_eq_one.mp (hcnt.2.1.symm.trans hbv1)
        obtain ⟨hu0W, ho1u0⟩ := mem_filter.mp (show u0 ∈ (W34 D).filter (fun u => o1 ∈ used (SubA2State.c D) (SubA2State.A D) u) by rw [hu0_eq]; simp)
        have hsc20_le : (sc D) 20 = (nb (EnoX D) u0 ∩ (W012_hi D)).card := by
          rw [(SubA2State.sc20_eq_sum_W34 D)]
          have hzero : ∀ u ∈ (W34 D), u ≠ u0 → (nb (remaining (SubA2State.M D) (SubA2State.A D)) u ∩ (W012_hi D)).card = 0 := fun u hu hne => by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro z hz
            have hnotu : o1 ∉ used (SubA2State.c D) (SubA2State.A D) u := fun h => hne (mem_singleton.mp (hu0_eq ▸ mem_filter.mpr ⟨hu, h⟩))
            have heR : ({u, z} : B) ∈ remaining (SubA2State.M D) (SubA2State.A D) := mem_nb.mp (mem_inter.mp hz).1
            have hz12 : z = w1 ∨ z = w2 := by simpa [hhi_eq] using (mem_inter.mp hz).2
            rcases suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) heR o1 with h | h
            · exact hnotu h
            · exact hz12.elim (fun e => hn1 (e ▸ h)) (fun e => hn2 (e ▸ h))
          have h1 : ∑ u ∈ (W34 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) u ∩ (W012_hi D)).card = (nb (remaining (SubA2State.M D) (SubA2State.A D)) u0 ∩ (W012_hi D)).card :=
            sum_eq_single u0 (fun u hu hne => hzero u hu hne) (fun h => (h hu0W).elim)
          rw [h1]; congr 1; ext z; simp only [mem_inter, mem_nb, EnoX, mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨⟨a, fun hx => (show (SubA2State.x D) = u0 ∨ (SubA2State.x D) = z by simpa using hx).elim (fun e => (SubA2State.x_not_W34 D) (e ▸ hu0W)) (fun e => (SubA2State.x_not_W012 D) (e ▸ (SubA2State.W012_hi_sub D) b))⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩
        by_cases hle1 : (sc D) 20 ≤ 1
        · omega
        · have hle2 : (sc D) 20 ≤ 2 := hsc20_le ▸ (card_le_card inter_subset_right).trans (Nat.le_of_eq hnhw2)
          have hr_ge2 : 2 ≤ (V1Rec.r ((v1Of D) u0)) := by
            rw [← (SubA2State.degNoX_W34 D) hu0W]; exact (by omega : 2 ≤ (sc D) 20).trans (hsc20_le ▸ card_le_card inter_subset_left)
          have huO_ge2 : 2 ≤ (V1Rec.uO ((v1Of D) u0)) := by
            rw [← (SubA2State.uO_W34 D) hu0W]; unfold uOOf
            have hc0_u0 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) u0 := mem_union_left _ (mem_tc.mpr ⟨(SubA2Frame.Tx (SubA2State.F D)), by rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; rcases (show u0 = (SubA2Frame.w3 (SubA2State.F D)) ∨ u0 = (SubA2Frame.w4 (SubA2State.F D)) by simpa [W34] using hu0W) with rfl | rfl <;> simp, (SubA2Frame.hTxc (SubA2State.F D))⟩)
            have hne_oc : o1 ≠ (SubA2State.c0 D) := fun e => (SubA2State.c0_not_O D) (e ▸ ho1)
            have hsub : ({o1, (SubA2State.c0 D)} : Finset I) ⊆ used (SubA2State.c D) (SubA2State.A D) u0 \ (F_cols D) := fun j hj => by
              rcases (show j = o1 ∨ j = (SubA2State.c0 D) by simpa using hj) with rfl | rfl
              · exact mem_sdiff.mpr ⟨ho1u0, fun hF => (mem_sdiff.mp hF).2 (by simp [O_cols] at ho1; rcases ho1 with rfl | rfl | rfl <;> simp)⟩
              · exact mem_sdiff.mpr ⟨hc0_u0, (SubA2State.c0_not_F D)⟩
            rw [← card_pair hne_oc]; exact card_le_card hsub
          have hpos : 1 ≤ ((W34 D).filter fun u => 2 ≤ (V1Rec.r ((v1Of D) u)) ∧ 2 ≤ (V1Rec.uO ((v1Of D) u))).card :=
            card_pos.mpr ⟨u0, mem_filter.mpr ⟨hu0W, hr_ge2, huO_ge2⟩⟩
          omega
      exact ⟨hnm, w1, hw1_520, w2, hw2_520, hw12, o1, ho1, hn1, hn2,
        card_pos.mpr ⟨o1, mem_filter.mpr ⟨ho1, hw012u_0⟩⟩,
        bv, cv, hbc_mem, card_pos.mpr ⟨o1, mem_filter.mpr ⟨ho1, hw012u_0, rfl, rfl⟩⟩,
        by omega, by omega, hb1⟩
    · exact Or.inr (hdiff_of w1 w2 hw1_hi hw2_hi hw12 o1 o2 ho1 ho2 hsame hn1 hn2)
  · -- nm2 ≥ 1 => pick a ∈ Wm2 (misses 2 O-colors), b = other (misses ≥ 1 O-color), choose distinct o1 ≠ o2!
    right
    have hcardM : (Wm2 D).card = (nm2 D) := by
      have hd1 : Disjoint (W51 D) (W6 D) := by rw [disjoint_left]; intro u a b; have := ((SubA2State.w51_props D) a).1; have := ((SubA2State.w6_props D) b).1; omega
      have hd2 : Disjoint ((W51 D) ∪ (W6 D)) (W52c1 D) := disjoint_union_left.mpr ⟨by rw [disjoint_left]; intro u a b; have := ((SubA2State.w51_props D) a).2.1; have := ((SubA2State.w52c1_props D) b).2.1; omega,
        by rw [disjoint_left]; intro u a b; have := ((SubA2State.w6_props D) a).1; have := ((SubA2State.w52c1_props D) b).1; omega⟩
      have heq : (Wm2 D) = (W51 D) ∪ (W6 D) ∪ (W52c1 D) := by ext u; simp only [Wm2, W51, W6, W52c1, V0Rec.isM2, mem_filter, mem_union, Bool.or_eq_true]; exact ⟨fun ⟨a, b⟩ => by rcases b with (h | h) | h; exact Or.inl (Or.inl ⟨a, h⟩); exact Or.inl (Or.inr ⟨a, h⟩); exact Or.inr ⟨a, h⟩, fun h => by rcases h with (⟨a, h⟩ | ⟨a, h⟩) | ⟨a, h⟩; exact ⟨a, Or.inl (Or.inl h)⟩; exact ⟨a, Or.inl (Or.inr h)⟩; exact ⟨a, Or.inr h⟩⟩
      rw [heq, card_union_of_disjoint hd2, card_union_of_disjoint hd1]; rfl
    obtain ⟨a, haM⟩ := card_pos.mp (by omega : 0 < (Wm2 D).card)
    have ha_hi : a ∈ (W012_hi D) := by
      obtain ⟨haW, hM⟩ := mem_filter.mp haM; unfold V0Rec.isM2 at hM; simp only [Bool.or_eq_true] at hM
      refine mem_filter.mpr ⟨haW, ?_⟩
      rcases hM with (p | q) | r
      · unfold V0Rec.isW51 at p; simp at p; exact p.2
      · unfold V0Rec.isW6 at q; simp at q; exact q.2
      · unfold V0Rec.isW52c1 at r; simp at r; exact r.1.2
    obtain ⟨b, hb_hi, hab⟩ : ∃ b ∈ (W012_hi D), a ≠ b := by
      have : 0 < ((W012_hi D).erase a).card := by rw [card_erase_of_mem ha_hi]; change 0 < (SubA2State.nhw D) - 1; omega
      obtain ⟨b, hb⟩ := card_pos.mp this; exact ⟨b, (mem_erase.mp hb).2, (mem_erase.mp hb).1.symm⟩
    have hmb := (SubA2State.w012_hi_miss_O D) hb_hi
    obtain ⟨o2, ho2_f⟩ := card_pos.mp (by rw [hmb]; split_ifs <;> omega : 0 < ((O_cols D).filter fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) b).card)
    obtain ⟨ho2, hn2⟩ := mem_filter.mp ho2_f
    have hma := (SubA2State.w012_hi_miss_O D) ha_hi; rw [if_pos haM] at hma
    have hpos1 : 0 < (((O_cols D).filter fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) a).erase o2).card := by
      by_cases hmem : o2 ∈ (O_cols D).filter fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) a
      · rw [card_erase_of_mem hmem, hma]; omega
      · rw [erase_eq_of_notMem hmem, hma]; omega
    obtain ⟨o1, ho1_e⟩ := card_pos.mp hpos1
    obtain ⟨ho12, ho1_f⟩ := mem_erase.mp ho1_e; obtain ⟨ho1, hn1⟩ := mem_filter.mp ho1_f
    exact hdiff_of a b ha_hi hb_hi hab o1 o2 ho1 ho2 ho12 hn1 hn2

/-- `nhw = 2` `n2ConnR` + `n2ConnD` witness (`nw52c0 = 1 ∧ (nw52c1 = 1 ∨ nw51 = 1)`). -/
private lemma n2_conn_witness (hnhw2 : (SubA2State.nhw D) = 2) (hw0c : (nw52c0 D) = 1) (hw1c : (nw52c1 D) = 1 ∨ (nw51 D) = 1)
    (mode : Nat)
    (hmode0 : mode = 0 → ∀ w1 ∈ (W012_hi D), ∀ w2 ∈ (W012_hi D), ({w1, w2} : B) ∉ remaining (SubA2State.M D) (SubA2State.A D))
    (hmode1 : mode = 1 → ∃ u0 ∈ (W52c0 D), ∃ u1 ∈ (W52c1 D), ({u0, u1} : B) ∈ remaining (SubA2State.M D) (SubA2State.A D))
    (hm01 : mode = 0 ∨ mode = 1) :
    ∃ r1_0 r1_1 r2_0 r2_1 d0v d1v : Nat,
      (r1_0, r1_1, r2_0, r2_1) ∈ n2ConnRSplits mode (SubA2State.wA0 D) (nw51 D) ∧
      (d0v, d1v) ∈ n2ConnDSplits (SubA2State.yA0 D) (nw52c1 D) (nw51 D) r1_0 r1_1 r2_0 r2_1 ∧
      (sc D) 19 = r1_0 + r1_1 ∧ (sc D) 20 = r2_0 + r2_1 ∧
      (sc D) 18 ≤ 2 - r2_0 ∧ (sc D) 17 + (sc D) 9 + (sc D) 10 ≤ 5 - r2_1 ∧
      (∑ w ∈ (W52c0 D), (V0Rec.r ((v0Of D) w))) + (sc D) 9 + (sc D) 10 = d0v ∧
      ((if (nw52c1 D) = 1 then (∑ w ∈ (W52c1 D), (V0Rec.r ((v0Of D) w))) + (sc D) 11 + (sc D) 12
        else (∑ w ∈ (W51 D), (V0Rec.r ((v0Of D) w))) + (sc D) 8) = d1v) ∧
      1 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1_0 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧
            r2_0 ≤ (V4Rec.w34u ((v4Of D) o)) ∧ d0v - r1_0 - r2_0 ≤ (V4Rec.yO ((v4Of D) o))).card ∧
      2 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1_1 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧
            r2_1 ≤ (V4Rec.w34u ((v4Of D) o)) ∧ d1v - r1_1 - r2_1 ≤ (V4Rec.yO ((v4Of D) o))).card ∧
      (mode = 1 → ∀ o ∈ (O_cols D),
        ((V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1_0 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧ r2_0 ≤ (V4Rec.w34u ((v4Of D) o)) ∧ d0v - r1_0 - r2_0 ≤ (V4Rec.yO ((v4Of D) o))) ∨
        ((V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1_1 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧ r2_1 ≤ (V4Rec.w34u ((v4Of D) o)) ∧ d1v - r1_1 - r2_1 ≤ (V4Rec.yO ((v4Of D) o)))) ∧
      (∀ u0 ∈ (W52c0 D), ∀ u1 ∈ (if (nw52c1 D) = 1 then (W52c1 D) else (W51 D)),
        r1_0 = (nb (EnoX D) u0 ∩ (W012 D)).card ∧ r1_1 = (nb (EnoX D) u1 ∩ (W012 D)).card ∧
        r2_0 = (nb (EnoX D) u0 ∩ (W34 D)).card ∧ r2_1 = (nb (EnoX D) u1 ∩ (W34 D)).card) := by
  obtain ⟨w0, hw0_eq⟩ := card_eq_one.mp hw0c
  have hw0_520 : w0 ∈ (W52c0 D) := by rw [hw0_eq]; simp
  have hw0 : w0 ∈ (W012 D) := (mem_filter.mp hw0_520).1
  have hw0_hi : w0 ∈ (W012_hi D) := mem_filter.mpr ⟨hw0, by have := (mem_filter.mp hw0_520).2; unfold V0Rec.isW52c0 at this; simp at this; exact this.1.2⟩
  -- Pick unique w1 in W52c1 (if nw52c1 = 1) or W51 (otherwise)
  have hex_w1 : ∃ w1 ∈ (Wm2 D), ((nw52c1 D) = 1 → (W52c1 D) = {w1}) ∧ ((nw52c1 D) ≠ 1 → (W51 D) = {w1}) := by
    by_cases h1 : (nw52c1 D) = 1
    · obtain ⟨w1, hw1_eq⟩ := card_eq_one.mp h1
      have hw1_in : w1 ∈ (W52c1 D) := by rw [hw1_eq]; simp
      exact ⟨w1, mem_filter.mpr ⟨(mem_filter.mp hw1_in).1, by unfold V0Rec.isM2; simp [(mem_filter.mp hw1_in).2]⟩, fun _ => hw1_eq, fun hn => (hn h1).elim⟩
    · have h51 : (nw51 D) = 1 := hw1c.resolve_left h1
      obtain ⟨w1, hw1_eq⟩ := card_eq_one.mp h51
      have hw1_in : w1 ∈ (W51 D) := by rw [hw1_eq]; simp
      exact ⟨w1, mem_filter.mpr ⟨(mem_filter.mp hw1_in).1, by unfold V0Rec.isM2; simp [(mem_filter.mp hw1_in).2]⟩, fun hc => (h1 hc).elim, fun _ => hw1_eq⟩
  obtain ⟨w1, hw1_m2, hw1_c1, hw1_51⟩ := hex_w1
  have hw1 : w1 ∈ (W012 D) := (mem_filter.mp hw1_m2).1
  have hw1_hi : w1 ∈ (W012_hi D) := by
    have hM := (mem_filter.mp hw1_m2).2; unfold V0Rec.isM2 at hM; simp only [Bool.or_eq_true] at hM
    refine mem_filter.mpr ⟨hw1, ?_⟩
    rcases hM with (p | q) | r
    · unfold V0Rec.isW51 at p; simp at p; exact p.2
    · unfold V0Rec.isW6 at q; simp at q; exact q.2
    · unfold V0Rec.isW52c1 at r; simp at r; exact r.1.2
  have hw01 : w0 ≠ w1 := fun e => by
    subst e; have h0 := (mem_filter.mp hw0_520).2; have hM := (mem_filter.mp hw1_m2).2
    have hp := (SubA2State.w012_hi_part D) w0 hw0 (mem_filter.mp hw0_hi).2; unfold V0Rec.isM2 at hM; simp only [Bool.or_eq_true] at hM
    rcases hp with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> simp_all
  have hhi_eq : (W012_hi D) = {w0, w1} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w0 ∨ z = w1 by simpa using hz) with rfl | rfl; exact hw0_hi; exact hw1_hi)
    (by change (W012_hi D).card ≤ _; rw [card_pair hw01]; exact Nat.le_of_eq hnhw2)).symm
  let r1_0 := (nb (EnoX D) w0 ∩ (W012 D)).card
  let r1_1 := (nb (EnoX D) w1 ∩ (W012 D)).card
  let r2_0 := (nb (EnoX D) w0 ∩ (W34 D)).card
  let r2_1 := (nb (EnoX D) w1 ∩ (W34 D)).card
  let d0v := (V0Rec.r ((v0Of D) w0)) + (py1Of D) w0
  let d1v := (V0Rec.r ((v0Of D) w1)) + (py1Of D) w1
  have hsc19 : (sc D) 19 = r1_0 + r1_1 := by
    change ∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card = _
    rw [hhi_eq, sum_pair hw01]; congr 1 <;> (congr 1; ext z; simp only [mem_inter, mem_nb, EnoX, mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨⟨a, fun hx => (show (SubA2State.x D) = _ ∨ (SubA2State.x D) = z by simpa using hx).elim (fun e => (SubA2State.x_not_W012 D) (e ▸ by assumption)) (fun e => (SubA2State.x_not_W012 D) (e ▸ b))⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩)
  have hsc20 : (sc D) 20 = r2_0 + r2_1 := by
    change ∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card = _
    rw [hhi_eq, sum_pair hw01]; congr 1 <;> (congr 1; ext z; simp only [mem_inter, mem_nb, EnoX, mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨⟨a, fun hx => (show (SubA2State.x D) = _ ∨ (SubA2State.x D) = z by simpa using hx).elim (fun e => (SubA2State.x_not_W012 D) (e ▸ by assumption)) (fun e => (SubA2State.x_not_W34 D) (e ▸ b))⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩)
  have hc0_not0 : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w0 := by have := ((SubA2State.w52c0_props D) hw0_520).2.2; unfold v0Of at this; by_contra c; simp [c] at this
  have hr1_0_wA0 : r1_0 ≤ (SubA2State.wA0 D) := card_le_card fun z hz => mem_filter.mpr ⟨(mem_inter.mp hz).2,
    (suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) (mem_filter.mp (mem_nb.mp (mem_inter.mp hz).1)).1 (SubA2State.c0 D)).resolve_left hc0_not0⟩
  have hr1_0_le2 : r1_0 ≤ 2 := (card_le_card fun z hz => mem_erase.mpr ⟨fun e => mem_pair_ne (mem_sdiff.mp (mem_filter.mp (mem_nb.mp (mem_inter.mp hz).1)).1).1 e.symm, (mem_inter.mp hz).2⟩).trans (by rw [card_erase_of_mem hw0, (SubA2State.card_W012 D)])
  have hr1_1_le2 : r1_1 ≤ 2 := (card_le_card fun z hz => mem_erase.mpr ⟨fun e => mem_pair_ne (mem_sdiff.mp (mem_filter.mp (mem_nb.mp (mem_inter.mp hz).1)).1).1 e.symm, (mem_inter.mp hz).2⟩).trans (by rw [card_erase_of_mem hw1, (SubA2State.card_W012 D)])
  have hr2_0_le2 : r2_0 ≤ 2 := (card_le_card inter_subset_right).trans (Nat.le_of_eq (SubA2State.card_W34 D))
  have hr2_1_le2 : r2_1 ≤ 2 := (card_le_card inter_subset_right).trans (Nat.le_of_eq (SubA2State.card_W34 D))
  have hmemR : (r1_0, r1_1, r2_0, r2_1) ∈ n2ConnRSplits mode (SubA2State.wA0 D) (nw51 D) := by
    unfold n2ConnRSplits; simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    rcases hm01 with rfl | rfl
    · have hno := hmode0 rfl
      have h10_le1 : r1_0 ≤ 1 := by
        have hsub : nb (EnoX D) w0 ∩ (W012 D) ⊆ (W012 D) \ {w0, w1} := fun z hz => mem_sdiff.mpr ⟨(mem_inter.mp hz).2, fun h =>
          (show z = w0 ∨ z = w1 by simpa using h).elim
            (fun e => mem_pair_ne (mem_sdiff.mp (mem_filter.mp (mem_nb.mp (mem_inter.mp hz).1)).1).1 e.symm)
            (fun e => hno w0 hw0_hi w1 hw1_hi (e ▸ (mem_filter.mp (mem_nb.mp (mem_inter.mp hz).1)).1))⟩
        have := card_le_card hsub; rw [card_sdiff_of_subset (by intro z hz; rcases (show z = w0 ∨ z = w1 by simpa using hz) with rfl | rfl; exact hw0; exact hw1), (SubA2State.card_W012 D), card_pair hw01] at this; exact this
      have h11_le1 : r1_1 ≤ 1 := by
        have hsub : nb (EnoX D) w1 ∩ (W012 D) ⊆ (W012 D) \ {w0, w1} := fun z hz => mem_sdiff.mpr ⟨(mem_inter.mp hz).2, fun h =>
          (show z = w0 ∨ z = w1 by simpa using h).elim
            (fun e => hno w1 hw1_hi w0 hw0_hi (e ▸ (mem_filter.mp (mem_nb.mp (mem_inter.mp hz).1)).1))
            (fun e => mem_pair_ne (mem_sdiff.mp (mem_filter.mp (mem_nb.mp (mem_inter.mp hz).1)).1).1 e.symm)⟩
        have := card_le_card hsub; rw [card_sdiff_of_subset (by intro z hz; rcases (show z = w0 ∨ z = w1 by simpa using hz) with rfl | rfl; exact hw0; exact hw1), (SubA2State.card_W012 D), card_pair hw01] at this; exact this
      have h11_wA0 : (nw51 D) = 1 → r1_1 ≤ (SubA2State.wA0 D) := fun h51 => by
        have hnc1 : (nw52c1 D) ≠ 1 := fun hc1 => by
          have : (nw52c0 D) + (nw52c1 D) + (nw51 D) ≤ (SubA2State.nhw D) := by
            have hws := (SubA2State.wSplits_mem D); unfold wSplits at hws
            rcases List.mem_flatMap.mp hws with ⟨a, ha, h1⟩; rcases List.mem_flatMap.mp h1 with ⟨b, hb, h2⟩
            rcases List.mem_filterMap.mp h2 with ⟨c, hc, h3⟩; simp only [List.mem_range] at ha hb hc
            dsimp only at h3; split_ifs at h3; cases h3; omega
          omega
        have hw1_51' : w1 ∈ (W51 D) := by rw [hw1_51 hnc1]; simp
        have hc0_not1 : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w1 := by have := ((SubA2State.w51_props D) hw1_51').2.2; unfold v0Of at this; by_contra c; simp [c] at this
        exact card_le_card fun z hz => mem_filter.mpr ⟨(mem_inter.mp hz).2,
          (suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) (mem_filter.mp (mem_nb.mp (mem_inter.mp hz).1)).1 (SubA2State.c0 D)).resolve_left hc0_not1⟩
      refine ⟨r1_0, by simp; omega, r1_1, by by_cases h51 : (nw51 D) = 1 <;> simp [h51] <;> [exact ⟨by omega, h11_wA0 h51⟩; omega],
        r2_0, by interval_cases r2_0 <;> simp, r2_1, by interval_cases r2_1 <;> simp, by simp⟩
    · obtain ⟨u0, hu0, u1, hu1, he01⟩ := hmode1 rfl
      have hu0_eq : u0 = w0 := mem_singleton.mp (hw0_eq ▸ hu0)
      have hc1_1 : (nw52c1 D) = 1 := by
        have hpos : 1 ≤ (nw52c1 D) := card_pos.mpr ⟨u1, hu1⟩
        have hle : (nw52c0 D) + (nw52c1 D) ≤ (SubA2State.nhw D) := by
          have hws := (SubA2State.wSplits_mem D); unfold wSplits at hws
          rcases List.mem_flatMap.mp hws with ⟨a, ha, h1⟩; rcases List.mem_flatMap.mp h1 with ⟨b, hb, h2⟩
          rcases List.mem_filterMap.mp h2 with ⟨c, hc, h3⟩; simp only [List.mem_range] at ha hb hc
          dsimp only at h3; split_ifs at h3; cases h3; omega
        omega
      have hu1_eq : u1 = w1 := mem_singleton.mp (hw1_c1 hc1_1 ▸ hu1)
      subst u0; subst u1
      have heE : ({w0, w1} : B) ∈ (EnoX D) := mem_filter.mpr ⟨he01, fun hx => (show (SubA2State.x D) = w0 ∨ (SubA2State.x D) = w1 by simpa using hx).elim (fun e => (SubA2State.x_not_W012 D) (e ▸ hw0)) (fun e => (SubA2State.x_not_W012 D) (e ▸ hw1))⟩
      have h10_pos : 1 ≤ r1_0 := card_pos.mpr ⟨w1, mem_inter.mpr ⟨mem_nb.mpr heE, hw1⟩⟩
      have h11_pos : 1 ≤ r1_1 := card_pos.mpr ⟨w0, mem_inter.mpr ⟨mem_nb.mpr (Finset.pair_comm w0 w1 ▸ heE), hw0⟩⟩
      refine ⟨r1_0 - 1, by simp; omega, r1_1 - 1, by simp; omega, r2_0, by interval_cases r2_0 <;> simp, r2_1, by interval_cases r2_1 <;> simp, by simp; omega⟩
  -- Check d0v, d1v bounds + n2ConnDSplits!
  have hr0_5 : (V0Rec.r ((v0Of D) w0)) = 5 := ((SubA2State.w52c0_props D) hw0_520).1
  have hr1_5 : (V0Rec.r ((v0Of D) w1)) = 5 := by
    by_cases h1 : (nw52c1 D) = 1
    · exact ((SubA2State.w52c1_props D) (by rw [hw1_c1 h1]; simp)).1
    · exact ((SubA2State.w51_props D) (by rw [hw1_51 h1]; simp)).1
  have hsp0 := (SubA2State.w012_degNoX_split D) hw0
  have hsp1 := (SubA2State.w012_degNoX_split D) hw1
  have hd0_sub : d0v - r1_0 - r2_0 = (nb (EnoX D) w0 ∩ (Y D)).card + (py1Of D) w0 := by omega
  have hd1_sub : d1v - r1_1 - r2_1 = (nb (EnoX D) w1 ∩ (Y D)).card + (py1Of D) w1 := by omega
  have hd0_yA0 : d0v - r1_0 - r2_0 ≤ min 6 (SubA2State.yA0 D) := hd0_sub ▸ (SubA2State.y_deg_le_yA0_of_uc0_zero D) hw0 hc0_not0
  have hd1_y6 : d1v - r1_1 - r2_1 ≤ 6 := by
    have hm1 := (SubA2State.w012_hi_miss_O D) hw1_hi; rw [if_pos hw1_m2] at hm1
    obtain ⟨o, ho⟩ := card_pos.mp (by omega : 0 < ((O_cols D).filter fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) w1).card)
    exact hd1_sub ▸ ((SubA2State.o_miss_stats D) hw1 (mem_filter.mp ho).1 (mem_filter.mp ho).2).2.2.2.2.2
  have hd1_yA0 : (nw51 D) = 1 → d1v - r1_1 - r2_1 ≤ min 6 (SubA2State.yA0 D) := fun h51 => by
    have hnc1 : (nw52c1 D) ≠ 1 := fun hc1 => by
      have hws := (SubA2State.wSplits_mem D); unfold wSplits at hws
      rcases List.mem_flatMap.mp hws with ⟨a, ha, h1⟩; rcases List.mem_flatMap.mp h1 with ⟨b, hb, h2⟩
      rcases List.mem_filterMap.mp h2 with ⟨c, hc, h3⟩; simp only [List.mem_range] at ha hb hc
      dsimp only at h3; split_ifs at h3; cases h3; omega
    have hw1_51' : w1 ∈ (W51 D) := by rw [hw1_51 hnc1]; simp
    have hc0_not1 : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w1 := by have := ((SubA2State.w51_props D) hw1_51').2.2; unfold v0Of at this; by_contra c; simp [c] at this
    exact hd1_sub ▸ (SubA2State.y_deg_le_yA0_of_uc0_zero D) hw1 hc0_not1
  have hpy0_le3 : (py1Of D) w0 ≤ 3 := ((SubA2State.py1Of_le D) hw0).1
  have hpy1_le : (py1Of D) w1 ≤ if (nw52c1 D) = 1 then 2 else 3 := by
    by_cases h1 : (nw52c1 D) = 1
    · rw [if_pos h1]; exact ((SubA2State.py1Of_le D) hw1).2 (by rw [hw1_c1 h1]; simp)
    · rw [if_neg h1]; exact ((SubA2State.py1Of_le D) hw1).1
  have hmemD : (d0v, d1v) ∈ n2ConnDSplits (SubA2State.yA0 D) (nw52c1 D) (nw51 D) r1_0 r1_1 r2_0 r2_1 := by
    unfold n2ConnDSplits; simp only [List.mem_flatMap]
    refine ⟨d0v, by have h5 : 5 ≤ d0v := (by omega); have h8 : d0v ≤ 8 := (by omega); interval_cases d0v <;> simp, ?_⟩
    have hc0 : (Nat.ble (r1_0 + r2_0) d0v && Nat.ble (d0v - r1_0 - r2_0) (min 6 (SubA2State.yA0 D))) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq]; omega
    rw [if_pos hc0]; simp only [List.mem_filterMap, List.mem_range]
    refine ⟨d1v - 5, ?_, ?_⟩
    · by_cases h1 : (nw52c1 D) = 1 <;> simp [h1] at hpy1_le ⊢ <;> omega
    · have hd1_ge5 : 5 ≤ d1v := by omega
      by_cases h51 : (nw51 D) = 1
      · have := hd1_yA0 h51; simp [h51]; omega
      · simp [h51]; omega
  -- hC0: sc 18 ≤ 2 - r2_0 (w1 ∈ Wm2 lies in ZERO O-blocks!)
  have hC0 : (sc D) 18 ≤ 2 - r2_0 := by
    have hsc18_eq : (sc D) 18 = ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, if w0 ∈ T.1 then (T.1 ∩ (W34 D)).card else 0 := by
      change ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card = _
      refine sum_congr rfl fun o ho => sum_congr rfl fun T hT => ?_
      have hnot1 : w1 ∉ T.1 := (SubA2State.wm2_no_O_blk D) hw1_m2 ho hT
      have heq : T.1 ∩ (W012_hi D) = if w0 ∈ T.1 then {w0} else ∅ := by
        rw [hhi_eq]; split_ifs with h0
        · ext z; simp only [mem_inter, mem_insert, mem_singleton]; exact ⟨fun ⟨a, b⟩ => b.resolve_right (fun e => hnot1 (e ▸ a)), fun e => ⟨e ▸ h0, Or.inl e⟩⟩
        · ext z; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]; rintro ⟨a, rfl | rfl⟩; exact h0 a; exact hnot1 a
      rw [heq]; split_ifs <;> simp
    have hle2 := (SubA2State.w012_r2_add_cwCrt_le2 D) hw0 (O_cols D) (SubA2State.c0_not_O D)
    rw [← hsc18_eq] at hle2; omega
  -- hC1: sc 17 + sc 9 + sc 10 ≤ 5 - r2_1
  have hC1 : (sc D) 17 + (sc D) 9 + (sc D) 10 ≤ 5 - r2_1 := by
    have hsc17_sp : (sc D) 17 =
        (∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, if w0 ∈ T.1 then (T.1 ∩ (W34 D)).card else 0) +
        (∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, if w1 ∈ T.1 then (T.1 ∩ (W34 D)).card else 0) := by
      rw [← sum_add_distrib]; change ∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card = _
      refine sum_congr rfl fun f _ => ?_; rw [← sum_add_distrib]; refine sum_congr rfl fun T _ => ?_
      have hc : (T.1 ∩ (W012_hi D)).card = (if w0 ∈ T.1 then 1 else 0) + (if w1 ∈ T.1 then 1 else 0) := by
        rw [hhi_eq, card_eq_sum_ones, ← sum_pair hw01 (f := fun z => if z ∈ T.1 then 1 else 0), ← sum_filter]
        exact sum_congr (by ext z; simp only [mem_inter, mem_filter, and_comm]) fun _ _ => rfl
      rw [hc]; split_ifs <;> ring
    have hw0_F : (∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, if w0 ∈ T.1 then (T.1 ∩ (W34 D)).card else 0) + (py1Of D) w0 ≤ 3 := by
      have h1 : ∀ f ∈ (F_cols D), (∑ T ∈ cblk (SubA2State.c D) f, if w0 ∈ T.1 then (T.1 ∩ (W34 D)).card else 0) ≤
          if f ∈ tc (SubA2State.c D) w0 then 1 else 0 := fun f hf => by
        by_cases htc : f ∈ tc (SubA2State.c D) w0
        · rw [if_pos htc]; obtain ⟨T0, hw0T0, hT0f⟩ := mem_tc.mp htc
          have huniq : ∀ T ∈ cblk (SubA2State.c D) f, w0 ∈ T.1 → T = T0 := fun T hT hwT => by
            by_contra hne; exact (SubA2State.hc D) T T0 hne ⟨w0, mem_inter.mpr ⟨hwT, hw0T0⟩⟩ ((mem_filter.mp hT).2.trans hT0f.symm)
          rw [sum_eq_single T0 (fun T hT hne => if_neg fun hwT => hne (huniq T hT hwT)) (fun h => (h (mem_filter.mpr ⟨mem_attach _ _, hT0f⟩)).elim), if_pos hw0T0]
          exact (SubA2State.triple_le1_W34 D) (fun h => (SubA2State.c0_not_F D) (by rwa [← hT0f, h] at hf))
        · rw [if_neg htc]; exact Nat.le_zero.mpr (sum_eq_zero fun T hT => by
            rw [if_neg fun hwT => htc (mem_tc.mpr ⟨T, hwT, (mem_filter.mp hT).2⟩)])
      have hpy_le : (py1Of D) w0 ≤ ((F_cols D).filter fun f => f ∈ pc (SubA2State.A D) w0).card := by
        let S := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ w0 ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1
        have hinj : Set.InjOn Prod.snd (S : Set Entry) := fun p1 h1 p2 h2 heq => by
          by_contra hne; exact disjoint_left.mp (((SubA2State.hA D).2 p1 (mem_filter.mp (mem_coe.mp h1)).1 p2 (mem_filter.mp (mem_coe.mp h2)).1 hne).2 heq) (mem_filter.mp (mem_coe.mp h1)).2.2.1 (mem_filter.mp (mem_coe.mp h2)).2.2.1
        rw [show (py1Of D) w0 = S.card from rfl, ← card_image_of_injOn hinj]
        exact card_le_card fun f hf => by obtain ⟨p, hp, rfl⟩ := mem_image.mp hf; exact mem_filter.mpr ⟨(mem_filter.mp hp).2.1, mem_pc.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1, rfl⟩⟩
      have hd_tp : Disjoint ((F_cols D).filter fun f => f ∈ tc (SubA2State.c D) w0) ((F_cols D).filter fun f => f ∈ pc (SubA2State.A D) w0) := by
        rw [disjoint_left]; intro f h1 h2
        obtain ⟨T, hwT, hTf⟩ := mem_tc.mp (mem_filter.mp h1).2; obtain ⟨p, hpA, hwp, hpf⟩ := mem_pc.mp (mem_filter.mp h2).2
        exact disjoint_left.mp (((SubA2State.hA D).1 p hpA).2 T (hTf.trans hpf.symm)) hwT hwp
      have hsum_tc : (∑ f ∈ (F_cols D), if f ∈ tc (SubA2State.c D) w0 then 1 else 0) = ((F_cols D).filter fun f => f ∈ tc (SubA2State.c D) w0).card := by
        rw [← sum_filter, card_eq_sum_ones]
      have hu := card_le_card (union_subset (filter_subset (fun f => f ∈ tc (SubA2State.c D) w0) (F_cols D)) (filter_subset (fun f => f ∈ pc (SubA2State.A D) w0) (F_cols D)))
      rw [card_union_of_disjoint hd_tp, (SubA2State.card_F D)] at hu
      have h1s := sum_le_sum h1; rw [hsum_tc] at h1s
      exact (Nat.add_le_add h1s hpy_le).trans hu
    have hpy_520 : (sc D) 9 + (sc D) 10 = (py1Of D) w0 := by
      have hpy_U : ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c0 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card = (py1Of D) w0 := by
        rw [hw0_eq]; congr 1; ext p; simp only [mem_filter]
        refine ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, ?_, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, ?_, d⟩⟩
        · obtain ⟨u, hu⟩ := card_eq_one.mp c; have := mem_inter.mp (show u ∈ p.1 ∩ {w0} by rw [hu]; simp); exact (mem_singleton.mp this.2) ▸ this.1
        · rw [show p.1 ∩ {w0} = {w0} by ext z; simp only [mem_inter, mem_singleton]; exact ⟨fun h => h.2, fun e => ⟨e ▸ c, e⟩⟩, card_singleton]
      rw [← hpy_U]
      have hsp : ∀ p : Entry, (p.1 ∩ (Y D)).card = (p.1 ∩ (Y52 D)).card + (p.1 ∩ ((Y D) \ (Y52 D))).card := fun p => by
        rw [← card_union_of_disjoint (by rw [disjoint_left]; intro z a b; exact (mem_sdiff.mp (mem_inter.mp b).2).2 (mem_inter.mp a).2)]
        congr 1; ext z; simp only [mem_inter, mem_union, mem_sdiff]; have hsub : (Y52 D) ⊆ (Y D) := filter_subset _ _
        exact ⟨fun ⟨a, b⟩ => if h : z ∈ (Y52 D) then Or.inl ⟨a, h⟩ else Or.inr ⟨a, b, h⟩, fun h => h.elim (fun ⟨a, b⟩ => ⟨a, hsub b⟩) (fun ⟨a, b, _⟩ => ⟨a, b⟩)⟩
      have hd : Disjoint ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c0 D)).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1)
          ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c0 D)).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1) := by
        rw [disjoint_left]; intro p a b; have h2p := pair2 ((SubA2State.hA D).1 p (mem_filter.mp a).1).1
        have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c0 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
        have hdj_p : Disjoint (p.1 ∩ (W52c0 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right; rw [card_union_of_disjoint hdj_p, hsp p] at hu
        have := (mem_filter.mp a).2.2.1; have := (mem_filter.mp a).2.2.2; have := (mem_filter.mp b).2.2.2; omega
      change ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c0 D)).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1).card + ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c0 D)).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1).card = _; rw [← card_union_of_disjoint hd]; congr 1; ext p; simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) <;> refine ⟨a, b, c, ?_⟩
        · have h2p := pair2 ((SubA2State.hA D).1 p a).1; have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c0 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
          have hdj_p : Disjoint (p.1 ∩ (W52c0 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right; rw [card_union_of_disjoint hdj_p] at hu; have := hsp p; omega
        · have h2p := pair2 ((SubA2State.hA D).1 p a).1; have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c0 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
          have hdj_p : Disjoint (p.1 ∩ (W52c0 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right; rw [card_union_of_disjoint hdj_p] at hu; have := hsp p; omega
      · rintro ⟨a, b, c, d⟩; have := hsp p; by_cases h52 : (p.1 ∩ (Y52 D)).card = 1; exact Or.inl ⟨a, b, c, h52⟩; exact Or.inr ⟨a, b, c, by omega⟩
    have hw1_F := (SubA2State.w012_r2_add_cwCrt_le2 D) hw1 (F_cols D) (SubA2State.c0_not_F D)
    omega
  -- eD0, eD1:
  have hD0_eq : (∑ w ∈ (W52c0 D), (V0Rec.r ((v0Of D) w))) + (sc D) 9 + (sc D) 10 = d0v := by
    rw [hw0_eq, sum_singleton]
    have hpy_520 : (sc D) 9 + (sc D) 10 = (py1Of D) w0 := by
      have hpy_U : ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c0 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card = (py1Of D) w0 := by
        rw [hw0_eq]; congr 1; ext p; simp only [mem_filter]
        refine ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, ?_, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, ?_, d⟩⟩
        · obtain ⟨u, hu⟩ := card_eq_one.mp c; have := mem_inter.mp (show u ∈ p.1 ∩ {w0} by rw [hu]; simp); exact (mem_singleton.mp this.2) ▸ this.1
        · rw [show p.1 ∩ {w0} = {w0} by ext z; simp only [mem_inter, mem_singleton]; exact ⟨fun h => h.2, fun e => ⟨e ▸ c, e⟩⟩, card_singleton]
      rw [← hpy_U]
      have hsp : ∀ p : Entry, (p.1 ∩ (Y D)).card = (p.1 ∩ (Y52 D)).card + (p.1 ∩ ((Y D) \ (Y52 D))).card := fun p => by
        rw [← card_union_of_disjoint (by rw [disjoint_left]; intro z a b; exact (mem_sdiff.mp (mem_inter.mp b).2).2 (mem_inter.mp a).2)]
        congr 1; ext z; simp only [mem_inter, mem_union, mem_sdiff]; have hsub : (Y52 D) ⊆ (Y D) := filter_subset _ _
        exact ⟨fun ⟨a, b⟩ => if h : z ∈ (Y52 D) then Or.inl ⟨a, h⟩ else Or.inr ⟨a, b, h⟩, fun h => h.elim (fun ⟨a, b⟩ => ⟨a, hsub b⟩) (fun ⟨a, b, _⟩ => ⟨a, b⟩)⟩
      have hd : Disjoint ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c0 D)).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1)
          ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c0 D)).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1) := by
        rw [disjoint_left]; intro p a b; have h2p := pair2 ((SubA2State.hA D).1 p (mem_filter.mp a).1).1
        have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c0 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
        have hdj_p : Disjoint (p.1 ∩ (W52c0 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right; rw [card_union_of_disjoint hdj_p, hsp p] at hu
        have := (mem_filter.mp a).2.2.1; have := (mem_filter.mp a).2.2.2; have := (mem_filter.mp b).2.2.2; omega
      change ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c0 D)).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1).card + ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c0 D)).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1).card = _; rw [← card_union_of_disjoint hd]; congr 1; ext p; simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) <;> refine ⟨a, b, c, ?_⟩
        · have h2p := pair2 ((SubA2State.hA D).1 p a).1; have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c0 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
          have hdj_p : Disjoint (p.1 ∩ (W52c0 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right; rw [card_union_of_disjoint hdj_p] at hu; have := hsp p; omega
        · have h2p := pair2 ((SubA2State.hA D).1 p a).1; have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c0 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
          have hdj_p : Disjoint (p.1 ∩ (W52c0 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right; rw [card_union_of_disjoint hdj_p] at hu; have := hsp p; omega
      · rintro ⟨a, b, c, d⟩; have := hsp p; by_cases h52 : (p.1 ∩ (Y52 D)).card = 1; exact Or.inl ⟨a, b, c, h52⟩; exact Or.inr ⟨a, b, c, by omega⟩
    omega
  have hD1_eq : (if (nw52c1 D) = 1 then (∑ w ∈ (W52c1 D), (V0Rec.r ((v0Of D) w))) + (sc D) 11 + (sc D) 12
        else (∑ w ∈ (W51 D), (V0Rec.r ((v0Of D) w))) + (sc D) 8) = d1v := by
    by_cases h1 : (nw52c1 D) = 1
    · rw [if_pos h1, hw1_c1 h1, sum_singleton]
      have hpy_1112 : (sc D) 11 + (sc D) 12 = (py1Of D) w1 := by
        have hpy_U : ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card = (py1Of D) w1 := by
          rw [hw1_c1 h1]; congr 1; ext p; simp only [mem_filter]
          refine ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, ?_, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, ?_, d⟩⟩
          · obtain ⟨u, hu⟩ := card_eq_one.mp c; have := mem_inter.mp (show u ∈ p.1 ∩ {w1} by rw [hu]; simp); exact (mem_singleton.mp this.2) ▸ this.1
          · rw [show p.1 ∩ {w1} = {w1} by ext z; simp only [mem_inter, mem_singleton]; exact ⟨fun h => h.2, fun e => ⟨e ▸ c, e⟩⟩, card_singleton]
        rw [← hpy_U]
        have hsp : ∀ p : Entry, (p.1 ∩ (Y D)).card = (p.1 ∩ (Y52 D)).card + (p.1 ∩ ((Y D) \ (Y52 D))).card := fun p => by
          rw [← card_union_of_disjoint (by rw [disjoint_left]; intro z a b; exact (mem_sdiff.mp (mem_inter.mp b).2).2 (mem_inter.mp a).2)]
          congr 1; ext z; simp only [mem_inter, mem_union, mem_sdiff]; have hsub : (Y52 D) ⊆ (Y D) := filter_subset _ _
          exact ⟨fun ⟨a, b⟩ => if h : z ∈ (Y52 D) then Or.inl ⟨a, h⟩ else Or.inr ⟨a, b, h⟩, fun h => h.elim (fun ⟨a, b⟩ => ⟨a, hsub b⟩) (fun ⟨a, b, _⟩ => ⟨a, b⟩)⟩
        have hd : Disjoint ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1)
            ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1) := by
          rw [disjoint_left]; intro p a b; have h2p := pair2 ((SubA2State.hA D).1 p (mem_filter.mp a).1).1
          have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c1 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
          have hdj_p : Disjoint (p.1 ∩ (W52c1 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right; rw [card_union_of_disjoint hdj_p, hsp p] at hu
          have := (mem_filter.mp a).2.2.1; have := (mem_filter.mp a).2.2.2; have := (mem_filter.mp b).2.2.2; omega
        change ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1).card + ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1).card = _; rw [← card_union_of_disjoint hd]; congr 1; ext p; simp only [mem_union, mem_filter]
        constructor
        · rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) <;> refine ⟨a, b, c, ?_⟩
          · have h2p := pair2 ((SubA2State.hA D).1 p a).1; have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c1 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
            have hdj_p : Disjoint (p.1 ∩ (W52c1 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right; rw [card_union_of_disjoint hdj_p] at hu; have := hsp p; omega
          · have h2p := pair2 ((SubA2State.hA D).1 p a).1; have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c1 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
            have hdj_p : Disjoint (p.1 ∩ (W52c1 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right; rw [card_union_of_disjoint hdj_p] at hu; have := hsp p; omega
        · rintro ⟨a, b, c, d⟩; have := hsp p; by_cases h52 : (p.1 ∩ (Y52 D)).card = 1; exact Or.inl ⟨a, b, c, h52⟩; exact Or.inr ⟨a, b, c, by omega⟩
      omega
    · rw [if_neg h1, hw1_51 h1, sum_singleton]
      have hpy_8 : (sc D) 8 = (py1Of D) w1 := by
        change ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W51 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card = (py1Of D) w1
        rw [hw1_51 h1]; congr 1; ext p; simp only [mem_filter]
        refine ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, ?_, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, ?_, d⟩⟩
        · obtain ⟨u, hu⟩ := card_eq_one.mp c; have := mem_inter.mp (show u ∈ p.1 ∩ {w1} by rw [hu]; simp); exact (mem_singleton.mp this.2) ▸ this.1
        · rw [show p.1 ∩ {w1} = {w1} by ext z; simp only [mem_inter, mem_singleton]; exact ⟨fun h => h.2, fun e => ⟨e ▸ c, e⟩⟩, card_singleton]
      omega
  -- hS0, hS1, hSu
  have hS0 : 1 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1_0 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧
        r2_0 ≤ (V4Rec.w34u ((v4Of D) o)) ∧ d0v - r1_0 - r2_0 ≤ (V4Rec.yO ((v4Of D) o))).card := by
    have hm0 := (SubA2State.w012_hi_miss_O D) hw0_hi
    have hsub : (O_cols D).filter (fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) w0) ⊆ (O_cols D).filter (fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1_0 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧ r2_0 ≤ (V4Rec.w34u ((v4Of D) o)) ∧ d0v - r1_0 - r2_0 ≤ (V4Rec.yO ((v4Of D) o))) := fun o ho => by
      obtain ⟨hoO, hnot⟩ := mem_filter.mp ho; have hs := (SubA2State.o_miss_stats D) hw0 hoO hnot
      exact mem_filter.mpr ⟨hoO, hs.1, hs.2.1, hs.2.2.1, hd0_sub ▸ hs.2.2.2.1⟩
    have := card_le_card hsub; rw [hm0] at this; split_ifs at this; exact (by omega : 1 ≤ 2).trans this; exact this
  have hS1 : 2 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1_1 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧
        r2_1 ≤ (V4Rec.w34u ((v4Of D) o)) ∧ d1v - r1_1 - r2_1 ≤ (V4Rec.yO ((v4Of D) o))).card := by
    have hm1 := (SubA2State.w012_hi_miss_O D) hw1_hi; rw [if_pos hw1_m2] at hm1
    have hsub : (O_cols D).filter (fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) w1) ⊆ (O_cols D).filter (fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1_1 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧ r2_1 ≤ (V4Rec.w34u ((v4Of D) o)) ∧ d1v - r1_1 - r2_1 ≤ (V4Rec.yO ((v4Of D) o))) := fun o ho => by
      obtain ⟨hoO, hnot⟩ := mem_filter.mp ho; have hs := (SubA2State.o_miss_stats D) hw1 hoO hnot
      exact mem_filter.mpr ⟨hoO, hs.1, hs.2.1, hs.2.2.1, hd1_sub ▸ hs.2.2.2.1⟩
    have := card_le_card hsub; rw [hm1] at this; exact this
  have hSu : mode = 1 → ∀ o ∈ (O_cols D),
      ((V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1_0 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧ r2_0 ≤ (V4Rec.w34u ((v4Of D) o)) ∧ d0v - r1_0 - r2_0 ≤ (V4Rec.yO ((v4Of D) o))) ∨
      ((V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1_1 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧ r2_1 ≤ (V4Rec.w34u ((v4Of D) o)) ∧ d1v - r1_1 - r2_1 ≤ (V4Rec.yO ((v4Of D) o))) := fun hm1 o ho => by
    obtain ⟨u0, hu0, u1, hu1, he01⟩ := hmode1 hm1
    have hu0_eq : u0 = w0 := mem_singleton.mp (hw0_eq ▸ hu0)
    have hc1_1 : (nw52c1 D) = 1 := by
      have hpos : 1 ≤ (nw52c1 D) := card_pos.mpr ⟨u1, hu1⟩
      have hle : (nw52c0 D) + (nw52c1 D) ≤ (SubA2State.nhw D) := by
        have hws := (SubA2State.wSplits_mem D); unfold wSplits at hws
        rcases List.mem_flatMap.mp hws with ⟨a, ha, h1⟩; rcases List.mem_flatMap.mp h1 with ⟨b, hb, h2⟩
        rcases List.mem_filterMap.mp h2 with ⟨c, hc, h3⟩; simp only [List.mem_range] at ha hb hc
        dsimp only at h3; split_ifs at h3; cases h3; omega
      omega
    have hu1_eq : u1 = w1 := mem_singleton.mp (hw1_c1 hc1_1 ▸ hu1)
    subst u0; subst u1
    have hmiss_all := ((SubA2State.n2_mode1_sound D) hnhw2 hw0c hc1_1 hu0 hu1 he01).2.2.2.1 o ho
    rcases hmiss_all with hnot0 | hnot1
    · left; have hs := (SubA2State.o_miss_stats D) hw0 ho hnot0; exact ⟨hs.1, hs.2.1, hs.2.2.1, hd0_sub ▸ hs.2.2.2.1⟩
    · right; have hs := (SubA2State.o_miss_stats D) hw1 ho hnot1; exact ⟨hs.1, hs.2.1, hs.2.2.1, hd1_sub ▸ hs.2.2.2.1⟩
  have hdet : ∀ u0 ∈ (W52c0 D), ∀ u1 ∈ (if (nw52c1 D) = 1 then (W52c1 D) else (W51 D)),
      r1_0 = (nb (EnoX D) u0 ∩ (W012 D)).card ∧ r1_1 = (nb (EnoX D) u1 ∩ (W012 D)).card ∧
      r2_0 = (nb (EnoX D) u0 ∩ (W34 D)).card ∧ r2_1 = (nb (EnoX D) u1 ∩ (W34 D)).card := fun u0 hu0 u1 hu1 => by
    have e0 : u0 = w0 := mem_singleton.mp (hw0_eq ▸ hu0)
    have e1 : u1 = w1 := by
      by_cases h1 : (nw52c1 D) = 1
      · rw [if_pos h1, hw1_c1 h1] at hu1; exact mem_singleton.mp hu1
      · rw [if_neg h1, hw1_51 h1] at hu1; exact mem_singleton.mp hu1
    subst e0; subst e1; exact ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨r1_0, r1_1, r2_0, r2_1, d0v, d1v, hmemR, hmemD, hsc19, hsc20, hC0, hC1, hD0_eq, hD1_eq, hS0, hS1, hSu, hdet⟩

/-- `nhw = 2` `n2MO1` + `n2MO1R` witness (`nm2 = 0` and `diff_o`). -/
private lemma n2_mo1_witness (hnhw2 : (SubA2State.nhw D) = 2) (hnm2 : (nm2 D) = 0) (mode : Nat)
    (hmode0 : mode = 0 → ∀ w1 ∈ (W012_hi D), ∀ w2 ∈ (W012_hi D), ({w1, w2} : B) ∉ remaining (SubA2State.M D) (SubA2State.A D))
    {w1 w2 : V} (hw1_hi : w1 ∈ (W012_hi D)) (hw2_hi : w2 ∈ (W012_hi D)) (hw12 : w1 ≠ w2)
    {o1 o2 : I} (ho1 : o1 ∈ (O_cols D)) (ho2 : o2 ∈ (O_cols D)) (ho12 : o1 ≠ o2)
    (hn1 : o1 ∉ used (SubA2State.c D) (SubA2State.A D) w1) (hn2 : o2 ∉ used (SubA2State.c D) (SubA2State.A D) w2) :
    ∃ mo1 ∈ ([0, 1, 2, 3, 4, 5, 6] : List Nat),
      1 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ (V4Rec.yO ((v4Of D) o)) = mo1).card ∧
      (∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w))) + (∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f))) ≤ (sc D) 19 + (sc D) 20 + mo1 * (SubA2State.nhw D) ∧
      ∃ r1_0 r1_1 r2_0 r2_1 : Nat,
        (r1_0, r1_1, r2_0, r2_1) ∈ n2MO1RSplits mode (((SubA2State.nhw D) - (nw52c1 D)) * min 2 (SubA2State.wA0 D) + (nw52c1 D) * 2) ∧
        (sc D) 19 = r1_0 + r1_1 ∧ (sc D) 20 = r2_0 + r2_1 ∧
        ((r2_0 = 2 ∨ r2_1 = 2) → ((F_cols D).filter fun f => (V3Rec.py1 ((v3Of D) f)) = 2 ∧ (V3Rec.b ((v3Of D) f)) < 2).card = 0) := by
  have hhi_eq : (W012_hi D) = {w1, w2} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w1 ∨ z = w2 by simpa using hz) with rfl | rfl; exact hw1_hi; exact hw2_hi)
    (by change (W012_hi D).card ≤ _; rw [card_pair hw12]; exact Nat.le_of_eq hnhw2)).symm
  have hw1 := (SubA2State.W012_hi_sub D) hw1_hi; have hw2 := (SubA2State.W012_hi_sub D) hw2_hi
  have hs1 := (SubA2State.o_miss_stats D) hw1 ho1 hn1; have hs2 := (SubA2State.o_miss_stats D) hw2 ho2 hn2
  let mo1 := max (V4Rec.yO ((v4Of D) o1)) (V4Rec.yO ((v4Of D) o2))
  have hmo_le6 : mo1 ≤ 6 := max_le ((SubA2State.o_counts_eq D) ho1).2.2.2.2.2.2 ((SubA2State.o_counts_eq D) ho2).2.2.2.2.2.2
  have hmo_mem : mo1 ∈ ([0, 1, 2, 3, 4, 5, 6] : List Nat) := by interval_cases mo1 <;> decide
  have hmo_ex : 1 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ (V4Rec.yO ((v4Of D) o)) = mo1).card := by
    by_cases h : (V4Rec.yO ((v4Of D) o2)) ≤ (V4Rec.yO ((v4Of D) o1))
    · exact card_pos.mpr ⟨o1, mem_filter.mpr ⟨ho1, hs1.1, by dsimp only [mo1]; omega⟩⟩
    · exact card_pos.mpr ⟨o2, mem_filter.mpr ⟨ho2, hs2.1, by dsimp only [mo1]; omega⟩⟩
  have hsc19_eq : (sc D) 19 = (nb (EnoX D) w1 ∩ (W012 D)).card + (nb (EnoX D) w2 ∩ (W012 D)).card := by
    change ∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card = _
    rw [hhi_eq, sum_pair hw12]; congr 1 <;> (congr 1; ext z; simp only [mem_inter, mem_nb, EnoX, mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨⟨a, fun hx => (show (SubA2State.x D) = _ ∨ (SubA2State.x D) = z by simpa using hx).elim (fun e => (SubA2State.x_not_W012 D) (e ▸ by assumption)) (fun e => (SubA2State.x_not_W012 D) (e ▸ b))⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩)
  have hsc20_eq : (sc D) 20 = (nb (EnoX D) w1 ∩ (W34 D)).card + (nb (EnoX D) w2 ∩ (W34 D)).card := by
    change ∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card = _
    rw [hhi_eq, sum_pair hw12]; congr 1 <;> (congr 1; ext z; simp only [mem_inter, mem_nb, EnoX, mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨⟨a, fun hx => (show (SubA2State.x D) = _ ∨ (SubA2State.x D) = z by simpa using hx).elim (fun e => (SubA2State.x_not_W012 D) (e ▸ by assumption)) (fun e => (SubA2State.x_not_W34 D) (e ▸ b))⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩)
  have hmo_ub : (∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w))) + (∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f))) ≤ (sc D) 19 + (sc D) 20 + mo1 * (SubA2State.nhw D) := by
    rw [← (SubA2State.sum_py1Of_W012_hi D), hhi_eq, sum_pair hw12, sum_pair hw12, hsc19_eq, hsc20_eq, hnhw2]
    have h1 := (SubA2State.w012_degNoX_split D) hw1
    have h2 := (SubA2State.w012_degNoX_split D) hw2
    dsimp only [mo1]; omega
  -- Order (w1, w2) -> (a, b) so (r1_a, r2_a) ≤_lex (r1_b, r2_b)
  let ra1 := (nb (EnoX D) w1 ∩ (W012 D)).card; let rb1 := (nb (EnoX D) w2 ∩ (W012 D)).card
  let ra2 := (nb (EnoX D) w1 ∩ (W34 D)).card; let rb2 := (nb (EnoX D) w2 ∩ (W34 D)).card
  have hswap : ∃ u0 u1 : V, u0 ∈ (W012_hi D) ∧ u1 ∈ (W012_hi D) ∧ u0 ≠ u1 ∧
      (nb (EnoX D) u0 ∩ (W012 D)).card ≤ (nb (EnoX D) u1 ∩ (W012 D)).card ∧
      ((nb (EnoX D) u0 ∩ (W012 D)).card = (nb (EnoX D) u1 ∩ (W012 D)).card → (nb (EnoX D) u0 ∩ (W34 D)).card ≤ (nb (EnoX D) u1 ∩ (W34 D)).card) := by
    by_cases h : ra1 < rb1 ∨ (ra1 = rb1 ∧ ra2 ≤ rb2)
    · exact ⟨w1, w2, hw1_hi, hw2_hi, hw12, by omega, fun e => by omega⟩
    · exact ⟨w2, w1, hw2_hi, hw1_hi, hw12.symm, by omega, fun e => by omega⟩
  obtain ⟨u0, u1, hu0_hi, hu1_hi, hu01, hle1, hle2⟩ := hswap
  have hu0 := (SubA2State.W012_hi_sub D) hu0_hi; have hu1 := (SubA2State.W012_hi_sub D) hu1_hi
  have hhi_u : (W012_hi D) = {u0, u1} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = u0 ∨ z = u1 by simpa using hz) with rfl | rfl; exact hu0_hi; exact hu1_hi)
    (by change (W012_hi D).card ≤ _; rw [card_pair hu01]; exact Nat.le_of_eq hnhw2)).symm
  let r1_0 := (nb (EnoX D) u0 ∩ (W012 D)).card; let r1_1 := (nb (EnoX D) u1 ∩ (W012 D)).card
  let r2_0 := (nb (EnoX D) u0 ∩ (W34 D)).card; let r2_1 := (nb (EnoX D) u1 ∩ (W34 D)).card
  have hsc19_u : (sc D) 19 = r1_0 + r1_1 := by
    change ∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card = _
    rw [hhi_u, sum_pair hu01]; congr 1 <;> (congr 1; ext z; simp only [mem_inter, mem_nb, EnoX, mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨⟨a, fun hx => (show (SubA2State.x D) = _ ∨ (SubA2State.x D) = z by simpa using hx).elim (fun e => (SubA2State.x_not_W012 D) (e ▸ by assumption)) (fun e => (SubA2State.x_not_W012 D) (e ▸ b))⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩)
  have hsc20_u : (sc D) 20 = r2_0 + r2_1 := by
    change ∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card = _
    rw [hhi_u, sum_pair hu01]; congr 1 <;> (congr 1; ext z; simp only [mem_inter, mem_nb, EnoX, mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨⟨a, fun hx => (show (SubA2State.x D) = _ ∨ (SubA2State.x D) = z by simpa using hx).elim (fun e => (SubA2State.x_not_W012 D) (e ▸ by assumption)) (fun e => (SubA2State.x_not_W34 D) (e ▸ b))⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩)
  have hr1_sum_cap : r1_0 + r1_1 ≤ ((SubA2State.nhw D) - (nw52c1 D)) * min 2 (SubA2State.wA0 D) + (nw52c1 D) * 2 := hsc19_u ▸ (SubA2State.uw_basic_sound D).1
  have hr1_max : r1_1 ≤ if mode == 0 then 1 else 2 := by
    by_cases hm0 : mode = 0
    · subst hm0; simp; have hno := hmode0 rfl
      have hsub : nb (EnoX D) u1 ∩ (W012 D) ⊆ (W012 D) \ {u0, u1} := fun z hz => mem_sdiff.mpr ⟨(mem_inter.mp hz).2, fun h =>
        (show z = u0 ∨ z = u1 by simpa using h).elim
          (fun e => hno u1 hu1_hi u0 hu0_hi (e ▸ (mem_filter.mp (mem_nb.mp (mem_inter.mp hz).1)).1))
          (fun e => mem_pair_ne (mem_sdiff.mp (mem_filter.mp (mem_nb.mp (mem_inter.mp hz).1)).1).1 e.symm)⟩
      have := card_le_card hsub; rw [card_sdiff_of_subset (by intro z hz; rcases (show z = u0 ∨ z = u1 by simpa using hz) with rfl | rfl; exact hu0; exact hu1), (SubA2State.card_W012 D), card_pair hu01] at this; exact this
    · simp [hm0]
      exact (card_le_card fun z hz => mem_erase.mpr ⟨fun e => mem_pair_ne (mem_sdiff.mp (mem_filter.mp (mem_nb.mp (mem_inter.mp hz).1)).1).1 e.symm, (mem_inter.mp hz).2⟩).trans (by rw [card_erase_of_mem hu1, (SubA2State.card_W012 D)])
  have hr2_0_le2 : r2_0 ≤ 2 := (card_le_card inter_subset_right).trans (Nat.le_of_eq (SubA2State.card_W34 D))
  have hr2_1_le2 : r2_1 ≤ 2 := (card_le_card inter_subset_right).trans (Nat.le_of_eq (SubA2State.card_W34 D))
  have hmemR : (r1_0, r1_1, r2_0, r2_1) ∈ n2MO1RSplits mode (((SubA2State.nhw D) - (nw52c1 D)) * min 2 (SubA2State.wA0 D) + (nw52c1 D) * 2) := by
    unfold n2MO1RSplits; simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
    refine ⟨r1_0, by omega, r1_1 - r1_0, by omega, r2_0, by interval_cases r2_0 <;> simp, r2_1, by interval_cases r2_1 <;> simp, ?_⟩
    have hnot : ¬(r1_0 = r1_0 + (r1_1 - r1_0) ∧ r2_1 < r2_0) := fun ⟨e, lt⟩ => by have := hle2 (by omega); omega
    have hcond : (r1_0 == r1_0 + (r1_1 - r1_0) && Nat.blt r2_1 r2_0) = false := by
      cases h : (r1_0 == r1_0 + (r1_1 - r1_0) && Nat.blt r2_1 r2_0); rfl
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h; exact (hnot h).elim
    rw [hcond]; simp; omega
  have hfb : (r2_0 = 2 ∨ r2_1 = 2) → ((F_cols D).filter fun f => (V3Rec.py1 ((v3Of D) f)) = 2 ∧ (V3Rec.b ((v3Of D) f)) < 2).card = 0 := fun hr2 => by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro f hf; obtain ⟨hfF, hpy2, hb2⟩ := mem_filter.mp hf
    have hW520 : ∀ u ∈ (W012_hi D), (V0Rec.r ((v0Of D) u)) = 5 := fun u hu => by
      rcases (SubA2State.w012_hi_part D) u ((SubA2State.W012_hi_sub D) hu) (mem_filter.mp hu).2 with ⟨a, _, _, _⟩ | ⟨_, b, _, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, _, d⟩
      · have : 0 < (nm2 D) := (by unfold nm2 nw51; exact Nat.add_pos_left (Nat.add_pos_left (card_pos.mpr ⟨u, mem_filter.mpr ⟨(SubA2State.W012_hi_sub D) hu, a⟩⟩) _) _); omega
      · exact ((SubA2State.w52c0_props D) (mem_filter.mpr ⟨(SubA2State.W012_hi_sub D) hu, b⟩)).1
      · have : 0 < (nm2 D) := (by unfold nm2 nw52c1; exact Nat.add_pos_right _ (card_pos.mpr ⟨u, mem_filter.mpr ⟨(SubA2State.W012_hi_sub D) hu, c⟩⟩)); omega
      · have : 0 < (nm2 D) := (by unfold nm2 nw6; exact Nat.add_pos_left (Nat.add_pos_right _ (card_pos.mpr ⟨u, mem_filter.mpr ⟨(SubA2State.W012_hi_sub D) hu, d⟩⟩)) _); omega
    -- Since (v3Of f).py1 = 2 and W012_hi = {u0, u1}, BOTH u0 and u1 have an F-pair in color f!
    let Sf := (SubA2State.A D).filter fun p => p.2 = f ∧ (p.1 ∩ (W012_hi D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1
    have hSf2 : Sf.card = 2 := by
      have hs := ((SubA2State.v3Of_spec D) hfF).2
      have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hfF).2
      have hPs : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter fun p => p.2 = f := by
        ext p; simp only [ApNoX, mem_filter]
        exact ⟨fun ⟨a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, a, hx, b⟩))⟩⟩
      have h1 : (((SubA2State.A D).filter fun p => p.2 = f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card = 2 := by
        rw [← hPs]; exact hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hpy2
      rw [← h1]; congr 1; ext p; simp only [Sf, mem_filter]
      refine ⟨fun ⟨hpA, hpf, hw1, hy1⟩ => ⟨⟨hpA, hpf⟩, ?_, hy1⟩, fun ⟨⟨hpA, hpf⟩, hw1, hy1⟩ => ⟨hpA, hpf, ?_, hy1⟩⟩
      · have h2p := pair2 ((SubA2State.hA D).1 p hpA).1; have hge1 : 1 ≤ (p.1 ∩ (W012 D)).card := (Nat.le_of_eq hw1.symm).trans (card_le_card (inter_subset_inter_left (SubA2State.W012_hi_sub D)))
        have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W012 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
        rw [card_union_of_disjoint ((SubA2State.disj_W012_Y D).mono inter_subset_right inter_subset_right)] at hu; omega
      · obtain ⟨w, hw⟩ := card_eq_one.mp hw1; obtain ⟨y, hy⟩ := card_eq_one.mp hy1
        have hwW : w ∈ (W012 D) := (mem_inter.mp (by rw [hw]; simp)).2; have hyY : y ∈ (Y D) := (mem_inter.mp (by rw [hy]; simp)).2
        have hne : w ≠ y := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) hwW (e ▸ hyY)
        have hpeq : p.1 = {w, y} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = y by simpa using hz) with rfl | rfl; exact (mem_inter.mp (by rw [hw]; simp)).1; exact (mem_inter.mp (by rw [hy]; simp)).1)
          (by rw [card_pair hne, pair2 ((SubA2State.hA D).1 p hpA).1])).symm
        have hwhi : w ∈ (W012_hi D) := mem_filter.mpr ⟨hwW, ((SubA2State.wy_f_pair_props D) hwW hyY hfF (hpf ▸ hpeq ▸ hpA)).1⟩
        rw [show p.1 ∩ (W012_hi D) = {w} by ext z; simp only [mem_inter, mem_singleton]; exact ⟨fun ⟨a, b⟩ => mem_singleton.mp (hw ▸ mem_inter.mpr ⟨a, (SubA2State.W012_hi_sub D) b⟩), fun e => ⟨e ▸ (hpeq ▸ by simp), e ▸ hwhi⟩⟩, card_singleton]
    have hboth : ∀ u ∈ (W012_hi D), ∃ y ∈ (Y D), (({u, y} : B), f) ∈ (SubA2State.A D) := fun u hu => by
      have hcnt : ∑ v ∈ (W012_hi D), (Sf.filter fun p => v ∈ p.1).card = 2 := by
        rw [dbl_count_mem Sf (W012_hi D) Prod.fst, ← hSf2, card_eq_sum_ones]
        exact sum_congr rfl fun p hp => (mem_filter.mp hp).2.2.1
      have hle1 : ∀ v ∈ (W012_hi D), (Sf.filter fun p => v ∈ p.1).card ≤ 1 := fun v _ => card_le_one.mpr fun p1 h1 p2 h2 => by
        by_contra hne; exact disjoint_left.mp (((SubA2State.hA D).2 p1 (mem_filter.mp (mem_filter.mp h1).1).1 p2 (mem_filter.mp (mem_filter.mp h2).1).1 hne).2
          ((mem_filter.mp (mem_filter.mp h1).1).2.1.trans (mem_filter.mp (mem_filter.mp h2).1).2.1.symm)) (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have hpos : 0 < (Sf.filter fun p => u ∈ p.1).card := by
        rw [hhi_u, sum_pair hu01] at hcnt
        have a := hle1 u0 hu0_hi; have b := hle1 u1 hu1_hi
        rw [hhi_u, mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> omega
      obtain ⟨p, hp⟩ := card_pos.mp hpos; obtain ⟨hpS, hup⟩ := mem_filter.mp hp; obtain ⟨hpA, hpf, _, hy1⟩ := mem_filter.mp hpS
      obtain ⟨y, hy⟩ := card_eq_one.mp hy1; have hyY : y ∈ (Y D) := (mem_inter.mp (by rw [hy]; simp)).2
      have huy : u ≠ y := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) ((SubA2State.W012_hi_sub D) hu) (e ▸ hyY)
      have hpeq : p.1 = {u, y} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = u ∨ z = y by simpa using hz) with rfl | rfl; exact hup; exact (mem_inter.mp (by rw [hy]; simp)).1)
        (by rw [card_pair huy, pair2 ((SubA2State.hA D).1 p hpA).1])).symm
      exact ⟨y, hyY, hpf ▸ hpeq ▸ hpA⟩
    rcases hr2 with h20 | h21
    · obtain ⟨y, hy, hp⟩ := hboth u0 hu0_hi; have := (SubA2State.fb2_of_r2_eq_2 D) hu0 hy hfF (hW520 u0 hu0_hi) h20 hp; omega
    · obtain ⟨y, hy, hp⟩ := hboth u1 hu1_hi; have := (SubA2State.fb2_of_r2_eq_2 D) hu1 hy hfF (hW520 u1 hu1_hi) h21 hp; omega
  exact ⟨mo1, hmo_mem, hmo_ex, hmo_ub, r1_0, r1_1, r2_0, r2_1, hmemR, hsc19_u, hsc20_u, hfb⟩

/- ### 4. Branch `nhw = 3`: `n3E1` / `n3Hall` (`nw52c0 = 2 ∧ nw52c1 = 1`) -/

private lemma n3_hall_witness (hnhw3 : (SubA2State.nhw D) = 3) (hw0c : (nw52c0 D) = 2) (hw1c : (nw52c1 D) = 1) :
    (sc D) 0 ≤ 1 ∨
    ((sc D) 0 = 2 ∧ ∃ d0sum r2v dYv : Nat,
      (d0sum, r2v, dYv) ∈ n3HallSplits ∧
      (∑ w ∈ (W52c0 D), (V0Rec.r ((v0Of D) w))) + (sc D) 9 + (sc D) 10 = d0sum ∧
      (∑ w ∈ (W52c1 D), (V0Rec.r ((v0Of D) w))) + (sc D) 11 + (sc D) 12 = 2 + r2v + dYv ∧
      (sc D) 20 + (sc D) 18 ≤ 4 + r2v ∧
      1 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) = 0 ∧ (d0sum + 1) / 2 ≤ (V4Rec.covO ((v4Of D) o))).card ∧
      2 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ 2 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧
            r2v ≤ (V4Rec.w34u ((v4Of D) o)) ∧ dYv ≤ (V4Rec.yO ((v4Of D) o))).card) := by
  by_cases hle1 : (sc D) 0 ≤ 1
  · exact Or.inl hle1
  · right
    obtain ⟨wA, wB, hwAB, hw0_eq⟩ := card_eq_two.mp hw0c
    obtain ⟨wC, hw1_eq⟩ := card_eq_one.mp hw1c
    have hwA_520 : wA ∈ (W52c0 D) := by rw [hw0_eq]; simp
    have hwB_520 : wB ∈ (W52c0 D) := by rw [hw0_eq]; simp
    have hwC_521 : wC ∈ (W52c1 D) := by rw [hw1_eq]; simp
    have hwA : wA ∈ (W012 D) := (mem_filter.mp hwA_520).1
    have hwB : wB ∈ (W012 D) := (mem_filter.mp hwB_520).1
    have hwC : wC ∈ (W012 D) := (mem_filter.mp hwC_521).1
    have hwAC : wA ≠ wC := fun e => by have := ((SubA2State.w52c0_props D) hwA_520).2.2; have := ((SubA2State.w52c1_props D) hwC_521).2.2; subst e; omega
    have hwBC : wB ≠ wC := fun e => by have := ((SubA2State.w52c0_props D) hwB_520).2.2; have := ((SubA2State.w52c1_props D) hwC_521).2.2; subst e; omega
    have hW012_eq : (W012 D) = {wA, wB, wC} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = wA ∨ z = wB ∨ z = wC by simpa using hz) with rfl | rfl | rfl; exact hwA; exact hwB; exact hwC)
      (by simp [hwAB, hwAC, hwBC, (SubA2State.card_W012 D)])).symm
    have hhi_eq : (W012_hi D) = (W012 D) := eq_of_subset_of_card_le (SubA2State.W012_hi_sub D) (by change (W012 D).card ≤ (W012_hi D).card; rw [(SubA2State.card_W012 D)]; exact Nat.le_of_eq hnhw3.symm)
    have hc0_notA : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) wA := by have := ((SubA2State.w52c0_props D) hwA_520).2.2; unfold v0Of at this; by_contra c; simp [c] at this
    have hc0_notB : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) wB := by have := ((SubA2State.w52c0_props D) hwB_520).2.2; unfold v0Of at this; by_contra c; simp [c] at this
    have hnot_AB : ({wA, wB} : B) ∉ remaining (SubA2State.M D) (SubA2State.A D) := fun h =>
      (suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) h (SubA2State.c0 D)).elim hc0_notA hc0_notB
    have hsub_sc0 : (remaining (SubA2State.M D) (SubA2State.A D)).filter (fun e => (e ∩ (W012 D)).card = 2) ⊆ {{wA, wC}, {wB, wC}} := fun e he => by
      obtain ⟨heR, he2⟩ := mem_filter.mp he; have h2 := pair2 (mem_sdiff.mp heR).1
      have heW : e ⊆ {wA, wB, wC} := hW012_eq ▸ (subset_of_card_inter_eq (by rw [he2, h2]))
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp h2
      have hu : u = wA ∨ u = wB ∨ u = wC := by simpa using heW (by simp : u ∈ ({u, v} : B))
      have hv : v = wA ∨ v = wB ∨ v = wC := by simpa using heW (by simp : v ∈ ({u, v} : B))
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact (huv rfl).elim
      · exact (hnot_AB heR).elim
      · simp
      · exact (hnot_AB (Finset.pair_comm u v ▸ heR)).elim
      · exact (huv rfl).elim
      · simp
      · simp [Finset.pair_comm]
      · simp [Finset.pair_comm]
      · exact (huv rfl).elim
    have hne_pair : ({wA, wC} : B) ≠ ({wB, wC} : B) := fun e => by
      have : wA ∈ ({wB, wC} : B) := e ▸ by simp
      rcases (show wA = wB ∨ wA = wC by simpa using this) with h | h; exact hwAB h; exact hwAC h
    have hsc0_le2 : (sc D) 0 ≤ 2 := (card_le_card hsub_sc0).trans (by rw [card_pair hne_pair])
    have hsc0_eq2 : (sc D) 0 = 2 := by omega
    have hfilt_eq : (remaining (SubA2State.M D) (SubA2State.A D)).filter (fun e => (e ∩ (W012 D)).card = 2) = {{wA, wC}, {wB, wC}} :=
      eq_of_subset_of_card_le hsub_sc0 (by rw [card_pair hne_pair]; exact Nat.le_of_eq hsc0_eq2.symm)
    have heAC : ({wA, wC} : B) ∈ remaining (SubA2State.M D) (SubA2State.A D) := (mem_filter.mp (by rw [hfilt_eq]; simp)).1
    have heBC : ({wB, wC} : B) ∈ remaining (SubA2State.M D) (SubA2State.A D) := (mem_filter.mp (by rw [hfilt_eq]; simp)).1
    -- r1(wC) = 2!
    have hr1_C : (nb (EnoX D) wC ∩ (W012 D)).card = 2 := by
      have hsub : nb (EnoX D) wC ∩ (W012 D) = {wA, wB} := by
        ext z; simp only [mem_inter, mem_nb, EnoX, mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨⟨he, _⟩, hzW⟩; rw [hW012_eq] at hzW
          rcases (show z = wA ∨ z = wB ∨ z = wC by simpa using hzW) with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (mem_pair_ne (mem_sdiff.mp he).1 rfl).elim
        · rintro (rfl | rfl)
          · exact ⟨⟨Finset.pair_comm z wC ▸ heAC, fun hx => (show (SubA2State.x D) = wC ∨ (SubA2State.x D) = z by simpa using hx).elim (fun e => (SubA2State.x_not_W012 D) (e ▸ hwC)) (fun e => (SubA2State.x_not_W012 D) (e ▸ hwA))⟩, hwA⟩
          · exact ⟨⟨Finset.pair_comm z wC ▸ heBC, fun hx => (show (SubA2State.x D) = wC ∨ (SubA2State.x D) = z by simpa using hx).elim (fun e => (SubA2State.x_not_W012 D) (e ▸ hwC)) (fun e => (SubA2State.x_not_W012 D) (e ▸ hwB))⟩, hwB⟩
      rw [hsub, card_pair hwAB]
    let d0sum := ((V0Rec.r ((v0Of D) wA)) + (py1Of D) wA) + ((V0Rec.r ((v0Of D) wB)) + (py1Of D) wB)
    let r2v := (nb (EnoX D) wC ∩ (W34 D)).card
    let dYv := (nb (EnoX D) wC ∩ (Y D)).card + (py1Of D) wC
    have hspC := (SubA2State.w012_degNoX_split D) hwC; rw [hr1_C] at hspC
    have hrA5 := ((SubA2State.w52c0_props D) hwA_520).1; have hrB5 := ((SubA2State.w52c0_props D) hwB_520).1; have hrC5 := ((SubA2State.w52c1_props D) hwC_521).1
    have hpyA := ((SubA2State.py1Of_le D) hwA).1; have hpyB := ((SubA2State.py1Of_le D) hwB).1; have hpyC := ((SubA2State.py1Of_le D) hwC).2 hwC_521
    have hr2_le2 : r2v ≤ 2 := (card_le_card inter_subset_right).trans (Nat.le_of_eq (SubA2State.card_W34 D))
    have hwC_m2 : wC ∈ (Wm2 D) := mem_filter.mpr ⟨hwC, by unfold V0Rec.isM2; simp [(mem_filter.mp hwC_521).2]⟩
    have hdY_le6 : dYv ≤ 6 := by
      have hmC := (SubA2State.w012_hi_miss_O D) (hhi_eq.symm ▸ hwC); rw [if_pos hwC_m2] at hmC
      obtain ⟨o, ho⟩ := card_pos.mp (by omega : 0 < ((O_cols D).filter fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) wC).card)
      exact ((SubA2State.o_miss_stats D) hwC (mem_filter.mp ho).1 (mem_filter.mp ho).2).2.2.2.2.2
    have hmem_hall : (d0sum, r2v, dYv) ∈ n3HallSplits := by
      unfold n3HallSplits; simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
      refine ⟨d0sum, by have h10 : 10 ≤ d0sum := (by omega); have h16 : d0sum ≤ 16 := (by omega); interval_cases d0sum <;> simp,
        r2v, by interval_cases r2v <;> simp, dYv - (3 - r2v), by omega, ?_⟩
      have h7 : Nat.ble (2 + r2v + (3 - r2v + (dYv - (3 - r2v)))) 7 = true := by simp only [Nat.ble_eq]; omega
      simp [h7]; omega
    -- eD0s, eD1v
    have hpy_sum_U : ∀ U : B, U ⊆ (W012 D) →
        ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card = ∑ w ∈ U, (py1Of D) w := by
      intro U hU
      let S := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1
      calc S.card = ∑ p ∈ S, (p.1 ∩ U).card := by rw [card_eq_sum_ones]; exact sum_congr rfl fun p hp => (mem_filter.mp hp).2.2.1.symm
        _ = ∑ w ∈ U, (S.filter fun p => w ∈ p.1).card := (dbl_count_mem S U Prod.fst).symm
        _ = ∑ w ∈ U, (py1Of D) w := sum_congr rfl fun w hw => by
            unfold py1Of; congr 1; ext p; simp only [S, mem_filter]
            refine ⟨fun ⟨⟨a, b, _, d⟩, e⟩ => ⟨a, b, e, d⟩, fun ⟨a, b, e, d⟩ => ⟨⟨a, b, ?_, d⟩, e⟩⟩
            have h2p := pair2 ((SubA2State.hA D).1 p a).1; have hge1 : 1 ≤ (p.1 ∩ U).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨e, hw⟩⟩
            have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ U ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
            rw [card_union_of_disjoint (((SubA2State.disj_W012_Y D).mono_left hU).mono inter_subset_right inter_subset_right)] at hu; omega
    have hPY_sp : ∀ U : B, U ⊆ (W012 D) →
        ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1).card +
        ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1).card = ∑ w ∈ U, (py1Of D) w := by
      intro U hU
      rw [← hpy_sum_U U hU]
      have hsp : ∀ p : Entry, (p.1 ∩ (Y D)).card = (p.1 ∩ (Y52 D)).card + (p.1 ∩ ((Y D) \ (Y52 D))).card := fun p => by
        rw [← card_union_of_disjoint (by rw [disjoint_left]; intro z a b; exact (mem_sdiff.mp (mem_inter.mp b).2).2 (mem_inter.mp a).2)]
        congr 1; ext z; simp only [mem_inter, mem_union, mem_sdiff]; have hsub : (Y52 D) ⊆ (Y D) := filter_subset _ _
        exact ⟨fun ⟨a, b⟩ => if h : z ∈ (Y52 D) then Or.inl ⟨a, h⟩ else Or.inr ⟨a, b, h⟩, fun h => h.elim (fun ⟨a, b⟩ => ⟨a, hsub b⟩) (fun ⟨a, b, _⟩ => ⟨a, b⟩)⟩
      have hd : Disjoint ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1)
          ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1) := by
        rw [disjoint_left]; intro p a b; have h2p := pair2 ((SubA2State.hA D).1 p (mem_filter.mp a).1).1
        have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ U ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
        rw [card_union_of_disjoint (((SubA2State.disj_W012_Y D).mono_left hU).mono inter_subset_right inter_subset_right), hsp p] at hu
        have := (mem_filter.mp a).2.2.1; have := (mem_filter.mp a).2.2.2; have := (mem_filter.mp b).2.2.2; omega
      rw [← card_union_of_disjoint hd]; congr 1; ext p; simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) <;> refine ⟨a, b, c, ?_⟩
        · have h2p := pair2 ((SubA2State.hA D).1 p a).1; have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ U ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
          rw [card_union_of_disjoint (((SubA2State.disj_W012_Y D).mono_left hU).mono inter_subset_right inter_subset_right)] at hu; have := hsp p; omega
        · have h2p := pair2 ((SubA2State.hA D).1 p a).1; have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ U ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
          rw [card_union_of_disjoint (((SubA2State.disj_W012_Y D).mono_left hU).mono inter_subset_right inter_subset_right)] at hu; have := hsp p; omega
      · rintro ⟨a, b, c, d⟩; have := hsp p; by_cases h52 : (p.1 ∩ (Y52 D)).card = 1; exact Or.inl ⟨a, b, c, h52⟩; exact Or.inr ⟨a, b, c, by omega⟩
    have hD0s : (∑ w ∈ (W52c0 D), (V0Rec.r ((v0Of D) w))) + (sc D) 9 + (sc D) 10 = d0sum := by
      have h1 := hPY_sp (W52c0 D) (filter_subset _ _)
      change (sc D) 9 + (sc D) 10 = _ at h1; rw [hw0_eq, sum_pair hwAB] at h1 ⊢; omega
    have hD1v : (∑ w ∈ (W52c1 D), (V0Rec.r ((v0Of D) w))) + (sc D) 11 + (sc D) 12 = 2 + r2v + dYv := by
      have h1 := hPY_sp (W52c1 D) (filter_subset _ _)
      change (sc D) 11 + (sc D) 12 = _ at h1; rw [hw1_eq, sum_singleton] at h1 ⊢; omega
    -- tW0b: sc 20 + sc 18 ≤ 4 + r2v
    have hW0b : (sc D) 20 + (sc D) 18 ≤ 4 + r2v := by
      have hsc20_sp : (sc D) 20 = (nb (EnoX D) wA ∩ (W34 D)).card + (nb (EnoX D) wB ∩ (W34 D)).card + r2v := by
        change ∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card = _
        rw [hhi_eq, hW012_eq, sum_insert (by simp [hwAB, hwAC]), sum_pair hwBC]
        have hfix : ∀ w ∈ (W012 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card = (nb (EnoX D) w ∩ (W34 D)).card := fun w hw => by
          congr 1; ext z; simp only [mem_inter, mem_nb, EnoX, mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨⟨a, fun hx => (show (SubA2State.x D) = w ∨ (SubA2State.x D) = z by simpa using hx).elim (fun e => (SubA2State.x_not_W012 D) (e ▸ hw)) (fun e => (SubA2State.x_not_W34 D) (e ▸ b))⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩
        rw [hfix wA hwA, hfix wB hwB, hfix wC hwC]; omega
      have hsc18_sp : (sc D) 18 =
          (∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, if wA ∈ T.1 then (T.1 ∩ (W34 D)).card else 0) +
          (∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, if wB ∈ T.1 then (T.1 ∩ (W34 D)).card else 0) := by
        rw [← sum_add_distrib]; change ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card = _
        refine sum_congr rfl fun o ho => ?_; rw [← sum_add_distrib]; refine sum_congr rfl fun T hT => ?_
        have hnotC : wC ∉ T.1 := (SubA2State.wm2_no_O_blk D) hwC_m2 ho hT
        have hc : (T.1 ∩ (W012_hi D)).card = (if wA ∈ T.1 then 1 else 0) + (if wB ∈ T.1 then 1 else 0) := by
          have h1 : ∑ z ∈ ({wA, wB, wC} : B), (if z ∈ T.1 then 1 else 0) = (if wA ∈ T.1 then 1 else 0) + (if wB ∈ T.1 then 1 else 0) := by
            rw [sum_insert (by simp [hwAB, hwAC]), sum_pair hwBC, if_neg hnotC, add_zero]
          rw [hhi_eq, hW012_eq, card_eq_sum_ones, ← h1, ← sum_filter]
          exact sum_congr (by ext z; simp only [mem_inter, mem_filter, and_comm]) fun _ _ => rfl
        rw [hc]; split_ifs <;> ring
      have hA2 := (SubA2State.w012_r2_add_cwCrt_le2 D) hwA (O_cols D) (SubA2State.c0_not_O D)
      have hB2 := (SubA2State.w012_r2_add_cwCrt_le2 D) hwB (O_cols D) (SubA2State.c0_not_O D)
      omega
    -- tS1: wC misses 2 O-colors -> both satisfy o_miss_stats with r1 = 2, r2 = r2v, dY = dYv!
    have hS1 : 2 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ 2 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧
          r2v ≤ (V4Rec.w34u ((v4Of D) o)) ∧ dYv ≤ (V4Rec.yO ((v4Of D) o))).card := by
      have hmC := (SubA2State.w012_hi_miss_O D) (hhi_eq.symm ▸ hwC); rw [if_pos hwC_m2] at hmC
      have hsub : (O_cols D).filter (fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) wC) ⊆ (O_cols D).filter (fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ 2 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧ r2v ≤ (V4Rec.w34u ((v4Of D) o)) ∧ dYv ≤ (V4Rec.yO ((v4Of D) o))) := fun o ho => by
        obtain ⟨hoO, hnot⟩ := mem_filter.mp ho; have hs := (SubA2State.o_miss_stats D) hwC hoO hnot
        exact mem_filter.mpr ⟨hoO, hs.1, hr1_C ▸ hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
      have := card_le_card hsub; rw [hmC] at this; exact this
    -- tS0: wC uses ONLY 1 O-color oC; since {wA, wC}, {wB, wC} ∈ remaining M A, BOTH wA and wB MUST miss oC!
    have hS0 : 1 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) = 0 ∧ (d0sum + 1) / 2 ≤ (V4Rec.covO ((v4Of D) o))).card := by
      obtain ⟨oC, hoC, _, hOeq⟩ := (SubA2State.wm2_used_O_eq D) hwC_m2
      have hnotA : oC ∉ used (SubA2State.c D) (SubA2State.A D) wA := by
        have hmA := (SubA2State.w012_hi_miss_O D) (hhi_eq.symm ▸ hwA)
        have hnmA : wA ∉ (Wm2 D) := fun h => by
          have := (mem_filter.mp h).2; have h0 := (mem_filter.mp hwA_520).2
          have hwA_hi : wA ∈ (W012_hi D) := hhi_eq.symm ▸ hwA
          have hp := (SubA2State.w012_hi_part D) wA hwA (mem_filter.mp hwA_hi).2
          unfold V0Rec.isM2 at this; simp only [Bool.or_eq_true] at this
          rcases hp with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> simp_all
        rw [if_neg hnmA] at hmA
        obtain ⟨oA, hoA_f⟩ := card_pos.mp (by omega : 0 < ((O_cols D).filter fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) wA).card)
        obtain ⟨hoA, hnoA⟩ := mem_filter.mp hoA_f
        have hoA_inC : oA ∈ used (SubA2State.c D) (SubA2State.A D) wC := (suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) heAC oA).resolve_left hnoA
        have heq : oA = oC := mem_singleton.mp (hOeq ▸ mem_inter.mpr ⟨hoA_inC, hoA⟩)
        exact heq ▸ hnoA
      have hnotB : oC ∉ used (SubA2State.c D) (SubA2State.A D) wB := by
        have hmB := (SubA2State.w012_hi_miss_O D) (hhi_eq.symm ▸ hwB)
        have hnmB : wB ∉ (Wm2 D) := fun h => by
          have := (mem_filter.mp h).2; have h0 := (mem_filter.mp hwB_520).2
          have hwB_hi : wB ∈ (W012_hi D) := hhi_eq.symm ▸ hwB
          have hp := (SubA2State.w012_hi_part D) wB hwB (mem_filter.mp hwB_hi).2
          unfold V0Rec.isM2 at this; simp only [Bool.or_eq_true] at this
          rcases hp with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> simp_all
        rw [if_neg hnmB] at hmB
        obtain ⟨oB, hoB_f⟩ := card_pos.mp (by omega : 0 < ((O_cols D).filter fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) wB).card)
        obtain ⟨hoB, hnoB⟩ := mem_filter.mp hoB_f
        have hoB_inC : oB ∈ used (SubA2State.c D) (SubA2State.A D) wC := (suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) heBC oB).resolve_left hnoB
        have heq : oB = oC := mem_singleton.mp (hOeq ▸ mem_inter.mpr ⟨hoB_inC, hoB⟩)
        exact heq ▸ hnoB
      have hcovA := ((SubA2State.o_miss_stats D) hwA hoC hnotA).2.2.2.2.1
      have hcovB := ((SubA2State.o_miss_stats D) hwB hoC hnotB).2.2.2.2.1
      have hw012u_0 : (V4Rec.w012u ((v4Of D) oC)) = 0 := by
        have hcnt := ((SubA2State.o_counts_eq D) hoC).1
        have hsub : (W012 D).filter (fun u => oC ∈ used (SubA2State.c D) (SubA2State.A D) u) ⊆ {wC} := fun u hu => by
          have huW := (mem_filter.mp hu).1; rw [hW012_eq] at huW
          rcases (show u = wA ∨ u = wB ∨ u = wC by simpa using huW) with rfl | rfl | rfl
          · exact (hnotA (mem_filter.mp hu).2).elim
          · exact (hnotB (mem_filter.mp hu).2).elim
          · simp
        have := card_le_card hsub; rw [card_singleton] at this; omega
      exact card_pos.mpr ⟨oC, mem_filter.mpr ⟨hoC, hw012u_0, by omega⟩⟩
    exact ⟨hsc0_eq2, d0sum, r2v, dYv, hmem_hall, hD0s, hD1v, hW0b, hS0, hS1⟩

end SubA2State

end SubA2Setup

/- === SubA2Dispatch === -/

/- Final dispatch (`ctxValid`, `row_sound`, `checkTree_sound`, `checkBucket_sound`)
    for SubA2 c0=1. -/



namespace SubA2Setup

open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 SubA2Farkas

namespace SubA2State

variable (D : SubA2State)

/- ### 1. Monotonicity & `ctxValid` -/

private lemma pyw_mono {a b : Nat} (hab : a ≤ b) (x : V0Rec) : (V0Rec.pyw a x) ≤ (V0Rec.pyw b x) := by
  unfold V0Rec.pyw; split_ifs <;> omega

private lemma pyy55cap_mono {a b : Nat} (hab : a ≤ b) (x : V2Rec) : (V2Rec.pyy55cap a x) ≤ (V2Rec.pyy55cap b x) := by
  unfold V2Rec.pyy55cap; split_ifs <;> omega

private def brN1R (r1v r2v : Nat) : Prop :=
  (SubA2State.nhw D) = 1 ∧ (sc D) 19 = r1v ∧ (sc D) 20 = r2v ∧
  ((nw6 D) = 0 → r2v = 2 → ((F_cols D).filter fun f => (V3Rec.py1 ((v3Of D) f)) = 1 ∧ (V3Rec.b ((v3Of D) f)) < 2).card = 0)

private def brN2Mode (mode : Nat) : Prop :=
  (SubA2State.nhw D) = 2 ∧ (mode = 0 ∨ mode = 1) ∧
  (mode = 0 → ∀ w1 ∈ (W012_hi D), ∀ w2 ∈ (W012_hi D), ({w1, w2} : B) ∉ remaining (SubA2State.M D) (SubA2State.A D)) ∧
  (mode = 1 → (nw52c0 D) = 1 ∧ (nw52c1 D) = 1 ∧ ∃ w0 ∈ (W52c0 D), ∃ w1 ∈ (W52c1 D), ({w0, w1} : B) ∈ remaining (SubA2State.M D) (SubA2State.A D))

private def brN2SamePre (mode : Nat) : Prop :=
  (SubA2State.brN2Mode D) mode ∧ (nm2 D) = 0 ∧
  ∃ w1 ∈ (W52c0 D), ∃ w2 ∈ (W52c0 D), w1 ≠ w2 ∧ ∃ os ∈ (O_cols D),
    os ∉ used (SubA2State.c D) (SubA2State.A D) w1 ∧ os ∉ used (SubA2State.c D) (SubA2State.A D) w2 ∧
    1 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) = 0).card

private def brN2DiffPre (mode : Nat) : Prop :=
  (SubA2State.brN2Mode D) mode ∧
  ∃ w1 ∈ (W012_hi D), ∃ w2 ∈ (W012_hi D), w1 ≠ w2 ∧ ∃ o1 ∈ (O_cols D), ∃ o2 ∈ (O_cols D), o1 ≠ o2 ∧
    o1 ∉ used (SubA2State.c D) (SubA2State.A D) w1 ∧ o2 ∉ used (SubA2State.c D) (SubA2State.A D) w2 ∧
    2 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1).card ∧
    (∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w))) + (∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f))) ≤
      (sc D) 19 + (sc D) 20 + ∑ o ∈ (O_cols D), (if (V4Rec.w012u ((v4Of D) o)) ≤ 1 then (V4Rec.yO ((v4Of D) o)) else 0) ∧
    (∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w))) + (∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f))) ≤
      (sc D) 19 + ∑ o ∈ (O_cols D), (if (V4Rec.w012u ((v4Of D) o)) ≤ 1 then (V4Rec.w34u ((v4Of D) o)) + (V4Rec.yO ((v4Of D) o)) else 0)

private def brN2CO2 (mode co2 : Nat) : Prop :=
  (SubA2State.brN2DiffPre D) mode ∧ 1 ≤ (nm2 D) ∧
  ((O_cols D).filter fun o => co2 < (V4Rec.cMissPos ((v4Of D) o))).card ≤ 1 ∧
  ((O_cols D).filter fun o => (V4Rec.cMissPos ((v4Of D) o)) < co2).card ≤ 1 ∧
  (∑ w ∈ (Wm2 D), (V0Rec.r ((v0Of D) w))) + (sc D) 8 + (sc D) 11 + (sc D) 12 + (sc D) 13 ≤ co2 * (nm2 D)

private def brN2ConnR (mode co2 r1_0 r1_1 r2_0 r2_1 : Nat) : Prop :=
  (SubA2State.brN2CO2 D) mode co2 ∧ (nw52c0 D) = 1 ∧ ((nw52c1 D) = 1 ∨ (nw51 D) = 1) ∧
  (sc D) 19 = r1_0 + r1_1 ∧ (sc D) 20 = r2_0 + r2_1 ∧
  (sc D) 18 ≤ 2 - r2_0 ∧ (sc D) 17 + (sc D) 9 + (sc D) 10 ≤ 5 - r2_1 ∧
  (∀ u0 ∈ (W52c0 D), ∀ u1 ∈ (if (nw52c1 D) = 1 then (W52c1 D) else (W51 D)),
    r1_0 = (nb (EnoX D) u0 ∩ (W012 D)).card ∧ r1_1 = (nb (EnoX D) u1 ∩ (W012 D)).card ∧
    r2_0 = (nb (EnoX D) u0 ∩ (W34 D)).card ∧ r2_1 = (nb (EnoX D) u1 ∩ (W34 D)).card)

private def brN2MO1 (mode mo1 : Nat) : Prop :=
  (SubA2State.brN2DiffPre D) mode ∧ (nm2 D) = 0 ∧
  1 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ (V4Rec.yO ((v4Of D) o)) = mo1).card ∧
  (∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w))) + (∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f))) ≤ (sc D) 19 + (sc D) 20 + mo1 * (SubA2State.nhw D)

private def brN3CO2 (co2 : Nat) : Prop :=
  (SubA2State.nhw D) = 3 ∧ 1 ≤ (nm2 D) ∧
  ((O_cols D).filter fun o => co2 < (V4Rec.cMissPos ((v4Of D) o))).card ≤ 1 ∧
  ((O_cols D).filter fun o => (V4Rec.cMissPos ((v4Of D) o)) < co2).card ≤ 1 ∧
  (∑ w ∈ (Wm2 D), (V0Rec.r ((v0Of D) w))) + (sc D) 8 + (sc D) 11 + (sc D) 12 + (sc D) 13 ≤ co2 * (nm2 D)

private def brValid : Branch → Prop
  | Branch.none => True
  | Branch.n1R r1v r2v => (SubA2State.brN1R D) r1v r2v
  | Branch.n1D r1v r2v dYv =>
    (SubA2State.brN1R D) r1v r2v ∧
    (∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w))) + (∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f))) = r1v + r2v + dYv ∧
    (if (nm2 D) = 1 then 2 else 1) ≤
      ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1v ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧
        r2v ≤ (V4Rec.w34u ((v4Of D) o)) ∧ dYv ≤ (V4Rec.yO ((v4Of D) o))).card
  | Branch.n2Mode mode => (SubA2State.brN2Mode D) mode
  | Branch.n2SamePre mode => (SubA2State.brN2SamePre D) mode
  | Branch.n2SameBC mode bv cv =>
    (SubA2State.brN2SamePre D) mode ∧
    1 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) = 0 ∧ (V4Rec.w34u ((v4Of D) o)) = bv ∧ (V4Rec.yO ((v4Of D) o)) = cv).card ∧
    (sc D) 20 ≤ 2 * bv ∧
    (∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w))) + (∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f))) ≤ (sc D) 19 + (sc D) 20 + 2 * cv ∧
    (bv = 1 → (sc D) 20 ≤ 1 + ((W34 D).filter fun u => 2 ≤ (V1Rec.r ((v1Of D) u)) ∧ 2 ≤ (V1Rec.uO ((v1Of D) u))).card)
  | Branch.n2DiffPre mode => (SubA2State.brN2DiffPre D) mode
  | Branch.n2CO2 mode co2 => (SubA2State.brN2CO2 D) mode co2
  | Branch.n2ConnR mode co2 r1_0 r1_1 r2_0 r2_1 => (SubA2State.brN2ConnR D) mode co2 r1_0 r1_1 r2_0 r2_1
  | Branch.n2ConnD mode co2 r1_0 r1_1 r2_0 r2_1 d0v d1v =>
    (SubA2State.brN2ConnR D) mode co2 r1_0 r1_1 r2_0 r2_1 ∧
    (∑ w ∈ (W52c0 D), (V0Rec.r ((v0Of D) w))) + (sc D) 9 + (sc D) 10 = d0v ∧
    (if (nw52c1 D) = 1 then (∑ w ∈ (W52c1 D), (V0Rec.r ((v0Of D) w))) + (sc D) 11 + (sc D) 12
     else (∑ w ∈ (W51 D), (V0Rec.r ((v0Of D) w))) + (sc D) 8) = d1v ∧
    1 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1_0 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧
          r2_0 ≤ (V4Rec.w34u ((v4Of D) o)) ∧ d0v - r1_0 - r2_0 ≤ (V4Rec.yO ((v4Of D) o))).card ∧
    2 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1_1 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧
          r2_1 ≤ (V4Rec.w34u ((v4Of D) o)) ∧ d1v - r1_1 - r2_1 ≤ (V4Rec.yO ((v4Of D) o))).card ∧
    (mode = 1 → ∀ o ∈ (O_cols D),
      ((V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1_0 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧ r2_0 ≤ (V4Rec.w34u ((v4Of D) o)) ∧ d0v - r1_0 - r2_0 ≤ (V4Rec.yO ((v4Of D) o))) ∨
      ((V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1_1 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧ r2_1 ≤ (V4Rec.w34u ((v4Of D) o)) ∧ d1v - r1_1 - r2_1 ≤ (V4Rec.yO ((v4Of D) o))))
  | Branch.n2MO1 mode mo1 => (SubA2State.brN2MO1 D) mode mo1
  | Branch.n2MO1R mode mo1 r1_0 r1_1 r2_0 r2_1 =>
    (SubA2State.brN2MO1 D) mode mo1 ∧ (sc D) 19 = r1_0 + r1_1 ∧ (sc D) 20 = r2_0 + r2_1 ∧
    ((r2_0 = 2 ∨ r2_1 = 2) → ((F_cols D).filter fun f => (V3Rec.py1 ((v3Of D) f)) = 2 ∧ (V3Rec.b ((v3Of D) f)) < 2).card = 0)
  | Branch.n3CO2 co2 => (SubA2State.brN3CO2 D) co2
  | Branch.n3E1 co2 => (SubA2State.brN3CO2 D) co2 ∧ (nw52c0 D) = 2 ∧ (nw52c1 D) = 1 ∧ (sc D) 0 ≤ 1
  | Branch.n3Hall co2 d0sum r2v dYv =>
    (SubA2State.brN3CO2 D) co2 ∧ (nw52c0 D) = 2 ∧ (nw52c1 D) = 1 ∧ (sc D) 0 = 2 ∧
    (∑ w ∈ (W52c0 D), (V0Rec.r ((v0Of D) w))) + (sc D) 9 + (sc D) 10 = d0sum ∧
    (∑ w ∈ (W52c1 D), (V0Rec.r ((v0Of D) w))) + (sc D) 11 + (sc D) 12 = 2 + r2v + dYv ∧
    (sc D) 20 + (sc D) 18 ≤ 4 + r2v ∧
    1 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) = 0 ∧ (d0sum + 1) / 2 ≤ (V4Rec.covO ((v4Of D) o))).card ∧
    2 ≤ ((O_cols D).filter fun o => (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ 2 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧
          r2v ≤ (V4Rec.w34u ((v4Of D) o)) ∧ dYv ≤ (V4Rec.yO ((v4Of D) o))).card

private def ctxValid (ctx : Ctx) : Prop :=
  (Ctx.qM ctx) = (SubA2State.qM D) ∧ (Ctx.Lm ctx) = (SubA2State.Lm D) ∧ (Ctx.ny ctx) = (SubA2State.ny D) ∧ (Ctx.nhw ctx) = (SubA2State.nhw D) ∧
  ((Ctx.c0Fixed ctx) = true → (Ctx.wA0 ctx) = (SubA2State.wA0 D) ∧ (Ctx.yA0 ctx) = (SubA2State.yA0 D)) ∧
  ((Ctx.wFixed ctx) = true → (Ctx.c0Fixed ctx) = true ∧ (Ctx.nw52c0 ctx) = (nw52c0 D) ∧ (Ctx.nw52c1 ctx) = (nw52c1 D) ∧ (Ctx.nw51 ctx) = (nw51 D)) ∧
  ((Ctx.yFixed ctx) = true → (Ctx.wFixed ctx) = true ∧ (Ctx.n52c0 ctx) = (n52c0 D) ∧ (Ctx.n52c1 ctx) = (n52c1 D) ∧ (Ctx.n6 ctx) = (n6 D)) ∧
  ((Ctx.br ctx) ≠ Branch.none → (Ctx.yFixed ctx) = true) ∧
  (SubA2State.brValid D) (Ctx.br ctx)

private lemma ctx_Nc0_ge {ctx : Ctx} (h : (SubA2State.ctxValid D) ctx) : (SubA2State.Nc0 D) ≤ (Ctx.Nc0 ctx) := by
  unfold Ctx.Nc0; cases hc : (Ctx.c0Fixed ctx)
  · simp; unfold SubA2State.Nc0
    have hw : (SubA2State.wA0 D) ≤ 3 := (card_filter_le _ _).trans (Nat.le_of_eq (SubA2State.card_W012 D))
    have hy : (SubA2State.yA0 D) ≤ 6 := (card_filter_le _ _).trans (Nat.le_of_eq (SubA2State.card_Y D))
    omega
  · simp; obtain ⟨hw, hy⟩ := h.2.2.2.2.1 hc; unfold SubA2State.Nc0; omega

private lemma ctx_w_eqs {ctx : Ctx} (h : (SubA2State.ctxValid D) ctx) (hw : (Ctx.wFixed ctx) = true) :
    (Ctx.wA0 ctx) = (SubA2State.wA0 D) ∧ (Ctx.yA0 ctx) = (SubA2State.yA0 D) ∧ (Ctx.nw52c0 ctx) = (nw52c0 D) ∧ (Ctx.nw52c1 ctx) = (nw52c1 D) ∧
    (Ctx.nw51 ctx) = (nw51 D) ∧ (Ctx.nw6 ctx) = (nw6 D) ∧ (Ctx.nhi1 ctx) = (nhi1 D) ∧ (Ctx.nm2 ctx) = (nm2 D) := by
  obtain ⟨hc0, h0, h1, h51⟩ := h.2.2.2.2.2.1 hw
  obtain ⟨hwa, hya⟩ := h.2.2.2.2.1 hc0
  have hpart : (nw52c0 D) + (nw52c1 D) + (nw51 D) + (nw6 D) = (SubA2State.nhw D) := by
    have := (SubA2State.wSplits_mem D); unfold wSplits at this; simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at this
    -- Use direct disjoint partition of W012_hi!
    have hsum : (W012_hi D).card = (W51 D).card + (W52c0 D).card + (W52c1 D).card + (W6 D).card := by
      have h1 : ∀ w ∈ (W012_hi D), (1 : Nat) = (if (V0Rec.isW51 ((v0Of D) w)) then 1 else 0) + (if (V0Rec.isW52c0 ((v0Of D) w)) then 1 else 0) +
          (if (V0Rec.isW52c1 ((v0Of D) w)) then 1 else 0) + (if (V0Rec.isW6 ((v0Of D) w)) then 1 else 0) := fun w hw => by
        rcases (SubA2State.w012_hi_part D) w ((SubA2State.W012_hi_sub D) hw) (mem_filter.mp hw).2 with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> simp [a, b, c, d]
      rw [card_eq_sum_ones, sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_add_distrib]
      have hflt : ∀ (p : V0Rec → Bool), (∀ w ∈ (W012 D), p ((v0Of D) w) = true → (V0Rec.isHi ((v0Of D) w)) = true) →
          (∑ w ∈ (W012_hi D), if p ((v0Of D) w) = true then 1 else 0) = ((W012 D).filter fun w => p ((v0Of D) w) = true).card := fun p hp => by
        rw [← sum_filter, card_eq_sum_ones]; congr 1; ext w; simp only [W012_hi, mem_filter]
        exact ⟨fun ⟨⟨a, _⟩, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨⟨a, hp w a c⟩, c⟩⟩
      rw [hflt V0Rec.isW51 (fun w _ h => by unfold V0Rec.isW51 at h; simp at h; exact h.2),
          hflt V0Rec.isW52c0 (fun w _ h => by unfold V0Rec.isW52c0 at h; simp at h; exact h.1.2),
          hflt V0Rec.isW52c1 (fun w _ h => by unfold V0Rec.isW52c1 at h; simp at h; exact h.1.2),
          hflt V0Rec.isW6 (fun w _ h => by unfold V0Rec.isW6 at h; simp at h; exact h.2)]
      rfl
    change (W52c0 D).card + (W52c1 D).card + (W51 D).card + (W6 D).card = (W012_hi D).card; omega
  have hnw6 : (Ctx.nw6 ctx) = (nw6 D) := by unfold Ctx.nw6; rw [h.2.2.2.1, h0, h1, h51]; omega
  have hnhi1 : (Ctx.nhi1 ctx) = (nhi1 D) := by unfold Ctx.nhi1 nhi1; rw [h51, hnw6]
  have hnm2 : (Ctx.nm2 ctx) = (nm2 D) := by unfold Ctx.nm2 nm2; rw [h51, hnw6, h1]
  exact ⟨hwa, hya, h0, h1, h51, hnw6, hnhi1, hnm2⟩

/- ### 2. Row LHS evaluation helpers -/

private noncomputable def rowLhs (ctx : Ctx) (r : RowTag) : Int :=
  (∑ i : Fin 3, evalOrZero (eval0 ctx) r ((g0 D) i)) +
  (∑ i : Fin 2, evalOrZero (eval1 ctx) r ((g1 D) i)) +
  (∑ i : Fin 6, evalOrZero (eval2 ctx) r ((g2 D) i)) +
  (∑ i : Fin 3, evalOrZero (eval3 ctx) r ((g3 D) i)) +
  (∑ i : Fin 3, evalOrZero (eval4 ctx) r ((g4 D) i)) +
  (∑ i : Fin 1, evalOrZero eval5 r ((g5 D) i)) +
  (∑ s : Fin 21, ((sc D) s : Int) * evalOrZero (evalS ctx) r s)

private lemma rowLhs_eq (ctx : Ctx) (r : RowTag) :
    (SubA2State.rowLhs D) ctx r =
      (∑ w ∈ (W012 D), evalOrZero (eval0 ctx) r ((v0Of D) w)) +
      (∑ w ∈ (W34 D), evalOrZero (eval1 ctx) r ((v1Of D) w)) +
      (∑ y ∈ (Y D), evalOrZero (eval2 ctx) r ((v2Of D) y)) +
      (∑ f ∈ (F_cols D), evalOrZero (eval3 ctx) r ((v3Of D) f)) +
      (∑ o ∈ (O_cols D), evalOrZero (eval4 ctx) r ((v4Of D) o)) +
      evalOrZero eval5 r (v5Of D) +
      (∑ s : Fin 21, ((sc D) s : Int) * evalOrZero (evalS ctx) r s) := by
  unfold rowLhs
  rw [(SubA2State.sum_g0 D), (SubA2State.sum_g1 D), (SubA2State.sum_g2 D), (SubA2State.sum_g3 D), (SubA2State.sum_g4 D), (SubA2State.sum_g5 D)]

private lemma sum_fin21_sc (ctx : Ctx) (r : RowTag) :
    ∑ s : Fin 21, ((sc D) s : Int) * evalOrZero (evalS ctx) r s =
      ((sc D) 0 : Int) * evalOrZero (evalS ctx) r ⟨0, by decide⟩ +
      ((sc D) 1 : Int) * evalOrZero (evalS ctx) r ⟨1, by decide⟩ +
      ((sc D) 2 : Int) * evalOrZero (evalS ctx) r ⟨2, by decide⟩ +
      ((sc D) 3 : Int) * evalOrZero (evalS ctx) r ⟨3, by decide⟩ +
      ((sc D) 4 : Int) * evalOrZero (evalS ctx) r ⟨4, by decide⟩ +
      ((sc D) 5 : Int) * evalOrZero (evalS ctx) r ⟨5, by decide⟩ +
      ((sc D) 6 : Int) * evalOrZero (evalS ctx) r ⟨6, by decide⟩ +
      ((sc D) 7 : Int) * evalOrZero (evalS ctx) r ⟨7, by decide⟩ +
      ((sc D) 8 : Int) * evalOrZero (evalS ctx) r ⟨8, by decide⟩ +
      ((sc D) 9 : Int) * evalOrZero (evalS ctx) r ⟨9, by decide⟩ +
      ((sc D) 10 : Int) * evalOrZero (evalS ctx) r ⟨10, by decide⟩ +
      ((sc D) 11 : Int) * evalOrZero (evalS ctx) r ⟨11, by decide⟩ +
      ((sc D) 12 : Int) * evalOrZero (evalS ctx) r ⟨12, by decide⟩ +
      ((sc D) 13 : Int) * evalOrZero (evalS ctx) r ⟨13, by decide⟩ +
      ((sc D) 14 : Int) * evalOrZero (evalS ctx) r ⟨14, by decide⟩ +
      ((sc D) 15 : Int) * evalOrZero (evalS ctx) r ⟨15, by decide⟩ +
      ((sc D) 16 : Int) * evalOrZero (evalS ctx) r ⟨16, by decide⟩ +
      ((sc D) 17 : Int) * evalOrZero (evalS ctx) r ⟨17, by decide⟩ +
      ((sc D) 18 : Int) * evalOrZero (evalS ctx) r ⟨18, by decide⟩ +
      ((sc D) 19 : Int) * evalOrZero (evalS ctx) r ⟨19, by decide⟩ +
      ((sc D) 20 : Int) * evalOrZero (evalS ctx) r ⟨20, by decide⟩ := sum_fin21_expand _

private def rowValid (ctx : Ctx) (r : RowTag) : Prop :=
  if (RowTag.isUb r) then (SubA2State.rowLhs D) ctx r ≤ pnVal (evalRhs ctx r)
  else (SubA2State.rowLhs D) ctx r = pnVal (evalRhs ctx r)

private lemma eval_none_sum {n : Nat} {α : Type*} (g : Fin n → α) :
    ∑ i : Fin n, evalOrZero (fun _ : Unit => (none : Option (α → Nat × Nat))) () (g i) = 0 := by
  simp [evalOrZero]

private lemma sum_g0_pn (p q : V0Rec → Nat) :
    ∑ i : Fin 3, pnVal (p ((g0 D) i), q ((g0 D) i)) =
      ((∑ w ∈ (W012 D), p ((v0Of D) w) : Nat) : Int) - ((∑ w ∈ (W012 D), q ((v0Of D) w) : Nat) : Int) := by
  rw [(SubA2State.sum_g0 D) (fun x => pnVal (p x, q x))]; exact sum_pn_int (W012 D) _ _

private lemma sum_g1_pn (p q : V1Rec → Nat) :
    ∑ i : Fin 2, pnVal (p ((g1 D) i), q ((g1 D) i)) =
      ((∑ w ∈ (W34 D), p ((v1Of D) w) : Nat) : Int) - ((∑ w ∈ (W34 D), q ((v1Of D) w) : Nat) : Int) := by
  rw [(SubA2State.sum_g1 D) (fun x => pnVal (p x, q x))]; exact sum_pn_int (W34 D) _ _

private lemma sum_g2_pn (p q : V2Rec → Nat) :
    ∑ i : Fin 6, pnVal (p ((g2 D) i), q ((g2 D) i)) =
      ((∑ y ∈ (Y D), p ((v2Of D) y) : Nat) : Int) - ((∑ y ∈ (Y D), q ((v2Of D) y) : Nat) : Int) := by
  rw [(SubA2State.sum_g2 D) (fun x => pnVal (p x, q x))]; exact sum_pn_int (Y D) _ _

private lemma sum_g3_pn (p q : V3Rec → Nat) :
    ∑ i : Fin 3, pnVal (p ((g3 D) i), q ((g3 D) i)) =
      ((∑ f ∈ (F_cols D), p ((v3Of D) f) : Nat) : Int) - ((∑ f ∈ (F_cols D), q ((v3Of D) f) : Nat) : Int) := by
  rw [(SubA2State.sum_g3 D) (fun x => pnVal (p x, q x))]; exact sum_pn_int (F_cols D) _ _

private lemma sum_g4_pn (p q : V4Rec → Nat) :
    ∑ i : Fin 3, pnVal (p ((g4 D) i), q ((g4 D) i)) =
      ((∑ o ∈ (O_cols D), p ((v4Of D) o) : Nat) : Int) - ((∑ o ∈ (O_cols D), q ((v4Of D) o) : Nat) : Int) := by
  rw [(SubA2State.sum_g4 D) (fun x => pnVal (p x, q x))]; exact sum_pn_int (O_cols D) _ _

private lemma sum_g5_pn (p q : V5Rec → Nat) :
    ∑ i : Fin 1, pnVal (p ((g5 D) i), q ((g5 D) i)) =
      ((p (v5Of D) : Nat) : Int) - ((q (v5Of D) : Nat) : Int) := by
  rw [(SubA2State.sum_g5 D) (fun x => pnVal (p x, q x))]; rfl

/-- Helper to simplify `∑ w ∈ U, if p w then f w else 0` to `∑ w ∈ U.filter p, f w`. -/
private lemma sum_ite_zero_eq_filter {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] (f : α → Nat) :
    (∑ a ∈ s, if p a then f a else 0) = ∑ a ∈ s.filter p, f a := (sum_filter p f).symm

/-- Helper to simplify `∑ w ∈ U, if p w then 1 else 0` to `(U.filter p).card`. -/
private lemma sum_ite_one_eq_card {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ a ∈ s, if p a then 1 else 0) = (s.filter p).card := by
  rw [← sum_filter, card_eq_sum_ones]

/- ### 3. Modular `row_sound` sub-lemmas -/

/-- Helper to extract `brValid (.n2Mode 0)` / `(.n2Mode 1)` / `(.n2DiffPre _)` / `(.n3CO2 _)` from nested `Branch`. -/
private lemma brValid_n2Mode0 {br : Branch} (h : (SubA2State.brValid D) br)
    (hm : match br with
      | Branch.n2Mode 0 | Branch.n2SamePre 0 | Branch.n2SameBC 0 .. | Branch.n2DiffPre 0
      | Branch.n2CO2 0 .. | Branch.n2ConnR 0 .. | Branch.n2ConnD 0 .. | Branch.n2MO1 0 .. | Branch.n2MO1R 0 .. => true
      | _ => false) : (SubA2State.brValid D) (Branch.n2Mode 0) := by
  cases br with
  | n2Mode m => cases m with | zero => exact h | succ _ => cases hm
  | n2SamePre m => cases m with | zero => exact h.1 | succ _ => cases hm
  | n2SameBC m _ _ => cases m with | zero => exact h.1.1 | succ _ => cases hm
  | n2DiffPre m => cases m with | zero => exact h.1 | succ _ => cases hm
  | n2CO2 m _ => cases m with | zero => exact h.1.1 | succ _ => cases hm
  | n2ConnR m _ _ _ _ _ => cases m with | zero => exact h.1.1.1 | succ _ => cases hm
  | n2ConnD m _ _ _ _ _ _ _ => cases m with | zero => exact h.1.1.1.1 | succ _ => cases hm
  | n2MO1 m _ => cases m with | zero => exact h.1.1 | succ _ => cases hm
  | n2MO1R m _ _ _ _ _ => cases m with | zero => exact h.1.1.1 | succ _ => cases hm
  | _ => cases hm

private lemma brValid_n2Mode1 {br : Branch} (h : (SubA2State.brValid D) br)
    (hm : match br with
      | Branch.n2Mode 1 | Branch.n2SamePre 1 | Branch.n2SameBC 1 .. | Branch.n2DiffPre 1
      | Branch.n2CO2 1 .. | Branch.n2ConnR 1 .. | Branch.n2ConnD 1 .. | Branch.n2MO1 1 .. | Branch.n2MO1R 1 .. => true
      | _ => false) : (SubA2State.brValid D) (Branch.n2Mode 1) := by
  cases br with
  | n2Mode m => cases m with | zero => cases hm | succ k => cases k with | zero => exact h | succ _ => cases hm
  | n2SamePre m => cases m with | zero => cases hm | succ k => cases k with | zero => exact h.1 | succ _ => cases hm
  | n2SameBC m _ _ => cases m with | zero => cases hm | succ k => cases k with | zero => exact h.1.1 | succ _ => cases hm
  | n2DiffPre m => cases m with | zero => cases hm | succ k => cases k with | zero => exact h.1 | succ _ => cases hm
  | n2CO2 m _ => cases m with | zero => cases hm | succ k => cases k with | zero => exact h.1.1 | succ _ => cases hm
  | n2ConnR m _ _ _ _ _ => cases m with | zero => cases hm | succ k => cases k with | zero => exact h.1.1.1 | succ _ => cases hm
  | n2ConnD m _ _ _ _ _ _ _ => cases m with | zero => cases hm | succ k => cases k with | zero => exact h.1.1.1.1 | succ _ => cases hm
  | n2MO1 m _ => cases m with | zero => cases hm | succ k => cases k with | zero => exact h.1.1 | succ _ => cases hm
  | n2MO1R m _ _ _ _ _ => cases m with | zero => cases hm | succ k => cases k with | zero => exact h.1.1.1 | succ _ => cases hm
  | _ => cases hm

private lemma brValid_n2Diff {br : Branch} (h : (SubA2State.brValid D) br)
    (hm : match br with
      | Branch.n2DiffPre _ | Branch.n2CO2 .. | Branch.n2ConnR .. | Branch.n2ConnD .. | Branch.n2MO1 .. | Branch.n2MO1R .. => true
      | _ => false) : ∃ m, (SubA2State.brValid D) (Branch.n2DiffPre m) := by
  cases br with
  | n2DiffPre m => exact ⟨m, h⟩
  | n2CO2 m _ => exact ⟨m, h.1⟩
  | n2ConnR m _ _ _ _ _ => exact ⟨m, h.1.1⟩
  | n2ConnD m _ _ _ _ _ _ _ => exact ⟨m, h.1.1.1⟩
  | n2MO1 m _ => exact ⟨m, h.1⟩
  | n2MO1R m _ _ _ _ _ => exact ⟨m, h.1.1⟩
  | _ => cases hm

private lemma brValid_n2CO2 {br : Branch} (h : (SubA2State.brValid D) br) (co2 : Nat)
    (hm : match br with
      | Branch.n2CO2 _ c | Branch.n2ConnR _ c .. | Branch.n2ConnD _ c .. => c == co2
      | _ => false) : ∃ m, (SubA2State.brValid D) (Branch.n2CO2 m co2) := by
  cases br with
  | n2CO2 m c => dsimp only at hm; rw [beq_iff_eq] at hm; subst c; exact ⟨m, h⟩
  | n2ConnR m c _ _ _ _ => dsimp only at hm; rw [beq_iff_eq] at hm; subst c; exact ⟨m, h.1⟩
  | n2ConnD m c _ _ _ _ _ _ => dsimp only at hm; rw [beq_iff_eq] at hm; subst c; exact ⟨m, h.1.1⟩
  | _ => cases hm

private lemma brValid_n3CO2 {br : Branch} (h : (SubA2State.brValid D) br) (co2 : Nat)
    (hm : match br with
      | Branch.n3CO2 c | Branch.n3E1 c | Branch.n3Hall c .. => c == co2
      | _ => false) : (SubA2State.brValid D) (Branch.n3CO2 co2) := by
  cases br with
  | n3CO2 c => dsimp only at hm; rw [beq_iff_eq] at hm; subst c; exact h
  | n3E1 c => dsimp only at hm; rw [beq_iff_eq] at hm; subst c; exact h.1
  | n3Hall c _ _ _ => dsimp only at hm; rw [beq_iff_eq] at hm; subst c; exact h.1
  | _ => cases hm

/-- Group A: all 44 equality rows (`RowTag.isUb = false`). -/
private lemma row_sound_eq {ctx : Ctx} (hctx : (SubA2State.ctxValid D) ctx) (r : RowTag)
    (hall : tagAllowed ctx r = true) (heq : (RowTag.isUb r) = false) :
    (SubA2State.rowLhs D) ctx r = pnVal (evalRhs ctx r) := by
  have hbr := hctx.2.2.2.2.2.2.2.2
  cases r with
  | eC0 =>
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_zero, add_zero, zero_add, (SubA2State.card_W012 D), sum_const_zero, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; rfl
  | eC1 =>
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_zero, add_zero, zero_add, (SubA2State.card_W34 D), sum_const_zero, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; rfl
  | eC2 =>
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_zero, add_zero, zero_add, (SubA2State.card_Y D), sum_const_zero, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; rfl
  | eC3 =>
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_zero, add_zero, zero_add, (SubA2State.card_F D), sum_const_zero, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; rfl
  | eC4 =>
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_zero, add_zero, zero_add, (SubA2State.card_O D), sum_const_zero, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; rfl
  | eC5 =>
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_zero, add_zero, zero_add, sum_const_zero, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; rfl
  | eLm =>
    have h := (SubA2State.eq_lm_sound D)
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, hctx.2.1, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eNy =>
    have h : ∑ y ∈ (Y D), (if (V2Rec.isHi ((v2Of D) y)) then 1 else 0) = (SubA2State.ny D) := sum_ite_one_eq_card _ _
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, hctx.2.2.1, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eNhw =>
    have h : ∑ w ∈ (W012 D), (if (V0Rec.isHi ((v0Of D) w)) then 1 else 0) = (SubA2State.nhw D) := sum_ite_one_eq_card _ _
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, hctx.2.2.2.1, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eWa0 =>
    obtain ⟨hwa, _⟩ := hctx.2.2.2.2.1 hall
    have h : ∑ w ∈ (W012 D), (V0Rec.uc0 ((v0Of D) w)) = (SubA2State.wA0 D) := by
      unfold v0Of SubA2State.wA0; exact sum_ite_one_eq_card _ _
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, hwa, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eYa0 =>
    obtain ⟨_, hya⟩ := hctx.2.2.2.2.1 hall
    have h : ∑ y ∈ (Y D), (V2Rec.uc0 ((v2Of D) y)) = (SubA2State.yA0 D) := by
      unfold v2Of SubA2State.yA0; exact sum_ite_one_eq_card _ _
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, hya, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eWaU =>
    have h1 : ∑ w ∈ (W012 D), (V0Rec.uc0 ((v0Of D) w)) = (SubA2State.wA0 D) := by unfold v0Of SubA2State.wA0; exact sum_ite_one_eq_card _ _
    have h2 := (SubA2State.v5_wA_yA_eq D).1
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eYaU =>
    have h1 : ∑ y ∈ (Y D), (V2Rec.uc0 ((v2Of D) y)) = (SubA2State.yA0 D) := by unfold v2Of SubA2State.yA0; exact sum_ite_one_eq_card _ _
    have h2 := (SubA2State.v5_wA_yA_eq D).2
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eUf3 =>
    have h := (SubA2State.eq_uf34_sound D)
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eTd3 =>
    have h := (SubA2State.eq_td34_sound D)
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eTd0 =>
    have h := (SubA2State.eq_td012_sound D)
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eQ0 =>
    have h := (SubA2State.eq_q012_sound D)
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eQ3 =>
    have h := (SubA2State.eq_q34_sound D)
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eQs =>
    have h := (SubA2State.eq_qsum_sound D)
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, hctx.1, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eQm =>
    have h := (SubA2State.eq_qm_sound D)
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, hctx.1, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eUo3 =>
    have h := (SubA2State.eq_uo34_sound D)
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eUo0 =>
    have h := (SubA2State.eq_uo012_sound D)
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eTdY =>
    have h := (SubA2State.eq_tdy_sound D)
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eUoY =>
    have h := (SubA2State.eq_uoy_sound D)
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eAc =>
    have h := (SubA2State.eq_ac_sound D)
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eRed =>
    have h := (SubA2State.eq_red_sound D)
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eFy =>
    have h := (SubA2State.eq_fy_sound D)
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | ePy1 =>
    have h := (SubA2State.eq_py1_sound D)
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eTdH =>
    have h := (SubA2State.eq_tdhi_sound D)
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have h0 : ∑ w ∈ (W012 D), (if (V0Rec.isHi ((v0Of D) w)) then (0 : Nat) else 0) = 0 := by simp
    have h1 : ∑ w ∈ (W012 D), (if (V0Rec.isHi ((v0Of D) w)) then (V0Rec.td ((v0Of D) w)) else 0) = (sc D) 15 + (sc D) 16 := h.symm
    have hsplit : ∑ i : Fin 3, pnVal (if (V0Rec.isHi ((g0 D) i)) then (0, (V0Rec.td ((g0 D) i))) else (0, 0)) =
        -((∑ w ∈ (W012 D), if (V0Rec.isHi ((v0Of D) w)) then (V0Rec.td ((v0Of D) w)) else 0 : Nat) : Int) := by
      rw [(SubA2State.sum_g0 D) (fun x => pnVal (if (V0Rec.isHi x) then (0, (V0Rec.td x)) else (0, 0)))]; trans ∑ w ∈ (W012 D), -((if (V0Rec.isHi ((v0Of D) w)) then (V0Rec.td ((v0Of D) w)) else 0 : Nat) : Int)
      · refine sum_congr rfl fun w _ => ?_; split_ifs <;> simp [pnVal]
      · rw [sum_neg_distrib, Nat.cast_sum]
    omega
  | eW0 =>
    have hw := (SubA2State.ctx_w_eqs D) hctx hall
    have h : ∑ w ∈ (W012 D), (if (V0Rec.isW52c0 ((v0Of D) w)) then 1 else 0) = (nw52c0 D) := sum_ite_one_eq_card _ _
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eW1 =>
    have hw := (SubA2State.ctx_w_eqs D) hctx hall
    have h : ∑ w ∈ (W012 D), (if (V0Rec.isW52c1 ((v0Of D) w)) then 1 else 0) = (nw52c1 D) := sum_ite_one_eq_card _ _
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.2.1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eW51 =>
    have hw := (SubA2State.ctx_w_eqs D) hctx hall
    have h : ∑ w ∈ (W012 D), (if (V0Rec.isW51 ((v0Of D) w)) then 1 else 0) = (nw51 D) := sum_ite_one_eq_card _ _
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.2.2.1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eY0 =>
    obtain ⟨_, h0, _, _⟩ := hctx.2.2.2.2.2.2.1 hall
    have h : ∑ y ∈ (Y D), (if (V2Rec.isY52c0 ((v2Of D) y)) then 1 else 0) = (n52c0 D) := sum_ite_one_eq_card _ _
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, h0, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eY1 =>
    obtain ⟨_, _, h1, _⟩ := hctx.2.2.2.2.2.2.1 hall
    have h : ∑ y ∈ (Y D), (if (V2Rec.isY52c1 ((v2Of D) y)) then 1 else 0) = (n52c1 D) := sum_ite_one_eq_card _ _
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, h1, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eY6 =>
    obtain ⟨_, _, _, h6⟩ := hctx.2.2.2.2.2.2.1 hall
    have h : ∑ y ∈ (Y D), (if (V2Rec.isY6 ((v2Of D) y)) then 1 else 0) = (n6 D) := sum_ite_one_eq_card _ _
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, h6, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | eR1v =>
    dsimp only [tagAllowed] at hall; cases hbr_c : (Ctx.br ctx) <;> simp only [hbr_c] at hall hbr
    · cases hall
    · rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbr_c, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; have := hbr.2.1; omega
    · rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbr_c, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; have := hbr.1.2.1; omega
    all_goals cases hall
  | eR2v =>
    dsimp only [tagAllowed] at hall; cases hbr_c : (Ctx.br ctx) <;> simp only [hbr_c] at hall hbr
    · cases hall
    · rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbr_c, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; have := hbr.2.2.1; omega
    · rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbr_c, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; have := hbr.1.2.2.1; omega
    all_goals cases hall
  | eDyv =>
    dsimp only [tagAllowed] at hall; cases hbr_c : (Ctx.br ctx) <;> simp only [hbr_c] at hall hbr
    case n1D r1v r2v dYv =>
      have hdy := hbr.2.1
      rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]
      simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, hbr_c, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
      unfold W012_hi at hdy; rw [← sum_ite_zero_eq_filter] at hdy; omega
    all_goals cases hall
  | eR1s =>
    dsimp only [tagAllowed] at hall; cases hbr_c : (Ctx.br ctx) <;> simp only [hbr_c] at hall hbr
    case n2ConnR => rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbr_c, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; have := hbr.2.2.2.1; omega
    case n2ConnD => rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbr_c, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; have := hbr.1.2.2.2.1; omega
    case n2MO1R => rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbr_c, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; have := hbr.2.1; omega
    all_goals cases hall
  | eR2s =>
    dsimp only [tagAllowed] at hall; cases hbr_c : (Ctx.br ctx) <;> simp only [hbr_c] at hall hbr
    case n2ConnR => rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbr_c, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; have := hbr.2.2.2.2.1; omega
    case n2ConnD => rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbr_c, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; have := hbr.1.2.2.2.2.1; omega
    case n2MO1R => rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbr_c, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; have := hbr.2.2.1; omega
    all_goals cases hall
  | eD0 =>
    dsimp only [tagAllowed] at hall; cases hbr_c : (Ctx.br ctx) <;> simp only [hbr_c] at hall hbr
    case n2ConnD =>
      have hd0 := hbr.2.1
      have h0 : ∑ i : Fin 3, pnVal (if (V0Rec.isW52c0 ((g0 D) i)) then ((V0Rec.r ((g0 D) i)), 0) else (0, 0)) =
          ((∑ w ∈ (W52c0 D), (V0Rec.r ((v0Of D) w)) : Nat) : Int) := by
        rw [(SubA2State.sum_g0 D) (fun x => pnVal (if (V0Rec.isW52c0 x) then ((V0Rec.r x), 0) else (0, 0)))]; unfold W52c0; rw [← sum_ite_zero_eq_filter, Nat.cast_sum]
        exact sum_congr rfl fun w _ => by split_ifs <;> simp [pnVal]
      unfold rowLhs; rw [(SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbr_c, h0]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, pnVal, sum_const_zero, mul_zero, add_zero, zero_add]; omega
    all_goals cases hall
  | eD1 =>
    dsimp only [tagAllowed] at hall; cases hbr_c : (Ctx.br ctx) <;> simp only [hbr_c] at hall hbr
    case n2ConnD =>
      have hd1 := hbr.2.2.1
      have hw_eq : (Ctx.nw52c1 ctx) = (nw52c1 D) :=
        ((SubA2State.ctx_w_eqs D) hctx (hctx.2.2.2.2.2.2.1 (hctx.2.2.2.2.2.2.2.1 (by simp [hbr_c]))).1).2.2.2.1
      by_cases h1 : (nw52c1 D) = 1
      · have h0 : ∑ i : Fin 3, pnVal (if (V0Rec.isW52c1 ((g0 D) i)) then ((V0Rec.r ((g0 D) i)), 0) else (0, 0)) =
            ((∑ w ∈ (W52c1 D), (V0Rec.r ((v0Of D) w)) : Nat) : Int) := by
          rw [(SubA2State.sum_g0 D) (fun x => pnVal (if (V0Rec.isW52c1 x) then ((V0Rec.r x), 0) else (0, 0)))]; unfold W52c1; rw [← sum_ite_zero_eq_filter, Nat.cast_sum]; exact sum_congr rfl fun w _ => by split_ifs <;> simp [pnVal]
        rw [if_pos h1] at hd1
        unfold rowLhs; rw [(SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbr_c, hw_eq, h1, beq_self_eq_true, ↓reduceIte, h0]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, pnVal, sum_const_zero, mul_zero, add_zero, zero_add]; omega
      · have h0 : ∑ i : Fin 3, pnVal (if (V0Rec.isW51 ((g0 D) i)) then ((V0Rec.r ((g0 D) i)), 0) else (0, 0)) =
            ((∑ w ∈ (W51 D), (V0Rec.r ((v0Of D) w)) : Nat) : Int) := by
          rw [(SubA2State.sum_g0 D) (fun x => pnVal (if (V0Rec.isW51 x) then ((V0Rec.r x), 0) else (0, 0)))]; unfold W51; rw [← sum_ite_zero_eq_filter, Nat.cast_sum]; exact sum_congr rfl fun w _ => by split_ifs <;> simp [pnVal]
        rw [if_neg h1] at hd1
        have hb : ((nw52c1 D) == 1) = false := beq_false_of_ne h1
        unfold rowLhs; rw [(SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbr_c, hw_eq, hb, Bool.false_eq_true, ↓reduceIte, h0]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, pnVal, sum_const_zero, mul_zero, add_zero, zero_add]; omega
    all_goals cases hall
  | eE2 =>
    dsimp only [tagAllowed] at hall; cases hbr_c : (Ctx.br ctx) <;> simp only [hbr_c] at hall hbr
    case n3Hall =>
      have := hbr.2.2.2.1
      rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbr_c, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
    all_goals cases hall
  | eD0s =>
    dsimp only [tagAllowed] at hall; cases hbr_c : (Ctx.br ctx) <;> simp only [hbr_c] at hall hbr
    case n3Hall =>
      have hd0 := hbr.2.2.2.2.1
      have h0 : ∑ i : Fin 3, pnVal (if (V0Rec.isW52c0 ((g0 D) i)) then ((V0Rec.r ((g0 D) i)), 0) else (0, 0)) =
          ((∑ w ∈ (W52c0 D), (V0Rec.r ((v0Of D) w)) : Nat) : Int) := by
        rw [(SubA2State.sum_g0 D) (fun x => pnVal (if (V0Rec.isW52c0 x) then ((V0Rec.r x), 0) else (0, 0)))]; unfold W52c0; rw [← sum_ite_zero_eq_filter, Nat.cast_sum]; exact sum_congr rfl fun w _ => by split_ifs <;> simp [pnVal]
      unfold rowLhs; rw [(SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbr_c, h0]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, pnVal, sum_const_zero, mul_zero, add_zero, zero_add]; omega
    all_goals cases hall
  | eD1v =>
    dsimp only [tagAllowed] at hall; cases hbr_c : (Ctx.br ctx) <;> simp only [hbr_c] at hall hbr
    case n3Hall =>
      have hd1 := hbr.2.2.2.2.2.1
      have h0 : ∑ i : Fin 3, pnVal (if (V0Rec.isW52c1 ((g0 D) i)) then ((V0Rec.r ((g0 D) i)), 0) else (0, 0)) =
          ((∑ w ∈ (W52c1 D), (V0Rec.r ((v0Of D) w)) : Nat) : Int) := by
        rw [(SubA2State.sum_g0 D) (fun x => pnVal (if (V0Rec.isW52c1 x) then ((V0Rec.r x), 0) else (0, 0)))]; unfold W52c1; rw [← sum_ite_zero_eq_filter, Nat.cast_sum]; exact sum_congr rfl fun w _ => by split_ifs <;> simp [pnVal]
      unfold rowLhs; rw [(SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbr_c, h0]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, pnVal, sum_const_zero, mul_zero, add_zero, zero_add]; omega
    all_goals cases hall
  | _ => cases heq

/-- Helper for `∑ i, pnVal (if p (g i) then (0, f (g i)) else (0, 0))` and positive counterpart. -/
private lemma sum_g0_ite_pos (p : V0Rec → Bool) (f : V0Rec → Nat) :
    ∑ i : Fin 3, pnVal (if p ((g0 D) i) then (f ((g0 D) i), 0) else (0, 0)) =
      ((∑ w ∈ (W012 D), if p ((v0Of D) w) then f ((v0Of D) w) else 0 : Nat) : Int) := by
  rw [(SubA2State.sum_g0 D) (fun x => pnVal (if p x then (f x, 0) else (0, 0))), Nat.cast_sum]; exact sum_congr rfl fun w _ => by split_ifs <;> simp [pnVal]

private lemma sum_g0_ite_neg (p : V0Rec → Bool) (f : V0Rec → Nat) :
    ∑ i : Fin 3, pnVal (if p ((g0 D) i) then (0, f ((g0 D) i)) else (0, 0)) =
      -((∑ w ∈ (W012 D), if p ((v0Of D) w) then f ((v0Of D) w) else 0 : Nat) : Int) := by
  rw [(SubA2State.sum_g0 D) (fun x => pnVal (if p x then (0, f x) else (0, 0))), Nat.cast_sum, ← sum_neg_distrib]; exact sum_congr rfl fun w _ => by split_ifs <;> simp [pnVal]

private lemma sum_g1_ite_neg (p : V1Rec → Bool) (f : V1Rec → Nat) :
    ∑ i : Fin 2, pnVal (if p ((g1 D) i) then (0, f ((g1 D) i)) else (0, 0)) =
      -((∑ w ∈ (W34 D), if p ((v1Of D) w) then f ((v1Of D) w) else 0 : Nat) : Int) := by
  rw [(SubA2State.sum_g1 D) (fun x => pnVal (if p x then (0, f x) else (0, 0))), Nat.cast_sum, ← sum_neg_distrib]; exact sum_congr rfl fun w _ => by split_ifs <;> simp [pnVal]

private lemma sum_g2_ite_pos (p : V2Rec → Bool) (f : V2Rec → Nat) :
    ∑ i : Fin 6, pnVal (if p ((g2 D) i) then (f ((g2 D) i), 0) else (0, 0)) =
      ((∑ y ∈ (Y D), if p ((v2Of D) y) then f ((v2Of D) y) else 0 : Nat) : Int) := by
  rw [(SubA2State.sum_g2 D) (fun x => pnVal (if p x then (f x, 0) else (0, 0))), Nat.cast_sum]; exact sum_congr rfl fun y _ => by split_ifs <;> simp [pnVal]

private lemma sum_g2_ite_neg (p : V2Rec → Bool) (f : V2Rec → Nat) :
    ∑ i : Fin 6, pnVal (if p ((g2 D) i) then (0, f ((g2 D) i)) else (0, 0)) =
      -((∑ y ∈ (Y D), if p ((v2Of D) y) then f ((v2Of D) y) else 0 : Nat) : Int) := by
  rw [(SubA2State.sum_g2 D) (fun x => pnVal (if p x then (0, f x) else (0, 0))), Nat.cast_sum, ← sum_neg_distrib]; exact sum_congr rfl fun y _ => by split_ifs <;> simp [pnVal]

private lemma sum_g3_ite_pos (p : V3Rec → Bool) (f : V3Rec → Nat) :
    ∑ i : Fin 3, pnVal (if p ((g3 D) i) then (f ((g3 D) i), 0) else (0, 0)) =
      ((∑ x ∈ (F_cols D), if p ((v3Of D) x) then f ((v3Of D) x) else 0 : Nat) : Int) := by
  rw [(SubA2State.sum_g3 D) (fun x => pnVal (if p x then (f x, 0) else (0, 0))), Nat.cast_sum]; exact sum_congr rfl fun x _ => by split_ifs <;> simp [pnVal]

private lemma sum_g4_ite_pos (p : V4Rec → Bool) (f : V4Rec → Nat) :
    ∑ i : Fin 3, pnVal (if p ((g4 D) i) then (f ((g4 D) i), 0) else (0, 0)) =
      ((∑ x ∈ (O_cols D), if p ((v4Of D) x) then f ((v4Of D) x) else 0 : Nat) : Int) := by
  rw [(SubA2State.sum_g4 D) (fun x => pnVal (if p x then (f x, 0) else (0, 0))), Nat.cast_sum]; exact sum_congr rfl fun x _ => by split_ifs <;> simp [pnVal]

private lemma sum_g4_ite_neg (p : V4Rec → Bool) (f : V4Rec → Nat) :
    ∑ i : Fin 3, pnVal (if p ((g4 D) i) then (0, f ((g4 D) i)) else (0, 0)) =
      -((∑ x ∈ (O_cols D), if p ((v4Of D) x) then f ((v4Of D) x) else 0 : Nat) : Int) := by
  rw [(SubA2State.sum_g4 D) (fun x => pnVal (if p x then (0, f x) else (0, 0))), Nat.cast_sum, ← sum_neg_distrib]; exact sum_congr rfl fun x _ => by split_ifs <;> simp [pnVal]

/-- Group B1: base UBs from `Ub1` and `Ub2`. -/
private lemma row_sound_ub1 {ctx : Ctx} (hctx : (SubA2State.ctxValid D) ctx) (r : RowTag)
    (hall : tagAllowed ctx r = true)
    (hmem : r ∈ [RowTag.uC2q, RowTag.uLp1, RowTag.uLp2, RowTag.uLp3, RowTag.uLp4, RowTag.uLp6, RowTag.uK6, RowTag.uCy, RowTag.uTc, RowTag.uMpd, RowTag.uMru,
      RowTag.uY35, RowTag.uWpd, RowTag.uWtd, RowTag.uWuf, RowTag.uFo1, RowTag.uFo3, RowTag.uFo4, RowTag.uFo5, RowTag.uTf1, RowTag.uTf2, RowTag.uTf3, RowTag.uTf4,
      RowTag.uTo1, RowTag.uTo2, RowTag.uTo3, RowTag.uCf1, RowTag.uCf2, RowTag.uCo2, RowTag.uCo3, RowTag.uTfc, RowTag.uTfq, RowTag.uToq, RowTag.uCfC, RowTag.uTfn, RowTag.uWto,
      RowTag.uCrL, RowTag.uR31, RowTag.uR32, RowTag.uR33, RowTag.uR34, RowTag.uR35, RowTag.uR01, RowTag.uR02, RowTag.uR03, RowTag.uR04, RowTag.uWy1, RowTag.uWy2,
      RowTag.uCr1, RowTag.uCr2, RowTag.uCr3, RowTag.uCr4, RowTag.uCr5, RowTag.uE2, RowTag.uFlc, RowTag.uEn1, RowTag.uR05, RowTag.uFp0, RowTag.uEp, RowTag.uN1c]) :
    (SubA2State.rowLhs D) ctx r ≤ pnVal (evalRhs ctx r) := by
  have hq := hctx.1; have hL := hctx.2.1; have hny := hctx.2.2.1; have hnhw := hctx.2.2.2.1
  cases r with
  | uC2q => have h := (SubA2State.ub_c2qd_sound D); rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [hq, Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uLp1 => have h := (SubA2State.ub_lp1_sound D); rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uLp2 => have h := (SubA2State.ub_lp2_sound D); rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uLp3 => have h := (SubA2State.ub_lp3_sound D); rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uLp4 => have h := (SubA2State.ub_lp4_sound D); rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uLp6 => have h := (SubA2State.ub_rw_cr_sound D).2.2.2.2.2.2.2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uK6 => have h := (SubA2State.ub_k6_sound D); rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uCy => have h := (SubA2State.ub_cy_sound D); rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uTc => have h := (SubA2State.ub_tc_sound D); rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [hq, hL, Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uMpd =>
    have h := (SubA2State.ub_maxpd_maxru_sound D).1
    have hmpd : (Ctx.maxPd ctx) = 132 - 6 * max 9 ((SubA2State.Lm D) + max 1 (SubA2State.qM D) - (SubA2State.qM D)) - 6 * max 1 (SubA2State.qM D) := by unfold Ctx.maxPd Ctx.LL Ctx.qL; rw [hq, hL]
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hmpd, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    split_ifs with hb <;> [simp [Nat.ble_eq] at hb; simp [Nat.ble_eq] at hb] <;> omega
  | uMru =>
    have h := (SubA2State.ub_maxpd_maxru_sound D).2
    have hmru : (Ctx.maxRu ctx) = 132 - 3 * max 9 ((SubA2State.Lm D) + max 1 (SubA2State.qM D) - (SubA2State.qM D)) - 5 * max 1 (SubA2State.qM D) := by unfold Ctx.maxRu Ctx.LL Ctx.qL; rw [hq, hL]
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hmru, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    split_ifs with hb <;> [simp [Nat.ble_eq] at hb; simp [Nat.ble_eq] at hb] <;> omega
  | uY35 => have h := (SubA2State.ub_y35_sound D); rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uWpd => have h := (SubA2State.ub_w34_basic_sound D).2.2; rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uWtd => have h := (SubA2State.ub_w34_basic_sound D).1; rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uWuf => have h := (SubA2State.ub_w34_basic_sound D).2.1; rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uFo1 => have h := (SubA2State.ub_fo_sound D).1; rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uFo3 => have h := (SubA2State.ub_fo_sound D).2.1; rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uFo4 => have h := (SubA2State.ub_fo_sound D).2.2.1; rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uFo5 => have h := (SubA2State.ub_fo_sound D).2.2.2; rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uTf1 =>
    have h := (SubA2State.ub_td_hi_sound D).1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uTf2 => have h := (SubA2State.ub_td_hi_sound D).2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uTf3 => have h := (SubA2State.ub_td_hi_sound D).2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [hnhw, Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uTf4 =>
    have h := (SubA2State.ub_td_hi_sound D).2.2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have heq : (∑ w ∈ (W012 D), if (!((V0Rec.isHi ((v0Of D) w)))) = true then min 3 (V0Rec.td ((v0Of D) w)) else 0) =
        ∑ w ∈ (W012 D), if !(V0Rec.isHi ((v0Of D) w)) = true then min 3 (V0Rec.td ((v0Of D) w)) else 0 := sum_congr rfl fun w _ => by cases (V0Rec.isHi ((v0Of D) w)) <;> rfl
    omega
  | uTo1 =>
    have h := (SubA2State.ub_td_hi_sound D).2.2.2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uTo2 => have h := (SubA2State.ub_td_hi_sound D).2.2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uTo3 =>
    have h := (SubA2State.ub_td_hi_sound D).2.2.2.2.2.2; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have heq : (∑ w ∈ (W012 D), if (!((V0Rec.isHi ((v0Of D) w)))) = true then min (V0Rec.td ((v0Of D) w)) ((V0Rec.uO ((v0Of D) w)) - 1 - (V0Rec.uc0 ((v0Of D) w))) else 0) =
        ∑ w ∈ (W012 D), if !(V0Rec.isHi ((v0Of D) w)) = true then min (V0Rec.td ((v0Of D) w)) ((V0Rec.uO ((v0Of D) w)) - 1 - (V0Rec.uc0 ((v0Of D) w))) else 0 := sum_congr rfl fun w _ => by cases (V0Rec.isHi ((v0Of D) w)) <;> rfl
    omega
  | uCf1 => have h := (SubA2State.ub_cw_cap_sound D).1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uCf2 => have h := (SubA2State.ub_cw_cap_sound D).2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uCo2 => have h := (SubA2State.ub_cw_cap_sound D).2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uCo3 => have h := (SubA2State.ub_cw_cap_sound D).2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uTfc => have h := (SubA2State.ub_cw_cap_sound D).2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hnhw, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uTfq =>
    have h := (SubA2State.ub_cw_cap_sound D).2.2.2.2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hnhw, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uToq =>
    have h := (SubA2State.ub_cw_cap_sound D).2.2.2.2.2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uCfC => have h := (SubA2State.ub_cw_cap_sound D).2.2.2.2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hnhw, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uTfn => have h := (SubA2State.ub_cw_cap_sound D).2.2.2.2.2.2.2.2; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hnhw, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uWto =>
    have h := (SubA2State.ub_w34_tdo_sound D)
    dsimp only at h
    have h1 : ∑ w ∈ (W34 D), evalOrZero (eval1 ctx) RowTag.uWto ((v1Of D) w) =
        -(∑ w ∈ (W34 D),
          if (V1Rec.td ((v1Of D) w)) - 1 - (V1Rec.uF ((v1Of D) w)) ≤ (SubA2State.nhw D) then
            ((min (min (SubA2State.nhw D) (V1Rec.r ((v1Of D) w))) ((SubA2State.nhw D) - ((V1Rec.td ((v1Of D) w)) - 1 - (V1Rec.uF ((v1Of D) w)))) : Nat) : Int)
          else -(((V1Rec.td ((v1Of D) w)) - 1 - (V1Rec.uF ((v1Of D) w)) - (SubA2State.nhw D) : Nat) : Int)) := by
      rw [← sum_neg_distrib]; refine sum_congr rfl fun w _ => ?_
      dsimp only [eval1, evalOrZero]; rw [hnhw]
      by_cases hb : (V1Rec.td ((v1Of D) w)) - 1 - (V1Rec.uF ((v1Of D) w)) ≤ (SubA2State.nhw D)
      · have hbt : Nat.ble ((V1Rec.td ((v1Of D) w)) - 1 - (V1Rec.uF ((v1Of D) w))) (SubA2State.nhw D) = true := Nat.ble_eq.mpr hb
        simp [hb, hbt, pnVal]
      · have hbf : Nat.ble ((V1Rec.td ((v1Of D) w)) - 1 - (V1Rec.uF ((v1Of D) w))) (SubA2State.nhw D) = false := by cases h' : Nat.ble _ _ <;> [rfl; exact (hb (Nat.ble_eq.mp h')).elim]
        simp [hb, hbf, pnVal]
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D), h1]; dsimp only [eval0, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]
    simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    omega
  | uCrL => have h := (SubA2State.ub_rw_cr_sound D).1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hnhw, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uR31 => have h := (SubA2State.ub_rw_cr_sound D).2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uR32 => have h := (SubA2State.ub_rw_cr_sound D).2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hnhw, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uR33 => have h := (SubA2State.ub_rw_cr_sound D).2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hnhw, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uR34 =>
    have h := (SubA2State.ub_rw_cr_sound D).2.2.2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have heq : (∑ w ∈ (W012 D), if (!((V0Rec.isHi ((v0Of D) w)))) = true then min 2 (V0Rec.r ((v0Of D) w)) else 0) =
        ∑ w ∈ (W012 D), if !(V0Rec.isHi ((v0Of D) w)) = true then min 2 (V0Rec.r ((v0Of D) w)) else 0 := sum_congr rfl fun w _ => by cases (V0Rec.isHi ((v0Of D) w)) <;> rfl
    omega
  | uR35 =>
    have h := (SubA2State.ub_rw_cr_sound D).2.2.2.2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have heq : (∑ w ∈ (W012 D), if (!((V0Rec.isHi ((v0Of D) w)))) = true then min 2 ((V0Rec.r ((v0Of D) w)) + (V0Rec.td ((v0Of D) w))) else 0) =
        ∑ w ∈ (W012 D), if !(V0Rec.isHi ((v0Of D) w)) = true then min 2 ((V0Rec.r ((v0Of D) w)) + (V0Rec.td ((v0Of D) w))) else 0 := sum_congr rfl fun w _ => by cases (V0Rec.isHi ((v0Of D) w)) <;> rfl
    omega
  | uR01 =>
    have h := (SubA2State.ub_rw_cr_sound D).2.2.2.2.2.2.1
    have heb : (if (Ctx.nhw ctx) == 0 then 0 else if (Ctx.nhw ctx) == 1 then 1 else 2) = (if (SubA2State.nhw D) = 0 then 0 else if (SubA2State.nhw D) = 1 then 1 else 2) := by
      rw [hnhw]; by_cases h0 : (SubA2State.nhw D) = 0 <;> by_cases h1 : (SubA2State.nhw D) = 1 <;> simp [h0, h1]
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, heb, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; rw [mul_comm ((sc D) 0 : Int)]; omega
  | uR02 => have h := (SubA2State.ub_rw_cr_sound D).2.2.2.2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hnhw, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uR03 =>
    have h := (SubA2State.ub_rw_cr_sound D).2.2.2.2.2.2.2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uR04 =>
    have h := (SubA2State.ub_rw_cr_sound D).2.2.2.2.2.2.2.2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have heq : (∑ w ∈ (W012 D), if (!((V0Rec.isHi ((v0Of D) w)))) = true then min 2 (V0Rec.r ((v0Of D) w)) else 0) =
        ∑ w ∈ (W012 D), if !(V0Rec.isHi ((v0Of D) w)) = true then min 2 (V0Rec.r ((v0Of D) w)) else 0 := sum_congr rfl fun w _ => by cases (V0Rec.isHi ((v0Of D) w)) <;> rfl
    omega
  | uWy1 =>
    have h := (SubA2State.ub_whi_y_sound D).1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g0_ite_pos D), sum_const_zero, mul_zero, add_zero, zero_add, hnhw, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have h2f : (∑ f ∈ (F_cols D), 2 * (V3Rec.cw012t ((v3Of D) f))) = 2 * ∑ f ∈ (F_cols D), (V3Rec.cw012t ((v3Of D) f)) := (mul_sum _ _ _).symm
    have h2o : (∑ o ∈ (O_cols D), 2 * (V4Rec.cw012t ((v4Of D) o))) = 2 * ∑ o ∈ (O_cols D), (V4Rec.cw012t ((v4Of D) o)) := (mul_sum _ _ _).symm
    omega
  | uWy2 =>
    have h := (SubA2State.ub_whi_y_sound D).2; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g0_ite_pos D), sum_const_zero, mul_zero, add_zero, zero_add, hnhw, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have h2f : (∑ f ∈ (F_cols D), 2 * (V3Rec.cw012t ((v3Of D) f))) = 2 * ∑ f ∈ (F_cols D), (V3Rec.cw012t ((v3Of D) f)) := (mul_sum _ _ _).symm
    have h2o : (∑ o ∈ (O_cols D), 2 * (V4Rec.cw012t ((v4Of D) o))) = 2 * ∑ o ∈ (O_cols D), (V4Rec.cw012t ((v4Of D) o)) := (mul_sum _ _ _).symm
    omega
  | uCr1 => have h := (SubA2State.ub_rw_cr_sound D).2.2.2.2.2.2.2.2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uCr2 => have h := (SubA2State.ub_rw_cr_sound D).2.2.2.2.2.2.2.2.2.2.2.2.1; rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uCr3 => have h := (SubA2State.ub_rw_cr_sound D).2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uCr4 => have h := (SubA2State.ub_rw_cr_sound D).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uCr5 => have h := (SubA2State.ub_rw_cr_sound D).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uE2 => have h := (SubA2State.ub_rw_cr_sound D).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uFlc =>
    have h := (SubA2State.ub_rw_cr_sound D).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hnhw, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have heq0 : (∑ w ∈ (W012 D), if (!((V0Rec.isHi ((v0Of D) w)))) = true then (V0Rec.r ((v0Of D) w)) + (V0Rec.td ((v0Of D) w)) else 0) =
        ∑ w ∈ (W012 D), if !(V0Rec.isHi ((v0Of D) w)) = true then (V0Rec.r ((v0Of D) w)) + (V0Rec.td ((v0Of D) w)) else 0 := sum_congr rfl fun w _ => by cases (V0Rec.isHi ((v0Of D) w)) <;> rfl
    have heq3 : (∑ f ∈ (F_cols D), ((V3Rec.cwCrt ((v3Of D) f)) + if (V3Rec.cwCrt ((v3Of D) f)) == 0 then (V3Rec.w012t ((v3Of D) f)) + (V3Rec.py1 ((v3Of D) f)) - (SubA2State.nhw D) else 0)) =
        ∑ f ∈ (F_cols D), ((V3Rec.cwCrt ((v3Of D) f)) + if (V3Rec.cwCrt ((v3Of D) f)) = 0 then (V3Rec.w012t ((v3Of D) f)) + (V3Rec.py1 ((v3Of D) f)) - (SubA2State.nhw D) else 0) :=
      sum_congr rfl fun f _ => by by_cases c : (V3Rec.cwCrt ((v3Of D) f)) = 0 <;> simp [c]
    omega
  | uEn1 =>
    have h1 : (SubA2State.nhw D) = 1 := by rw [← hnhw]; exact beq_iff_eq.mp hall
    have h := (SubA2State.ub_nhw_guarded_sound D).1 h1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have heq : (∑ f ∈ (F_cols D), if (V3Rec.py1 ((v3Of D) f)) == 1 then (V3Rec.cw012 ((v3Of D) f)) else 0) =
        ∑ f ∈ (F_cols D), if (V3Rec.py1 ((v3Of D) f)) = 1 then (V3Rec.cw012 ((v3Of D) f)) else 0 := sum_congr rfl fun f _ => by by_cases c : (V3Rec.py1 ((v3Of D) f)) = 1 <;> simp [c]
    omega
  | uR05 =>
    have h1 : (SubA2State.nhw D) = 1 := by rw [← hnhw]; exact beq_iff_eq.mp hall
    have h := (SubA2State.ub_nhw_guarded_sound D).2.1 h1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have heq : (∑ w ∈ (W012 D), if (!((V0Rec.isHi ((v0Of D) w)))) = true then min 1 (V0Rec.r ((v0Of D) w)) else 0) =
        ∑ w ∈ (W012 D), if !(V0Rec.isHi ((v0Of D) w)) = true then min 1 (V0Rec.r ((v0Of D) w)) else 0 := sum_congr rfl fun w _ => by cases (V0Rec.isHi ((v0Of D) w)) <;> rfl
    omega
  | uFp0 =>
    have h12 : (SubA2State.nhw D) = 1 ∨ (SubA2State.nhw D) = 2 := by dsimp only [tagAllowed] at hall; rw [← hnhw]; simpa [Bool.or_eq_true, beq_iff_eq] using hall
    have h := (SubA2State.ub_nhw_guarded_sound D).2.2.1 h12; rw [← sum_ite_one_eq_card] at h
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hnhw, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have heq : (∑ f ∈ (F_cols D), if ((V3Rec.py1 ((v3Of D) f)) == 1 && Nat.ble 1 (V3Rec.cw012 ((v3Of D) f))) = true then 1 else 0) =
        ∑ f ∈ (F_cols D), if (V3Rec.py1 ((v3Of D) f)) = 1 ∧ 1 ≤ (V3Rec.cw012 ((v3Of D) f)) then 1 else 0 :=
      sum_congr rfl fun f _ => by by_cases c1 : (V3Rec.py1 ((v3Of D) f)) = 1 <;> by_cases c2 : 1 ≤ (V3Rec.cw012 ((v3Of D) f)) <;> simp [c1, c2, Nat.ble_eq]
    omega
  | uEp =>
    have h1 : 1 ≤ (SubA2State.nhw D) := by rw [← hnhw]; exact Nat.ble_eq.mp hall
    have h := (SubA2State.ub_nhw_guarded_sound D).2.2.2.1 h1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have heq : (∑ w ∈ (W012 D), if Nat.ble 1 (V0Rec.r ((v0Of D) w)) = true then 3 else 0) =
        ∑ w ∈ (W012 D), if 1 ≤ (V0Rec.r ((v0Of D) w)) then 3 else 0 := sum_congr rfl fun w _ => by by_cases c : 1 ≤ (V0Rec.r ((v0Of D) w)) <;> simp [c, Nat.ble_eq]
    omega
  | uN1c =>
    have h1 : (SubA2State.nhw D) = 1 := by rw [← hnhw]; exact beq_iff_eq.mp hall
    have h := (SubA2State.ub_nhw_guarded_sound D).2.2.2.2 h1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have heq0 : (∑ w ∈ (W012 D), if (!((V0Rec.isHi ((v0Of D) w)))) = true then (V0Rec.r ((v0Of D) w)) else 0) =
        ∑ w ∈ (W012 D), if !(V0Rec.isHi ((v0Of D) w)) = true then (V0Rec.r ((v0Of D) w)) else 0 := sum_congr rfl fun w _ => by cases (V0Rec.isHi ((v0Of D) w)) <;> rfl
    have heq1 : (∑ w ∈ (W34 D), if Nat.ble 1 (V1Rec.r ((v1Of D) w)) = true then 1 else 0) =
        ∑ w ∈ (W34 D), if 1 ≤ (V1Rec.r ((v1Of D) w)) then 1 else 0 := sum_congr rfl fun w _ => by by_cases c : 1 ≤ (V1Rec.r ((v1Of D) w)) <;> simp [c, Nat.ble_eq]
    omega
  | _ => simp at hmem

end SubA2State

end SubA2Setup

/- === SubA2Dispatch2 === -/

/- Final dispatch part 2 (`row_sound_ub2`, `row_sound_wy`, `row_sound_br`, `row_sound`,
    `checkTree_sound`, `checkBucket_sound`) for SubA2 c0=1. -/



namespace SubA2Setup

open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 SubA2Farkas

namespace SubA2State

variable (D : SubA2State)

set_option maxHeartbeats 800000 in
/-- Group B2: base UBs from `Ub3` (`C0_1..6`, `S2`, `U0_4`, `U1_3`, `RU4`, `PYW1..4`, `PYY*`, `LO*`, `NY*`, `HIY`). -/
private lemma row_sound_ub2 {ctx : Ctx} (hctx : (SubA2State.ctxValid D) ctx) (r : RowTag)
    (hall : tagAllowed ctx r = true)
    (hmem : r ∈ [RowTag.uC01, RowTag.uC02, RowTag.uC03, RowTag.uC04, RowTag.uC05, RowTag.uC06, RowTag.uS2, RowTag.uU04, RowTag.uU13, RowTag.uRu4,
      RowTag.uPw1, RowTag.uPw2, RowTag.uPw3, RowTag.uPw4, RowTag.uPy1, RowTag.uPy2, RowTag.uPy3, RowTag.uPy4, RowTag.uPy5, RowTag.uPy6, RowTag.uPy7, RowTag.uPy8, RowTag.uPy9, RowTag.uPyA,
      RowTag.uP55, RowTag.uP66, RowTag.uLo1, RowTag.uLo2, RowTag.uNy1, RowTag.uNy2, RowTag.uL0, RowTag.uL3, RowTag.uHiy]) :
    (SubA2State.rowLhs D) ctx r ≤ pnVal (evalRhs ctx r) := by
  have hny := hctx.2.2.1; have hNc0 := (SubA2State.ctx_Nc0_ge D) hctx
  cases r with
  | uC01 =>
    have h := (SubA2State.ub_c0_s2_u_ru4_sound D).1
    have h0 : ∑ i : Fin 3, pnVal (if (V0Rec.uc0 ((g0 D) i)) == 0 then ((V0Rec.r ((g0 D) i)), 0) else (0, (V0Rec.r ((g0 D) i)))) =
        ((∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 0 then (V0Rec.r ((v0Of D) w)) else 0 : Nat) : Int) -
        ((∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 then (V0Rec.r ((v0Of D) w)) else 0 : Nat) : Int) := by
      rw [(SubA2State.sum_g0 D) (fun x => pnVal (if (V0Rec.uc0 x) == 0 then ((V0Rec.r x), 0) else (0, (V0Rec.r x)))), Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun w _ => ?_
      have h01 : (V0Rec.uc0 ((v0Of D) w)) = 0 ∨ (V0Rec.uc0 ((v0Of D) w)) = 1 := by unfold v0Of; split_ifs <;> simp
      rcases h01 with hc | hc <;> simp [hc, pnVal]
    have h2 : ∑ i : Fin 6, pnVal (if (V2Rec.uc0 ((g2 D) i)) == 0 then ((V2Rec.r ((g2 D) i)) - 1, 0) else (0, (V2Rec.r ((g2 D) i)) - 1)) =
        ((∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 0 then (V2Rec.r ((v2Of D) y)) - 1 else 0 : Nat) : Int) -
        ((∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 1 then (V2Rec.r ((v2Of D) y)) - 1 else 0 : Nat) : Int) := by
      rw [(SubA2State.sum_g2 D) (fun x => pnVal (if (V2Rec.uc0 x) == 0 then ((V2Rec.r x) - 1, 0) else (0, (V2Rec.r x) - 1))), Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      have h01 : (V2Rec.uc0 ((v2Of D) y)) = 0 ∨ (V2Rec.uc0 ((v2Of D) y)) = 1 := by unfold v2Of; split_ifs <;> simp
      rcases h01 with hc | hc <;> simp [hc, pnVal]
    have h1 : ∑ i : Fin 2, pnVal (0, (V1Rec.r ((g1 D) i))) = -((∑ w ∈ (W34 D), (V1Rec.r ((v1Of D) w)) : Nat) : Int) := by
      rw [(SubA2State.sum_g1 D) (fun x => pnVal (0, (V1Rec.r x))), Nat.cast_sum, ← sum_neg_distrib]
      exact sum_congr rfl fun w _ => by simp [pnVal]
    dsimp only [rowLhs, eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, h0, h1, h2, sum_const_zero, mul_zero, add_zero, zero_add]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, pnVal, sum_const_zero, mul_zero, add_zero, zero_add]; omega
  | uC02 =>
    have h := (SubA2State.ub_c0_s2_u_ru4_sound D).2.1
    have h0 : ∑ i : Fin 3, pnVal (if (V0Rec.uc0 ((g0 D) i)) == 1 && Nat.ble (V0Rec.uO ((g0 D) i)) 2 then ((V0Rec.r ((g0 D) i)), 0) else (0, (V0Rec.r ((g0 D) i)))) =
        ((∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ (V0Rec.uO ((v0Of D) w)) ≤ 2 then (V0Rec.r ((v0Of D) w)) else 0 : Nat) : Int) -
        ((∑ w ∈ (W012 D), if !((V0Rec.uc0 ((v0Of D) w)) = 1 ∧ (V0Rec.uO ((v0Of D) w)) ≤ 2) then (V0Rec.r ((v0Of D) w)) else 0 : Nat) : Int) := by
      rw [(SubA2State.sum_g0 D) (fun x => pnVal (if (V0Rec.uc0 x) == 1 && Nat.ble (V0Rec.uO x) 2 then ((V0Rec.r x), 0) else (0, (V0Rec.r x)))), Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]; refine sum_congr rfl fun w _ => ?_
      by_cases hc : (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ (V0Rec.uO ((v0Of D) w)) ≤ 2
      · have ht : ((V0Rec.uc0 ((v0Of D) w)) == 1 && Nat.ble (V0Rec.uO ((v0Of D) w)) 2) = true := by simp [hc.1, Nat.ble_eq.mpr hc.2]
        simp [hc, ht, pnVal]
      · have hf : ((V0Rec.uc0 ((v0Of D) w)) == 1 && Nat.ble (V0Rec.uO ((v0Of D) w)) 2) = false := by cases h' : (_ && _) <;> (first | rfl | (simp [Nat.ble_eq] at h'; exact (hc h').elim))
        simp [hc, hf, pnVal]
    have h1 : ∑ i : Fin 2, pnVal (if Nat.ble (V1Rec.uO ((g1 D) i)) 2 then ((V1Rec.r ((g1 D) i)), 0) else (0, (V1Rec.r ((g1 D) i)))) =
        ((∑ w ∈ (W34 D), if (V1Rec.uO ((v1Of D) w)) ≤ 2 then (V1Rec.r ((v1Of D) w)) else 0 : Nat) : Int) -
        ((∑ w ∈ (W34 D), if 3 ≤ (V1Rec.uO ((v1Of D) w)) then (V1Rec.r ((v1Of D) w)) else 0 : Nat) : Int) := by
      rw [(SubA2State.sum_g1 D) (fun x => pnVal (if Nat.ble (V1Rec.uO x) 2 then ((V1Rec.r x), 0) else (0, (V1Rec.r x)))), Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]; refine sum_congr rfl fun w _ => ?_
      by_cases hc : (V1Rec.uO ((v1Of D) w)) ≤ 2
      · have h3 : ¬(3 ≤ (V1Rec.uO ((v1Of D) w))) := by omega
        simp [hc, h3, Nat.ble_eq.mpr hc, pnVal]
      · have h3 : 3 ≤ (V1Rec.uO ((v1Of D) w)) := by omega
        have hf : Nat.ble (V1Rec.uO ((v1Of D) w)) 2 = false := by cases h' : Nat.ble _ _ <;> [rfl; exact (hc (Nat.ble_eq.mp h')).elim]
        simp [hc, h3, hf, pnVal]
    have h2 : ∑ i : Fin 6, pnVal (if (V2Rec.uc0 ((g2 D) i)) == 1 && Nat.ble (V2Rec.uO ((g2 D) i)) 2 then ((V2Rec.r ((g2 D) i)) - 1, 0) else (0, (V2Rec.r ((g2 D) i)) - 1)) =
        ((∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ (V2Rec.uO ((v2Of D) y)) ≤ 2 then (V2Rec.r ((v2Of D) y)) - 1 else 0 : Nat) : Int) -
        ((∑ y ∈ (Y D), if !((V2Rec.uc0 ((v2Of D) y)) = 1 ∧ (V2Rec.uO ((v2Of D) y)) ≤ 2) then (V2Rec.r ((v2Of D) y)) - 1 else 0 : Nat) : Int) := by
      rw [(SubA2State.sum_g2 D) (fun x => pnVal (if (V2Rec.uc0 x) == 1 && Nat.ble (V2Rec.uO x) 2 then ((V2Rec.r x) - 1, 0) else (0, (V2Rec.r x) - 1))), Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]; refine sum_congr rfl fun y _ => ?_
      by_cases hc : (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ (V2Rec.uO ((v2Of D) y)) ≤ 2
      · have ht : ((V2Rec.uc0 ((v2Of D) y)) == 1 && Nat.ble (V2Rec.uO ((v2Of D) y)) 2) = true := by simp [hc.1, Nat.ble_eq.mpr hc.2]
        simp [hc, ht, pnVal]
      · have hf : ((V2Rec.uc0 ((v2Of D) y)) == 1 && Nat.ble (V2Rec.uO ((v2Of D) y)) 2) = false := by cases h' : (_ && _) <;> (first | rfl | (simp [Nat.ble_eq] at h'; exact (hc h').elim))
        simp [hc, hf, pnVal]
    dsimp only [rowLhs, eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, h0, h1, h2, sum_const_zero, mul_zero, add_zero, zero_add]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, pnVal, sum_const_zero, mul_zero, add_zero, zero_add]; omega
  | uC03 =>
    obtain ⟨hwa, _⟩ := hctx.2.2.2.2.1 hall; have h := (SubA2State.ub_c0_s2_u_ru4_sound D).2.2.1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hwa, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uC04 =>
    obtain ⟨hwa, _⟩ := hctx.2.2.2.2.1 hall; have h := (SubA2State.ub_c0_s2_u_ru4_sound D).2.2.2.1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hwa, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have heq : (∑ w ∈ (W012 D), if ((V0Rec.uc0 ((v0Of D) w)) == 1 && Nat.ble 3 (V0Rec.uO ((v0Of D) w))) = true then (SubA2State.wA0 D) else 0) =
        ∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w)) then (SubA2State.wA0 D) else 0 :=
      sum_congr rfl fun w _ => by by_cases c : (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w)) <;> simp [c, Nat.ble_eq]
    omega
  | uC05 =>
    obtain ⟨_, hya⟩ := hctx.2.2.2.2.1 hall; have h := (SubA2State.ub_c0_s2_u_ru4_sound D).2.2.2.2.1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hya, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uC06 =>
    have h := (SubA2State.ub_c0_s2_u_ru4_sound D).2.2.2.2.2.1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have heq : (∑ w ∈ (W012 D), if ((V0Rec.uc0 ((v0Of D) w)) == 1) = true then (V0Rec.r ((v0Of D) w)) else 0) =
        ∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 then (V0Rec.r ((v0Of D) w)) else 0 := sum_congr rfl fun w _ => by by_cases c : (V0Rec.uc0 ((v0Of D) w)) = 1 <;> simp [c]
    omega
  | uS2 =>
    have h := (SubA2State.ub_c0_s2_u_ru4_sound D).2.2.2.2.2.2.1
    have h0 : ∑ i : Fin 3, pnVal (if (V0Rec.isW52 ((g0 D) i)) then ((V0Rec.r ((g0 D) i)), 0) else if Nat.ble 2 (V0Rec.uO ((g0 D) i)) then (0, (V0Rec.r ((g0 D) i))) else (0, 0)) =
        ((∑ w ∈ (W012 D), if (V0Rec.isW52 ((v0Of D) w)) then (V0Rec.r ((v0Of D) w)) else 0 : Nat) : Int) -
        ((∑ w ∈ (W012 D), if !(V0Rec.isW52 ((v0Of D) w)) ∧ 2 ≤ (V0Rec.uO ((v0Of D) w)) then (V0Rec.r ((v0Of D) w)) else 0 : Nat) : Int) := by
      rw [(SubA2State.sum_g0 D) (fun x => pnVal (if (V0Rec.isW52 x) then ((V0Rec.r x), 0) else if Nat.ble 2 (V0Rec.uO x) then (0, (V0Rec.r x)) else (0, 0))), Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]; refine sum_congr rfl fun w _ => ?_
      cases hb : (V0Rec.isW52 ((v0Of D) w)) <;> by_cases h2 : 2 ≤ (V0Rec.uO ((v0Of D) w)) <;> simp [hb, h2, Nat.ble_eq, pnVal]
    have h1 : ∑ i : Fin 2, pnVal (if Nat.ble 2 (V1Rec.uO ((g1 D) i)) then (0, (V1Rec.r ((g1 D) i))) else (0, 0)) =
        -((∑ w ∈ (W34 D), if 2 ≤ (V1Rec.uO ((v1Of D) w)) then (V1Rec.r ((v1Of D) w)) else 0 : Nat) : Int) := by
      rw [(SubA2State.sum_g1 D) (fun x => pnVal (if Nat.ble 2 (V1Rec.uO x) then (0, (V1Rec.r x)) else (0, 0))), Nat.cast_sum, ← sum_neg_distrib]; refine sum_congr rfl fun w _ => ?_
      by_cases h2 : 2 ≤ (V1Rec.uO ((v1Of D) w)) <;> simp [h2, Nat.ble_eq, pnVal]
    have h2 : ∑ i : Fin 6, pnVal (if (V2Rec.isY52 ((g2 D) i)) then ((V2Rec.r ((g2 D) i)) - 1, 0) else if Nat.ble 2 (V2Rec.uO ((g2 D) i)) then (0, (V2Rec.r ((g2 D) i)) - 1) else (0, 0)) =
        ((∑ y ∈ (Y D), if (V2Rec.isY52 ((v2Of D) y)) then (V2Rec.r ((v2Of D) y)) - 1 else 0 : Nat) : Int) -
        ((∑ y ∈ (Y D), if !(V2Rec.isY52 ((v2Of D) y)) ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) then (V2Rec.r ((v2Of D) y)) - 1 else 0 : Nat) : Int) := by
      rw [(SubA2State.sum_g2 D) (fun x => pnVal (if (V2Rec.isY52 x) then ((V2Rec.r x) - 1, 0) else if Nat.ble 2 (V2Rec.uO x) then (0, (V2Rec.r x) - 1) else (0, 0))), Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]; refine sum_congr rfl fun y _ => ?_
      cases hb : (V2Rec.isY52 ((v2Of D) y)) <;> by_cases h2 : 2 ≤ (V2Rec.uO ((v2Of D) y)) <;> simp [hb, h2, Nat.ble_eq, pnVal]
    unfold rowLhs; rw [(SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, h0, h1, h2, sum_const_zero, mul_zero, add_zero, zero_add]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, pnVal, sum_const_zero, mul_zero, add_zero, zero_add]; omega
  | uU04 =>
    have h := (SubA2State.ub_c0_s2_u_ru4_sound D).2.2.2.2.2.2.2.1
    have h0 : ∑ i : Fin 3, pnVal (if (V0Rec.uO ((g0 D) i)) == 4 then (0, (V0Rec.r ((g0 D) i))) else (0, 0)) =
        -((∑ w ∈ (W012 D), if (V0Rec.uO ((v0Of D) w)) = 4 then (V0Rec.r ((v0Of D) w)) else 0 : Nat) : Int) := by
      rw [(SubA2State.sum_g0 D) (fun x => pnVal (if (V0Rec.uO x) == 4 then (0, (V0Rec.r x)) else (0, 0))), Nat.cast_sum, ← sum_neg_distrib]; refine sum_congr rfl fun w _ => ?_; by_cases c : (V0Rec.uO ((v0Of D) w)) = 4 <;> simp [c, pnVal]
    have h1 : ∑ i : Fin 2, pnVal (if (V1Rec.uO ((g1 D) i)) == 4 then (0, (V1Rec.r ((g1 D) i))) else (0, 0)) =
        -((∑ w ∈ (W34 D), if (V1Rec.uO ((v1Of D) w)) = 4 then (V1Rec.r ((v1Of D) w)) else 0 : Nat) : Int) := by
      rw [(SubA2State.sum_g1 D) (fun x => pnVal (if (V1Rec.uO x) == 4 then (0, (V1Rec.r x)) else (0, 0))), Nat.cast_sum, ← sum_neg_distrib]; refine sum_congr rfl fun w _ => ?_; by_cases c : (V1Rec.uO ((v1Of D) w)) = 4 <;> simp [c, pnVal]
    have h2 : ∑ i : Fin 6, pnVal (if (V2Rec.uO ((g2 D) i)) == 0 then ((V2Rec.r ((g2 D) i)) - 1, 0) else if (V2Rec.uO ((g2 D) i)) == 4 then (0, (V2Rec.r ((g2 D) i)) - 1) else (0, 0)) =
        ((∑ y ∈ (Y D), if (V2Rec.uO ((v2Of D) y)) = 0 then (V2Rec.r ((v2Of D) y)) - 1 else 0 : Nat) : Int) -
        ((∑ y ∈ (Y D), if (V2Rec.uO ((v2Of D) y)) = 4 then (V2Rec.r ((v2Of D) y)) - 1 else 0 : Nat) : Int) := by
      rw [(SubA2State.sum_g2 D) (fun x => pnVal (if (V2Rec.uO x) == 0 then ((V2Rec.r x) - 1, 0) else if (V2Rec.uO x) == 4 then (0, (V2Rec.r x) - 1) else (0, 0))), Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]; refine sum_congr rfl fun y _ => ?_
      by_cases c0 : (V2Rec.uO ((v2Of D) y)) = 0 <;> by_cases c4 : (V2Rec.uO ((v2Of D) y)) = 4 <;> simp [c0, c4, pnVal]
    dsimp only [rowLhs, eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, h0, h1, h2, sum_const_zero, mul_zero, add_zero, zero_add]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, pnVal, sum_const_zero, mul_zero, add_zero, zero_add]; omega
  | uU13 =>
    have h := (SubA2State.ub_c0_s2_u_ru4_sound D).2.2.2.2.2.2.2.2.1
    have h0 : ∑ i : Fin 3, pnVal (if Nat.ble (V0Rec.uO ((g0 D) i)) 1 then ((V0Rec.r ((g0 D) i)), 0) else if Nat.ble 3 (V0Rec.uO ((g0 D) i)) then (0, (V0Rec.r ((g0 D) i))) else (0, 0)) =
        ((∑ w ∈ (W012 D), if (V0Rec.uO ((v0Of D) w)) ≤ 1 then (V0Rec.r ((v0Of D) w)) else 0 : Nat) : Int) -
        ((∑ w ∈ (W012 D), if 3 ≤ (V0Rec.uO ((v0Of D) w)) then (V0Rec.r ((v0Of D) w)) else 0 : Nat) : Int) := by
      rw [(SubA2State.sum_g0 D) (fun x => pnVal (if Nat.ble (V0Rec.uO x) 1 then ((V0Rec.r x), 0) else if Nat.ble 3 (V0Rec.uO x) then (0, (V0Rec.r x)) else (0, 0))), Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]; refine sum_congr rfl fun w _ => ?_
      by_cases c1 : (V0Rec.uO ((v0Of D) w)) ≤ 1 <;> by_cases c3 : 3 ≤ (V0Rec.uO ((v0Of D) w)) <;> simp [c1, c3, Nat.ble_eq, pnVal] <;> omega
    have h1 : ∑ i : Fin 2, pnVal (if Nat.ble (V1Rec.uO ((g1 D) i)) 1 then ((V1Rec.r ((g1 D) i)), 0) else if Nat.ble 3 (V1Rec.uO ((g1 D) i)) then (0, (V1Rec.r ((g1 D) i))) else (0, 0)) =
        ((∑ w ∈ (W34 D), if (V1Rec.uO ((v1Of D) w)) ≤ 1 then (V1Rec.r ((v1Of D) w)) else 0 : Nat) : Int) -
        ((∑ w ∈ (W34 D), if 3 ≤ (V1Rec.uO ((v1Of D) w)) then (V1Rec.r ((v1Of D) w)) else 0 : Nat) : Int) := by
      rw [(SubA2State.sum_g1 D) (fun x => pnVal (if Nat.ble (V1Rec.uO x) 1 then ((V1Rec.r x), 0) else if Nat.ble 3 (V1Rec.uO x) then (0, (V1Rec.r x)) else (0, 0))), Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]; refine sum_congr rfl fun w _ => ?_
      by_cases c1 : (V1Rec.uO ((v1Of D) w)) ≤ 1 <;> by_cases c3 : 3 ≤ (V1Rec.uO ((v1Of D) w)) <;> simp [c1, c3, Nat.ble_eq, pnVal] <;> omega
    have h2 : ∑ i : Fin 6, pnVal (if Nat.ble (V2Rec.uO ((g2 D) i)) 1 then ((V2Rec.r ((g2 D) i)) - 1, 0) else if Nat.ble 3 (V2Rec.uO ((g2 D) i)) then (0, (V2Rec.r ((g2 D) i)) - 1) else (0, 0)) =
        ((∑ y ∈ (Y D), if (V2Rec.uO ((v2Of D) y)) ≤ 1 then (V2Rec.r ((v2Of D) y)) - 1 else 0 : Nat) : Int) -
        ((∑ y ∈ (Y D), if 3 ≤ (V2Rec.uO ((v2Of D) y)) then (V2Rec.r ((v2Of D) y)) - 1 else 0 : Nat) : Int) := by
      rw [(SubA2State.sum_g2 D) (fun x => pnVal (if Nat.ble (V2Rec.uO x) 1 then ((V2Rec.r x) - 1, 0) else if Nat.ble 3 (V2Rec.uO x) then (0, (V2Rec.r x) - 1) else (0, 0))), Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]; refine sum_congr rfl fun y _ => ?_
      by_cases c1 : (V2Rec.uO ((v2Of D) y)) ≤ 1 <;> by_cases c3 : 3 ≤ (V2Rec.uO ((v2Of D) y)) <;> simp [c1, c3, Nat.ble_eq, pnVal] <;> omega
    dsimp only [rowLhs, eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, h0, h1, h2, sum_const_zero, mul_zero, add_zero, zero_add]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, pnVal, sum_const_zero, mul_zero, add_zero, zero_add]; omega
  | uRu4 =>
    have h := (SubA2State.ub_c0_s2_u_ru4_sound D).2.2.2.2.2.2.2.2.2
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uPw1 =>
    have h := (SubA2State.ub_pyw_pyy_sound D).1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    have hm : (∑ w ∈ (W012 D), if (V0Rec.isW51 ((v0Of D) w)) then (V0Rec.pyw (SubA2State.Nc0 D) ((v0Of D) w)) else 0) ≤
        ∑ w ∈ (W012 D), if (V0Rec.isW51 ((v0Of D) w)) then (V0Rec.pyw (Ctx.Nc0 ctx) ((v0Of D) w)) else 0 := sum_le_sum fun w _ => by split_ifs; exact pyw_mono hNc0 _; exact le_rfl
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uPw2 =>
    have h := (SubA2State.ub_pyw_pyy_sound D).2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    have hm : (∑ w ∈ (W012 D), if (V0Rec.isW52c0 ((v0Of D) w)) then (V0Rec.pyw (SubA2State.Nc0 D) ((v0Of D) w)) else 0) ≤
        ∑ w ∈ (W012 D), if (V0Rec.isW52c0 ((v0Of D) w)) then (V0Rec.pyw (Ctx.Nc0 ctx) ((v0Of D) w)) else 0 := sum_le_sum fun w _ => by split_ifs; exact pyw_mono hNc0 _; exact le_rfl
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uPw3 =>
    have h := (SubA2State.ub_pyw_pyy_sound D).2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    have hm : (∑ w ∈ (W012 D), if (V0Rec.isW52c1 ((v0Of D) w)) then (V0Rec.pyw (SubA2State.Nc0 D) ((v0Of D) w)) else 0) ≤
        ∑ w ∈ (W012 D), if (V0Rec.isW52c1 ((v0Of D) w)) then (V0Rec.pyw (Ctx.Nc0 ctx) ((v0Of D) w)) else 0 := sum_le_sum fun w _ => by split_ifs; exact pyw_mono hNc0 _; exact le_rfl
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uPw4 =>
    have h := (SubA2State.ub_pyw_pyy_sound D).2.2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    have hm : (∑ w ∈ (W012 D), if (V0Rec.isW6 ((v0Of D) w)) then (V0Rec.pyw (SubA2State.Nc0 D) ((v0Of D) w)) else 0) ≤
        ∑ w ∈ (W012 D), if (V0Rec.isW6 ((v0Of D) w)) then (V0Rec.pyw (Ctx.Nc0 ctx) ((v0Of D) w)) else 0 := sum_le_sum fun w _ => by split_ifs; exact pyw_mono hNc0 _; exact le_rfl
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uPy1 =>
    have h := (SubA2State.ub_pyw_pyy_sound D).2.2.2.2.1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g2_ite_neg D), sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have heq : (∑ y ∈ (Y D), if ((V2Rec.uc0 ((v2Of D) y)) == 1 && Nat.ble 3 (V2Rec.uO ((v2Of D) y))) = true then (V2Rec.fcap ((v2Of D) y)) else 0) =
        ∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) then (V2Rec.fcap ((v2Of D) y)) else 0 :=
      sum_congr rfl fun y _ => by by_cases c : (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) <;> simp [c, Nat.ble_eq]
    omega
  | uPy2 =>
    have h := (SubA2State.ub_pyw_pyy_sound D).2.2.2.2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g2_ite_neg D), sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uPy3 =>
    have h := (SubA2State.ub_pyw_pyy_sound D).2.2.2.2.2.2.1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g2_ite_neg D), sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have heq : (∑ y ∈ (Y D), if (!(V2Rec.isY52 ((v2Of D) y)) && (V2Rec.uc0 ((v2Of D) y)) == 1 && Nat.ble 2 (V2Rec.uO ((v2Of D) y))) = true then (V2Rec.fcap ((v2Of D) y)) else 0) =
        ∑ y ∈ (Y D), if (!(V2Rec.isY52 ((v2Of D) y))) = true ∧ (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) then (V2Rec.fcap ((v2Of D) y)) else 0 :=
      sum_congr rfl fun y _ => by cases (V2Rec.isY52 ((v2Of D) y)) <;> by_cases c : (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) <;> simp [c, Nat.ble_eq]
    omega
  | uPy4 =>
    have h := (SubA2State.ub_pyw_pyy_sound D).2.2.2.2.2.2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g2_ite_neg D), sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uPy5 =>
    have h := (SubA2State.ub_pyw_pyy_sound D).2.2.2.2.2.2.2.2.1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g2_ite_neg D), sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have heq : (∑ y ∈ (Y D), if (!(V2Rec.isY52 ((v2Of D) y)) && (((V2Rec.uc0 ((v2Of D) y)) == 0 && Nat.ble 2 (V2Rec.uO ((v2Of D) y))) || ((V2Rec.uc0 ((v2Of D) y)) == 1 && Nat.ble 3 (V2Rec.uO ((v2Of D) y))))) = true then (V2Rec.fcap ((v2Of D) y)) else 0) =
        ∑ y ∈ (Y D), if (!(V2Rec.isY52 ((v2Of D) y))) = true ∧ (((V2Rec.uc0 ((v2Of D) y)) = 0 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y))) ∨ ((V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)))) then (V2Rec.fcap ((v2Of D) y)) else 0 :=
      sum_congr rfl fun y _ => by cases (V2Rec.isY52 ((v2Of D) y)) <;> by_cases c1 : (V2Rec.uc0 ((v2Of D) y)) = 0 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) <;> by_cases c2 : (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) <;> simp [c1, c2, Nat.ble_eq]
    omega
  | uPy6 =>
    have h := (SubA2State.ub_pyw_pyy_sound D).2.2.2.2.2.2.2.2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g2_ite_neg D), sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uPy7 =>
    have h := (SubA2State.ub_pyw_pyy_sound D).2.2.2.2.2.2.2.2.2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g2_ite_neg D), sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uPy8 =>
    have h := (SubA2State.ub_pyw_pyy_sound D).2.2.2.2.2.2.2.2.2.2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g2_ite_neg D), sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uPy9 =>
    have h := (SubA2State.ub_pyw_pyy_sound D).2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g2_ite_neg D), sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have heq : (∑ y ∈ (Y D), if (!(V2Rec.isY52 ((v2Of D) y)) && Nat.ble 2 (V2Rec.uO ((v2Of D) y))) = true then (V2Rec.fcap ((v2Of D) y)) else 0) =
        ∑ y ∈ (Y D), if (!(V2Rec.isY52 ((v2Of D) y))) = true ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) then (V2Rec.fcap ((v2Of D) y)) else 0 :=
      sum_congr rfl fun y _ => by cases (V2Rec.isY52 ((v2Of D) y)) <;> by_cases c : 2 ≤ (V2Rec.uO ((v2Of D) y)) <;> simp [c, Nat.ble_eq]
    omega
  | uPyA => have h := (SubA2State.ub_pyw_pyy_sound D).2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uP55 =>
    have h := (SubA2State.ub_pyw_pyy_sound D).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hm : ∑ y ∈ (Y D), (V2Rec.pyy55cap (SubA2State.Nc0 D) ((v2Of D) y)) ≤ ∑ y ∈ (Y D), (V2Rec.pyy55cap (Ctx.Nc0 ctx) ((v2Of D) y)) := sum_le_sum fun y _ => pyy55cap_mono hNc0 _
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uP66 => have h := (SubA2State.ub_pyw_pyy_sound D).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uLo1 =>
    have h := (SubA2State.ub_lo_ny_hiy_sound D).1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g2_ite_neg D), sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have heq : (∑ y ∈ (Y D), if (!((V2Rec.isHi ((v2Of D) y)))) = true then (V2Rec.r ((v2Of D) y)) - 1 else 0) =
        ∑ y ∈ (Y D), if !(V2Rec.isHi ((v2Of D) y)) = true then (V2Rec.r ((v2Of D) y)) - 1 else 0 := sum_congr rfl fun y _ => by cases (V2Rec.isHi ((v2Of D) y)) <;> rfl
    omega
  | uLo2 => have h := (SubA2State.ub_lo_ny_hiy_sound D).2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g2_ite_neg D), sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uNy1 => have h := (SubA2State.ub_lo_ny_hiy_sound D).2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [hny, Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uNy2 => have h := (SubA2State.ub_lo_ny_hiy_sound D).2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [hny, Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uL0 => have h := (SubA2State.ub_lo_ny_hiy_sound D).2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hny, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uL3 => have h := (SubA2State.ub_lo_ny_hiy_sound D).2.2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hny, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | uHiy => have h := (SubA2State.ub_lo_ny_hiy_sound D).2.2.2.2.2.2; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g2_ite_pos D), sum_const_zero, mul_zero, add_zero, zero_add, hny, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | _ => simp at hmem

set_option maxHeartbeats 800000 in
/-- Group C: all W-level and Y-level UBs (`w*` and `y*`). -/
private lemma row_sound_wy {ctx : Ctx} (hctx : (SubA2State.ctxValid D) ctx) (r : RowTag)
    (hall : tagAllowed ctx r = true)
    (hmem : r ∈ [RowTag.wRc0, RowTag.wTf0, RowTag.wTf1, RowTag.wLc0, RowTag.wPc1, RowTag.wPc0, RowTag.wPc2, RowTag.wPc6, RowTag.wP0, RowTag.wLin,
      RowTag.wCr1, RowTag.wCa1, RowTag.wCr6, RowTag.wCr0, RowTag.wCa0, RowTag.wCy0, RowTag.wCr2, RowTag.wCa2, RowTag.wN3, RowTag.wYr, RowTag.wYra, RowTag.wW3c, RowTag.wW0c,
      RowTag.wM2, RowTag.wC2, RowTag.wNo2, RowTag.yS2, RowTag.yP55, RowTag.yPy0, RowTag.yPy1, RowTag.yP66]) :
    (SubA2State.rowLhs D) ctx r ≤ pnVal (evalRhs ctx r) := by
  have hnhw := hctx.2.2.2.1
  cases r with
  | wRc0 =>
    have hw := (SubA2State.ctx_w_eqs D) hctx hall; have h := (SubA2State.uw_basic_sound D).1
    have hrc : (Ctx.rW012Cap ctx) = ((SubA2State.nhw D) - (nw52c1 D)) * min 2 (SubA2State.wA0 D) + (nw52c1 D) * 2 := by unfold Ctx.rW012Cap; rw [hnhw, hw.1, hw.2.2.2.1]
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hrc, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | wTf0 =>
    have hw := (SubA2State.ctx_w_eqs D) hctx hall; have h := (SubA2State.uw_basic_sound D).2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | wTf1 =>
    have h := (SubA2State.uw_basic_sound D).2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g0_ite_pos D), sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | wLc0 =>
    simp only [tagAllowed, Bool.and_eq_true, Nat.ble_eq] at hall
    have hw := (SubA2State.ctx_w_eqs D) hctx hall.1
    have h := (SubA2State.uw_basic_sound D).2.2.2.1 (by omega); simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    have h0 : (∑ w ∈ (W012 D), if (!((V0Rec.isHi ((v0Of D) w))) && (V0Rec.uc0 ((v0Of D) w)) == 0) = true then (V0Rec.r ((v0Of D) w)) else 0) =
        ∑ w ∈ (W012 D), if (!(V0Rec.isHi ((v0Of D) w))) = true then (if (V0Rec.uc0 ((v0Of D) w)) = 0 then (V0Rec.r ((v0Of D) w)) else 0) else 0 :=
      sum_congr rfl fun w _ => by cases (V0Rec.isHi ((v0Of D) w)) <;> by_cases c : (V0Rec.uc0 ((v0Of D) w)) = 0 <;> simp [c]
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g0_ite_pos D), sum_const_zero, mul_zero, add_zero, zero_add, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | wPc1 => have hw := (SubA2State.ctx_w_eqs D) hctx hall; have h := (SubA2State.uw_basic_sound D).2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.2.2.1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | wPc0 => have hw := (SubA2State.ctx_w_eqs D) hctx hall; have h := (SubA2State.uw_basic_sound D).2.2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | wPc2 => have hw := (SubA2State.ctx_w_eqs D) hctx hall; have h := (SubA2State.uw_basic_sound D).2.2.2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.2.1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | wPc6 => have hw := (SubA2State.ctx_w_eqs D) hctx hall; have h := (SubA2State.uw_basic_sound D).2.2.2.2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.2.2.2.1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | wP0 =>
    simp only [tagAllowed, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hall
    have hw := (SubA2State.ctx_w_eqs D) hctx hall.1
    have h := (SubA2State.uw_basic_sound D).2.2.2.2.2.2.2.2.1 (by rcases hall.2 with h1 | h2 <;> [left; right] <;> omega)
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | wLin =>
    simp only [tagAllowed, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hall
    have hw := (SubA2State.ctx_w_eqs D) hctx hall.1.1
    have hnot : ¬((nw52c0 D) = 1 ∧ (nw52c1 D) = 1) := fun ⟨a, b⟩ => by
      have : ((Ctx.nw52c0 ctx) == 1 && (Ctx.nw52c1 ctx) == 1) = true := by simp [hw.2.2.1, hw.2.2.2.1, a, b]
      rw [hall.2] at this; cases this
    have h := (SubA2State.uw_basic_sound D).2.2.2.2.2.2.2.2.2 ⟨by omega, by simp [hnot]⟩; rw [← sum_ite_one_eq_card] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have heq : (∑ f ∈ (F_cols D), if ((V3Rec.py1 ((v3Of D) f)) == 1 && Nat.ble 1 (V3Rec.cw012 ((v3Of D) f))) = true then 1 else 0) =
        ∑ f ∈ (F_cols D), if (V3Rec.py1 ((v3Of D) f)) = 1 ∧ 1 ≤ (V3Rec.cw012 ((v3Of D) f)) then 1 else 0 :=
      sum_congr rfl fun f _ => by by_cases c1 : (V3Rec.py1 ((v3Of D) f)) = 1 <;> by_cases c2 : 1 ≤ (V3Rec.cw012 ((v3Of D) f)) <;> simp [c1, c2, Nat.ble_eq]
    omega
  | wCr1 =>
    simp only [tagAllowed, Bool.and_eq_true] at hall; have hw := (SubA2State.ctx_w_eqs D) hctx hall.1; have h := (SubA2State.uw_compat_caps_sound D).1
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g1_ite_neg D), (SubA2State.sum_g2_ite_neg D), sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.2.2.1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e0 : (∑ w ∈ (W012 D), if ((V0Rec.uc0 ((v0Of D) w)) == 1 && Nat.ble 3 (V0Rec.uO ((v0Of D) w))) = true then min (nw51 D) (V0Rec.r ((v0Of D) w)) else 0) = ∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w)) then min (nw51 D) (V0Rec.r ((v0Of D) w)) else 0 := sum_congr rfl fun w _ => by by_cases c : (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w)) <;> simp [c, Nat.ble_eq]
    have e1 : (∑ w ∈ (W34 D), if Nat.ble 3 (V1Rec.uO ((v1Of D) w)) = true then min (nw51 D) (V1Rec.r ((v1Of D) w)) else 0) = ∑ w ∈ (W34 D), if 3 ≤ (V1Rec.uO ((v1Of D) w)) then min (nw51 D) (V1Rec.r ((v1Of D) w)) else 0 := sum_congr rfl fun w _ => by by_cases c : 3 ≤ (V1Rec.uO ((v1Of D) w)) <;> simp [c, Nat.ble_eq]
    have e2 : (∑ y ∈ (Y D), if ((V2Rec.uc0 ((v2Of D) y)) == 1 && Nat.ble 3 (V2Rec.uO ((v2Of D) y))) = true then min (nw51 D) ((V2Rec.r ((v2Of D) y)) - 1) else 0) = ∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) then min (nw51 D) ((V2Rec.r ((v2Of D) y)) - 1) else 0 := sum_congr rfl fun y _ => by by_cases c : (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) <;> simp [c, Nat.ble_eq]
    omega
  | wCa1 =>
    simp only [tagAllowed, Bool.and_eq_true] at hall; have hw := (SubA2State.ctx_w_eqs D) hctx hall.1; have h := (SubA2State.uw_compat_caps_sound D).2.1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g1_ite_neg D), (SubA2State.sum_g2_ite_neg D), sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.2.2.1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e0 : (∑ w ∈ (W012 D), if ((V0Rec.uc0 ((v0Of D) w)) == 1 && Nat.ble 3 (V0Rec.uO ((v0Of D) w))) = true then min (nw51 D) (V0Rec.r ((v0Of D) w)) else 0) = ∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w)) then min (nw51 D) (V0Rec.r ((v0Of D) w)) else 0 := sum_congr rfl fun w _ => by by_cases c : (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w)) <;> simp [c, Nat.ble_eq]
    have e1 : (∑ w ∈ (W34 D), if Nat.ble 3 (V1Rec.uO ((v1Of D) w)) = true then min (nw51 D) (V1Rec.r ((v1Of D) w)) else 0) = ∑ w ∈ (W34 D), if 3 ≤ (V1Rec.uO ((v1Of D) w)) then min (nw51 D) (V1Rec.r ((v1Of D) w)) else 0 := sum_congr rfl fun w _ => by by_cases c : 3 ≤ (V1Rec.uO ((v1Of D) w)) <;> simp [c, Nat.ble_eq]
    have e2 : (∑ y ∈ (Y D), if ((V2Rec.uc0 ((v2Of D) y)) == 1 && Nat.ble 3 (V2Rec.uO ((v2Of D) y))) = true then min (nw51 D) ((V2Rec.r ((v2Of D) y)) - 1 + (V2Rec.fcap ((v2Of D) y))) else 0) = ∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) then min (nw51 D) ((V2Rec.r ((v2Of D) y)) - 1 + (V2Rec.fcap ((v2Of D) y))) else 0 := sum_congr rfl fun y _ => by by_cases c : (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) <;> simp [c, Nat.ble_eq]
    omega
  | wCr6 =>
    simp only [tagAllowed, Bool.and_eq_true] at hall; have hw := (SubA2State.ctx_w_eqs D) hctx hall.1; have h := (SubA2State.uw_compat_caps_sound D).2.2.1
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g1_ite_neg D), (SubA2State.sum_g2_ite_neg D), sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.2.2.2.1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e0 : (∑ w ∈ (W012 D), if ((V0Rec.uc0 ((v0Of D) w)) == 1 && Nat.ble 3 (V0Rec.uO ((v0Of D) w))) = true then min (nw6 D) (V0Rec.r ((v0Of D) w)) else 0) = ∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w)) then min (nw6 D) (V0Rec.r ((v0Of D) w)) else 0 := sum_congr rfl fun w _ => by by_cases c : (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w)) <;> simp [c, Nat.ble_eq]
    have e1 : (∑ w ∈ (W34 D), if Nat.ble 3 (V1Rec.uO ((v1Of D) w)) = true then min (nw6 D) (V1Rec.r ((v1Of D) w)) else 0) = ∑ w ∈ (W34 D), if 3 ≤ (V1Rec.uO ((v1Of D) w)) then min (nw6 D) (V1Rec.r ((v1Of D) w)) else 0 := sum_congr rfl fun w _ => by by_cases c : 3 ≤ (V1Rec.uO ((v1Of D) w)) <;> simp [c, Nat.ble_eq]
    have e2 : (∑ y ∈ (Y D), if ((V2Rec.uc0 ((v2Of D) y)) == 1 && Nat.ble 3 (V2Rec.uO ((v2Of D) y))) = true then min (nw6 D) ((V2Rec.r ((v2Of D) y)) - 1) else 0) = ∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) then min (nw6 D) ((V2Rec.r ((v2Of D) y)) - 1) else 0 := sum_congr rfl fun y _ => by by_cases c : (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) <;> simp [c, Nat.ble_eq]
    omega
  | wCr0 =>
    simp only [tagAllowed, Bool.and_eq_true] at hall; have hw := (SubA2State.ctx_w_eqs D) hctx hall.1; have h := (SubA2State.uw_compat_caps_sound D).2.2.2.1
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g1_ite_neg D), (SubA2State.sum_g2_ite_neg D), sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e0 : (∑ w ∈ (W012 D), if ((V0Rec.uc0 ((v0Of D) w)) == 1 && Nat.ble 2 (V0Rec.uO ((v0Of D) w))) = true then min (nw52c0 D) (V0Rec.r ((v0Of D) w)) else 0) = ∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 2 ≤ (V0Rec.uO ((v0Of D) w)) then min (nw52c0 D) (V0Rec.r ((v0Of D) w)) else 0 := sum_congr rfl fun w _ => by by_cases c : (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 2 ≤ (V0Rec.uO ((v0Of D) w)) <;> simp [c, Nat.ble_eq]
    have e1 : (∑ w ∈ (W34 D), if Nat.ble 2 (V1Rec.uO ((v1Of D) w)) = true then min (nw52c0 D) (V1Rec.r ((v1Of D) w)) else 0) = ∑ w ∈ (W34 D), if 2 ≤ (V1Rec.uO ((v1Of D) w)) then min (nw52c0 D) (V1Rec.r ((v1Of D) w)) else 0 := sum_congr rfl fun w _ => by by_cases c : 2 ≤ (V1Rec.uO ((v1Of D) w)) <;> simp [c, Nat.ble_eq]
    have e2 : (∑ y ∈ (Y D), if ((V2Rec.uc0 ((v2Of D) y)) == 1 && Nat.ble 2 (V2Rec.uO ((v2Of D) y))) = true then min (nw52c0 D) ((V2Rec.r ((v2Of D) y)) - 1) else 0) = ∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) then min (nw52c0 D) ((V2Rec.r ((v2Of D) y)) - 1) else 0 := sum_congr rfl fun y _ => by by_cases c : (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) <;> simp [c, Nat.ble_eq]
    omega
  | wCa0 =>
    simp only [tagAllowed, Bool.and_eq_true] at hall; have hw := (SubA2State.ctx_w_eqs D) hctx hall.1; have h := (SubA2State.uw_compat_caps_sound D).2.2.2.2.1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g1_ite_neg D), (SubA2State.sum_g2_ite_neg D), sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e0 : (∑ w ∈ (W012 D), if ((V0Rec.uc0 ((v0Of D) w)) == 1 && Nat.ble 2 (V0Rec.uO ((v0Of D) w))) = true then min (nw52c0 D) (V0Rec.r ((v0Of D) w)) else 0) = ∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 2 ≤ (V0Rec.uO ((v0Of D) w)) then min (nw52c0 D) (V0Rec.r ((v0Of D) w)) else 0 := sum_congr rfl fun w _ => by by_cases c : (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 2 ≤ (V0Rec.uO ((v0Of D) w)) <;> simp [c, Nat.ble_eq]
    have e1 : (∑ w ∈ (W34 D), if Nat.ble 2 (V1Rec.uO ((v1Of D) w)) = true then min (nw52c0 D) (V1Rec.r ((v1Of D) w)) else 0) = ∑ w ∈ (W34 D), if 2 ≤ (V1Rec.uO ((v1Of D) w)) then min (nw52c0 D) (V1Rec.r ((v1Of D) w)) else 0 := sum_congr rfl fun w _ => by by_cases c : 2 ≤ (V1Rec.uO ((v1Of D) w)) <;> simp [c, Nat.ble_eq]
    have e2 : (∑ y ∈ (Y D), if ((V2Rec.uc0 ((v2Of D) y)) == 1 && Nat.ble 2 (V2Rec.uO ((v2Of D) y))) = true then min (nw52c0 D) ((V2Rec.r ((v2Of D) y)) - 1 + (V2Rec.fcap ((v2Of D) y))) else 0) = ∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) then min (nw52c0 D) ((V2Rec.r ((v2Of D) y)) - 1 + (V2Rec.fcap ((v2Of D) y))) else 0 := sum_congr rfl fun y _ => by by_cases c : (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) <;> simp [c, Nat.ble_eq]
    omega
  | wCy0 =>
    simp only [tagAllowed, Bool.and_eq_true] at hall; have hw := (SubA2State.ctx_w_eqs D) hctx hall.1; have h := (SubA2State.uw_compat_caps_sound D).2.2.2.2.2.1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g2_ite_neg D), sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e2 : (∑ y ∈ (Y D), if ((V2Rec.uc0 ((v2Of D) y)) == 1 && Nat.ble 2 (V2Rec.uO ((v2Of D) y))) = true then min (nw52c0 D) (V2Rec.fcap ((v2Of D) y)) else 0) = ∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) then min (nw52c0 D) (V2Rec.fcap ((v2Of D) y)) else 0 := sum_congr rfl fun y _ => by by_cases c : (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) <;> simp [c, Nat.ble_eq]
    omega
  | wCr2 =>
    simp only [tagAllowed, Bool.and_eq_true] at hall; have hw := (SubA2State.ctx_w_eqs D) hctx hall.1; have h := (SubA2State.uw_compat_caps_sound D).2.2.2.2.2.2.1
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g1_ite_neg D), (SubA2State.sum_g2_ite_neg D), sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.2.1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e0 : (∑ w ∈ (W012 D), if (((V0Rec.uc0 ((v0Of D) w)) == 0 && Nat.ble 2 (V0Rec.uO ((v0Of D) w))) || ((V0Rec.uc0 ((v0Of D) w)) == 1 && Nat.ble 3 (V0Rec.uO ((v0Of D) w)))) = true then min (nw52c1 D) (V0Rec.r ((v0Of D) w)) else 0) = ∑ w ∈ (W012 D), if ((V0Rec.uc0 ((v0Of D) w)) = 0 ∧ 2 ≤ (V0Rec.uO ((v0Of D) w))) ∨ ((V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w))) then min (nw52c1 D) (V0Rec.r ((v0Of D) w)) else 0 := sum_congr rfl fun w _ => by by_cases c1 : (V0Rec.uc0 ((v0Of D) w)) = 0 ∧ 2 ≤ (V0Rec.uO ((v0Of D) w)) <;> by_cases c2 : (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w)) <;> simp [c1, c2, Nat.ble_eq]
    have e1 : (∑ w ∈ (W34 D), if Nat.ble 3 (V1Rec.uO ((v1Of D) w)) = true then min (nw52c1 D) (V1Rec.r ((v1Of D) w)) else 0) = ∑ w ∈ (W34 D), if 3 ≤ (V1Rec.uO ((v1Of D) w)) then min (nw52c1 D) (V1Rec.r ((v1Of D) w)) else 0 := sum_congr rfl fun w _ => by by_cases c : 3 ≤ (V1Rec.uO ((v1Of D) w)) <;> simp [c, Nat.ble_eq]
    have e2 : (∑ y ∈ (Y D), if (((V2Rec.uc0 ((v2Of D) y)) == 0 && Nat.ble 2 (V2Rec.uO ((v2Of D) y))) || ((V2Rec.uc0 ((v2Of D) y)) == 1 && Nat.ble 3 (V2Rec.uO ((v2Of D) y)))) = true then min (nw52c1 D) ((V2Rec.r ((v2Of D) y)) - 1) else 0) = ∑ y ∈ (Y D), if ((V2Rec.uc0 ((v2Of D) y)) = 0 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y))) ∨ ((V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y))) then min (nw52c1 D) ((V2Rec.r ((v2Of D) y)) - 1) else 0 := sum_congr rfl fun y _ => by by_cases c1 : (V2Rec.uc0 ((v2Of D) y)) = 0 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) <;> by_cases c2 : (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) <;> simp [c1, c2, Nat.ble_eq]
    omega
  | wCa2 =>
    simp only [tagAllowed, Bool.and_eq_true] at hall; have hw := (SubA2State.ctx_w_eqs D) hctx hall.1; have h := (SubA2State.uw_compat_caps_sound D).2.2.2.2.2.2.2.1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g1_ite_neg D), (SubA2State.sum_g2_ite_neg D), sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.2.1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e0 : (∑ w ∈ (W012 D), if (((V0Rec.uc0 ((v0Of D) w)) == 0 && Nat.ble 2 (V0Rec.uO ((v0Of D) w))) || ((V0Rec.uc0 ((v0Of D) w)) == 1 && Nat.ble 3 (V0Rec.uO ((v0Of D) w)))) = true then min (nw52c1 D) (V0Rec.r ((v0Of D) w)) else 0) = ∑ w ∈ (W012 D), if ((V0Rec.uc0 ((v0Of D) w)) = 0 ∧ 2 ≤ (V0Rec.uO ((v0Of D) w))) ∨ ((V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w))) then min (nw52c1 D) (V0Rec.r ((v0Of D) w)) else 0 := sum_congr rfl fun w _ => by by_cases c1 : (V0Rec.uc0 ((v0Of D) w)) = 0 ∧ 2 ≤ (V0Rec.uO ((v0Of D) w)) <;> by_cases c2 : (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w)) <;> simp [c1, c2, Nat.ble_eq]
    have e1 : (∑ w ∈ (W34 D), if Nat.ble 3 (V1Rec.uO ((v1Of D) w)) = true then min (nw52c1 D) (V1Rec.r ((v1Of D) w)) else 0) = ∑ w ∈ (W34 D), if 3 ≤ (V1Rec.uO ((v1Of D) w)) then min (nw52c1 D) (V1Rec.r ((v1Of D) w)) else 0 := sum_congr rfl fun w _ => by by_cases c : 3 ≤ (V1Rec.uO ((v1Of D) w)) <;> simp [c, Nat.ble_eq]
    have e2 : (∑ y ∈ (Y D), if (((V2Rec.uc0 ((v2Of D) y)) == 0 && Nat.ble 2 (V2Rec.uO ((v2Of D) y))) || ((V2Rec.uc0 ((v2Of D) y)) == 1 && Nat.ble 3 (V2Rec.uO ((v2Of D) y)))) = true then min (nw52c1 D) ((V2Rec.r ((v2Of D) y)) - 1 + (V2Rec.fcap ((v2Of D) y))) else 0) = ∑ y ∈ (Y D), if ((V2Rec.uc0 ((v2Of D) y)) = 0 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y))) ∨ ((V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y))) then min (nw52c1 D) ((V2Rec.r ((v2Of D) y)) - 1 + (V2Rec.fcap ((v2Of D) y))) else 0 := sum_congr rfl fun y _ => by by_cases c1 : (V2Rec.uc0 ((v2Of D) y)) = 0 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) <;> by_cases c2 : (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) <;> simp [c1, c2, Nat.ble_eq]
    omega
  | wN3 =>
    simp only [tagAllowed, Bool.and_eq_true] at hall; have hw := (SubA2State.ctx_w_eqs D) hctx hall.1; have h := (SubA2State.uw_compat_caps_sound D).2.2.2.2.2.2.2.2.1
    have hnn : (Ctx.nhi1 ctx) + (Ctx.nw52c1 ctx) = (nm2 D) := by rw [hw.2.2.2.2.2.2.1, hw.2.2.2.1]; rfl
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g1_ite_neg D), sum_const_zero, mul_zero, add_zero, zero_add, hnn, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e1 : (∑ w ∈ (W34 D), if Nat.ble 3 (V1Rec.uO ((v1Of D) w)) = true then min (nm2 D) (V1Rec.r ((v1Of D) w)) else 0) = ∑ w ∈ (W34 D), if 3 ≤ (V1Rec.uO ((v1Of D) w)) then min (nm2 D) (V1Rec.r ((v1Of D) w)) else 0 := sum_congr rfl fun w _ => by by_cases c : 3 ≤ (V1Rec.uO ((v1Of D) w)) <;> simp [c, Nat.ble_eq]
    omega
  | wYr =>
    simp only [tagAllowed, Bool.and_eq_true] at hall; have hw := (SubA2State.ctx_w_eqs D) hctx hall.1; have h := (SubA2State.uw_compat_caps_sound D).2.2.2.2.2.2.2.2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g0_ite_pos D), sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.2.1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e2 : (∑ y ∈ (Y D), min ((if ((V2Rec.uc0 ((v2Of D) y)) == 1 && Nat.ble 3 (V2Rec.uO ((v2Of D) y))) = true then (nhi1 D) else 0) + (if ((V2Rec.uc0 ((v2Of D) y)) == 1 && Nat.ble 2 (V2Rec.uO ((v2Of D) y))) = true then (nw52c0 D) else 0) + (if (((V2Rec.uc0 ((v2Of D) y)) == 0 && Nat.ble 2 (V2Rec.uO ((v2Of D) y))) || ((V2Rec.uc0 ((v2Of D) y)) == 1 && Nat.ble 3 (V2Rec.uO ((v2Of D) y)))) = true then (nw52c1 D) else 0)) ((V2Rec.r ((v2Of D) y)) - 1)) =
        ∑ y ∈ (Y D), min ((if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) then (nhi1 D) else 0) + (if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) then (nw52c0 D) else 0) + (if ((V2Rec.uc0 ((v2Of D) y)) = 0 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y))) ∨ ((V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y))) then (nw52c1 D) else 0)) ((V2Rec.r ((v2Of D) y)) - 1) :=
      sum_congr rfl fun y _ => by by_cases c1 : (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) <;> by_cases c2 : (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) <;> by_cases c3 : (V2Rec.uc0 ((v2Of D) y)) = 0 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) <;> simp [c1, c2, c3, Nat.ble_eq]
    omega
  | wYra =>
    simp only [tagAllowed, Bool.and_eq_true] at hall; have hw := (SubA2State.ctx_w_eqs D) hctx hall.1; have h := (SubA2State.uw_compat_caps_sound D).2.2.2.2.2.2.2.2.2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g0_ite_pos D), sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.2.1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e2 : (∑ y ∈ (Y D), min ((if ((V2Rec.uc0 ((v2Of D) y)) == 1 && Nat.ble 3 (V2Rec.uO ((v2Of D) y))) = true then (nhi1 D) else 0) + (if ((V2Rec.uc0 ((v2Of D) y)) == 1 && Nat.ble 2 (V2Rec.uO ((v2Of D) y))) = true then (nw52c0 D) else 0) + (if (((V2Rec.uc0 ((v2Of D) y)) == 0 && Nat.ble 2 (V2Rec.uO ((v2Of D) y))) || ((V2Rec.uc0 ((v2Of D) y)) == 1 && Nat.ble 3 (V2Rec.uO ((v2Of D) y)))) = true then (nw52c1 D) else 0)) ((V2Rec.r ((v2Of D) y)) - 1 + (V2Rec.fcap ((v2Of D) y)))) =
        ∑ y ∈ (Y D), min ((if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) then (nhi1 D) else 0) + (if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) then (nw52c0 D) else 0) + (if ((V2Rec.uc0 ((v2Of D) y)) = 0 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y))) ∨ ((V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y))) then (nw52c1 D) else 0)) ((V2Rec.r ((v2Of D) y)) - 1 + (V2Rec.fcap ((v2Of D) y))) :=
      sum_congr rfl fun y _ => by by_cases c1 : (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) <;> by_cases c2 : (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) <;> by_cases c3 : (V2Rec.uc0 ((v2Of D) y)) = 0 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) <;> simp [c1, c2, c3, Nat.ble_eq]
    omega
  | wW3c =>
    simp only [tagAllowed, Bool.and_eq_true] at hall; have hw := (SubA2State.ctx_w_eqs D) hctx hall.1; have h := (SubA2State.uw_compat_caps_sound D).2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.2.2.2.2.1, hw.2.2.2.1, hw.2.2.1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e1 : (∑ w ∈ (W34 D), min ((if Nat.ble 3 (V1Rec.uO ((v1Of D) w)) = true then (nhi1 D) + (nw52c1 D) else 0) + (if Nat.ble 2 (V1Rec.uO ((v1Of D) w)) = true then (nw52c0 D) else 0)) (V1Rec.r ((v1Of D) w))) =
        ∑ w ∈ (W34 D), min ((if 3 ≤ (V1Rec.uO ((v1Of D) w)) then (nhi1 D) + (nw52c1 D) else 0) + (if 2 ≤ (V1Rec.uO ((v1Of D) w)) then (nw52c0 D) else 0)) (V1Rec.r ((v1Of D) w)) :=
      sum_congr rfl fun w _ => by by_cases c1 : 3 ≤ (V1Rec.uO ((v1Of D) w)) <;> by_cases c2 : 2 ≤ (V1Rec.uO ((v1Of D) w)) <;> simp [c1, c2, Nat.ble_eq]
    omega
  | wW0c =>
    simp only [tagAllowed, Bool.and_eq_true, beq_iff_eq] at hall; have hw := (SubA2State.ctx_w_eqs D) hctx hall.1
    have h := (SubA2State.uw_compat_caps_sound D).2.2.2.2.2.2.2.2.2.2.2.2 (by omega); simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.2.1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e0 : (∑ w ∈ (W012 D), if (!((V0Rec.isHi ((v0Of D) w)))) = true then min ((if ((V0Rec.uc0 ((v0Of D) w)) == 1 && Nat.ble 3 (V0Rec.uO ((v0Of D) w))) = true then (nhi1 D) else 0) + (if ((V0Rec.uc0 ((v0Of D) w)) == 1 && Nat.ble 2 (V0Rec.uO ((v0Of D) w))) = true then (nw52c0 D) else 0) + (if (((V0Rec.uc0 ((v0Of D) w)) == 0 && Nat.ble 2 (V0Rec.uO ((v0Of D) w))) || ((V0Rec.uc0 ((v0Of D) w)) == 1 && Nat.ble 3 (V0Rec.uO ((v0Of D) w)))) = true then (nw52c1 D) else 0)) (V0Rec.r ((v0Of D) w)) else 0) =
        ∑ w ∈ (W012 D), if (!(V0Rec.isHi ((v0Of D) w))) = true then min ((if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w)) then (nhi1 D) else 0) + (if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 2 ≤ (V0Rec.uO ((v0Of D) w)) then (nw52c0 D) else 0) + (if ((V0Rec.uc0 ((v0Of D) w)) = 0 ∧ 2 ≤ (V0Rec.uO ((v0Of D) w))) ∨ ((V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w))) then (nw52c1 D) else 0)) (V0Rec.r ((v0Of D) w)) else 0 :=
      sum_congr rfl fun w _ => by
        cases (V0Rec.isHi ((v0Of D) w))
        · by_cases c1 : (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w)) <;> by_cases c2 : (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 2 ≤ (V0Rec.uO ((v0Of D) w)) <;> by_cases c3 : (V0Rec.uc0 ((v0Of D) w)) = 0 ∧ 2 ≤ (V0Rec.uO ((v0Of D) w)) <;> simp [c1, c2, c3, Nat.ble_eq]
        · simp
    omega
  | wM2 =>
    simp only [tagAllowed, Bool.and_eq_true, Nat.ble_eq] at hall; have hw := (SubA2State.ctx_w_eqs D) hctx hall.1
    have h := ((SubA2State.uw_m2_c2_no2a_sound D).1 (by omega)).1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    have hlc : (if (Ctx.nm2 ctx) == 1 then 2 else if (Ctx.nm2 ctx) == 2 then 3 else 1) = (if (nm2 D) = 1 then 2 else if (nm2 D) = 2 then 3 else 1) := by rw [hw.2.2.2.2.2.2.2]; by_cases h1 : (nm2 D) = 1 <;> by_cases h2 : (nm2 D) = 2 <;> simp [h1, h2]
    have hrc : (if (Ctx.nm2 ctx) == 1 then 1 else if (Ctx.nm2 ctx) == 2 then 2 else 1) = (if (nm2 D) = 1 then 1 else if (nm2 D) = 2 then 2 else 1) := by rw [hw.2.2.2.2.2.2.2]; by_cases h1 : (nm2 D) = 1 <;> by_cases h2 : (nm2 D) = 2 <;> simp [h1, h2]
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g0_ite_pos D), sum_const_zero, mul_zero, add_zero, zero_add, hlc, hrc, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    set lc := if (nm2 D) = 1 then 2 else if (nm2 D) = 2 then 3 else 1
    set rc := if (nm2 D) = 1 then 1 else if (nm2 D) = 2 then 2 else 1
    have hm1 : (∑ w ∈ (W012 D), if (V0Rec.isM2 ((v0Of D) w)) then lc * (V0Rec.r ((v0Of D) w)) else 0) = lc * ∑ w ∈ (W012 D), if (V0Rec.isM2 ((v0Of D) w)) then (V0Rec.r ((v0Of D) w)) else 0 := by rw [mul_sum]; exact sum_congr rfl fun w _ => by split_ifs <;> ring
    have hm2 : (∑ o ∈ (O_cols D), rc * (V4Rec.yMissPos ((v4Of D) o))) = rc * ∑ o ∈ (O_cols D), (V4Rec.yMissPos ((v4Of D) o)) := (mul_sum _ _ _).symm
    have hZ : ((lc * ((∑ w ∈ (W012 D), if (V0Rec.isM2 ((v0Of D) w)) then (V0Rec.r ((v0Of D) w)) else 0) + (sc D) 8 + (sc D) 11 + (sc D) 12 + (sc D) 13) : Nat) : Int) ≤
        ((lc * ((sc D) 19 + (sc D) 20) : Nat) : Int) + ((rc * ∑ o ∈ (O_cols D), (V4Rec.yMissPos ((v4Of D) o)) : Nat) : Int) := by exact_mod_cast h
    rw [hm1, hm2]; push_cast at hZ ⊢; linarith
  | wC2 =>
    simp only [tagAllowed, Bool.and_eq_true, Nat.ble_eq] at hall; have hw := (SubA2State.ctx_w_eqs D) hctx hall.1
    have h := ((SubA2State.uw_m2_c2_no2a_sound D).1 (by omega)).2; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    have hlc : (if (Ctx.nm2 ctx) == 1 then 2 else if (Ctx.nm2 ctx) == 2 then 3 else 1) = (if (nm2 D) = 1 then 2 else if (nm2 D) = 2 then 3 else 1) := by rw [hw.2.2.2.2.2.2.2]; by_cases h1 : (nm2 D) = 1 <;> by_cases h2 : (nm2 D) = 2 <;> simp [h1, h2]
    have hrc : (if (Ctx.nm2 ctx) == 1 then 1 else if (Ctx.nm2 ctx) == 2 then 2 else 1) = (if (nm2 D) = 1 then 1 else if (nm2 D) = 2 then 2 else 1) := by rw [hw.2.2.2.2.2.2.2]; by_cases h1 : (nm2 D) = 1 <;> by_cases h2 : (nm2 D) = 2 <;> simp [h1, h2]
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g0_ite_pos D), sum_const_zero, mul_zero, add_zero, zero_add, hlc, hrc, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    set lc := if (nm2 D) = 1 then 2 else if (nm2 D) = 2 then 3 else 1
    set rc := if (nm2 D) = 1 then 1 else if (nm2 D) = 2 then 2 else 1
    have hm1 : (∑ w ∈ (W012 D), if (V0Rec.isM2 ((v0Of D) w)) then lc * (V0Rec.r ((v0Of D) w)) else 0) = lc * ∑ w ∈ (W012 D), if (V0Rec.isM2 ((v0Of D) w)) then (V0Rec.r ((v0Of D) w)) else 0 := by rw [mul_sum]; exact sum_congr rfl fun w _ => by split_ifs <;> ring
    have hm2 : (∑ o ∈ (O_cols D), rc * (V4Rec.cMissPos ((v4Of D) o))) = rc * ∑ o ∈ (O_cols D), (V4Rec.cMissPos ((v4Of D) o)) := (mul_sum _ _ _).symm
    have hZ : ((lc * ((∑ w ∈ (W012 D), if (V0Rec.isM2 ((v0Of D) w)) then (V0Rec.r ((v0Of D) w)) else 0) + (sc D) 8 + (sc D) 11 + (sc D) 12 + (sc D) 13) : Nat) : Int) ≤
        ((rc * ∑ o ∈ (O_cols D), (V4Rec.cMissPos ((v4Of D) o)) : Nat) : Int) := by exact_mod_cast h
    rw [hm1, hm2]; push_cast at hZ ⊢; linarith
  | wNo2 =>
    simp only [tagAllowed, Bool.and_eq_true, Nat.ble_eq] at hall; have hw := (SubA2State.ctx_w_eqs D) hctx hall.1
    have h := (SubA2State.uw_m2_c2_no2a_sound D).2 (by omega)
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e4 : (∑ o ∈ (O_cols D), if ((V4Rec.w012u ((v4Of D) o)) == 2) = true then 1 else 0) = ∑ o ∈ (O_cols D), if (V4Rec.w012u ((v4Of D) o)) = 2 then 1 else 0 := sum_congr rfl fun o _ => by by_cases c : (V4Rec.w012u ((v4Of D) o)) = 2 <;> simp [c]
    omega
  | yS2 =>
    obtain ⟨hwf, hy0, hy1, _⟩ := hctx.2.2.2.2.2.2.1 hall; have hw := (SubA2State.ctx_w_eqs D) hctx hwf; have h := (SubA2State.uy_sound D).1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.1, hw.2.2.2.1, hy0, hy1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | yP55 =>
    obtain ⟨_, hy0, hy1, _⟩ := hctx.2.2.2.2.2.2.1 hall; have h := (SubA2State.uy_sound D).2.1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hy0, hy1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | yPy0 =>
    obtain ⟨hwf, _, hy1, _⟩ := hctx.2.2.2.2.2.2.1 hall; have hw := (SubA2State.ctx_w_eqs D) hctx hwf; have h := (SubA2State.uy_sound D).2.2.1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.1, hy1, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | yPy1 =>
    obtain ⟨hwf, hy0, _, _⟩ := hctx.2.2.2.2.2.2.1 hall; have hw := (SubA2State.ctx_w_eqs D) hctx hwf; have h := (SubA2State.uy_sound D).2.2.2.1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hw.2.2.2.1, hy0, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | yP66 =>
    obtain ⟨_, _, _, hy6⟩ := hctx.2.2.2.2.2.2.1 hall; have h := (SubA2State.uy_sound D).2.2.2.2
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hy6, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | _ => simp at hmem

private lemma br_n2Mode0 {br : Branch}
    (hm : (match br with
      | Branch.n2Mode 0 | Branch.n2SamePre 0 | Branch.n2SameBC 0 .. | Branch.n2DiffPre 0
      | Branch.n2CO2 0 .. | Branch.n2ConnR 0 .. | Branch.n2ConnD 0 .. | Branch.n2MO1 0 .. | Branch.n2MO1R 0 .. => true
      | _ => false) = true) (h : (SubA2State.brValid D) br) : (SubA2State.brValid D) (Branch.n2Mode 0) := by
  cases br with
  | n2Mode m => cases m with | zero => exact h | succ _ => cases hm
  | n2SamePre m => cases m with | zero => exact h.1 | succ _ => cases hm
  | n2SameBC m _ _ => cases m with | zero => exact h.1.1 | succ _ => cases hm
  | n2DiffPre m => cases m with | zero => exact h.1 | succ _ => cases hm
  | n2CO2 m _ => cases m with | zero => exact h.1.1 | succ _ => cases hm
  | n2ConnR m _ _ _ _ _ => cases m with | zero => exact h.1.1.1 | succ _ => cases hm
  | n2ConnD m _ _ _ _ _ _ _ => cases m with | zero => exact h.1.1.1.1 | succ _ => cases hm
  | n2MO1 m _ => cases m with | zero => exact h.1.1 | succ _ => cases hm
  | n2MO1R m _ _ _ _ _ => cases m with | zero => exact h.1.1.1 | succ _ => cases hm
  | _ => cases hm

private lemma br_n2Mode1 {br : Branch}
    (hm : (match br with
      | Branch.n2Mode 1 | Branch.n2SamePre 1 | Branch.n2SameBC 1 .. | Branch.n2DiffPre 1
      | Branch.n2CO2 1 .. | Branch.n2ConnR 1 .. | Branch.n2ConnD 1 .. | Branch.n2MO1 1 .. | Branch.n2MO1R 1 .. => true
      | _ => false) = true) (h : (SubA2State.brValid D) br) : (SubA2State.brValid D) (Branch.n2Mode 1) := by
  cases br with
  | n2Mode m => cases m with | zero => cases hm | succ k => cases k with | zero => exact h | succ _ => cases hm
  | n2SamePre m => cases m with | zero => cases hm | succ k => cases k with | zero => exact h.1 | succ _ => cases hm
  | n2SameBC m _ _ => cases m with | zero => cases hm | succ k => cases k with | zero => exact h.1.1 | succ _ => cases hm
  | n2DiffPre m => cases m with | zero => cases hm | succ k => cases k with | zero => exact h.1 | succ _ => cases hm
  | n2CO2 m _ => cases m with | zero => cases hm | succ k => cases k with | zero => exact h.1.1 | succ _ => cases hm
  | n2ConnR m _ _ _ _ _ => cases m with | zero => cases hm | succ k => cases k with | zero => exact h.1.1.1 | succ _ => cases hm
  | n2ConnD m _ _ _ _ _ _ _ => cases m with | zero => cases hm | succ k => cases k with | zero => exact h.1.1.1.1 | succ _ => cases hm
  | n2MO1 m _ => cases m with | zero => cases hm | succ k => cases k with | zero => exact h.1.1 | succ _ => cases hm
  | n2MO1R m _ _ _ _ _ => cases m with | zero => cases hm | succ k => cases k with | zero => exact h.1.1.1 | succ _ => cases hm
  | _ => cases hm

private lemma br_n2Diff {br : Branch}
    (hm : (match br with
      | Branch.n2DiffPre _ | Branch.n2CO2 .. | Branch.n2ConnR .. | Branch.n2ConnD .. | Branch.n2MO1 .. | Branch.n2MO1R .. => true
      | _ => false) = true) (h : (SubA2State.brValid D) br) : ∃ m, (SubA2State.brValid D) (Branch.n2DiffPre m) := by
  cases br with
  | n2DiffPre m => exact ⟨m, h⟩
  | n2CO2 m _ => exact ⟨m, h.1⟩
  | n2ConnR m _ _ _ _ _ => exact ⟨m, h.1.1⟩
  | n2ConnD m _ _ _ _ _ _ _ => exact ⟨m, h.1.1.1⟩
  | n2MO1 m _ => exact ⟨m, h.1⟩
  | n2MO1R m _ _ _ _ _ => exact ⟨m, h.1.1⟩
  | _ => cases hm

private lemma br_n2CO2 {br : Branch} (co2 : Nat)
    (hm : (match br with
      | Branch.n2CO2 _ c | Branch.n2ConnR _ c .. | Branch.n2ConnD _ c .. => c == co2
      | _ => false) = true) (h : (SubA2State.brValid D) br) : ∃ m, (SubA2State.brValid D) (Branch.n2CO2 m co2) := by
  cases br with
  | n2CO2 m c => dsimp only at hm; rw [beq_iff_eq] at hm; subst c; exact ⟨m, h⟩
  | n2ConnR m c _ _ _ _ => dsimp only at hm; rw [beq_iff_eq] at hm; subst c; exact ⟨m, h.1⟩
  | n2ConnD m c _ _ _ _ _ _ => dsimp only at hm; rw [beq_iff_eq] at hm; subst c; exact ⟨m, h.1.1⟩
  | _ => cases hm

private lemma br_n3CO2 {br : Branch} (co2 : Nat)
    (hm : (match br with
      | Branch.n3CO2 c | Branch.n3E1 c | Branch.n3Hall c .. => c == co2
      | _ => false) = true) (h : (SubA2State.brValid D) br) : (SubA2State.brValid D) (Branch.n3CO2 co2) := by
  cases br with
  | n3CO2 c => dsimp only at hm; rw [beq_iff_eq] at hm; subst c; exact h
  | n3E1 c => dsimp only at hm; rw [beq_iff_eq] at hm; subst c; exact h.1
  | n3Hall c _ _ _ => dsimp only at hm; rw [beq_iff_eq] at hm; subst c; exact h.1
  | _ => cases hm

set_option maxHeartbeats 1200000 in
/-- Group D: all branch UBs (`b1*`, `m0*`, `m1*`, `s*`, `d*`, `h*`, `o*`, `t*`). -/
private lemma row_sound_br {ctx : Ctx} (hctx : (SubA2State.ctxValid D) ctx) (r : RowTag)
    (hall : tagAllowed ctx r = true)
    (hub : (RowTag.isUb r) = true)
    (hn1 : r ∉ [RowTag.uC2q, RowTag.uLp1, RowTag.uLp2, RowTag.uLp3, RowTag.uLp4, RowTag.uLp6, RowTag.uK6, RowTag.uCy, RowTag.uTc, RowTag.uMpd, RowTag.uMru,
      RowTag.uY35, RowTag.uWpd, RowTag.uWtd, RowTag.uWuf, RowTag.uFo1, RowTag.uFo3, RowTag.uFo4, RowTag.uFo5, RowTag.uTf1, RowTag.uTf2, RowTag.uTf3, RowTag.uTf4,
      RowTag.uTo1, RowTag.uTo2, RowTag.uTo3, RowTag.uCf1, RowTag.uCf2, RowTag.uCo2, RowTag.uCo3, RowTag.uTfc, RowTag.uTfq, RowTag.uToq, RowTag.uCfC, RowTag.uTfn, RowTag.uWto,
      RowTag.uCrL, RowTag.uR31, RowTag.uR32, RowTag.uR33, RowTag.uR34, RowTag.uR35, RowTag.uR01, RowTag.uR02, RowTag.uR03, RowTag.uR04, RowTag.uWy1, RowTag.uWy2,
      RowTag.uCr1, RowTag.uCr2, RowTag.uCr3, RowTag.uCr4, RowTag.uCr5, RowTag.uE2, RowTag.uFlc, RowTag.uEn1, RowTag.uR05, RowTag.uFp0, RowTag.uEp, RowTag.uN1c])
    (hn2 : r ∉ [RowTag.uC01, RowTag.uC02, RowTag.uC03, RowTag.uC04, RowTag.uC05, RowTag.uC06, RowTag.uS2, RowTag.uU04, RowTag.uU13, RowTag.uRu4,
      RowTag.uPw1, RowTag.uPw2, RowTag.uPw3, RowTag.uPw4, RowTag.uPy1, RowTag.uPy2, RowTag.uPy3, RowTag.uPy4, RowTag.uPy5, RowTag.uPy6, RowTag.uPy7, RowTag.uPy8, RowTag.uPy9, RowTag.uPyA,
      RowTag.uP55, RowTag.uP66, RowTag.uLo1, RowTag.uLo2, RowTag.uNy1, RowTag.uNy2, RowTag.uL0, RowTag.uL3, RowTag.uHiy])
    (hn3 : r ∉ [RowTag.wRc0, RowTag.wTf0, RowTag.wTf1, RowTag.wLc0, RowTag.wPc1, RowTag.wPc0, RowTag.wPc2, RowTag.wPc6, RowTag.wP0, RowTag.wLin,
      RowTag.wCr1, RowTag.wCa1, RowTag.wCr6, RowTag.wCr0, RowTag.wCa0, RowTag.wCy0, RowTag.wCr2, RowTag.wCa2, RowTag.wN3, RowTag.wYr, RowTag.wYra, RowTag.wW3c, RowTag.wW0c,
      RowTag.wM2, RowTag.wC2, RowTag.wNo2, RowTag.yS2, RowTag.yP55, RowTag.yPy0, RowTag.yPy1, RowTag.yP66]) :
    (SubA2State.rowLhs D) ctx r ≤ pnVal (evalRhs ctx r) := by
  have hbr := hctx.2.2.2.2.2.2.2.2
  have hnhw := hctx.2.2.2.1
  have hbr_w : (Ctx.br ctx) ≠ Branch.none → (Ctx.wFixed ctx) = true := fun hne => (hctx.2.2.2.2.2.2.1 (hctx.2.2.2.2.2.2.2.1 hne)).1
  cases r with
  | b1Fb =>
    have hfb : ((F_cols D).filter fun f => (V3Rec.py1 ((v3Of D) f)) = 1 ∧ (V3Rec.b ((v3Of D) f)) < 2).card = 0 := by
      dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr
      case n1R r1v r2v =>
        have hw := (SubA2State.ctx_w_eqs D) hctx (hbr_w (by simp [hbc]))
        simp only [tagAllowed, Bool.and_eq_true, beq_iff_eq] at hall; exact hbr.2.2.2 (hw.2.2.2.2.2.1 ▸ hall.1) hall.2
      case n1D r1v r2v dYv =>
        have hw := (SubA2State.ctx_w_eqs D) hctx (hbr_w (by simp [hbc]))
        simp only [tagAllowed, Bool.and_eq_true, beq_iff_eq] at hall; exact hbr.1.2.2.2 (hw.2.2.2.2.2.1 ▸ hall.1) hall.2
      all_goals cases hall
    rw [← sum_ite_one_eq_card] at hfb
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e3 : (∑ f ∈ (F_cols D), if ((V3Rec.py1 ((v3Of D) f)) == 1 && Nat.blt (V3Rec.b ((v3Of D) f)) 2) = true then 1 else 0) = ∑ f ∈ (F_cols D), if (V3Rec.py1 ((v3Of D) f)) = 1 ∧ (V3Rec.b ((v3Of D) f)) < 2 then 1 else 0 :=
      sum_congr rfl fun f _ => by by_cases c1 : (V3Rec.py1 ((v3Of D) f)) = 1 <;> by_cases c2 : (V3Rec.b ((v3Of D) f)) < 2 <;> simp [c1, c2, Nat.blt_eq]
    omega
  | b1Cov r1 r2 dY =>
    dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr
    case n1D r1v r2v dYv =>
      have hw := (SubA2State.ctx_w_eqs D) hctx (hbr_w (by simp [hbc]))
      simp only [tagAllowed, Bool.and_eq_true, beq_iff_eq] at hall; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hall
      have h := hbr.2.2; rw [← sum_ite_one_eq_card] at h
      have hnm : (if (Ctx.nm2 ctx) == 1 then 2 else 1) = (if (nm2 D) = 1 then 2 else 1) := by rw [hw.2.2.2.2.2.2.2]; by_cases c : (nm2 D) = 1 <;> simp [c]
      rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hnm, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
      have e4 : (∑ o ∈ (O_cols D), if (Nat.ble (V4Rec.w012u ((v4Of D) o)) 1 && Nat.ble r1 (1 + (V4Rec.w012u ((v4Of D) o))) && Nat.ble r2 (V4Rec.w34u ((v4Of D) o)) && Nat.ble dY (V4Rec.yO ((v4Of D) o))) = true then 1 else 0) =
          ∑ o ∈ (O_cols D), if (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧ r2 ≤ (V4Rec.w34u ((v4Of D) o)) ∧ dY ≤ (V4Rec.yO ((v4Of D) o)) then 1 else 0 :=
        sum_congr rfl fun o _ => by by_cases c : (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧ r2 ≤ (V4Rec.w34u ((v4Of D) o)) ∧ dY ≤ (V4Rec.yO ((v4Of D) o)) <;> simp [c, Nat.ble_eq, and_assoc]
      omega
    all_goals cases hall
  | m0R1 =>
    have hm0 := D.br_n2Mode0 hall hbr; have h := ((SubA2State.n2_mode0_sound D) hm0.1 (hm0.2.2.1 rfl)).1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | m0R2 =>
    have hm0 := D.br_n2Mode0 hall hbr; have h := ((SubA2State.n2_mode0_sound D) hm0.1 (hm0.2.2.1 rfl)).1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | m0To =>
    have hm0 := D.br_n2Mode0 hall hbr; have h := ((SubA2State.n2_mode0_sound D) hm0.1 (hm0.2.2.1 rfl)).2.1; rw [← sum_ite_one_eq_card] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e4 : (∑ o ∈ (O_cols D), if ((V4Rec.cw012t ((v4Of D) o)) == 1) = true then 2 else 0) = 2 * ∑ o ∈ (O_cols D), if (V4Rec.cw012t ((v4Of D) o)) = 1 then 1 else 0 := by rw [mul_sum]; exact sum_congr rfl fun o _ => by by_cases c : (V4Rec.cw012t ((v4Of D) o)) = 1 <;> simp [c]
    omega
  | m0Co =>
    have hm0 := D.br_n2Mode0 hall hbr; have h := ((SubA2State.n2_mode0_sound D) hm0.1 (hm0.2.2.1 rfl)).2.2.1; rw [← sum_ite_one_eq_card] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e4 : (∑ o ∈ (O_cols D), if ((V4Rec.cw012t ((v4Of D) o)) == 1 && (V4Rec.cwCrt ((v4Of D) o)) == 2) = true then 2 else 0) = 2 * ∑ o ∈ (O_cols D), if (V4Rec.cw012t ((v4Of D) o)) = 1 ∧ (V4Rec.cwCrt ((v4Of D) o)) = 2 then 1 else 0 := by rw [mul_sum]; exact sum_congr rfl fun o _ => by by_cases c : (V4Rec.cw012t ((v4Of D) o)) = 1 ∧ (V4Rec.cwCrt ((v4Of D) o)) = 2 <;> simp [c]
    omega
  | m0E2 =>
    have hm0 := D.br_n2Mode0 hall hbr; have h := ((SubA2State.n2_mode0_sound D) hm0.1 (hm0.2.2.1 rfl)).2.2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e0 : (∑ w ∈ (W012 D), if (!((V0Rec.isHi ((v0Of D) w)))) = true then (V0Rec.r ((v0Of D) w)) else 0) = ∑ w ∈ (W012 D), if (!(V0Rec.isHi ((v0Of D) w))) = true then (V0Rec.r ((v0Of D) w)) else 0 := sum_congr rfl fun w _ => by cases (V0Rec.isHi ((v0Of D) w)) <;> rfl
    omega
  | m0V1 =>
    have hm0 := D.br_n2Mode0 hall hbr; have h := ((SubA2State.n2_mode0_sound D) hm0.1 (hm0.2.2.1 rfl)).2.2.2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e0 : (∑ w ∈ (W012 D), if (!((V0Rec.isHi ((v0Of D) w)))) = true then (V0Rec.r ((v0Of D) w)) + (V0Rec.td ((v0Of D) w)) else 0) = ∑ w ∈ (W012 D), if (!(V0Rec.isHi ((v0Of D) w))) = true then (V0Rec.r ((v0Of D) w)) + (V0Rec.td ((v0Of D) w)) else 0 := sum_congr rfl fun w _ => by cases (V0Rec.isHi ((v0Of D) w)) <;> rfl
    have e3 : (∑ f ∈ (F_cols D), ((V3Rec.cwCrt ((v3Of D) f)) + if (V3Rec.cwCrt ((v3Of D) f)) == 0 then (V3Rec.w012t ((v3Of D) f)) + (V3Rec.py1 ((v3Of D) f)) - 2 else 0)) = ∑ f ∈ (F_cols D), ((V3Rec.cwCrt ((v3Of D) f)) + if (V3Rec.cwCrt ((v3Of D) f)) = 0 then (V3Rec.w012t ((v3Of D) f)) + (V3Rec.py1 ((v3Of D) f)) - 2 else 0) := sum_congr rfl fun f _ => by by_cases c : (V3Rec.cwCrt ((v3Of D) f)) = 0 <;> simp [c]
    omega
  | m0Cr =>
    have hm0 := D.br_n2Mode0 hall hbr; have h := ((SubA2State.n2_mode0_sound D) hm0.1 (hm0.2.2.1 rfl)).2.2.2.2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e0 : (∑ w ∈ (W012 D), if (!((V0Rec.isHi ((v0Of D) w)))) = true then (V0Rec.r ((v0Of D) w)) else 0) = ∑ w ∈ (W012 D), if (!(V0Rec.isHi ((v0Of D) w))) = true then (V0Rec.r ((v0Of D) w)) else 0 := sum_congr rfl fun w _ => by cases (V0Rec.isHi ((v0Of D) w)) <;> rfl
    have e1 : (∑ w ∈ (W34 D), if Nat.ble 1 (V1Rec.r ((v1Of D) w)) = true then 2 else 0) = ∑ w ∈ (W34 D), if 1 ≤ (V1Rec.r ((v1Of D) w)) then 2 else 0 := sum_congr rfl fun w _ => by by_cases c : 1 ≤ (V1Rec.r ((v1Of D) w)) <;> simp [c, Nat.ble_eq]
    omega
  | m0Ln =>
    simp only [tagAllowed, Bool.and_eq_true] at hall; have hm0 := D.br_n2Mode0 hall.2 hbr
    have h := ((SubA2State.n2_mode0_sound D) hm0.1 (hm0.2.2.1 rfl)).2.2.2.2.2.2; rw [← sum_ite_one_eq_card] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e3 : (∑ f ∈ (F_cols D), if ((V3Rec.py1 ((v3Of D) f)) == 1 && Nat.ble 1 (V3Rec.cw012 ((v3Of D) f))) = true then 1 else 0) = ∑ f ∈ (F_cols D), if (V3Rec.py1 ((v3Of D) f)) = 1 ∧ 1 ≤ (V3Rec.cw012 ((v3Of D) f)) then 1 else 0 := sum_congr rfl fun f _ => by by_cases c1 : (V3Rec.py1 ((v3Of D) f)) = 1 <;> by_cases c2 : 1 ≤ (V3Rec.cw012 ((v3Of D) f)) <;> simp [c1, c2, Nat.ble_eq]
    omega
  | m1R1 =>
    simp only [tagAllowed, Bool.and_eq_true] at hall; have hm1 := D.br_n2Mode1 hall.2 hbr
    obtain ⟨hw0c, hw1c, w0, hw0, w1, hw1, he⟩ := hm1.2.2.2 rfl
    have h := ((SubA2State.n2_mode1_sound D) hm1.1 hw0c hw1c hw0 hw1 he).1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | m1R2 =>
    simp only [tagAllowed, Bool.and_eq_true] at hall; have hm1 := D.br_n2Mode1 hall.2 hbr
    obtain ⟨hw0c, hw1c, w0, hw0, w1, hw1, he⟩ := hm1.2.2.2 rfl
    have h := ((SubA2State.n2_mode1_sound D) hm1.1 hw0c hw1c hw0 hw1 he).1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | m1No =>
    simp only [tagAllowed, Bool.and_eq_true] at hall; have hm1 := D.br_n2Mode1 hall.2 hbr
    obtain ⟨hw0c, hw1c, w0, hw0, w1, hw1, he⟩ := hm1.2.2.2 rfl
    have h := ((SubA2State.n2_mode1_sound D) hm1.1 hw0c hw1c hw0 hw1 he).2.2.1
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e4 : (∑ o ∈ (O_cols D), if ((V4Rec.w012u ((v4Of D) o)) == 2) = true then 1 else 0) = ∑ o ∈ (O_cols D), if (V4Rec.w012u ((v4Of D) o)) = 2 then 1 else 0 := sum_congr rfl fun o _ => by by_cases c : (V4Rec.w012u ((v4Of D) o)) = 2 <;> simp [c]
    omega
  | m1E1 =>
    simp only [tagAllowed, Bool.and_eq_true] at hall; have hm1 := D.br_n2Mode1 hall.2 hbr
    obtain ⟨hw0c, hw1c, w0, hw0, w1, hw1, he⟩ := hm1.2.2.2 rfl
    have h := ((SubA2State.n2_mode1_sound D) hm1.1 hw0c hw1c hw0 hw1 he).2.1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | m1Dc =>
    simp only [tagAllowed, Bool.and_eq_true] at hall; have hm1 := D.br_n2Mode1 hall.2 hbr
    obtain ⟨hw0c, hw1c, w0, hw0, w1, hw1, he⟩ := hm1.2.2.2 rfl
    have h := ((SubA2State.n2_mode1_sound D) hm1.1 hw0c hw1c hw0 hw1 he).2.2.2.2.1
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]
    simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    omega
  | m1Dy =>
    simp only [tagAllowed, Bool.and_eq_true] at hall; have hm1 := D.br_n2Mode1 hall.2 hbr
    obtain ⟨hw0c, hw1c, w0, hw0, w1, hw1, he⟩ := hm1.2.2.2 rfl
    have h := ((SubA2State.n2_mode1_sound D) hm1.1 hw0c hw1c hw0 hw1 he).2.2.2.2.2
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]
    simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    omega
  | sU0b =>
    have hpre : ∃ m, (SubA2State.brValid D) (Branch.n2SamePre m) := by dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr <;> first | exact ⟨_, hbr⟩ | exact ⟨_, hbr.1⟩ | cases hall
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := hpre; rw [← sum_ite_one_eq_card] at h
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e4 : (∑ o ∈ (O_cols D), if ((V4Rec.w012u ((v4Of D) o)) == 0) = true then 1 else 0) = ∑ o ∈ (O_cols D), if (V4Rec.w012u ((v4Of D) o)) = 0 then 1 else 0 := sum_congr rfl fun o _ => by by_cases c : (V4Rec.w012u ((v4Of D) o)) = 0 <;> simp [c]
    omega
  | sE0 =>
    have hpre : ∃ m, (SubA2State.brValid D) (Branch.n2SamePre m) := by dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr <;> first | exact ⟨_, hbr⟩ | exact ⟨_, hbr.1⟩ | cases hall
    obtain ⟨_, hm, hnm, w1, hw1, w2, hw2, hne, os, hos, hn1, hn2, _⟩ := hpre
    have h := (SubA2State.n2_same_e0o_sound D) hm.1 hnm hw1 hw2 hne hos hn1 hn2
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
  | sEx bv cv =>
    dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr
    case n2SameBC m b c =>
      simp only [tagAllowed, Bool.and_eq_true, beq_iff_eq] at hall; obtain ⟨⟨_, rfl⟩, rfl⟩ := hall
      have h := hbr.2.1; rw [← sum_ite_one_eq_card] at h
      rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
      have e4 : (∑ o ∈ (O_cols D), if ((V4Rec.w012u ((v4Of D) o)) == 0 && (V4Rec.w34u ((v4Of D) o)) == bv && (V4Rec.yO ((v4Of D) o)) == cv) = true then 1 else 0) =
          ∑ o ∈ (O_cols D), if (V4Rec.w012u ((v4Of D) o)) = 0 ∧ (V4Rec.w34u ((v4Of D) o)) = bv ∧ (V4Rec.yO ((v4Of D) o)) = cv then 1 else 0 :=
        sum_congr rfl fun o _ => by by_cases c : (V4Rec.w012u ((v4Of D) o)) = 0 ∧ (V4Rec.w34u ((v4Of D) o)) = bv ∧ (V4Rec.yO ((v4Of D) o)) = cv <;> simp [c, and_assoc]
      omega
    all_goals cases hall
  | sS2 =>
    dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr
    case n2SameBC => have h := hbr.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbc, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
    all_goals cases hall
  | sSy =>
    dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr
    case n2SameBC =>
      have h := hbr.2.2.2.1; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
      rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g0_ite_pos D), sum_const_zero, mul_zero, add_zero, zero_add, hbc, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
    all_goals cases hall
  | sB1 =>
    dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr
    case n2SameBC m b c =>
      cases b with
      | zero => cases hall
      | succ k =>
        cases k with
        | zero =>
          have h := hbr.2.2.2.2 rfl; rw [← sum_ite_one_eq_card] at h
          rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
          have e1 : (∑ w ∈ (W34 D), if (Nat.ble 2 (V1Rec.r ((v1Of D) w)) && Nat.ble 2 (V1Rec.uO ((v1Of D) w))) = true then 1 else 0) = ∑ w ∈ (W34 D), if 2 ≤ (V1Rec.r ((v1Of D) w)) ∧ 2 ≤ (V1Rec.uO ((v1Of D) w)) then 1 else 0 :=
            sum_congr rfl fun w _ => by by_cases c : 2 ≤ (V1Rec.r ((v1Of D) w)) ∧ 2 ≤ (V1Rec.uO ((v1Of D) w)) <;> simp [c, Nat.ble_eq]
          omega
        | succ _ => cases hall
    all_goals cases hall
  | dC2o =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _⟩ := D.br_n2Diff hall hbr; rw [← sum_ite_one_eq_card] at h
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e4 : (∑ o ∈ (O_cols D), if Nat.ble (V4Rec.w012u ((v4Of D) o)) 1 = true then 1 else 0) = ∑ o ∈ (O_cols D), if (V4Rec.w012u ((v4Of D) o)) ≤ 1 then 1 else 0 := sum_congr rfl fun o _ => by by_cases c : (V4Rec.w012u ((v4Of D) o)) ≤ 1 <;> simp [c, Nat.ble_eq]
    omega
  | dDyo =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := D.br_n2Diff hall hbr; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g0_ite_pos D), sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e4 : (∑ o ∈ (O_cols D), if Nat.ble (V4Rec.w012u ((v4Of D) o)) 1 = true then (V4Rec.yO ((v4Of D) o)) else 0) = ∑ o ∈ (O_cols D), if (V4Rec.w012u ((v4Of D) o)) ≤ 1 then (V4Rec.yO ((v4Of D) o)) else 0 := sum_congr rfl fun o _ => by by_cases c : (V4Rec.w012u ((v4Of D) o)) ≤ 1 <;> simp [c, Nat.ble_eq]
    omega
  | dD3y =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := D.br_n2Diff hall hbr; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g0_ite_pos D), sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e4 : (∑ o ∈ (O_cols D), if Nat.ble (V4Rec.w012u ((v4Of D) o)) 1 = true then (V4Rec.w34u ((v4Of D) o)) + (V4Rec.yO ((v4Of D) o)) else 0) = ∑ o ∈ (O_cols D), if (V4Rec.w012u ((v4Of D) o)) ≤ 1 then (V4Rec.w34u ((v4Of D) o)) + (V4Rec.yO ((v4Of D) o)) else 0 := sum_congr rfl fun o _ => by by_cases c : (V4Rec.w012u ((v4Of D) o)) ≤ 1 <;> simp [c, Nat.ble_eq]
    omega
  | dHic c =>
    have hmc : (match (Ctx.br ctx) with | Branch.n2CO2 _ co2 | Branch.n2ConnR _ co2 .. | Branch.n2ConnD _ co2 .. => co2 == c | _ => false) = true := by
      dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall <;> simp [tagAllowed, Bool.and_eq_true, beq_iff_eq] at hall ⊢; all_goals exact hall.2.symm
    obtain ⟨_, _, _, h, _, _⟩ := D.br_n2CO2 c hmc hbr; rw [← sum_ite_one_eq_card] at h
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e4 : (∑ o ∈ (O_cols D), if Nat.blt c (V4Rec.cMissPos ((v4Of D) o)) = true then 1 else 0) = ∑ o ∈ (O_cols D), if c < (V4Rec.cMissPos ((v4Of D) o)) then 1 else 0 := sum_congr rfl fun o _ => by by_cases hc : c < (V4Rec.cMissPos ((v4Of D) o)) <;> simp [hc, Nat.blt_eq]
    omega
  | dLoc c =>
    have hmc : (match (Ctx.br ctx) with | Branch.n2CO2 _ co2 | Branch.n2ConnR _ co2 .. | Branch.n2ConnD _ co2 .. => co2 == c | _ => false) = true := by
      dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall <;> simp [tagAllowed, Bool.and_eq_true, beq_iff_eq] at hall ⊢; all_goals exact hall.2.symm
    obtain ⟨_, _, _, _, h, _⟩ := D.br_n2CO2 c hmc hbr; rw [← sum_ite_one_eq_card] at h
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e4 : (∑ o ∈ (O_cols D), if Nat.blt (V4Rec.cMissPos ((v4Of D) o)) c = true then 1 else 0) = ∑ o ∈ (O_cols D), if (V4Rec.cMissPos ((v4Of D) o)) < c then 1 else 0 := sum_congr rfl fun o _ => by by_cases hc : (V4Rec.cMissPos ((v4Of D) o)) < c <;> simp [hc, Nat.blt_eq]
    omega
  | dCo2 =>
    dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr
    case n2CO2 m co2 =>
      have hw := (SubA2State.ctx_w_eqs D) hctx (hbr_w (by simp [hbc])); have h := hbr.2.2.2.2; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
      rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g0_ite_pos D), sum_const_zero, mul_zero, add_zero, zero_add, hbc, hw.2.2.2.2.2.2.2, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
    case n2ConnR m co2 _ _ _ _ =>
      have hw := (SubA2State.ctx_w_eqs D) hctx (hbr_w (by simp [hbc])); have h := hbr.1.2.2.2.2; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
      rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g0_ite_pos D), sum_const_zero, mul_zero, add_zero, zero_add, hbc, hw.2.2.2.2.2.2.2, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
    case n2ConnD m co2 _ _ _ _ _ _ =>
      have hw := (SubA2State.ctx_w_eqs D) hctx (hbr_w (by simp [hbc])); have h := hbr.1.1.2.2.2.2; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
      rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g0_ite_pos D), sum_const_zero, mul_zero, add_zero, zero_add, hbc, hw.2.2.2.2.2.2.2, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
    all_goals cases hall
  | hC0 =>
    dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr
    case n2ConnR => have h := hbr.2.2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbc, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
    case n2ConnD => have h := hbr.1.2.2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbc, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
    all_goals cases hall
  | hC1 =>
    dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr
    case n2ConnR => have h := hbr.2.2.2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbc, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
    case n2ConnD => have h := hbr.1.2.2.2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbc, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
    all_goals cases hall
  | hS0 r1 r2 dY =>
    dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr
    case n2ConnD m co2 r1_0 r1_1 r2_0 r2_1 d0v d1v =>
      simp only [tagAllowed, Bool.and_eq_true, beq_iff_eq] at hall; obtain ⟨⟨⟨_, hr1⟩, hr2⟩, hdY⟩ := hall; rw [hr1, hr2, hdY]
      have h := hbr.2.2.2.1; rw [← sum_ite_one_eq_card] at h
      rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
      have e4 : (∑ o ∈ (O_cols D), if (Nat.ble (V4Rec.w012u ((v4Of D) o)) 1 && Nat.ble r1_0 (1 + (V4Rec.w012u ((v4Of D) o))) && Nat.ble r2_0 (V4Rec.w34u ((v4Of D) o)) && Nat.ble (d0v - r1_0 - r2_0) (V4Rec.yO ((v4Of D) o))) = true then 1 else 0) =
          ∑ o ∈ (O_cols D), if (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1_0 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧ r2_0 ≤ (V4Rec.w34u ((v4Of D) o)) ∧ d0v - r1_0 - r2_0 ≤ (V4Rec.yO ((v4Of D) o)) then 1 else 0 :=
        sum_congr rfl fun o _ => by by_cases c : (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1_0 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧ r2_0 ≤ (V4Rec.w34u ((v4Of D) o)) ∧ d0v - r1_0 - r2_0 ≤ (V4Rec.yO ((v4Of D) o)) <;> simp [c, Nat.ble_eq, and_assoc]
      omega
    all_goals cases hall
  | hS1 r1 r2 dY =>
    dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr
    case n2ConnD m co2 r1_0 r1_1 r2_0 r2_1 d0v d1v =>
      simp only [tagAllowed, Bool.and_eq_true, beq_iff_eq] at hall; obtain ⟨⟨⟨_, hr1⟩, hr2⟩, hdY⟩ := hall; rw [hr1, hr2, hdY]
      have h := hbr.2.2.2.2.1; rw [← sum_ite_one_eq_card] at h
      rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
      have e4 : (∑ o ∈ (O_cols D), if (Nat.ble (V4Rec.w012u ((v4Of D) o)) 1 && Nat.ble r1_1 (1 + (V4Rec.w012u ((v4Of D) o))) && Nat.ble r2_1 (V4Rec.w34u ((v4Of D) o)) && Nat.ble (d1v - r1_1 - r2_1) (V4Rec.yO ((v4Of D) o))) = true then 1 else 0) =
          ∑ o ∈ (O_cols D), if (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1_1 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧ r2_1 ≤ (V4Rec.w34u ((v4Of D) o)) ∧ d1v - r1_1 - r2_1 ≤ (V4Rec.yO ((v4Of D) o)) then 1 else 0 :=
        sum_congr rfl fun o _ => by by_cases c : (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ r1_1 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧ r2_1 ≤ (V4Rec.w34u ((v4Of D) o)) ∧ d1v - r1_1 - r2_1 ≤ (V4Rec.yO ((v4Of D) o)) <;> simp [c, Nat.ble_eq, and_assoc]
      omega
    all_goals cases hall
  | hSu =>
    dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr
    case n2ConnD m co2 r1_0 r1_1 r2_0 r2_1 d0v d1v =>
      cases m with
      | zero => cases hall
      | succ k =>
        cases k with
        | zero =>
          have hall_o := hbr.2.2.2.2.2 rfl
          have h0 : ∑ o ∈ (O_cols D), (if ((Nat.ble (V4Rec.w012u ((v4Of D) o)) 1 && Nat.ble r1_0 (1 + (V4Rec.w012u ((v4Of D) o))) && Nat.ble r2_0 (V4Rec.w34u ((v4Of D) o)) && Nat.ble (d0v - r1_0 - r2_0) (V4Rec.yO ((v4Of D) o))) ||
              (Nat.ble (V4Rec.w012u ((v4Of D) o)) 1 && Nat.ble r1_1 (1 + (V4Rec.w012u ((v4Of D) o))) && Nat.ble r2_1 (V4Rec.w34u ((v4Of D) o)) && Nat.ble (d1v - r1_1 - r2_1) (V4Rec.yO ((v4Of D) o)))) = true then 0 else 1) = 0 :=
            sum_eq_zero fun o ho => by
              rcases hall_o o ho with h1 | h2
              · have ht : (Nat.ble (V4Rec.w012u ((v4Of D) o)) 1 && Nat.ble r1_0 (1 + (V4Rec.w012u ((v4Of D) o))) && Nat.ble r2_0 (V4Rec.w34u ((v4Of D) o)) && Nat.ble (d0v - r1_0 - r2_0) (V4Rec.yO ((v4Of D) o))) = true := by simp [Nat.ble_eq, h1]
                simp [ht]
              · have ht : (Nat.ble (V4Rec.w012u ((v4Of D) o)) 1 && Nat.ble r1_1 (1 + (V4Rec.w012u ((v4Of D) o))) && Nat.ble r2_1 (V4Rec.w34u ((v4Of D) o)) && Nat.ble (d1v - r1_1 - r2_1) (V4Rec.yO ((v4Of D) o))) = true := by simp [Nat.ble_eq, h2]
                simp [ht]
          rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, hbc, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
        | succ _ => cases hall
    all_goals cases hall
  | oEx m1 =>
    dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr
    case n2MO1 m mo1 =>
      simp only [tagAllowed, Bool.and_eq_true, beq_iff_eq] at hall; obtain ⟨_, rfl⟩ := hall
      have h := hbr.2.2.1; rw [← sum_ite_one_eq_card] at h
      rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
      have e4 : (∑ o ∈ (O_cols D), if (Nat.ble (V4Rec.w012u ((v4Of D) o)) 1 && (V4Rec.yO ((v4Of D) o)) == m1) = true then 1 else 0) = ∑ o ∈ (O_cols D), if (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ (V4Rec.yO ((v4Of D) o)) = m1 then 1 else 0 :=
        sum_congr rfl fun o _ => by by_cases c : (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ (V4Rec.yO ((v4Of D) o)) = m1 <;> simp [c, Nat.ble_eq]
      omega
    case n2MO1R m mo1 _ _ _ _ =>
      simp only [tagAllowed, Bool.and_eq_true, beq_iff_eq] at hall; obtain ⟨_, rfl⟩ := hall
      have h := hbr.1.2.2.1; rw [← sum_ite_one_eq_card] at h
      rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
      have e4 : (∑ o ∈ (O_cols D), if (Nat.ble (V4Rec.w012u ((v4Of D) o)) 1 && (V4Rec.yO ((v4Of D) o)) == m1) = true then 1 else 0) = ∑ o ∈ (O_cols D), if (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ (V4Rec.yO ((v4Of D) o)) = m1 then 1 else 0 :=
        sum_congr rfl fun o _ => by by_cases c : (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ (V4Rec.yO ((v4Of D) o)) = m1 <;> simp [c, Nat.ble_eq]
      omega
    all_goals cases hall
  | oMo =>
    dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr
    case n2MO1 =>
      have h := hbr.2.2.2; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
      rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g0_ite_pos D), sum_const_zero, mul_zero, add_zero, zero_add, hbc, hnhw, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
    case n2MO1R =>
      have h := hbr.1.2.2.2; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
      rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g0_ite_pos D), sum_const_zero, mul_zero, add_zero, zero_add, hbc, hnhw, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
    all_goals cases hall
  | oFb =>
    dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr
    case n2MO1R m mo1 r1_0 r1_1 r2_0 r2_1 =>
      simp only [tagAllowed, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hall
      have h := hbr.2.2.2 hall.2; rw [← sum_ite_one_eq_card] at h
      rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
      have e3 : (∑ f ∈ (F_cols D), if ((V3Rec.py1 ((v3Of D) f)) == 2 && Nat.blt (V3Rec.b ((v3Of D) f)) 2) = true then 1 else 0) = ∑ f ∈ (F_cols D), if (V3Rec.py1 ((v3Of D) f)) = 2 ∧ (V3Rec.b ((v3Of D) f)) < 2 then 1 else 0 :=
        sum_congr rfl fun f _ => by by_cases c1 : (V3Rec.py1 ((v3Of D) f)) = 2 <;> by_cases c2 : (V3Rec.b ((v3Of D) f)) < 2 <;> simp [c1, c2, Nat.blt_eq]
      omega
    all_goals cases hall
  | tWco =>
    have h3 : (SubA2State.nhw D) = 3 := by dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr <;> first | exact hbr.1 | exact hbr.1.1 | cases hall
    have h := (SubA2State.n3_wco_sound D) h3
    rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e4 : (∑ o ∈ (O_cols D), if Nat.ble (V4Rec.w012u ((v4Of D) o)) 2 = true then (2 - (V4Rec.w012u ((v4Of D) o))) * (V4Rec.covO ((v4Of D) o)) else 0) =
        ∑ o ∈ (O_cols D), if (V4Rec.w012u ((v4Of D) o)) ≤ 2 then (2 - (V4Rec.w012u ((v4Of D) o))) * (V4Rec.covO ((v4Of D) o)) else 0 :=
      sum_congr rfl fun o _ => by by_cases c : (V4Rec.w012u ((v4Of D) o)) ≤ 2 <;> simp [c, Nat.ble_eq]
    omega
  | tHic c =>
    have hmc : (match (Ctx.br ctx) with | Branch.n3CO2 co2 | Branch.n3E1 co2 | Branch.n3Hall co2 .. => co2 == c | _ => false) = true := by
      dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall <;> simp [tagAllowed, Bool.and_eq_true, beq_iff_eq] at hall ⊢; all_goals exact hall.2.symm
    have h := (D.br_n3CO2 c hmc hbr).2.2.1; rw [← sum_ite_one_eq_card] at h
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e4 : (∑ o ∈ (O_cols D), if Nat.blt c (V4Rec.cMissPos ((v4Of D) o)) = true then 1 else 0) = ∑ o ∈ (O_cols D), if c < (V4Rec.cMissPos ((v4Of D) o)) then 1 else 0 := sum_congr rfl fun o _ => by by_cases hc : c < (V4Rec.cMissPos ((v4Of D) o)) <;> simp [hc, Nat.blt_eq]
    omega
  | tLoc c =>
    have hmc : (match (Ctx.br ctx) with | Branch.n3CO2 co2 | Branch.n3E1 co2 | Branch.n3Hall co2 .. => co2 == c | _ => false) = true := by
      dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall <;> simp [tagAllowed, Bool.and_eq_true, beq_iff_eq] at hall ⊢; all_goals exact hall.2.symm
    have h := (D.br_n3CO2 c hmc hbr).2.2.2.1; rw [← sum_ite_one_eq_card] at h
    rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
    have e4 : (∑ o ∈ (O_cols D), if Nat.blt (V4Rec.cMissPos ((v4Of D) o)) c = true then 1 else 0) = ∑ o ∈ (O_cols D), if (V4Rec.cMissPos ((v4Of D) o)) < c then 1 else 0 := sum_congr rfl fun o _ => by by_cases hc : (V4Rec.cMissPos ((v4Of D) o)) < c <;> simp [hc, Nat.blt_eq]
    omega
  | tCo2 =>
    dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr
    case n3CO2 co2 =>
      have hw := (SubA2State.ctx_w_eqs D) hctx (hbr_w (by simp [hbc])); have h := hbr.2.2.2.2; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
      rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g0_ite_pos D), sum_const_zero, mul_zero, add_zero, zero_add, hbc, hw.2.2.2.2.2.2.2, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
    case n3E1 co2 =>
      have hw := (SubA2State.ctx_w_eqs D) hctx (hbr_w (by simp [hbc])); have h := hbr.1.2.2.2.2; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
      rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g0_ite_pos D), sum_const_zero, mul_zero, add_zero, zero_add, hbc, hw.2.2.2.2.2.2.2, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
    case n3Hall co2 _ _ _ =>
      have hw := (SubA2State.ctx_w_eqs D) hctx (hbr_w (by simp [hbc])); have h := hbr.1.2.2.2.2; simp only [W012_hi, W012_lo, W51, W52c0, W52c1, W52, W6, Wm2, Y_hi, Y52, Y52c0, Y52c1, Y6] at h; rw [← sum_ite_zero_eq_filter] at h
      rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, (SubA2State.sum_g0_ite_pos D), sum_const_zero, mul_zero, add_zero, zero_add, hbc, hw.2.2.2.2.2.2.2, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
    all_goals cases hall
  | tE1 =>
    dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr
    case n3E1 => have h := hbr.2.2.2; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
    all_goals cases hall
  | tW0b =>
    dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr
    case n3Hall => have h := hbr.2.2.2.2.2.2.1; rw [(SubA2State.rowLhs_eq D), (SubA2State.sum_fin21_sc D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, hbc, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]; omega
    all_goals cases hall
  | tS0 d0n =>
    dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr
    case n3Hall co2 d0sum r2v dYv =>
      simp only [tagAllowed, Bool.and_eq_true, beq_iff_eq] at hall; obtain ⟨_, rfl⟩ := hall
      have h := hbr.2.2.2.2.2.2.2.1; rw [← sum_ite_one_eq_card] at h
      rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
      have e4 : (∑ o ∈ (O_cols D), if ((V4Rec.w012u ((v4Of D) o)) == 0 && Nat.ble ((d0sum + 1) / 2) (V4Rec.covO ((v4Of D) o))) = true then 1 else 0) =
          ∑ o ∈ (O_cols D), if (V4Rec.w012u ((v4Of D) o)) = 0 ∧ (d0sum + 1) / 2 ≤ (V4Rec.covO ((v4Of D) o)) then 1 else 0 :=
        sum_congr rfl fun o _ => by by_cases c : (V4Rec.w012u ((v4Of D) o)) = 0 ∧ (d0sum + 1) / 2 ≤ (V4Rec.covO ((v4Of D) o)) <;> simp [c, Nat.ble_eq]
      omega
    all_goals cases hall
  | tS1 r2 dY =>
    dsimp only [tagAllowed] at hall; cases hbc : (Ctx.br ctx) <;> simp only [hbc] at hall hbr
    case n3Hall co2 d0sum r2v dYv =>
      simp only [tagAllowed, Bool.and_eq_true, beq_iff_eq] at hall; obtain ⟨⟨_, hr2⟩, hdY⟩ := hall; rw [hr2, hdY]
      have h := hbr.2.2.2.2.2.2.2.2; rw [← sum_ite_one_eq_card] at h
      rw [(SubA2State.rowLhs_eq D)]; dsimp only [eval0, eval1, eval2, eval3, eval4, eval5, evalS, evalRhs, evalOrZero, pnVal]; simp only [Nat.reduceBEq, Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ↓reduceIte, sum_const_zero, mul_zero, add_zero, zero_add, apply_ite Prod.fst, apply_ite Prod.snd, ite_self, sub_zero, zero_sub, Nat.cast_zero, Nat.cast_one, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib, ← Nat.cast_sum]
      have e4 : (∑ o ∈ (O_cols D), if (Nat.ble (V4Rec.w012u ((v4Of D) o)) 1 && Nat.ble 2 (1 + (V4Rec.w012u ((v4Of D) o))) && Nat.ble r2v (V4Rec.w34u ((v4Of D) o)) && Nat.ble dYv (V4Rec.yO ((v4Of D) o))) = true then 1 else 0) =
          ∑ o ∈ (O_cols D), if (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ 2 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧ r2v ≤ (V4Rec.w34u ((v4Of D) o)) ∧ dYv ≤ (V4Rec.yO ((v4Of D) o)) then 1 else 0 :=
        sum_congr rfl fun o _ => by by_cases c : (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧ 2 ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧ r2v ≤ (V4Rec.w34u ((v4Of D) o)) ∧ dYv ≤ (V4Rec.yO ((v4Of D) o)) <;> simp [c, Nat.ble_eq, and_assoc]
      omega
    all_goals cases hall
  | _ => first | (exfalso; apply hn1; simp; done) | (exfalso; apply hn2; simp; done) | (exfalso; apply hn3; simp; done) | (simp [RowTag.isUb] at hub; done)

/-- Unified `row_sound` across all 213 `RowTag`s! -/
private lemma row_sound {ctx : Ctx} (hctx : (SubA2State.ctxValid D) ctx) (r : RowTag) (hall : tagAllowed ctx r = true) :
    (SubA2State.rowValid D) ctx r := by
  unfold rowValid
  cases hub : (RowTag.isUb r)
  · simp; exact (SubA2State.row_sound_eq D) hctx r hall hub
  · simp
    by_cases h1 : r ∈ [RowTag.uC2q, RowTag.uLp1, RowTag.uLp2, RowTag.uLp3, RowTag.uLp4, RowTag.uLp6, RowTag.uK6, RowTag.uCy, RowTag.uTc, RowTag.uMpd, RowTag.uMru,
      RowTag.uY35, RowTag.uWpd, RowTag.uWtd, RowTag.uWuf, RowTag.uFo1, RowTag.uFo3, RowTag.uFo4, RowTag.uFo5, RowTag.uTf1, RowTag.uTf2, RowTag.uTf3, RowTag.uTf4,
      RowTag.uTo1, RowTag.uTo2, RowTag.uTo3, RowTag.uCf1, RowTag.uCf2, RowTag.uCo2, RowTag.uCo3, RowTag.uTfc, RowTag.uTfq, RowTag.uToq, RowTag.uCfC, RowTag.uTfn, RowTag.uWto,
      RowTag.uCrL, RowTag.uR31, RowTag.uR32, RowTag.uR33, RowTag.uR34, RowTag.uR35, RowTag.uR01, RowTag.uR02, RowTag.uR03, RowTag.uR04, RowTag.uWy1, RowTag.uWy2,
      RowTag.uCr1, RowTag.uCr2, RowTag.uCr3, RowTag.uCr4, RowTag.uCr5, RowTag.uE2, RowTag.uFlc, RowTag.uEn1, RowTag.uR05, RowTag.uFp0, RowTag.uEp, RowTag.uN1c]
    · exact (SubA2State.row_sound_ub1 D) hctx r hall h1
    · by_cases h2 : r ∈ [RowTag.uC01, RowTag.uC02, RowTag.uC03, RowTag.uC04, RowTag.uC05, RowTag.uC06, RowTag.uS2, RowTag.uU04, RowTag.uU13, RowTag.uRu4,
        RowTag.uPw1, RowTag.uPw2, RowTag.uPw3, RowTag.uPw4, RowTag.uPy1, RowTag.uPy2, RowTag.uPy3, RowTag.uPy4, RowTag.uPy5, RowTag.uPy6, RowTag.uPy7, RowTag.uPy8, RowTag.uPy9, RowTag.uPyA,
        RowTag.uP55, RowTag.uP66, RowTag.uLo1, RowTag.uLo2, RowTag.uNy1, RowTag.uNy2, RowTag.uL0, RowTag.uL3, RowTag.uHiy]
      · exact (SubA2State.row_sound_ub2 D) hctx r hall h2
      · by_cases h3 : r ∈ [RowTag.wRc0, RowTag.wTf0, RowTag.wTf1, RowTag.wLc0, RowTag.wPc1, RowTag.wPc0, RowTag.wPc2, RowTag.wPc6, RowTag.wP0, RowTag.wLin,
          RowTag.wCr1, RowTag.wCa1, RowTag.wCr6, RowTag.wCr0, RowTag.wCa0, RowTag.wCy0, RowTag.wCr2, RowTag.wCa2, RowTag.wN3, RowTag.wYr, RowTag.wYra, RowTag.wW3c, RowTag.wW0c,
          RowTag.wM2, RowTag.wC2, RowTag.wNo2, RowTag.yS2, RowTag.yP55, RowTag.yPy0, RowTag.yPy1, RowTag.yP66]
        · exact (SubA2State.row_sound_wy D) hctx r hall h3
        · exact (SubA2State.row_sound_br D) hctx r hall hub h1 h2 h3

/- ### 4. `checkTree_sound` and `checkBucket_sound` -/

private lemma c0PairsList_mem : ((SubA2State.wA0 D), (SubA2State.yA0 D)) ∈ c0PairsList := by
  have hw := (SubA2State.v5_wA_yA_eq D).1; have hy := (SubA2State.v5_wA_yA_eq D).2
  have hmem := (SubA2State.v5Of_spec D).1
  have hcheck : ∀ x ∈ vC0All, ((V5Rec.wA x), (V5Rec.yA x)) ∈ c0PairsList := by decide
  rw [← hw, ← hy]; exact hcheck (v5Of D) hmem

set_option maxHeartbeats 800000 in
private lemma checkTree_sound (t : CertTree) :
    ∀ (ctx : Ctx) (L0 : List V0Rec) (L1 : List V1Rec) (L2 : List V2Rec)
      (L3 : List V3Rec) (L4 : List V4Rec) (L5 : List V5Rec),
      (SubA2State.ctxValid D) ctx →
      (∀ i, (g0 D) i ∈ L0) → (∀ i, (g1 D) i ∈ L1) → (∀ i, (g2 D) i ∈ L2) →
      (∀ i, (g3 D) i ∈ L3) → (∀ i, (g4 D) i ∈ L4) → (∀ i, (g5 D) i ∈ L5) →
      checkTree ctx L0 L1 L2 L3 L4 L5 t = true → False := by
  cases t with
  | lf cert =>
    intro ctx L0 L1 L2 L3 L4 L5 hctx hg0 hg1 hg2 hg3 hg4 hg5 hchk
    simp only [checkTree] at hchk
    exact farkas_contra_of_nat L0 L1 L2 L3 L4 L5 (eval0 ctx) (eval1 ctx) (eval2 ctx) (eval3 ctx)
      (eval4 ctx) eval5 (evalS ctx) (evalRhs ctx) RowTag.isUb (tagAllowed ctx)
      (g0 D) (g1 D) (g2 D) (g3 D) (g4 D) (g5 D) (sc D) hg0 hg1 hg2 hg3 hg4 hg5 cert
      (fun r hall => (SubA2State.row_sound D) hctx r hall) (checkCertFast_sound ctx L0 L1 L2 L3 L4 L5 cert hchk)
  | ef =>
    intro ctx L0 L1 L2 L3 L4 L5 _ _ _ _ hg3 _ _ hchk
    simp only [checkTree, List.isEmpty_iff] at hchk
    have := hg3 ⟨0, by decide⟩; rw [hchk] at this; cases this
  | c0 ch =>
    intro ctx L0 L1 L2 L3 L4 L5 hctx _ hg1 _ hg3 hg4 _ hchk
    simp only [checkTree, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨t', ht', hsub⟩ := checkTreeC0_mem _ _ _ _ c0PairsList ch hchk.2 ((SubA2State.wA0 D), (SubA2State.yA0 D)) (SubA2State.c0PairsList_mem D)
    have hctx' : (SubA2State.ctxValid D) ((Ctx.setC0 ctx) (SubA2State.wA0 D) (SubA2State.yA0 D)) :=
      ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, fun _ => ⟨rfl, rfl⟩,
       (fun hw => by rw [(hctx.2.2.2.2.2.1 hw).1] at hchk; cases hchk.1),
       (fun hy => by rw [(hctx.2.2.2.2.2.1 (hctx.2.2.2.2.2.2.1 hy).1).1] at hchk; cases hchk.1),
       hctx.2.2.2.2.2.2.2.1, hctx.2.2.2.2.2.2.2.2⟩
    have hg0' : ∀ i, (g0 D) i ∈ genV0 (Ctx.qM ctx) (2 + (SubA2State.wA0 D) + (SubA2State.yA0 D)) := fun i => hctx.1 ▸ (SubA2State.hg0_mem D) (SubA2State.Nc0 D) le_rfl i
    have hg2' : ∀ i, (g2 D) i ∈ genV2 (Ctx.qM ctx) (2 + (SubA2State.wA0 D) + (SubA2State.yA0 D)) := fun i => hctx.1 ▸ (SubA2State.hg2_mem D) (SubA2State.Nc0 D) le_rfl i
    have hg5' : ∀ i, (g5 D) i ∈ vC0All.filter (fun x => (V5Rec.wA x) == (SubA2State.wA0 D) && (V5Rec.yA x) == (SubA2State.yA0 D)) := fun i => by
      have := (SubA2State.hg5_mem D) true (fun _ => (SubA2State.v5_wA_yA_eq D)) i; simpa using this
    exact checkTree_sound t' _ _ _ _ _ _ _ hctx' hg0' hg1 hg2' hg3 hg4 hg5' hsub
  | wS ch =>
    intro ctx L0 L1 L2 L3 L4 L5 hctx hg0 hg1 hg2 hg3 hg4 hg5 hchk
    simp only [checkTree, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨hwa, _⟩ := hctx.2.2.2.2.1 hchk.1.1
    have hmem : ((nw52c0 D), (nw52c1 D), (nw51 D)) ∈ wSplits (Ctx.wA0 ctx) (Ctx.nhw ctx) := by rw [hwa, hctx.2.2.2.1]; exact (SubA2State.wSplits_mem D)
    obtain ⟨t', ht', hsub⟩ := checkTreeList_mem _ _ _ _ _ _ _ (wSplits (Ctx.wA0 ctx) (Ctx.nhw ctx)) ch hchk.2 _ hmem
    have hctx' : (SubA2State.ctxValid D) ((Ctx.setW ctx) (nw52c0 D) (nw52c1 D) (nw51 D)) :=
      ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2.1,
       fun _ => ⟨hchk.1.1, rfl, rfl, rfl⟩,
       (fun hy => by rw [(hctx.2.2.2.2.2.2.1 hy).1] at hchk; cases hchk.1.2),
       hctx.2.2.2.2.2.2.2.1, hctx.2.2.2.2.2.2.2.2⟩
    exact checkTree_sound t' _ _ _ _ _ _ _ hctx' hg0 hg1 hg2 hg3 hg4 hg5 hsub
  | yS ch =>
    intro ctx L0 L1 L2 L3 L4 L5 hctx hg0 hg1 hg2 hg3 hg4 hg5 hchk
    simp only [checkTree, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    have hw := (SubA2State.ctx_w_eqs D) hctx hchk.1.1
    have hmem : ((n52c0 D), (n52c1 D), (n6 D)) ∈ ySplits (Ctx.yA0 ctx) (Ctx.ny ctx) := by rw [hw.2.1, hctx.2.2.1]; exact (SubA2State.ySplits_mem D)
    obtain ⟨t', ht', hsub⟩ := checkTreeList_mem _ _ _ _ _ _ _ (ySplits (Ctx.yA0 ctx) (Ctx.ny ctx)) ch hchk.2 _ hmem
    have hctx' : (SubA2State.ctxValid D) ((Ctx.setY ctx) (n52c0 D) (n52c1 D) (n6 D)) :=
      ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2.1, hctx.2.2.2.2.2.1,
       fun _ => ⟨hchk.1.1, rfl, rfl, rfl⟩, fun _ => rfl, hctx.2.2.2.2.2.2.2.2⟩
    exact checkTree_sound t' _ _ _ _ _ _ _ hctx' hg0 hg1 hg2 hg3 hg4 hg5 hsub
  | n1R ch =>
    intro ctx L0 L1 L2 L3 L4 L5 hctx hg0 hg1 hg2 hg3 hg4 hg5 hchk
    simp only [checkTree, Bool.and_eq_true, beq_iff_eq] at hchk
    have h1 : (SubA2State.nhw D) = 1 := hctx.2.2.2.1.symm.trans hchk.1.1.2
    have hw := (SubA2State.ctx_w_eqs D) hctx (hctx.2.2.2.2.2.2.1 hchk.1.1.1).1
    obtain ⟨r1v, r2v, _, hmemR, _, hr1, hr2, _, hfb, _⟩ := (SubA2State.n1_witness D) h1
    have hrc : (Ctx.rW012Cap ctx) = ((SubA2State.nhw D) - (nw52c1 D)) * min 2 (SubA2State.wA0 D) + (nw52c1 D) * 2 := by unfold Ctx.rW012Cap; rw [hctx.2.2.2.1, hw.1, hw.2.2.2.1]
    obtain ⟨t', ht', hsub⟩ := checkTreeList_mem _ _ _ _ _ _ _ (n1RSplits (Ctx.rW012Cap ctx)) ch hchk.2 (r1v, r2v) (hrc.symm ▸ hmemR)
    have hctx' : (SubA2State.ctxValid D) ((Ctx.setBr ctx) (Branch.n1R r1v r2v)) :=
      ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2.1, hctx.2.2.2.2.2.1, hctx.2.2.2.2.2.2.1,
       fun _ => hchk.1.1.1, ⟨h1, hr1, hr2, hfb⟩⟩
    exact checkTree_sound t' _ _ _ _ _ _ _ hctx' hg0 hg1 hg2 hg3 hg4 hg5 hsub
  | n1D ch =>
    intro ctx L0 L1 L2 L3 L4 L5 hctx hg0 hg1 hg2 hg3 hg4 hg5 hchk
    simp only [checkTree] at hchk; cases hbc : (Ctx.br ctx) <;> rw [hbc] at hchk
    case n1R r1v r2v =>
      have hbr := hctx.2.2.2.2.2.2.2.2; rw [hbc] at hbr
      have hyf : (Ctx.yFixed ctx) = true := hctx.2.2.2.2.2.2.2.1 (by simp [hbc])
      have hw := (SubA2State.ctx_w_eqs D) hctx (hctx.2.2.2.2.2.2.1 hyf).1
      obtain ⟨r1', r2', dYv, _, hmemD, hr1', hr2', hdy, _, hcov⟩ := (SubA2State.n1_witness D) hbr.1
      have e1 : r1' = r1v := hr1'.symm.trans hbr.2.1; have e2 : r2' = r2v := hr2'.symm.trans hbr.2.2.1
      subst e1; subst e2
      obtain ⟨t', ht', hsub⟩ := checkTreeList_mem _ _ _ _ _ _ _ (n1DSplits (Ctx.nw6 ctx) r1' r2') ch hchk dYv (hw.2.2.2.2.2.1.symm ▸ hmemD)
      have hctx' : (SubA2State.ctxValid D) ((Ctx.setBr ctx) (Branch.n1D r1' r2' dYv)) :=
        ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2.1, hctx.2.2.2.2.2.1, hctx.2.2.2.2.2.2.1,
         fun _ => hyf, ⟨hbr, hdy, hcov⟩⟩
      exact checkTree_sound t' _ _ _ _ _ _ _ hctx' hg0 hg1 hg2 hg3 hg4 hg5 hsub
    all_goals cases hchk
  | n2M ch =>
    intro ctx L0 L1 L2 L3 L4 L5 hctx hg0 hg1 hg2 hg3 hg4 hg5 hchk
    simp only [checkTree, Bool.and_eq_true, beq_iff_eq] at hchk
    have h2 : (SubA2State.nhw D) = 2 := hctx.2.2.2.1.symm.trans hchk.1.1.2
    have hw := (SubA2State.ctx_w_eqs D) hctx (hctx.2.2.2.2.2.2.1 hchk.1.1.1).1
    rcases (SubA2State.n2_mode_split D) h2 with hno | ⟨hw0c, hw1c, w0, hw0, w1, hw1, he⟩
    · have hmem : 0 ∈ n2ModeSplits (Ctx.nw52c0 ctx) (Ctx.nw52c1 ctx) := by unfold n2ModeSplits; split_ifs <;> simp
      obtain ⟨t', ht', hsub⟩ := checkTreeList_mem _ _ _ _ _ _ _ _ ch hchk.2 0 hmem
      have hctx' : (SubA2State.ctxValid D) ((Ctx.setBr ctx) (Branch.n2Mode 0)) :=
        ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2.1, hctx.2.2.2.2.2.1, hctx.2.2.2.2.2.2.1,
         fun _ => hchk.1.1.1, ⟨h2, Or.inl rfl, fun _ => hno, (fun hc => by cases hc)⟩⟩
      exact checkTree_sound t' _ _ _ _ _ _ _ hctx' hg0 hg1 hg2 hg3 hg4 hg5 hsub
    · have hmem : 1 ∈ n2ModeSplits (Ctx.nw52c0 ctx) (Ctx.nw52c1 ctx) := by unfold n2ModeSplits; simp [hw.2.2.1, hw.2.2.2.1, hw0c, hw1c]
      obtain ⟨t', ht', hsub⟩ := checkTreeList_mem _ _ _ _ _ _ _ _ ch hchk.2 1 hmem
      have hctx' : (SubA2State.ctxValid D) ((Ctx.setBr ctx) (Branch.n2Mode 1)) :=
        ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2.1, hctx.2.2.2.2.2.1, hctx.2.2.2.2.2.2.1,
         fun _ => hchk.1.1.1, ⟨h2, Or.inr rfl, (fun hc => by cases hc), fun _ => ⟨hw0c, hw1c, w0, hw0, w1, hw1, he⟩⟩⟩
      exact checkTree_sound t' _ _ _ _ _ _ _ hctx' hg0 hg1 hg2 hg3 hg4 hg5 hsub
  | n2SD same diff =>
    intro ctx L0 L1 L2 L3 L4 L5 hctx hg0 hg1 hg2 hg3 hg4 hg5 hchk
    simp only [checkTree] at hchk; cases hbc : (Ctx.br ctx) <;> rw [hbc] at hchk
    case n2Mode mode =>
      have hbr := hctx.2.2.2.2.2.2.2.2; rw [hbc] at hbr
      have hyf : (Ctx.yFixed ctx) = true := hctx.2.2.2.2.2.2.2.1 (by simp [hbc])
      have hw := (SubA2State.ctx_w_eqs D) hctx (hctx.2.2.2.2.2.2.1 hyf).1
      simp only [checkTree, Bool.and_eq_true] at hchk
      rcases (SubA2State.n2_sd_witness D) hbr.1 with ⟨hnm, w1, hw1, w2, hw2, hne, os, hos, hn1, hn2, hu0, _⟩ |
          ⟨w1, hw1, w2, hw2, hne, o1, ho1, o2, ho2, ho12, hn1, hn2, hc2, hdy, hd3⟩
      · have hnm0 : (Ctx.nm2 ctx) = 0 := hw.2.2.2.2.2.2.2.trans hnm
        cases same with
        | none => simp [hnm0] at hchk
        | some ts =>
          simp only [hnm0, beq_self_eq_true, ↓reduceIte] at hchk
          have hctx' : (SubA2State.ctxValid D) ((Ctx.setBr ctx) (Branch.n2SamePre mode)) :=
            ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2.1, hctx.2.2.2.2.2.1, hctx.2.2.2.2.2.2.1,
             fun _ => hyf, ⟨hbr, hnm, w1, hw1, w2, hw2, hne, os, hos, hn1, hn2, hu0⟩⟩
          exact checkTree_sound ts _ _ _ _ _ _ _ hctx' hg0 hg1 hg2 hg3 hg4 hg5 hchk.1
      · have hctx' : (SubA2State.ctxValid D) ((Ctx.setBr ctx) (Branch.n2DiffPre mode)) :=
          ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2.1, hctx.2.2.2.2.2.1, hctx.2.2.2.2.2.2.1,
           fun _ => hyf, ⟨hbr, w1, hw1, w2, hw2, hne, o1, ho1, o2, ho2, ho12, hn1, hn2, hc2, hdy, hd3⟩⟩
        exact checkTree_sound diff _ _ _ _ _ _ _ hctx' hg0 hg1 hg2 hg3 hg4 hg5 hchk.2
    all_goals cases hchk
  | n2SB ch =>
    intro ctx L0 L1 L2 L3 L4 L5 hctx hg0 hg1 hg2 hg3 hg4 hg5 hchk
    simp only [checkTree] at hchk; cases hbc : (Ctx.br ctx) <;> rw [hbc] at hchk
    case n2SamePre mode =>
      have hbr := hctx.2.2.2.2.2.2.2.2; rw [hbc] at hbr
      have hyf : (Ctx.yFixed ctx) = true := hctx.2.2.2.2.2.2.2.1 (by simp [hbc])
      simp only [checkTree, Bool.and_eq_true] at hchk
      -- Re-extract bv, cv from n2_sd_witness (the diff branch is impossible because os is missed by BOTH w1, w2 of W52c0, each misses only 1 O-color!)
      have hbr0 := hbr
      obtain ⟨hm, hnm, w1, hw1, w2, hw2, hne, os, hos, hn1, hn2, _⟩ := hbr
      rcases (SubA2State.n2_sd_witness D) hm.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, bv, cv, hmemBC, hex, hs2, hsy, hb1⟩ |
          ⟨u1, hu1, u2, hu2, hu12, o1, ho1, o2, ho2, ho12, hnu1, hnu2, _, _, _⟩
      · obtain ⟨t', ht', hsub⟩ := checkTreeList_mem _ _ _ _ _ _ _ n2SameBCSplits ch hchk.2 (bv, cv) hmemBC
        have hctx' : (SubA2State.ctxValid D) ((Ctx.setBr ctx) (Branch.n2SameBC mode bv cv)) :=
          ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2.1, hctx.2.2.2.2.2.1, hctx.2.2.2.2.2.2.1,
           fun _ => hyf, ⟨hbr0, hex, hs2, hsy, hb1⟩⟩
        exact checkTree_sound t' _ _ _ _ _ _ _ hctx' hg0 hg1 hg2 hg3 hg4 hg5 hsub
      · -- Contradiction: W012_hi = {w1, w2} = {u1, u2}, both w1, w2 miss ONLY os (card 1)!
        have hhi_w : (W012_hi D) = {w1, w2} := (eq_of_subset_of_card_le (fun z hz => by
          rcases (show z = w1 ∨ z = w2 by simpa using hz) with rfl | rfl
          · exact mem_filter.mpr ⟨(mem_filter.mp hw1).1, by have := (mem_filter.mp hw1).2; unfold V0Rec.isW52c0 at this; simp at this; exact this.1.2⟩
          · exact mem_filter.mpr ⟨(mem_filter.mp hw2).1, by have := (mem_filter.mp hw2).2; unfold V0Rec.isW52c0 at this; simp at this; exact this.1.2⟩) (by rw [card_pair hne]; exact Nat.le_of_eq hm.1)).symm
        have h1 : ∀ u ∈ (W012_hi D), ∀ o ∈ (O_cols D), o ∉ used (SubA2State.c D) (SubA2State.A D) u → o = os := fun u hu o ho hnot => by
          have hmO := (SubA2State.w012_hi_miss_O D) hu
          have hnm' : u ∉ (Wm2 D) := fun h => by
            have hd1 : Disjoint (W51 D) (W6 D) := by rw [disjoint_left]; intro z a b; have := ((SubA2State.w51_props D) a).1; have := ((SubA2State.w6_props D) b).1; omega
            have hd2 : Disjoint ((W51 D) ∪ (W6 D)) (W52c1 D) := disjoint_union_left.mpr ⟨by rw [disjoint_left]; intro z a b; have := ((SubA2State.w51_props D) a).2.1; have := ((SubA2State.w52c1_props D) b).2.1; omega,
              by rw [disjoint_left]; intro z a b; have := ((SubA2State.w6_props D) a).1; have := ((SubA2State.w52c1_props D) b).1; omega⟩
            have heq : (Wm2 D) = (W51 D) ∪ (W6 D) ∪ (W52c1 D) := by ext z; simp only [Wm2, W51, W6, W52c1, V0Rec.isM2, mem_filter, mem_union, Bool.or_eq_true]; exact ⟨fun ⟨a, b⟩ => by rcases b with (h | h) | h; exact Or.inl (Or.inl ⟨a, h⟩); exact Or.inl (Or.inr ⟨a, h⟩); exact Or.inr ⟨a, h⟩, fun h => by rcases h with (⟨a, h⟩ | ⟨a, h⟩) | ⟨a, h⟩; exact ⟨a, Or.inl (Or.inl h)⟩; exact ⟨a, Or.inl (Or.inr h)⟩; exact ⟨a, Or.inr h⟩⟩
            have hc : (Wm2 D).card = (nm2 D) := by rw [heq, card_union_of_disjoint hd2, card_union_of_disjoint hd1]; rfl
            have := card_pos.mpr ⟨u, h⟩; omega
          rw [if_neg hnm'] at hmO
          have hnot_os : os ∉ used (SubA2State.c D) (SubA2State.A D) u := by rw [hhi_w, mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl; exact hn1; exact hn2
          exact card_le_one.mp (Nat.le_of_eq hmO) o (mem_filter.mpr ⟨ho, hnot⟩) os (mem_filter.mpr ⟨hos, hnot_os⟩)
        exact ho12 ((h1 u1 hu1 o1 ho1 hnu1).trans (h1 u2 hu2 o2 ho2 hnu2).symm)
    all_goals cases hchk
  | n2C ch =>
    intro ctx L0 L1 L2 L3 L4 L5 hctx hg0 hg1 hg2 hg3 hg4 hg5 hchk
    simp only [checkTree] at hchk; cases hbc : (Ctx.br ctx) <;> rw [hbc] at hchk
    case n2DiffPre mode =>
      have hbr := hctx.2.2.2.2.2.2.2.2; rw [hbc] at hbr
      have hyf : (Ctx.yFixed ctx) = true := hctx.2.2.2.2.2.2.2.1 (by simp [hbc])
      have hw := (SubA2State.ctx_w_eqs D) hctx (hctx.2.2.2.2.2.2.1 hyf).1
      simp only [checkTree, Bool.and_eq_true, Nat.ble_eq] at hchk
      have hnm1 : 1 ≤ (nm2 D) := hw.2.2.2.2.2.2.2 ▸ hchk.1
      obtain ⟨co2, hmemC, hgt, hlt, hco⟩ := (SubA2State.exists_co2_median D) hnm1
      obtain ⟨t', ht', hsub⟩ := checkTreeList_mem _ _ _ _ _ _ _ co2Splits ch hchk.2 co2 hmemC
      have hctx' : (SubA2State.ctxValid D) ((Ctx.setBr ctx) (Branch.n2CO2 mode co2)) :=
        ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2.1, hctx.2.2.2.2.2.1, hctx.2.2.2.2.2.2.1,
         fun _ => hyf, ⟨hbr, hnm1, hgt, hlt, hco⟩⟩
      exact checkTree_sound t' _ _ _ _ _ _ _ hctx' hg0 hg1 hg2 hg3 hg4 hg5 hsub
    all_goals cases hchk
  | n2CR ch =>
    intro ctx L0 L1 L2 L3 L4 L5 hctx hg0 hg1 hg2 hg3 hg4 hg5 hchk
    simp only [checkTree] at hchk; cases hbc : (Ctx.br ctx) <;> rw [hbc] at hchk
    case n2CO2 mode co2 =>
      have hbr := hctx.2.2.2.2.2.2.2.2; rw [hbc] at hbr
      have hyf : (Ctx.yFixed ctx) = true := hctx.2.2.2.2.2.2.2.1 (by simp [hbc])
      have hw := (SubA2State.ctx_w_eqs D) hctx (hctx.2.2.2.2.2.2.1 hyf).1
      simp only [checkTree, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
      have hw0c : (nw52c0 D) = 1 := hw.2.2.1.symm.trans hchk.1.1
      have hw1c : (nw52c1 D) = 1 ∨ (nw51 D) = 1 := by rcases hchk.1.2 with h | h; exact Or.inl (hw.2.2.2.1.symm.trans h); exact Or.inr (hw.2.2.2.2.1.symm.trans h)
      have hm := hbr.1.1
      obtain ⟨r1_0, r1_1, r2_0, r2_1, _, _, hmemR, _, hr1, hr2, hc0, hc1, _, _, _, _, _, hdet⟩ :=
        (SubA2State.n2_conn_witness D) hm.1 hw0c hw1c mode hm.2.2.1 (fun h1 => let ⟨_, _, a⟩ := hm.2.2.2 h1; a) hm.2.1
      have hmemR' : (r1_0, r1_1, r2_0, r2_1) ∈ n2ConnRSplits mode (Ctx.wA0 ctx) (Ctx.nw51 ctx) := by rw [hw.1, hw.2.2.2.2.1]; exact hmemR
      obtain ⟨t', ht', hsub⟩ := checkTreeList_mem _ _ _ _ _ _ _ _ ch hchk.2 _ hmemR'
      have hctx' : (SubA2State.ctxValid D) ((Ctx.setBr ctx) (Branch.n2ConnR mode co2 r1_0 r1_1 r2_0 r2_1)) :=
        ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2.1, hctx.2.2.2.2.2.1, hctx.2.2.2.2.2.2.1,
         fun _ => hyf, ⟨hbr, hw0c, hw1c, hr1, hr2, hc0, hc1, hdet⟩⟩
      exact checkTree_sound t' _ _ _ _ _ _ _ hctx' hg0 hg1 hg2 hg3 hg4 hg5 hsub
    all_goals cases hchk
  | n2CD ch =>
    intro ctx L0 L1 L2 L3 L4 L5 hctx hg0 hg1 hg2 hg3 hg4 hg5 hchk
    simp only [checkTree] at hchk; cases hbc : (Ctx.br ctx) <;> rw [hbc] at hchk
    case n2ConnR mode co2 r1_0 r1_1 r2_0 r2_1 =>
      have hbr := hctx.2.2.2.2.2.2.2.2; rw [hbc] at hbr
      have hyf : (Ctx.yFixed ctx) = true := hctx.2.2.2.2.2.2.2.1 (by simp [hbc])
      have hw := (SubA2State.ctx_w_eqs D) hctx (hctx.2.2.2.2.2.2.1 hyf).1
      have hm := hbr.1.1.1
      obtain ⟨r1a, r1b, r2a, r2b, d0v, d1v, _, hmemD, _, _, _, _, hd0, hd1, hs0, hs1, hsu, hdeta⟩ :=
        (SubA2State.n2_conn_witness D) hm.1 hbr.2.1 hbr.2.2.1 mode hm.2.2.1 (fun h1 => let ⟨_, _, a⟩ := hm.2.2.2 h1; a) hm.2.1
      obtain ⟨u0, hu0⟩ := card_pos.mp (by rw [show (W52c0 D).card = (nw52c0 D) from rfl, hbr.2.1]; omega)
      have hu1_pos : 0 < (if (nw52c1 D) = 1 then (W52c1 D) else (W51 D)).card := by
        by_cases h1 : (nw52c1 D) = 1
        · rw [if_pos h1]; change 0 < (nw52c1 D); omega
        · rw [if_neg h1]; have h51 := hbr.2.2.1.resolve_left h1; change 0 < (nw51 D); omega
      obtain ⟨u1, hu1⟩ := card_pos.mp hu1_pos
      have d1 := hbr.2.2.2.2.2.2.2 u0 hu0 u1 hu1
      have d2 := hdeta u0 hu0 u1 hu1
      have e1 : r1a = r1_0 := d2.1.trans d1.1.symm; have e2 : r1b = r1_1 := d2.2.1.trans d1.2.1.symm
      have e3 : r2a = r2_0 := d2.2.2.1.trans d1.2.2.1.symm; have e4 : r2b = r2_1 := d2.2.2.2.trans d1.2.2.2.symm
      subst e1; subst e2; subst e3; subst e4
      have hmemD' : (d0v, d1v) ∈ n2ConnDSplits (Ctx.yA0 ctx) (Ctx.nw52c1 ctx) (Ctx.nw51 ctx) r1a r1b r2a r2b := by
        rw [hw.2.1, hw.2.2.2.1, hw.2.2.2.2.1]; exact hmemD
      obtain ⟨t', ht', hsub⟩ := checkTreeList_mem _ _ _ _ _ _ _ _ ch hchk (d0v, d1v) hmemD'
      have hctx' : (SubA2State.ctxValid D) ((Ctx.setBr ctx) (Branch.n2ConnD mode co2 r1a r1b r2a r2b d0v d1v)) :=
        ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2.1, hctx.2.2.2.2.2.1, hctx.2.2.2.2.2.2.1,
         fun _ => hyf, ⟨hbr, hd0, hd1, hs0, hs1, hsu⟩⟩
      exact checkTree_sound t' _ _ _ _ _ _ _ hctx' hg0 hg1 hg2 hg3 hg4 hg5 hsub
    all_goals cases hchk
  | n2O ch =>
    intro ctx L0 L1 L2 L3 L4 L5 hctx hg0 hg1 hg2 hg3 hg4 hg5 hchk
    simp only [checkTree] at hchk; cases hbc : (Ctx.br ctx) <;> rw [hbc] at hchk
    case n2DiffPre mode =>
      have hbr := hctx.2.2.2.2.2.2.2.2; rw [hbc] at hbr
      have hyf : (Ctx.yFixed ctx) = true := hctx.2.2.2.2.2.2.2.1 (by simp [hbc])
      have hw := (SubA2State.ctx_w_eqs D) hctx (hctx.2.2.2.2.2.2.1 hyf).1
      simp only [checkTree, Bool.and_eq_true, beq_iff_eq] at hchk
      have hnm0 : (nm2 D) = 0 := hw.2.2.2.2.2.2.2.symm.trans hchk.1
      have hbr0 := hbr
      obtain ⟨hm, w1, hw1, w2, hw2, hw12, o1, ho1, o2, ho2, ho12, hn1, hn2, _, _, _⟩ := hbr
      obtain ⟨mo1, hmemM, hex, hub, _⟩ := (SubA2State.n2_mo1_witness D) hm.1 hnm0 mode hm.2.2.1 hw1 hw2 hw12 ho1 ho2 ho12 hn1 hn2
      obtain ⟨t', ht', hsub⟩ := checkTreeList_mem _ _ _ _ _ _ _ [0, 1, 2, 3, 4, 5, 6] ch hchk.2 mo1 hmemM
      have hctx' : (SubA2State.ctxValid D) ((Ctx.setBr ctx) (Branch.n2MO1 mode mo1)) :=
        ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2.1, hctx.2.2.2.2.2.1, hctx.2.2.2.2.2.2.1,
         fun _ => hyf, ⟨hbr0, hnm0, hex, hub⟩⟩
      exact checkTree_sound t' _ _ _ _ _ _ _ hctx' hg0 hg1 hg2 hg3 hg4 hg5 hsub
    all_goals cases hchk
  | n2OR ch =>
    intro ctx L0 L1 L2 L3 L4 L5 hctx hg0 hg1 hg2 hg3 hg4 hg5 hchk
    simp only [checkTree] at hchk; cases hbc : (Ctx.br ctx) <;> rw [hbc] at hchk
    case n2MO1 mode mo1 =>
      have hbr := hctx.2.2.2.2.2.2.2.2; rw [hbc] at hbr
      have hyf : (Ctx.yFixed ctx) = true := hctx.2.2.2.2.2.2.2.1 (by simp [hbc])
      have hw := (SubA2State.ctx_w_eqs D) hctx (hctx.2.2.2.2.2.2.1 hyf).1
      have hbr0 := hbr
      obtain ⟨⟨hm, w1, hw1, w2, hw2, hw12, o1, ho1, o2, ho2, ho12, hn1, hn2, _, _, _⟩, hnm0, _, _⟩ := hbr
      obtain ⟨_, _, _, _, r1_0, r1_1, r2_0, r2_1, hmemR, hr1, hr2, hfb⟩ :=
        (SubA2State.n2_mo1_witness D) hm.1 hnm0 mode hm.2.2.1 hw1 hw2 hw12 ho1 ho2 ho12 hn1 hn2
      have hrc : (Ctx.rW012Cap ctx) = ((SubA2State.nhw D) - (nw52c1 D)) * min 2 (SubA2State.wA0 D) + (nw52c1 D) * 2 := by unfold Ctx.rW012Cap; rw [hctx.2.2.2.1, hw.1, hw.2.2.2.1]
      obtain ⟨t', ht', hsub⟩ := checkTreeList_mem _ _ _ _ _ _ _ _ ch hchk (r1_0, r1_1, r2_0, r2_1) (hrc.symm ▸ hmemR)
      have hctx' : (SubA2State.ctxValid D) ((Ctx.setBr ctx) (Branch.n2MO1R mode mo1 r1_0 r1_1 r2_0 r2_1)) :=
        ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2.1, hctx.2.2.2.2.2.1, hctx.2.2.2.2.2.2.1,
         fun _ => hyf, ⟨hbr0, hr1, hr2, hfb⟩⟩
      exact checkTree_sound t' _ _ _ _ _ _ _ hctx' hg0 hg1 hg2 hg3 hg4 hg5 hsub
    all_goals cases hchk
  | n3C ch =>
    intro ctx L0 L1 L2 L3 L4 L5 hctx hg0 hg1 hg2 hg3 hg4 hg5 hchk
    simp only [checkTree, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hchk
    have h3 : (SubA2State.nhw D) = 3 := hctx.2.2.2.1.symm.trans hchk.1.1.1.2
    have hw := (SubA2State.ctx_w_eqs D) hctx (hctx.2.2.2.2.2.2.1 hchk.1.1.1.1).1
    have hnm1 : 1 ≤ (nm2 D) := hw.2.2.2.2.2.2.2 ▸ hchk.1.2
    obtain ⟨co2, hmemC, hgt, hlt, hco⟩ := (SubA2State.exists_co2_median D) hnm1
    obtain ⟨t', ht', hsub⟩ := checkTreeList_mem _ _ _ _ _ _ _ co2Splits ch hchk.2 co2 hmemC
    have hctx' : (SubA2State.ctxValid D) ((Ctx.setBr ctx) (Branch.n3CO2 co2)) :=
      ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2.1, hctx.2.2.2.2.2.1, hctx.2.2.2.2.2.2.1,
       fun _ => hchk.1.1.1.1, ⟨h3, hnm1, hgt, hlt, hco⟩⟩
    exact checkTree_sound t' _ _ _ _ _ _ _ hctx' hg0 hg1 hg2 hg3 hg4 hg5 hsub
  | n3E le1 eq2 =>
    intro ctx L0 L1 L2 L3 L4 L5 hctx hg0 hg1 hg2 hg3 hg4 hg5 hchk
    simp only [checkTree] at hchk; cases hbc : (Ctx.br ctx) <;> rw [hbc] at hchk
    case n3CO2 co2 =>
      have hbr := hctx.2.2.2.2.2.2.2.2; rw [hbc] at hbr
      have hyf : (Ctx.yFixed ctx) = true := hctx.2.2.2.2.2.2.2.1 (by simp [hbc])
      have hw := (SubA2State.ctx_w_eqs D) hctx (hctx.2.2.2.2.2.2.1 hyf).1
      simp only [checkTree, Bool.and_eq_true, beq_iff_eq] at hchk
      have hw0c : (nw52c0 D) = 2 := hw.2.2.1.symm.trans hchk.1.1.1
      have hw1c : (nw52c1 D) = 1 := hw.2.2.2.1.symm.trans hchk.1.1.2
      rcases (SubA2State.n3_hall_witness D) hbr.1 hw0c hw1c with hle1 | ⟨he2, d0sum, r2v, dYv, hmemH, hd0, hd1, hw0b, hs0, hs1⟩
      · have hctx' : (SubA2State.ctxValid D) ((Ctx.setBr ctx) (Branch.n3E1 co2)) :=
          ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2.1, hctx.2.2.2.2.2.1, hctx.2.2.2.2.2.2.1,
           fun _ => hyf, ⟨hbr, hw0c, hw1c, hle1⟩⟩
        exact checkTree_sound le1 _ _ _ _ _ _ _ hctx' hg0 hg1 hg2 hg3 hg4 hg5 hchk.1.2
      · obtain ⟨t', ht', hsub⟩ := checkTreeList_mem _ _ _ _ _ _ _ n3HallSplits eq2 hchk.2 (d0sum, r2v, dYv) hmemH
        have hctx' : (SubA2State.ctxValid D) ((Ctx.setBr ctx) (Branch.n3Hall co2 d0sum r2v dYv)) :=
          ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2.1, hctx.2.2.2.2.2.1, hctx.2.2.2.2.2.2.1,
           fun _ => hyf, ⟨hbr, hw0c, hw1c, he2, hd0, hd1, hw0b, hs0, hs1⟩⟩
        exact checkTree_sound t' _ _ _ _ _ _ _ hctx' hg0 hg1 hg2 hg3 hg4 hg5 hsub
    all_goals cases hchk
termination_by sizeOf t
decreasing_by
  all_goals first
    | (simp_wf; omega)
    | (simp_wf; simp; done)
    | (simp_wf; simp; omega)
    | (have := List.sizeOf_lt_of_mem (by assumption); simp_wf; done)
    | (have := List.sizeOf_lt_of_mem (by assumption); simp_wf; omega)

/-- Top-level soundness: if `checkBucket D.qM D.Lm D.ny D.nhw t = true`, then `False`! -/
private theorem checkBucket_sound (t : CertTree) (hchk : checkBucket (SubA2State.qM D) (SubA2State.Lm D) (SubA2State.ny D) (SubA2State.nhw D) t = true) : False := by
  have hctx : (SubA2State.ctxValid D) (initCtx (SubA2State.qM D) (SubA2State.Lm D) (SubA2State.ny D) (SubA2State.nhw D)) :=
    ⟨rfl, rfl, rfl, rfl, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => (h rfl).elim), trivial⟩
  have hNc11 : (SubA2State.Nc0 D) ≤ 11 := by
    unfold SubA2State.Nc0; have hw : (SubA2State.wA0 D) ≤ 3 := (card_filter_le _ _).trans (Nat.le_of_eq (SubA2State.card_W012 D))
    have hy : (SubA2State.yA0 D) ≤ 6 := (card_filter_le _ _).trans (Nat.le_of_eq (SubA2State.card_Y D)); omega
  exact (SubA2State.checkTree_sound D) t (initCtx (SubA2State.qM D) (SubA2State.Lm D) (SubA2State.ny D) (SubA2State.nhw D))
    (genV0 (SubA2State.qM D) 11) (genV1 (SubA2State.qM D)) (genV2 (SubA2State.qM D) 11)
    (vFAll.filter (fun f => Nat.ble (V3Rec.py1 f) (SubA2State.nhw D) && Nat.ble ((V3Rec.yP f) - (V3Rec.py1 f) - (V3Rec.py3 f)) (SubA2State.ny D))) vOAll vC0All
    hctx ((SubA2State.hg0_mem D) 11 hNc11) (SubA2State.hg1_mem D) ((SubA2State.hg2_mem D) 11 hNc11) (SubA2State.hg3_mem D) (SubA2State.hg4_mem D)
    (fun i => (SubA2State.hg5_mem D) false (fun h => by cases h) i) hchk

end SubA2State

end SubA2Setup

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ qM Lm ny nhw : Nat,
    (qM = 0 ∨ qM = 3 ∨ qM = 4 ∨ (qM = 1 ∧ Lm = 8)) →
    (qM ≤ 4 ∧ 8 ≤ Lm ∧ (if qM = 0 then Lm ≤ 12 else 2 * Lm + 3 * qM ≤ 30) ∧ ny ≤ 6 ∧ nhw ≤ 3) →
    ∃ t : CertTree, checkBucket qM Lm ny nhw t = true

def H2 : Prop :=
  ∀ qM Lm ny nhw : Nat,
    qM = 2 →
    (qM ≤ 4 ∧ 8 ≤ Lm ∧ (if qM = 0 then Lm ≤ 12 else 2 * Lm + 3 * qM ≤ 30) ∧ ny ≤ 6 ∧ nhw ≤ 3) →
    ∃ t : CertTree, checkBucket qM Lm ny nhw t = true

def H3 : Prop :=
  ∀ qM Lm ny nhw : Nat,
    (qM = 1 ∧ Lm ≠ 8 ∧ Lm ≠ 10) →
    (qM ≤ 4 ∧ 8 ≤ Lm ∧ (if qM = 0 then Lm ≤ 12 else 2 * Lm + 3 * qM ≤ 30) ∧ ny ≤ 6 ∧ nhw ≤ 3) →
    ∃ t : CertTree, checkBucket qM Lm ny nhw t = true

def H4 : Prop :=
  ∀ qM Lm ny nhw : Nat,
    (qM = 1 ∧ Lm = 10) →
    (qM ≤ 4 ∧ 8 ≤ Lm ∧ (if qM = 0 then Lm ≤ 12 else 2 * Lm + 3 * qM ≤ 30) ∧ ny ≤ 6 ∧ nhw ≤ 3) →
    ∃ t : CertTree, checkBucket qM Lm ny nhw t = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0 hb0 A hA hmin x hrx hac htd T0 hxT0 hc1 _ _
  obtain ⟨F, hFT⟩ := suba2_extract_frame hL hM hA hrx hac htd T0 hxT0
  have hcsz : csz c (SubA2Frame.i3 F) = 1 := by rw [← SubA2Frame.hTxc F, hFT]; exact hc1
  let D : SubA2State :=
    SubA2State.mk L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0 hb0 A hA hmin x hrx hac htd F hcsz
  have hval : (SubA2State.qM D) ≤ 4 ∧ 8 ≤ (SubA2State.Lm D) ∧
      (if (SubA2State.qM D) = 0 then (SubA2State.Lm D) ≤ 12 else 2 * (SubA2State.Lm D) + 3 * (SubA2State.qM D) ≤ 30) ∧
      (SubA2State.ny D) ≤ 6 ∧ (SubA2State.nhw D) ≤ 3 := by
    have h13 := suba2_lm_le_13 hL hM
    have h8 := suba2_c01_lm_ge_8 hL hM hno6 hc hbal hpos F hcsz
    have hny : (SubA2State.ny D) ≤ 6 := (Finset.card_filter_le _ _).trans (Nat.le_of_eq (SubA2State.card_Y D))
    have hnhw : (SubA2State.nhw D) ≤ 3 := (Finset.card_filter_le _ _).trans (Nat.le_of_eq (SubA2State.card_W012 D))
    have hqM4 : (SubA2State.qM D) ≤ 4 := by
      have h8' : 8 ≤ (SubA2State.Lm D) := h8
      have : 2 * (SubA2State.Lm D) + 3 * (SubA2State.qM D) ≤ 30 := h13.2.1
      omega
    refine ⟨hqM4, h8, ?_, hny, hnhw⟩
    split_ifs with hq0
    · exact h13.2.2 hq0
    · exact h13.2.1
  have hex : ∃ t : CertTree, checkBucket (SubA2State.qM D) (SubA2State.Lm D) (SubA2State.ny D) (SubA2State.nhw D) t = true := by
    have hqM4 := hval.1
    by_cases hq0 : (SubA2State.qM D) = 0
    · exact h1 (SubA2State.qM D) (SubA2State.Lm D) (SubA2State.ny D) (SubA2State.nhw D) (Or.inl hq0) hval
    · by_cases hq2 : (SubA2State.qM D) = 2
      · exact h2 (SubA2State.qM D) (SubA2State.Lm D) (SubA2State.ny D) (SubA2State.nhw D) hq2 hval
      · by_cases hq3 : (SubA2State.qM D) = 3
        · exact h1 (SubA2State.qM D) (SubA2State.Lm D) (SubA2State.ny D) (SubA2State.nhw D) (Or.inr (Or.inl hq3)) hval
        · by_cases hq4 : (SubA2State.qM D) = 4
          · exact h1 (SubA2State.qM D) (SubA2State.Lm D) (SubA2State.ny D) (SubA2State.nhw D) (Or.inr (Or.inr (Or.inl hq4))) hval
          · have hq1 : (SubA2State.qM D) = 1 := by omega
            by_cases hL8 : (SubA2State.Lm D) = 8
            · exact h1 (SubA2State.qM D) (SubA2State.Lm D) (SubA2State.ny D) (SubA2State.nhw D) (Or.inr (Or.inr (Or.inr ⟨hq1, hL8⟩))) hval
            · by_cases hL10 : (SubA2State.Lm D) = 10
              · exact h4 (SubA2State.qM D) (SubA2State.Lm D) (SubA2State.ny D) (SubA2State.nhw D) ⟨hq1, hL10⟩ hval
              · exact h3 (SubA2State.qM D) (SubA2State.Lm D) (SubA2State.ny D) (SubA2State.nhw D) ⟨hq1, hL8, hL10⟩ hval
  obtain ⟨t, ht⟩ := hex
  exact SubA2Setup.SubA2State.checkBucket_sound D t ht

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
