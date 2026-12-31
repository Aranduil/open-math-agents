import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1

/-! SubA2 c0=1 Tier 3: W/Y/Branch soundness (SoundWY..SoundBr2), split on 8 <= Lm. -/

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
  c2n genV0 genV0Raw v0Full_eq p wSplits ySplits co2Splits suba2_edge_cov suba2_c01_csz c2 c2_eq_card_powersetCard
  lin_pack_within suba2_sum_M_split suba2_used_x suba2_block_card_split suba2_pairs_summary suba2_f_pair_cov_all
  uOOf finEnum ApNoX suba2_c01_hit_W34 suba2_color_used_card dbl_count_mem suba2_sum_I_split V0Rec
  V0Rec.mk V0Rec.r V0Rec.td V0Rec.uc0 V1Rec V1Rec.mk V1Rec.r V2Rec V2Rec.mk V2Rec.r V2Rec.uO V2Rec.uc0
  V3Rec V3Rec.mk V3Rec.b V3Rec.cw012 V3Rec.py1 V3Rec.cw012t V3Rec.cwCrt V4Rec V4Rec.mk V4Rec.q
  V4Rec.wT V4Rec.wA V4Rec.yA V4Rec.cw012 V4Rec.w34t V4Rec.wA34 V4Rec.cw012t V4Rec.cwCrt V5Rec
  V5Rec.mk V5Rec.cw012 Ctx.mk W0 SubA2Frame SubA2Frame.mk SubA2Frame.w0 SubA2Frame.w1 SubA2Frame.w2
  SubA2Frame.w3 SubA2Frame.w4 SubA2Frame.i0 SubA2Frame.i1 SubA2Frame.i2 SubA2Frame.i3 SubA2Frame.Tx
  SubA2Frame.hw01 SubA2Frame.hw02 SubA2Frame.hw12 SubA2Frame.hi01 SubA2Frame.hi02 SubA2Frame.hi12
  SubA2Frame.hp0 SubA2Frame.hp1 SubA2Frame.hp2 SubA2Frame.hTx_eq SubA2Frame.hTxc SubA2Frame.hWeq
  SubA2Frame.hx_not SubA2State SubA2State.mk SubA2State.M SubA2State.hL SubA2State.hM SubA2State.hno6
  SubA2State.c SubA2State.hc SubA2State.hbal SubA2State.hb0 SubA2State.A SubA2State.hA SubA2State.hmin
  SubA2State.x SubA2State.hrx SubA2State.hacx SubA2State.htdx SubA2State.F SubA2State.hcsz1 Branch.n2MO1
  n2MO1 CertTree.c0 V0Rec.uO V0Rec.isHi V0Rec.isW52c0 V0Rec.isW52c1 V0Rec.isW52 V0Rec.isW51 V0Rec.isW6
  V0Rec.isM2 V1Rec.uO V2Rec.isHi V2Rec.isY52 V2Rec.isY52c0 V2Rec.isY52c1 V2Rec.isY6 V2Rec.fcap
  V3Rec.w012t V4Rec.w012u V4Rec.w34u V4Rec.yT V4Rec.yO V4Rec.covO V4Rec.yMissPos V4Rec.cMissPos
  W012 W34 Y O_cols F_cols SubA2State.c0 SubA2State.qM v0Of v1Of v2Of W012_hi W51 W52c0 W52c1
  W52 W6 Y_hi Y52 Y52c0 Y52c1 Y6 SubA2State.nhw SubA2State.ny SubA2State.wA0 SubA2State.yA0 SubA2State.Nc0
  v3Of v4Of v5Of g0 g3 sc SubA2State.card_W012 SubA2State.card_W34 SubA2State.card_Y SubA2State.card_O
  SubA2State.card_F SubA2State.v3Of_spec SubA2State.v4Of_spec SubA2State.v5Of_spec SubA2State.hg0_mem
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

open private
  W012_lo EnoX degNoX SubA2State.wy_f_pair_props SubA2State.hg3_mem SubA2State.w012_hi_part SubA2State.cblk_c0_eq
  SubA2State.filter_Ao_eq ub_lp1_sound SubA2State.disj_W012_W34 SubA2State.disj_W012_Y SubA2State.disj_W34_Y
  SubA2State.x_not_W012 SubA2State.x_not_W34 SubA2State.x_not_Y SubA2State.c0_not_F SubA2State.c0_not_O
  SubA2State.triple_x_not_of_ne_c0 SubA2State.triple_le1_W34 SubA2State.W012_hi_sub SubA2State.W012_split
  SubA2State.card_W012_lo SubA2State.sum_cblk_inter_eq_sum_ti SubA2State.ti_filter_le_tc_inter
  SubA2State.v3_w012t_eq SubA2State.v4_w012t_eq SubA2State.f_cblk_hi_le_nhw_sub_py1 SubA2State.sc1_eq_sum_W012
  SubA2State.sc20_eq_sum_W34 SubA2State.ub_rw_cr_sound subset_of_card_inter_eq SubA2State.yy_f_pair_props
  SubA2State.degNoX_W012 SubA2State.degNoX_W34 SubA2State.degNoX_Y SubA2State.enox_uO_sum SubA2State.uO_W012
  SubA2State.uO_W34 SubA2State.uO_Y SubA2State.sum_noX_split SubA2State.f_pairs_Y_le_fcap SubA2State.f_pair_WY_compat
  ub_pyw_pyy_sound
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1

/- === SubA2SoundWY === -/

/- Soundness of all W-level and Y-level equalities and inequalities for SubA2 c0=1:
    EQ_W52C0/C1/51, UW_RCAP0, UW_TF0/1, UW_LC0, UW_PYC_*, UW_P012, UW_LIN,
    UW_CR_*, UW_CRA_*, UW_CY_52C0, UW_N3, UW_YR, UW_YRA, UW_W34C, UW_W0C,
    UW_M2, UW_C2, UW_NO2A, EQ_Y52C0/C1/6, UY_S2, UY_P55, UY_PY0/1, UY_P66. -/



namespace SubA2Setup

open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 SubA2Farkas

namespace SubA2State

variable (D : SubA2State)

private lemma edge_cov_univ {u v : V} (he : ({u, v} : B) ∈ remaining (SubA2State.M D) (SubA2State.A D)) :
    used (SubA2State.c D) (SubA2State.A D) u ∪ used (SubA2State.c D) (SubA2State.A D) v = univ := by
  ext j; simp only [mem_union, mem_univ, iff_true]; exact suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) he j

private lemma f_pair_cov_univ {p : Entry} (hpA : p ∈ (SubA2State.A D)) (hpF : p.2 ∈ (F_cols D)) {u v : V}
    (hpeq : p.1 = {u, v}) (hv : v ∈ (Y D)) :
    used (SubA2State.c D) (SubA2State.A D) u ∪ used (SubA2State.c D) (SubA2State.A D) v = univ := by
  have hxv : ({(SubA2State.x D), v} : B) ∈ remaining (SubA2State.M D) (SubA2State.A D) := mem_nb.mp hv
  have hxv_ne : (SubA2State.x D) ≠ v := fun h => (SubA2State.x_not_Y D) (h ▸ hv)
  have huv_ne : u ≠ v := by
    have h2 := pair2 ((SubA2State.hA D).1 p hpA).1; rw [hpeq] at h2; intro h; subst h; simp at h2
  have hxu_ne : (SubA2State.x D) ≠ u := by
    intro h; subst h
    exact (mem_sdiff.mp hxv).2 (mem_image.mpr ⟨p, hpA, hpeq⟩)
  have hp' : (({v, u} : B), p.2) ∈ (SubA2State.A D) := by
    have : p = ({v, u}, p.2) := Prod.ext (hpeq.trans (Finset.pair_comm u v)) rfl
    exact this ▸ hpA
  have hfx : p.2 ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by
    rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hpF).2
  ext col; simp only [mem_union, mem_univ, iff_true]
  by_cases hcv : col ∈ used (SubA2State.c D) (SubA2State.A D) v
  · exact Or.inr hcv
  · exact Or.inl (suba2_f_pair_cov_all (SubA2State.hA D) (SubA2State.hmin D) hxv_ne hxu_ne huv_ne.symm hxv hp' hfx hcv)

/- ### 1. Exact W-class & Y-class counts and structural properties -/

private def nw52c0 : Nat := (W52c0 D).card
private def nw52c1 : Nat := (W52c1 D).card
private def nw51 : Nat := (W51 D).card
private def nw6 : Nat := (W6 D).card
private def nhi1 : Nat := (nw51 D) + (nw6 D)
private def nm2 : Nat := (nw51 D) + (nw6 D) + (nw52c1 D)
private def Wm2 : B := (W012 D).filter fun w => (V0Rec.isM2 ((v0Of D) w))

private def n52c0 : Nat := (Y52c0 D).card
private def n52c1 : Nat := (Y52c1 D).card
private def n6 : Nat := (Y6 D).card

/-- For `w ∈ W6`, `uO w = 1` and `uc0 w = 0`. -/
private lemma w6_props {w : V} (hw : w ∈ (W6 D)) : (V0Rec.r ((v0Of D) w)) = 6 ∧ (V0Rec.uO ((v0Of D) w)) = 1 ∧ (V0Rec.uc0 ((v0Of D) w)) = 0 := by
  have hw0 := (mem_filter.mp hw).1; have h6 := (mem_filter.mp hw).2
  unfold V0Rec.isW6 at h6; simp only [Bool.and_eq_true, beq_iff_eq] at h6
  have hmem := (SubA2State.hg0_mem D) 11 (by unfold SubA2State.Nc0 SubA2State.wA0 SubA2State.yA0; have := (card_filter_le (W012 D) (fun w => (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w)).trans (Nat.le_of_eq (SubA2State.card_W012 D)); have := (card_filter_le (Y D) (fun y => (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y)).trans (Nat.le_of_eq (SubA2State.card_Y D)); omega)
  let i := (finEnum (W012 D) (SubA2State.card_W012 D)).symm ⟨w, hw0⟩
  have hv : (v0Of D) w ∈ genV0 (SubA2State.qM D) 11 := by have := hmem i; unfold g0 i at this; simpa using this
  have hv : (v0Of D) w ∈ genV0Raw 4 11 := by rw [v0Full_eq]; exact (List.mem_filter.mp hv).1
  unfold genV0Raw at hv
  rw [List.mem_flatMap] at hv; obtain ⟨r, _, hv⟩ := hv
  rw [List.mem_flatMap] at hv; obtain ⟨td, _, hv⟩ := hv
  rw [List.mem_flatMap] at hv; obtain ⟨ac, _, hv⟩ := hv
  split_ifs at hv with hc1
  · rw [List.mem_flatMap] at hv; obtain ⟨qd, _, hv⟩ := hv
    rw [List.mem_filterMap] at hv; obtain ⟨uc0, huc, hv⟩ := hv
    split_ifs at hv with hc2
    · injection hv with hveq
      have hr6 : r = 6 := by have := h6.1; rw [← hveq] at this; exact this
      subst hr6
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.ble_eq, beq_iff_eq] at hc1 hc2
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at huc
      have hrac : 6 + ac ≤ 9 := hc1.1.1.1.1.1.2
      have hrac2 : 6 + ac + 2 * td ≤ 11 := hc1.1.1.1.1.2
      have hactd4 : 4 ≤ ac + td := hc1.1.1.2
      have hactd : ac + td = 4 := by omega
      have huc0 : uc0 = 0 := by
        rcases huc with rfl | rfl
        · rfl
        · exfalso; have h2 := hc2.1; simp only [beq_self_eq_true, Bool.true_eq_false, false_or] at h2; omega
      rw [← hveq]; refine ⟨rfl, (by unfold V0Rec.uO; dsimp only; omega), huc0⟩
  · cases hv

/-- For `w ∈ W51`, `r w = 5`, `uO w = 1`, `uc0 w = 0`. -/
private lemma w51_props {w : V} (hw : w ∈ (W51 D)) : (V0Rec.r ((v0Of D) w)) = 5 ∧ (V0Rec.uO ((v0Of D) w)) = 1 ∧ (V0Rec.uc0 ((v0Of D) w)) = 0 := by
  have hw0 := (mem_filter.mp hw).1; have h51 := (mem_filter.mp hw).2
  unfold V0Rec.isW51 at h51; simp only [Bool.and_eq_true, beq_iff_eq] at h51
  have hxw : ∃ ow ∈ (O_cols D), (({(SubA2State.x D), w} : B), ow) ∈ (SubA2State.A D) := by
    simp only [W012, mem_insert, mem_singleton] at hw0
    rcases hw0 with rfl | rfl | rfl; exact ⟨(SubA2Frame.i0 (SubA2State.F D)), by simp [O_cols], (SubA2Frame.hp0 (SubA2State.F D))⟩; exact ⟨(SubA2Frame.i1 (SubA2State.F D)), by simp [O_cols], (SubA2Frame.hp1 (SubA2State.F D))⟩; exact ⟨(SubA2Frame.i2 (SubA2State.F D)), by simp [O_cols], (SubA2Frame.hp2 (SubA2State.F D))⟩
  obtain ⟨ow, howO, hpow⟩ := hxw
  have hc0_not : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w := fun hc0 => by
    have hsub : ({ow, (SubA2State.c0 D)} : Finset I) ⊆ used (SubA2State.c D) (SubA2State.A D) w \ (F_cols D) := fun j hj => by
      rcases (show j = ow ∨ j = (SubA2State.c0 D) by simpa using hj) with rfl | rfl
      · exact mem_sdiff.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hpow, by simp, rfl⟩), fun hF => (mem_sdiff.mp hF).2 (by simp only [O_cols, mem_insert, mem_singleton] at howO ⊢; tauto)⟩
      · exact mem_sdiff.mpr ⟨hc0, (SubA2State.c0_not_F D)⟩
    have hne : ow ≠ (SubA2State.c0 D) := fun h => (SubA2State.c0_not_O D) (h ▸ howO)
    have h2 := card_le_card hsub; rw [card_pair hne] at h2
    have huO := (SubA2State.uO_W012 D) hw0; unfold uOOf at huO; omega
  exact ⟨h51.1.1, h51.1.2, by simp [v0Of, hc0_not]⟩

private lemma w52c0_props {w : V} (hw : w ∈ (W52c0 D)) : (V0Rec.r ((v0Of D) w)) = 5 ∧ (V0Rec.uO ((v0Of D) w)) = 2 ∧ (V0Rec.uc0 ((v0Of D) w)) = 0 := by
  have h := (mem_filter.mp hw).2; unfold V0Rec.isW52c0 at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1.1.1, h.1.1.2, h.2⟩

private lemma w52c1_props {w : V} (hw : w ∈ (W52c1 D)) : (V0Rec.r ((v0Of D) w)) = 5 ∧ (V0Rec.uO ((v0Of D) w)) = 2 ∧ (V0Rec.uc0 ((v0Of D) w)) = 1 := by
  have h := (mem_filter.mp hw).2; unfold V0Rec.isW52c1 at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1.1.1, h.1.1.2, h.2⟩

/-- Unique `O`-color paired with `x` for `w ∈ W012`. -/
private lemma w012_own_o {w : V} (hw : w ∈ (W012 D)) :
    ∃ ow ∈ (O_cols D), (({(SubA2State.x D), w} : B), ow) ∈ (SubA2State.A D) ∧ ∀ o ∈ (O_cols D), (({(SubA2State.x D), w} : B), o) ∈ (SubA2State.A D) → o = ow := by
  simp only [W012, mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · refine ⟨(SubA2Frame.i0 (SubA2State.F D)), by simp [O_cols], (SubA2Frame.hp0 (SubA2State.F D)), fun o _ ho => ?_⟩
    by_contra hne; exact ((SubA2State.hA D).2 _ ho _ (SubA2Frame.hp0 (SubA2State.F D)) (fun e => hne (by injection e))).1 rfl
  · refine ⟨(SubA2Frame.i1 (SubA2State.F D)), by simp [O_cols], (SubA2Frame.hp1 (SubA2State.F D)), fun o _ ho => ?_⟩
    by_contra hne; exact ((SubA2State.hA D).2 _ ho _ (SubA2Frame.hp1 (SubA2State.F D)) (fun e => hne (by injection e))).1 rfl
  · refine ⟨(SubA2Frame.i2 (SubA2State.F D)), by simp [O_cols], (SubA2Frame.hp2 (SubA2State.F D)), fun o _ ho => ?_⟩
    by_contra hne; exact ((SubA2State.hA D).2 _ ho _ (SubA2Frame.hp2 (SubA2State.F D)) (fun e => hne (by injection e))).1 rfl

/-- Key structural property of `Wm2 = W51 ∪ W6 ∪ W52c1`: `used w ∩ O_cols = {o_w}`! -/
private lemma wm2_used_O_eq {w : V} (hw : w ∈ (Wm2 D)) :
    ∃ ow ∈ (O_cols D), (({(SubA2State.x D), w} : B), ow) ∈ (SubA2State.A D) ∧ used (SubA2State.c D) (SubA2State.A D) w ∩ (O_cols D) = {ow} := by
  have hw0 := (mem_filter.mp hw).1; have hm2 := (mem_filter.mp hw).2
  obtain ⟨ow, howO, hpow, _⟩ := (SubA2State.w012_own_o D) hw0
  have how_in : ow ∈ used (SubA2State.c D) (SubA2State.A D) w ∩ (O_cols D) := mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hpow, by simp, rfl⟩), howO⟩
  have hcard1 : (used (SubA2State.c D) (SubA2State.A D) w ∩ (O_cols D)).card ≤ 1 := by
    have huO := (SubA2State.uO_W012 D) hw0; unfold uOOf at huO
    unfold V0Rec.isM2 at hm2; simp only [Bool.or_eq_true] at hm2
    rcases hm2 with (h51 | h6) | h521
    · have h1 := ((SubA2State.w51_props D) (mem_filter.mpr ⟨hw0, h51⟩)).2.1
      have hsub : used (SubA2State.c D) (SubA2State.A D) w ∩ (O_cols D) ⊆ used (SubA2State.c D) (SubA2State.A D) w \ (F_cols D) := fun j hj =>
        mem_sdiff.mpr ⟨(mem_inter.mp hj).1, fun hF => (mem_sdiff.mp hF).2 (by have hj2 := (mem_inter.mp hj).2; simp only [O_cols, mem_insert, mem_singleton] at hj2 ⊢; tauto)⟩
      have := card_le_card hsub; omega
    · have h1 := ((SubA2State.w6_props D) (mem_filter.mpr ⟨hw0, h6⟩)).2.1
      have hsub : used (SubA2State.c D) (SubA2State.A D) w ∩ (O_cols D) ⊆ used (SubA2State.c D) (SubA2State.A D) w \ (F_cols D) := fun j hj =>
        mem_sdiff.mpr ⟨(mem_inter.mp hj).1, fun hF => (mem_sdiff.mp hF).2 (by have hj2 := (mem_inter.mp hj).2; simp only [O_cols, mem_insert, mem_singleton] at hj2 ⊢; tauto)⟩
      have := card_le_card hsub; omega
    · have hp := (SubA2State.w52c1_props D) (mem_filter.mpr ⟨hw0, h521⟩)
      have hc0 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w \ (F_cols D) := mem_sdiff.mpr ⟨by have := hp.2.2; unfold v0Of at this; by_contra h; simp [h] at this, (SubA2State.c0_not_F D)⟩
      have hsub : used (SubA2State.c D) (SubA2State.A D) w ∩ (O_cols D) ⊆ (used (SubA2State.c D) (SubA2State.A D) w \ (F_cols D)).erase (SubA2State.c0 D) := fun j hj =>
        mem_erase.mpr ⟨fun h => (SubA2State.c0_not_O D) (h ▸ (mem_inter.mp hj).2),
          mem_sdiff.mpr ⟨(mem_inter.mp hj).1, fun hF => (mem_sdiff.mp hF).2 (by have hj2 := (mem_inter.mp hj).2; simp only [O_cols, mem_insert, mem_singleton] at hj2 ⊢; tauto)⟩⟩
      have hle := card_le_card hsub; rw [card_erase_of_mem hc0] at hle; omega
  exact ⟨ow, howO, hpow, (eq_of_subset_of_card_le (singleton_subset_iff.mpr how_in) (by rw [card_singleton]; exact hcard1)).symm⟩

/-- `W012_hi` partitions into `W51`, `W52c0`, `W52c1`, `W6`, so `(nw52c0, nw52c1, nw51) ∈ wSplits wA0 nhw`! -/
private lemma wSplits_mem : ((nw52c0 D), (nw52c1 D), (nw51 D)) ∈ wSplits (SubA2State.wA0 D) (SubA2State.nhw D) := by
  have hpart : (SubA2State.nhw D) = (nw51 D) + (nw52c0 D) + (nw52c1 D) + (nw6 D) := by
    have h1 : ∀ w ∈ (W012_hi D), (1 : Nat) = (if (V0Rec.isW51 ((v0Of D) w)) then 1 else 0) +
        (if (V0Rec.isW52c0 ((v0Of D) w)) then 1 else 0) + (if (V0Rec.isW52c1 ((v0Of D) w)) then 1 else 0) + (if (V0Rec.isW6 ((v0Of D) w)) then 1 else 0) := fun w hw => by
      rcases (SubA2State.w012_hi_part D) w ((SubA2State.W012_hi_sub D) hw) (mem_filter.mp hw).2 with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> simp [a, b, c, d]
    have hs := sum_congr rfl h1
    simp only [sum_const, smul_eq_mul, mul_one, sum_add_distrib, ← sum_filter] at hs
    have hf : ∀ p : V0Rec → Bool, (∀ x, p x = true → (V0Rec.isHi x) = true) →
        ((W012_hi D).filter fun w => p ((v0Of D) w) = true) = (W012 D).filter fun w => p ((v0Of D) w) = true := fun p hp => by
      ext w; simp only [W012_hi, mem_filter]; exact ⟨fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨⟨a, hp _ b⟩, b⟩⟩
    rw [hf _ (fun x h => by unfold V0Rec.isW51 at h; simp at h; exact h.2),
        hf _ (fun x h => by unfold V0Rec.isW52c0 at h; simp at h; exact h.1.2),
        hf _ (fun x h => by unfold V0Rec.isW52c1 at h; simp at h; exact h.1.2),
        hf _ (fun x h => by unfold V0Rec.isW6 at h; simp at h; exact h.2)] at hs
    exact hs
  have hc0_sum : (nw51 D) + (nw52c0 D) + (nw6 D) ≤ 3 - (SubA2State.wA0 D) := by
    let W0 := (W012 D).filter fun w => (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w
    have hW0c : W0.card = 3 - (SubA2State.wA0 D) := by
      have := card_filter_add_card_filter_not (s := (W012 D)) (p := fun w => (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w)
      rw [(SubA2State.card_W012 D)] at this; change (SubA2State.wA0 D) + W0.card = 3 at this; omega
    have hsub : (W51 D) ∪ (W52c0 D) ∪ (W6 D) ⊆ W0 := union_subset (union_subset
      (fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1, by have := ((SubA2State.w51_props D) hw).2.2; unfold v0Of at this; by_contra h; simp [h] at this⟩)
      (fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1, by have := ((SubA2State.w52c0_props D) hw).2.2; unfold v0Of at this; by_contra h; simp [h] at this⟩))
      (fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1, by have := ((SubA2State.w6_props D) hw).2.2; unfold v0Of at this; by_contra h; simp [h] at this⟩)
    have hd12 : Disjoint (W51 D) (W52c0 D) := by rw [disjoint_left]; intro w a b; have := ((SubA2State.w51_props D) a).2.1; have := ((SubA2State.w52c0_props D) b).2.1; omega
    have hd13 : Disjoint (W51 D) (W6 D) := by rw [disjoint_left]; intro w a b; have := ((SubA2State.w51_props D) a).1; have := ((SubA2State.w6_props D) b).1; omega
    have hd23 : Disjoint (W52c0 D) (W6 D) := by rw [disjoint_left]; intro w a b; have := ((SubA2State.w52c0_props D) a).1; have := ((SubA2State.w6_props D) b).1; omega
    have hle := card_le_card hsub
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩), card_union_of_disjoint hd12, hW0c] at hle; exact hle
  have hc1_le : (nw52c1 D) ≤ (SubA2State.wA0 D) := card_le_card fun w hw =>
    mem_filter.mpr ⟨(mem_filter.mp hw).1, by have := ((SubA2State.w52c1_props D) hw).2.2; unfold v0Of at this; by_contra h; simp [h] at this⟩
  unfold wSplits
  rw [List.mem_flatMap]; refine ⟨(nw52c0 D), List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]; refine ⟨(nw52c1 D), List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_filterMap]; refine ⟨(nw51 D), List.mem_range.mpr (by omega), ?_⟩
  have hble : Nat.ble ((SubA2State.nhw D) - ((nw52c0 D) + (nw52c1 D)) - (nw51 D)) (3 - (SubA2State.wA0 D) - (nw52c0 D) - (nw51 D)) = true := Nat.ble_eq.mpr (by omega)
  simp [hble]

/-- `(n52c0, n52c1, n6) ∈ ySplits yA0 ny`. -/
private lemma ySplits_mem : ((n52c0 D), (n52c1 D), (n6 D)) ∈ ySplits (SubA2State.yA0 D) (SubA2State.ny D) := by
  have hd01 : Disjoint (Y52c0 D) (Y52c1 D) := by
    rw [disjoint_left]; intro y a b
    have ha := (mem_filter.mp a).2; have hb := (mem_filter.mp b).2
    unfold V2Rec.isY52c0 at ha; unfold V2Rec.isY52c1 at hb; simp only [Bool.and_eq_true, beq_iff_eq] at ha hb; omega
  have hd06 : Disjoint (Y52c0 D) (Y6 D) := by
    rw [disjoint_left]; intro y a b
    have ha := (mem_filter.mp a).2; have hb := (mem_filter.mp b).2
    unfold V2Rec.isY52c0 V2Rec.isY52 at ha; unfold V2Rec.isY6 at hb; simp only [Bool.and_eq_true, beq_iff_eq] at ha hb; omega
  have hd16 : Disjoint (Y52c1 D) (Y6 D) := by
    rw [disjoint_left]; intro y a b
    have ha := (mem_filter.mp a).2; have hb := (mem_filter.mp b).2
    unfold V2Rec.isY52c1 V2Rec.isY52 at ha; unfold V2Rec.isY6 at hb; simp only [Bool.and_eq_true, beq_iff_eq] at ha hb; omega
  have hsub : (Y52c0 D) ∪ (Y52c1 D) ∪ (Y6 D) ⊆ (Y_hi D) := union_subset (union_subset
    (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, by have := (mem_filter.mp hy).2; unfold V2Rec.isY52c0 V2Rec.isY52 at this; simp only [Bool.and_eq_true, beq_iff_eq] at this; unfold V2Rec.isHi; exact Nat.ble_eq.mpr (by omega)⟩)
    (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, by have := (mem_filter.mp hy).2; unfold V2Rec.isY52c1 V2Rec.isY52 at this; simp only [Bool.and_eq_true, beq_iff_eq] at this; unfold V2Rec.isHi; exact Nat.ble_eq.mpr (by omega)⟩))
    (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, by have := (mem_filter.mp hy).2; unfold V2Rec.isY6 at this; simp only [beq_iff_eq] at this; unfold V2Rec.isHi; exact Nat.ble_eq.mpr (by omega)⟩)
  have hsum_le := card_le_card hsub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd06, hd16⟩), card_union_of_disjoint hd01] at hsum_le
  change (n52c0 D) + (n52c1 D) + (n6 D) ≤ (SubA2State.ny D) at hsum_le
  have hc0_le : (n52c0 D) ≤ 6 - (SubA2State.yA0 D) := by
    have hY0 : ((Y D).filter fun y => (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) y).card = 6 - (SubA2State.yA0 D) := by
      have := card_filter_add_card_filter_not (s := (Y D)) (p := fun y => (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y)
      rw [(SubA2State.card_Y D)] at this; change (SubA2State.yA0 D) + _ = 6 at this; omega
    rw [← hY0]; refine card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, ?_⟩
    have h := (mem_filter.mp hy).2; unfold V2Rec.isY52c0 at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    have := h.2; unfold v2Of at this; by_contra hc; simp [hc] at this
  have hc1_le : (n52c1 D) ≤ (SubA2State.yA0 D) := card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, by
      have h := (mem_filter.mp hy).2; unfold V2Rec.isY52c1 at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
      have := h.2; unfold v2Of at this; by_contra hc; simp [hc] at this⟩
  unfold ySplits
  rw [List.mem_flatMap]; refine ⟨(n52c0 D), List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]; refine ⟨(n52c1 D), List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_map]; exact ⟨(n6 D), List.mem_range.mpr (by omega), rfl⟩

/- ### 2. `UW_RCAP0`, `UW_TF0/1`, `UW_LC0`, `UW_PYC_*`, `UW_P012`, `UW_LIN` -/

private lemma uw_basic_sound :
    -- UW_RCAP0
    ((sc D) 19 ≤ ((SubA2State.nhw D) - (nw52c1 D)) * min 2 (SubA2State.wA0 D) + (nw52c1 D) * 2) ∧
    -- UW_TF0
    ((sc D) 15 + (sc D) 9 + (sc D) 10 ≤ 3 * (nw52c0 D) + ∑ w ∈ (Wm2 D), (V0Rec.td ((v0Of D) w))) ∧
    -- UW_TF1
    (∑ w ∈ (Wm2 D), (V0Rec.td ((v0Of D) w)) ≤ (sc D) 15) ∧
    -- UW_LC0
    ((nw52c0 D) + (nw51 D) + (nw6 D) + 1 ≤ 3 - (SubA2State.wA0 D) →
      (∑ w ∈ (W012_lo D), if (V0Rec.uc0 ((v0Of D) w)) = 0 then (V0Rec.r ((v0Of D) w)) else 0) + (sc D) 20 ≤
      ((3 - (SubA2State.wA0 D)) - ((nw52c0 D) + (nw51 D) + (nw6 D))) * (SubA2State.yA0 D) + (sc D) 0 + (sc D) 1) ∧
    -- UW_PYC_51/52C0/52C1/6
    ((sc D) 8 ≤ ∑ f ∈ (F_cols D), min (nw51 D) (V3Rec.py1 ((v3Of D) f))) ∧
    ((sc D) 9 + (sc D) 10 ≤ ∑ f ∈ (F_cols D), min (nw52c0 D) (V3Rec.py1 ((v3Of D) f))) ∧
    ((sc D) 11 + (sc D) 12 ≤ ∑ f ∈ (F_cols D), min (nw52c1 D) (V3Rec.py1 ((v3Of D) f))) ∧
    ((sc D) 13 ≤ ∑ f ∈ (F_cols D), min (nw6 D) (V3Rec.py1 ((v3Of D) f))) ∧
    -- UW_P012
    ((2 ≤ (nw52c0 D) + (nw51 D) ∨ 2 ≤ (nw52c1 D)) → (sc D) 0 + ∑ f ∈ (F_cols D), (V3Rec.cw012 ((v3Of D) f)) ≤ 2 + ∑ f ∈ (F_cols D), (V3Rec.cw012t ((v3Of D) f))) ∧
    -- UW_LIN
    (((SubA2State.nhw D) = 2 ∧ !((nw52c0 D) = 1 ∧ (nw52c1 D) = 1)) →
      (sc D) 0 + ((F_cols D).filter fun f => (V3Rec.py1 ((v3Of D) f)) = 1 ∧ 1 ≤ (V3Rec.cw012 ((v3Of D) f))).card ≤ 2) := by
  -- Helper: Wm2 ∪ W52c0 = W012_hi (disjoint!)
  have hWm2_disj : Disjoint (Wm2 D) (W52c0 D) := by
    rw [disjoint_left]; intro w h1 h2
    have hm := (mem_filter.mp h1).2; have h0 := (mem_filter.mp h2).2
    have hhi := (mem_filter.mp h2).1
    have hp := (SubA2State.w012_hi_part D) w hhi (by unfold V0Rec.isW52c0 at h0; simp at h0; exact h0.1.2)
    unfold V0Rec.isM2 at hm; simp only [Bool.or_eq_true] at hm
    rcases hp with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> simp_all
  have hWm2_union : (Wm2 D) ∪ (W52c0 D) = (W012_hi D) := by
    ext w; simp only [mem_union, Wm2, W52c0, W012_hi, mem_filter, V0Rec.isM2, Bool.or_eq_true]
    constructor
    · rintro (⟨hw, (h51 | h6) | h521⟩ | ⟨hw, h520⟩)
      · exact ⟨hw, by unfold V0Rec.isW51 at h51; simp at h51; exact h51.2⟩
      · exact ⟨hw, by unfold V0Rec.isW6 at h6; simp at h6; exact h6.2⟩
      · exact ⟨hw, by unfold V0Rec.isW52c1 at h521; simp at h521; exact h521.1.2⟩
      · exact ⟨hw, by unfold V0Rec.isW52c0 at h520; simp at h520; exact h520.1.2⟩
    · rintro ⟨hw, hhi⟩; rcases (SubA2State.w012_hi_part D) w hw hhi with ⟨a, _, _, _⟩ | ⟨_, b, _, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, _, d⟩
      · exact Or.inl ⟨hw, Or.inl (Or.inl a)⟩
      · exact Or.inr ⟨hw, b⟩
      · exact Or.inl ⟨hw, Or.inr c⟩
      · exact Or.inl ⟨hw, Or.inl (Or.inr d)⟩
  -- Helper: PYC bound for any subset U ⊆ W012!
  have hPYC : ∀ U : B, U ⊆ (W012 D) →
      ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card ≤
      ∑ f ∈ (F_cols D), min U.card (V3Rec.py1 ((v3Of D) f)) := fun U hU => by
    have hdisj : Set.PairwiseDisjoint ((F_cols D) : Set I) (fun f => (SubA2State.A D).filter fun p => p.2 = f ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1) :=
      fun f1 _ f2 _ hne => by change Disjoint _ _; rw [disjoint_left]; intro p a b; exact hne ((mem_filter.mp a).2.1.symm.trans (mem_filter.mp b).2.1)
    have hbi : (F_cols D).biUnion (fun f => (SubA2State.A D).filter fun p => p.2 = f ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1) =
        (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1 := by
      ext p; simp only [mem_biUnion, mem_filter]; exact ⟨fun ⟨f, hf, hpA, hpf, h2⟩ => ⟨hpA, hpf ▸ hf, h2⟩, fun ⟨hpA, hpF, h2⟩ => ⟨p.2, hpF, hpA, rfl, h2⟩⟩
    rw [← hbi, card_biUnion hdisj]; refine sum_le_sum fun f hf => le_min ?_ ?_
    · refine card_le_card_of_injOn (fun p => if h : (p.1 ∩ U).Nonempty then Classical.choose h else (SubA2State.x D)) ?_ ?_
      · intro p hp; have hne : (p.1 ∩ U).Nonempty := card_pos.mp (by have := (mem_filter.mp hp).2.2.1; omega)
        dsimp only; rw [dif_pos hne]; exact (mem_inter.mp (Classical.choose_spec hne)).2
      · intro p1 h1 p2 h2 heq
        have hn1 : (p1.1 ∩ U).Nonempty := card_pos.mp (by have := (mem_filter.mp h1).2.2.1; omega)
        have hn2 : (p2.1 ∩ U).Nonempty := card_pos.mp (by have := (mem_filter.mp h2).2.2.1; omega)
        dsimp only at heq; rw [dif_pos hn1, dif_pos hn2] at heq; by_contra hne
        exact disjoint_left.mp (((SubA2State.hA D).2 p1 (mem_filter.mp h1).1 p2 (mem_filter.mp h2).1 hne).2 ((mem_filter.mp h1).2.1.trans (mem_filter.mp h2).2.1.symm))
          (mem_inter.mp (Classical.choose_spec hn1)).1 (heq ▸ (mem_inter.mp (Classical.choose_spec hn2)).1)
    · have hs := ((SubA2State.v3Of_spec D) hf).2
      have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
      have hPs : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter fun p => p.2 = f := by
        ext p; simp only [ApNoX, mem_filter]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, h1, hx, h2⟩))⟩⟩
      rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hPs]
      refine card_le_card fun p hp => ?_
      obtain ⟨hpA, hpf, hU1, hY1⟩ := mem_filter.mp hp
      have h2p := pair2 ((SubA2State.hA D).1 p hpA).1
      have hW_ge1 : 1 ≤ (p.1 ∩ (W012 D)).card := (by omega : 1 ≤ (p.1 ∩ U).card).trans (card_le_card (inter_subset_inter_left hU))
      have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W012 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
      rw [card_union_of_disjoint ((SubA2State.disj_W012_Y D).mono inter_subset_right inter_subset_right)] at hu
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hpf⟩, by change (p.1 ∩ (W012 D)).card = 1; omega, hY1⟩
  -- Helper: if {w1, w2} ⊆ W012 (w1 ≠ w2) misses some color j ∉ F_cols (j ∉ used w1 ∧ j ∉ used w2),
  -- then {w1, w2} is NEITHER in remaining M A NOR in A with an F-color!
  have hno_pair_of_miss : ∀ w1 w2 : V, w1 ∈ (W012 D) → w2 ∈ (W012 D) → w1 ≠ w2 →
      (∃ j : I, j ∉ used (SubA2State.c D) (SubA2State.A D) w1 ∧ j ∉ used (SubA2State.c D) (SubA2State.A D) w2) →
      ({w1, w2} : B) ∉ remaining (SubA2State.M D) (SubA2State.A D) ∧ ∀ f ∈ (F_cols D), (({w1, w2} : B), f) ∉ (SubA2State.A D) := by
    rintro w1 w2 hw1 hw2 hne ⟨j, hj1, hj2⟩
    refine ⟨fun he => (suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) he j).elim hj1 hj2, fun f hf hp => ?_⟩
    -- Recolor ({w1, w2}, f) -> ({w1, w2}, j): preserves Valid and phi, then violates hb0 at (x, w1)!
    have hjf : j ≠ f := fun h => hj1 (h ▸ mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩))
    let A' : Assign := insert (({w1, w2} : B), j) ((SubA2State.A D).erase (({w1, w2} : B), f))
    have hnotmem : (({w1, w2} : B), j) ∉ (SubA2State.A D).erase (({w1, w2} : B), f) := fun hm =>
      ((SubA2State.hA D).2 _ (mem_erase.mp hm).2 _ hp (fun e => hjf (by injection e))).1 rfl
    have hA' : Valid (SubA2State.c D) A' := by
      constructor
      · intro q hq; rcases mem_insert.mp hq with rfl | hqe
        · refine ⟨((SubA2State.hA D).1 _ hp).1, fun T hTj => ?_⟩
          rw [disjoint_left]; intro v hvT hv
          rcases (show v = w1 ∨ v = w2 by simpa using hv) with rfl | rfl
          · exact hj1 (mem_union_left _ (mem_tc.mpr ⟨T, hvT, hTj⟩))
          · exact hj2 (mem_union_left _ (mem_tc.mpr ⟨T, hvT, hTj⟩))
        · exact (SubA2State.hA D).1 q (mem_erase.mp hqe).2
      · intro q1 hq1 q2 hq2 hne'
        rcases mem_insert.mp hq1 with rfl | hq1e <;> rcases mem_insert.mp hq2 with rfl | hq2e
        · exact (hne' rfl).elim
        · have hq2A := (mem_erase.mp hq2e).2
          have hq2ne : q2 ≠ (({w1, w2} : B), f) := (mem_erase.mp hq2e).1
          refine ⟨fun h1 => ((SubA2State.hA D).2 _ hp q2 hq2A hq2ne.symm).1 h1, fun hc => ?_⟩
          rw [disjoint_left]; intro v hv hv2
          rcases (show v = w1 ∨ v = w2 by simpa using hv) with rfl | rfl
          · exact hj1 (mem_union_right _ (mem_pc.mpr ⟨q2, hq2A, hv2, hc.symm⟩))
          · exact hj2 (mem_union_right _ (mem_pc.mpr ⟨q2, hq2A, hv2, hc.symm⟩))
        · have hq1A := (mem_erase.mp hq1e).2
          have hq1ne : q1 ≠ (({w1, w2} : B), f) := (mem_erase.mp hq1e).1
          refine ⟨fun h1 => ((SubA2State.hA D).2 q1 hq1A _ hp hq1ne).1 h1, fun hc => ?_⟩
          rw [disjoint_left]; intro v hv1 hv
          rcases (show v = w1 ∨ v = w2 by simpa using hv) with rfl | rfl
          · exact hj1 (mem_union_right _ (mem_pc.mpr ⟨q1, hq1A, hv1, hc⟩))
          · exact hj2 (mem_union_right _ (mem_pc.mpr ⟨q1, hq1A, hv1, hc⟩))
        · exact (SubA2State.hA D).2 q1 (mem_erase.mp hq1e).2 q2 (mem_erase.mp hq2e).2 hne'
    have himg : A'.image Prod.fst = (SubA2State.A D).image Prod.fst := by
      ext e; simp only [A', image_insert, mem_insert, mem_image, mem_erase]
      constructor
      · rintro (rfl | ⟨q, ⟨_, hqA⟩, rfl⟩); exact ⟨_, hp, rfl⟩; exact ⟨q, hqA, rfl⟩
      · rintro ⟨q, hqA, rfl⟩; by_cases hqp : q = (({w1, w2} : B), f); exact Or.inl (by rw [hqp]); exact Or.inr ⟨q, ⟨hqp, hqA⟩, rfl⟩
    have hrem : remaining (SubA2State.M D) A' = remaining (SubA2State.M D) (SubA2State.A D) := by unfold remaining; rw [himg]
    have hphi : phi (SubA2State.M D) A' = phi (SubA2State.M D) (SubA2State.A D) := by unfold phi rdeg; rw [hrem]
    have hmin' : ∀ G, Valid (SubA2State.c D) G → phi (SubA2State.M D) A' ≤ phi (SubA2State.M D) G := fun G hG => hphi ▸ (SubA2State.hmin D) G hG
    have hrx' : rdeg (SubA2State.M D) A' (SubA2State.x D) = 6 := by unfold rdeg; rw [hrem]; exact (SubA2State.hrx D)
    have hacx' : ac A' (SubA2State.x D) = 3 := by
      have hxne : (SubA2State.x D) ∉ ({w1, w2} : B) := fun hx => by
        rcases (show (SubA2State.x D) = w1 ∨ (SubA2State.x D) = w2 by simpa using hx) with h | h
        · exact (SubA2State.x_not_W012 D) (h ▸ hw1)
        · exact (SubA2State.x_not_W012 D) (h ▸ hw2)
      have heq : A'.filter (fun q => (SubA2State.x D) ∈ q.1) = (SubA2State.A D).filter (fun q => (SubA2State.x D) ∈ q.1) := by
        ext q; simp only [A', mem_filter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, hqA⟩, hxq⟩; exact (hxne hxq).elim; exact ⟨hqA, hxq⟩
        · rintro ⟨hqA, hxq⟩; exact ⟨Or.inr ⟨fun h => hxne (by rw [h] at hxq; exact hxq), hqA⟩, hxq⟩
      unfold ac ai; rw [heq]; exact (SubA2State.hacx D)
    obtain ⟨ow1, _, hpow1, _⟩ := (SubA2State.w012_own_o D) hw1
    have hpow1' : (({(SubA2State.x D), w1} : B), ow1) ∈ A' := mem_insert_of_mem (mem_erase.mpr ⟨fun h => (SubA2State.x_not_W012 D) (by
      have h1 : (SubA2State.x D) ∈ ({w1, w2} : B) := by rw [← (by injection h : ({(SubA2State.x D), w1} : B) = {w1, w2})]; simp
      rcases (show (SubA2State.x D) = w1 ∨ (SubA2State.x D) = w2 by simpa using h1) with e | e; exact e ▸ hw1; exact e ▸ hw2), hpow1⟩)
    have hfx' : f ∉ used (SubA2State.c D) A' (SubA2State.x D) := by
      have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
      intro h; rcases mem_union.mp h with htc | hpc
      · exact hfx (mem_union_left _ htc)
      · obtain ⟨q, hqA', hxq, hqf⟩ := mem_pc.mp hpc
        rcases mem_insert.mp hqA' with rfl | hqe
        · exact hjf hqf
        · exact hfx (mem_union_right _ (mem_pc.mpr ⟨q, (mem_erase.mp hqe).2, hxq, hqf⟩))
    have hfw1' := (SubA2State.hb0 D) A' hA' hmin' (SubA2State.x D) hrx' hacx' (SubA2State.htdx D) _ hpow1' (by simp) w1 (by simp) (fun h => (SubA2State.x_not_W012 D) (h ▸ hw1)) f hfx'
    rcases mem_union.mp hfw1' with htc | hpc
    · obtain ⟨T, hw1T, hTf⟩ := mem_tc.mp htc
      exact disjoint_left.mp (((SubA2State.hA D).1 _ hp).2 T hTf) hw1T (by simp)
    · obtain ⟨q, hqA', hw1q, hqf⟩ := mem_pc.mp hpc
      rcases mem_insert.mp hqA' with rfl | hqe
      · exact hjf hqf
      · exact disjoint_left.mp (((SubA2State.hA D).2 q (mem_erase.mp hqe).2 _ hp (mem_erase.mp hqe).1).2 hqf) hw1q (by simp)
  -- Helper: PY split for W52c0/W52c1 reused from ub_pyw_pyy_sound
  have hPY_sp : ∀ U : B, U ⊆ (W012 D) →
      ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1).card +
      ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1).card =
      ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card := by
    intro U hU
    have hsp : ∀ p : Entry, (p.1 ∩ (Y D)).card = (p.1 ∩ (Y52 D)).card + (p.1 ∩ ((Y D) \ (Y52 D))).card := fun p => by
      rw [← card_union_of_disjoint (by rw [disjoint_left]; intro z a b; exact (mem_sdiff.mp (mem_inter.mp b).2).2 (mem_inter.mp a).2)]
      congr 1; ext z; simp only [mem_inter, mem_union, mem_sdiff]; have hsub : (Y52 D) ⊆ (Y D) := filter_subset _ _
      exact ⟨fun ⟨a, b⟩ => if h : z ∈ (Y52 D) then Or.inl ⟨a, h⟩ else Or.inr ⟨a, b, h⟩, fun h => h.elim (fun ⟨a, b⟩ => ⟨a, hsub b⟩) (fun ⟨a, b, _⟩ => ⟨a, b⟩)⟩
    have hd : Disjoint ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1)
        ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1) := by
      rw [disjoint_left]; intro p h1 h2; have h2p := pair2 ((SubA2State.hA D).1 p (mem_filter.mp h1).1).1
      have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ U ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
      rw [card_union_of_disjoint (((SubA2State.disj_W012_Y D).mono_left hU).mono inter_subset_right inter_subset_right), hsp p] at hu
      have := (mem_filter.mp h1).2.2.1; have := (mem_filter.mp h1).2.2.2; have := (mem_filter.mp h2).2.2.2; omega
    rw [← card_union_of_disjoint hd]; congr 1; ext p; simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨hpA, hpF, hU1, h1⟩ | ⟨hpA, hpF, hU1, h2⟩) <;> refine ⟨hpA, hpF, hU1, ?_⟩
      · have h2p := pair2 ((SubA2State.hA D).1 p hpA).1; have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ U ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
        rw [card_union_of_disjoint (((SubA2State.disj_W012_Y D).mono_left hU).mono inter_subset_right inter_subset_right)] at hu; have := hsp p; omega
      · have h2p := pair2 ((SubA2State.hA D).1 p hpA).1; have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ U ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
        rw [card_union_of_disjoint (((SubA2State.disj_W012_Y D).mono_left hU).mono inter_subset_right inter_subset_right)] at hu; have := hsp p; omega
    · rintro ⟨hpA, hpF, hU1, hY1⟩; have := hsp p; by_cases h1 : (p.1 ∩ (Y52 D)).card = 1; exact Or.inl ⟨hpA, hpF, hU1, h1⟩; exact Or.inr ⟨hpA, hpF, hU1, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- UW_RCAP0
    have hsplit : (W012_hi D) = ((W012_hi D) \ (W52c1 D)) ∪ (W52c1 D) := by
      ext w; simp only [mem_union, mem_sdiff, W52c1, W012_hi, mem_filter]
      constructor
      · intro h; by_cases h1 : (V0Rec.isW52c1 ((v0Of D) w)) = true; exact Or.inr ⟨h.1, h1⟩; exact Or.inl ⟨h, fun c => h1 c.2⟩
      · rintro (⟨h, _⟩ | ⟨hw, h1⟩); exact h; exact ⟨hw, by unfold V0Rec.isW52c1 at h1; simp at h1; exact h1.1.2⟩
    have hsub52c1 : (W52c1 D) ⊆ (W012_hi D) := fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1, by have := (mem_filter.mp hw).2; unfold V0Rec.isW52c1 at this; simp at this; exact this.1.2⟩
    change ∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card ≤ _
    rw [hsplit, sum_union disjoint_sdiff_self_left]
    refine Nat.add_le_add ?_ ?_
    · calc ∑ w ∈ (W012_hi D) \ (W52c1 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card
          ≤ ∑ _w ∈ (W012_hi D) \ (W52c1 D), min 2 (SubA2State.wA0 D) := sum_le_sum fun w hw => le_min ?_ ?_
        _ = ((SubA2State.nhw D) - (nw52c1 D)) * min 2 (SubA2State.wA0 D) := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset hsub52c1]; rfl
      · have hsub : nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D) ⊆ (W012 D).erase w := fun v hv =>
          mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv).1)).1).symm, (mem_inter.mp hv).2⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem ((SubA2State.W012_hi_sub D) (mem_sdiff.mp hw).1), (SubA2State.card_W012 D)])
      · have huc0 : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w := by
          have hw0 := (mem_filter.mp (mem_sdiff.mp hw).1).1; have hhi := (mem_filter.mp (mem_sdiff.mp hw).1).2
          have hnot : (V0Rec.isW52c1 ((v0Of D) w)) = false := by
            have h2 := (mem_sdiff.mp hw).2; rw [W52c1, mem_filter] at h2; cases h : (V0Rec.isW52c1 ((v0Of D) w)); rfl; exact absurd ⟨hw0, h⟩ h2
          rcases (SubA2State.w012_hi_part D) w hw0 hhi with ⟨a, _, _, _⟩ | ⟨_, b, _, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, _, d⟩
          · have := ((SubA2State.w51_props D) (mem_filter.mpr ⟨hw0, a⟩)).2.2; unfold v0Of at this; by_contra h; simp [h] at this
          · have := ((SubA2State.w52c0_props D) (mem_filter.mpr ⟨hw0, b⟩)).2.2; unfold v0Of at this; by_contra h; simp [h] at this
          · simp [hnot] at c
          · have := ((SubA2State.w6_props D) (mem_filter.mpr ⟨hw0, d⟩)).2.2; unfold v0Of at this; by_contra h; simp [h] at this
        refine card_le_card fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).2,
          (suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) (mem_nb.mp (mem_inter.mp hv).1) (SubA2State.c0 D)).resolve_left huc0⟩
    · calc ∑ w ∈ (W52c1 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card
          ≤ ∑ _w ∈ (W52c1 D), 2 := sum_le_sum fun w hw => by
            have hsub : nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D) ⊆ (W012 D).erase w := fun v hv =>
              mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv).1)).1).symm, (mem_inter.mp hv).2⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem (filter_subset _ _ hw), (SubA2State.card_W012 D)])
        _ = (nw52c1 D) * 2 := by rw [sum_const, smul_eq_mul]; rfl
  · -- UW_TF0
    have h910 : (sc D) 9 + (sc D) 10 = ∑ w ∈ (W52c0 D), ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ w ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1).card := by
      rw [show (sc D) 9 + (sc D) 10 = _ from hPY_sp (W52c0 D) (filter_subset _ _)]
      let S := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c0 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1
      calc S.card = ∑ p ∈ S, (p.1 ∩ (W52c0 D)).card := by rw [card_eq_sum_ones]; exact sum_congr rfl fun p hp => (mem_filter.mp hp).2.2.1.symm
        _ = ∑ w ∈ (W52c0 D), (S.filter fun p => w ∈ p.1).card := (dbl_count_mem S (W52c0 D) Prod.fst).symm
        _ = ∑ w ∈ (W52c0 D), ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ w ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1).card := by
            refine sum_congr rfl fun w hw => by
              congr 1; ext p; simp only [S, mem_filter]
              refine ⟨fun ⟨⟨a, b, _, d⟩, e⟩ => ⟨a, b, e, d⟩, fun ⟨a, b, e, d⟩ => ⟨⟨a, b, by
                have h2p := pair2 ((SubA2State.hA D).1 p a).1
                have hge1 : 1 ≤ (p.1 ∩ (W52c0 D)).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨e, hw⟩⟩
                have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c0 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
                have hdj : Disjoint (p.1 ∩ (W52c0 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right
                rw [card_union_of_disjoint hdj] at hu
                omega, d⟩, e⟩⟩
    have h15 : (sc D) 15 = (∑ w ∈ (Wm2 D), ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D)).card) +
        ∑ w ∈ (W52c0 D), ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D)).card := by
      change ∑ w ∈ (W012_hi D), _ = _; rw [← hWm2_union, sum_union hWm2_disj]
    rw [add_assoc ((sc D) 15), h15, h910]
    have hm2_le : ∑ w ∈ (Wm2 D), ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D)).card ≤ ∑ w ∈ (Wm2 D), (V0Rec.td ((v0Of D) w)) :=
      sum_le_sum fun w _ => (card_filter_le _ _).trans (Nat.le_of_eq (ti_card (M := (SubA2State.M D)) w))
    have h520_le : (∑ w ∈ (W52c0 D), ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D)).card) +
        (∑ w ∈ (W52c0 D), ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ w ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1).card) ≤ 3 * (nw52c0 D) := by
      rw [← sum_add_distrib]
      calc _ ≤ ∑ _w ∈ (W52c0 D), 3 := sum_le_sum fun w _ => by
            have h1 := (SubA2State.ti_filter_le_tc_inter D) (F_cols D) w
            have h2 : ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ w ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1).card ≤ (pc (SubA2State.A D) w ∩ (F_cols D)).card := by
              refine card_le_card_of_injOn Prod.snd (fun p hp => mem_inter.mpr ⟨mem_pc.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1, rfl⟩, (mem_filter.mp hp).2.1⟩) ?_
              intro p1 hp1 p2 hp2 heq; by_contra hne
              exact disjoint_left.mp (((SubA2State.hA D).2 p1 (mem_filter.mp hp1).1 p2 (mem_filter.mp hp2).1 hne).2 heq) (mem_filter.mp hp1).2.2.1 (mem_filter.mp hp2).2.2.1
            have hd : Disjoint (tc (SubA2State.c D) w ∩ (F_cols D)) (pc (SubA2State.A D) w ∩ (F_cols D)) := by
              rw [disjoint_left]; intro j a b
              obtain ⟨T, hwT, hTj⟩ := mem_tc.mp (mem_inter.mp a).1; obtain ⟨p, hpA, hwp, hpj⟩ := mem_pc.mp (mem_inter.mp b).1
              exact disjoint_left.mp (((SubA2State.hA D).1 p hpA).2 T (hTj.trans hpj.symm)) hwT hwp
            have h3 := card_le_card (union_subset (inter_subset_right : tc (SubA2State.c D) w ∩ (F_cols D) ⊆ (F_cols D)) (inter_subset_right : pc (SubA2State.A D) w ∩ (F_cols D) ⊆ (F_cols D)))
            rw [card_union_of_disjoint hd, (SubA2State.card_F D)] at h3; omega
        _ = 3 * (nw52c0 D) := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
    omega
  · -- UW_TF1
    have h15 : (sc D) 15 = (∑ w ∈ (Wm2 D), ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D)).card) +
        ∑ w ∈ (W52c0 D), ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D)).card := by
      change ∑ w ∈ (W012_hi D), _ = _; rw [← hWm2_union, sum_union hWm2_disj]
    rw [h15]
    have heq : ∑ w ∈ (Wm2 D), (V0Rec.td ((v0Of D) w)) = ∑ w ∈ (Wm2 D), ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D)).card := by
      refine sum_congr rfl fun w hw => ?_
      obtain ⟨ow, _, hpow, hOeq⟩ := (SubA2State.wm2_used_O_eq D) hw
      have hfilt : (ti (M := (SubA2State.M D)) w).filter (fun T => (SubA2State.c D) T ∈ (F_cols D)) = ti (M := (SubA2State.M D)) w := by
        ext T; simp only [mem_filter, and_iff_left_iff_imp]; intro hT
        have hwT : w ∈ T.1 := (mem_filter.mp hT).2
        have hnotc0 : (SubA2State.c D) T ≠ (SubA2State.c0 D) := fun h => by
          have hTx : T = (SubA2Frame.Tx (SubA2State.F D)) := mem_singleton.mp ((SubA2State.cblk_c0_eq D) ▸ mem_filter.mpr ⟨mem_univ _, h⟩)
          rw [hTx, (SubA2Frame.hTx_eq (SubA2State.F D))] at hwT
          rcases (show w = (SubA2State.x D) ∨ w = (SubA2Frame.w3 (SubA2State.F D)) ∨ w = (SubA2Frame.w4 (SubA2State.F D)) by simpa using hwT) with rfl | rfl | rfl
          · exact (SubA2State.x_not_W012 D) (mem_filter.mp hw).1
          · exact disjoint_left.mp (SubA2State.disj_W012_W34 D) (mem_filter.mp hw).1 (by simp [W34])
          · exact disjoint_left.mp (SubA2State.disj_W012_W34 D) (mem_filter.mp hw).1 (by simp [W34])
        have hnotO : (SubA2State.c D) T ∉ (O_cols D) := fun hO => by
          have hm : (SubA2State.c D) T ∈ used (SubA2State.c D) (SubA2State.A D) w ∩ (O_cols D) := mem_inter.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨T, hwT, rfl⟩), hO⟩
          rw [hOeq, mem_singleton] at hm
          exact disjoint_left.mp (((SubA2State.hA D).1 _ hpow).2 T hm) hwT (by simp)
        exact mem_sdiff.mpr ⟨mem_univ _, fun h4 => by simp [O_cols, SubA2State.c0] at hnotc0 hnotO h4; tauto⟩
      rw [hfilt]; exact (ti_card (M := (SubA2State.M D)) w).symm
    omega
  · -- UW_LC0
    intro _
    let Wlo0 := (W012_lo D).filter fun w => (V0Rec.uc0 ((v0Of D) w)) = 0
    have hcard_Wlo0 : Wlo0.card = (3 - (SubA2State.wA0 D)) - ((nw52c0 D) + (nw51 D) + (nw6 D)) := by
      let W0 := (W012 D).filter fun w => (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w
      have hW0c : W0.card = 3 - (SubA2State.wA0 D) := by
        have := card_filter_add_card_filter_not (s := (W012 D)) (p := fun w => (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w)
        rw [(SubA2State.card_W012 D)] at this; change (SubA2State.wA0 D) + W0.card = 3 at this; omega
      have hpart : W0 = ((W52c0 D) ∪ (W51 D) ∪ (W6 D)) ∪ Wlo0 := by
        ext w; simp only [W0, Wlo0, W012_lo, W52c0, W51, W6, mem_union, mem_filter]
        constructor
        · rintro ⟨hw, hc0⟩
          by_cases hhi : (V0Rec.isHi ((v0Of D) w)) = true
          · left; rcases (SubA2State.w012_hi_part D) w hw hhi with ⟨a, _, _, _⟩ | ⟨_, b, _, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, _, d⟩
            · exact Or.inl (Or.inr ⟨hw, a⟩)
            · exact Or.inl (Or.inl ⟨hw, b⟩)
            · exfalso; have := ((SubA2State.w52c1_props D) (mem_filter.mpr ⟨hw, c⟩)).2.2; unfold v0Of at this; simp [hc0] at this
            · exact Or.inr ⟨hw, d⟩
          · right; exact ⟨⟨hw, by cases h : (V0Rec.isHi ((v0Of D) w)); rfl; exact absurd h hhi⟩, by simp [v0Of, hc0]⟩
        · rintro (((⟨hw, h⟩ | ⟨hw, h⟩) | ⟨hw, h⟩) | ⟨⟨hw, _⟩, hc0⟩)
          · exact ⟨hw, by have := ((SubA2State.w52c0_props D) (mem_filter.mpr ⟨hw, h⟩)).2.2; unfold v0Of at this; by_contra c; simp [c] at this⟩
          · exact ⟨hw, by have := ((SubA2State.w51_props D) (mem_filter.mpr ⟨hw, h⟩)).2.2; unfold v0Of at this; by_contra c; simp [c] at this⟩
          · exact ⟨hw, by have := ((SubA2State.w6_props D) (mem_filter.mpr ⟨hw, h⟩)).2.2; unfold v0Of at this; by_contra c; simp [c] at this⟩
          · exact ⟨hw, by unfold v0Of at hc0; by_contra c; simp [c] at hc0⟩
      have hd12 : Disjoint (W52c0 D) (W51 D) := by rw [disjoint_left]; intro w a b; have := ((SubA2State.w52c0_props D) a).2.1; have := ((SubA2State.w51_props D) b).2.1; omega
      have hd13 : Disjoint ((W52c0 D) ∪ (W51 D)) (W6 D) := disjoint_union_left.mpr ⟨by rw [disjoint_left]; intro w a b; have := ((SubA2State.w52c0_props D) a).1; have := ((SubA2State.w6_props D) b).1; omega,
        by rw [disjoint_left]; intro w a b; have := ((SubA2State.w51_props D) a).1; have := ((SubA2State.w6_props D) b).1; omega⟩
      have hd_lo : Disjoint ((W52c0 D) ∪ (W51 D) ∪ (W6 D)) Wlo0 := by
        rw [disjoint_left]; intro w h1 h2
        have hnot : (V0Rec.isHi ((v0Of D) w)) = false := by have := (mem_filter.mp (mem_filter.mp h2).1).2; simp at this; exact this
        rcases mem_union.mp h1 with h12 | h6
        · rcases mem_union.mp h12 with h520 | h51
          · have := (mem_filter.mp h520).2; unfold V0Rec.isW52c0 at this; simp [hnot] at this
          · have := (mem_filter.mp h51).2; unfold V0Rec.isW51 at this; simp [hnot] at this
        · have := (mem_filter.mp h6).2; unfold V0Rec.isW6 at this; simp [hnot] at this
      have hc := congrArg Finset.card hpart
      rw [hW0c, card_union_of_disjoint hd_lo, card_union_of_disjoint hd13, card_union_of_disjoint hd12] at hc; change 3 - (SubA2State.wA0 D) = (nw52c0 D) + (nw51 D) + (nw6 D) + Wlo0.card at hc; omega
    have hper : ∀ w ∈ Wlo0, (V0Rec.r ((v0Of D) w)) = (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card +
        (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card + (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (Y D)).card := fun w hw => by
      have hw0 := filter_subset _ _ (mem_filter.mp hw).1
      have hxw : (SubA2State.x D) ∉ nb (remaining (SubA2State.M D) (SubA2State.A D)) w := fun hx => by
        obtain ⟨o, _, ho, _⟩ := (SubA2State.w012_own_o D) hw0
        exact (mem_sdiff.mp (mem_nb.mp hx)).2 (mem_image.mpr ⟨_, ho, Finset.pair_comm (SubA2State.x D) w⟩)
      have huniv : nb (remaining (SubA2State.M D) (SubA2State.A D)) w =
          (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)) ∪ (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)) ∪ (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (Y D)) := by
        ext v; simp only [mem_union, mem_inter]
        refine ⟨fun hv => ?_, fun h => by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h⟩
        have hvx : v ≠ (SubA2State.x D) := fun e => hxw (e ▸ hv)
        by_cases hvY : v ∈ (Y D); exact Or.inr ⟨hv, hvY⟩
        have hvW : v ∈ ({(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D)), (SubA2Frame.w3 (SubA2State.F D)), (SubA2Frame.w4 (SubA2State.F D))} : B) := by
          rw [← (SubA2Frame.hWeq (SubA2State.F D))]; exact mem_sdiff.mpr ⟨mem_univ v, fun h => (mem_insert.mp h).elim hvx hvY⟩
        simp only [W012, W34, mem_insert, mem_singleton] at hvW ⊢; rcases hvW with rfl | rfl | rfl | rfl | rfl; exact Or.inl (Or.inl ⟨hv, Or.inl rfl⟩); exact Or.inl (Or.inl ⟨hv, Or.inr (Or.inl rfl)⟩); exact Or.inl (Or.inl ⟨hv, Or.inr (Or.inr rfl)⟩); exact Or.inl (Or.inr ⟨hv, Or.inl rfl⟩); exact Or.inl (Or.inr ⟨hv, Or.inr rfl⟩)
      conv_lhs => change PairDegree (remaining (SubA2State.M D) (SubA2State.A D)) w; rw [← nb_card (E := remaining (SubA2State.M D) (SubA2State.A D)) (fun e he => pair2 (mem_sdiff.mp he).1) w, huniv]
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨(SubA2State.disj_W012_Y D).mono inter_subset_right inter_subset_right, (SubA2State.disj_W34_Y D).mono inter_subset_right inter_subset_right⟩),
          card_union_of_disjoint ((SubA2State.disj_W012_W34 D).mono inter_subset_right inter_subset_right)]
    have hY_le : ∑ w ∈ Wlo0, (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (Y D)).card ≤ Wlo0.card * (SubA2State.yA0 D) := by
      calc _ ≤ ∑ _w ∈ Wlo0, (SubA2State.yA0 D) := sum_le_sum fun w hw => by
            have hc0 : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w := by have := (mem_filter.mp hw).2; unfold v0Of at this; by_contra c; simp [c] at this
            exact card_le_card fun y hy => mem_filter.mpr ⟨(mem_inter.mp hy).2,
              (suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) (mem_nb.mp (mem_inter.mp hy).1) (SubA2State.c0 D)).resolve_left hc0⟩
        _ = Wlo0.card * (SubA2State.yA0 D) := by rw [sum_const, smul_eq_mul]
    have hW0_le : ∑ w ∈ Wlo0, (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card ≤ (sc D) 0 := by
      have h1 : ∀ w ∈ Wlo0, (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card =
          (((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2).filter fun e => w ∈ e).card := fun w hw => by
        have hw0 := filter_subset _ _ (mem_filter.mp hw).1
        refine card_nbij (fun v => ({w, v} : B)) ?_ ?_ ?_
        · intro v hv; obtain ⟨hnb, hvW⟩ := mem_inter.mp hv; have he := mem_nb.mp hnb; have hne := mem_pair_ne (mem_sdiff.mp he).1
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨he, ?_⟩, by simp⟩
          rw [inter_eq_left.mpr (by intro z hz; rcases (show z = w ∨ z = v by simpa using hz) with rfl | rfl; exact hw0; exact hvW), card_pair hne]
        · intro v1 h1 v2 h2 heq
          have hne := mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).1
          dsimp only at heq; have hm : v1 ∈ ({w, v2} : B) := heq ▸ (by simp : v1 ∈ ({w, v1} : B)); exact (show v1 = w ∨ v1 = v2 by simpa using hm).resolve_left hne.symm
        · intro e he; obtain ⟨heF, hwe⟩ := mem_filter.mp he; obtain ⟨heR, he2⟩ := mem_filter.mp heF
          have hsub : e ⊆ (W012 D) := subset_of_card_inter_eq (by rw [he2, pair2 (mem_sdiff.mp heR).1])
          obtain ⟨v, hve, hne⟩ : ∃ v ∈ e, v ≠ w := by
            have : 0 < (e.erase w).card := by rw [card_erase_of_mem hwe, pair2 (mem_sdiff.mp heR).1]; omega
            obtain ⟨v, hv⟩ := card_pos.mp this; exact ⟨v, (mem_erase.mp hv).2, (mem_erase.mp hv).1⟩
          have heq : e = {w, v} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = v by simpa using hz) with rfl | rfl; exact hwe; exact hve)
            (by rw [card_pair hne.symm, pair2 (mem_sdiff.mp heR).1])).symm
          exact ⟨v, mem_inter.mpr ⟨mem_nb.mpr (heq ▸ heR), hsub hve⟩, heq.symm⟩
      rw [sum_congr rfl h1]; change ∑ x ∈ Wlo0, (((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2).filter fun e => x ∈ id e).card ≤ _; rw [dbl_count_mem _ Wlo0 id]; dsimp only [id]
      calc _ ≤ ∑ _e ∈ (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2, 1 := sum_le_sum fun e he => by
            by_contra hgt; have h2 := pair2 (mem_sdiff.mp (mem_filter.mp he).1).1
            have he2 : (e ∩ Wlo0).card = 2 := by have := (card_le_card (inter_subset_left : e ∩ Wlo0 ⊆ e)).trans (Nat.le_of_eq h2); omega
            have hsub : e ⊆ Wlo0 := subset_of_card_inter_eq (by rw [he2, h2])
            obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp h2
            have hu : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) u := by have := (mem_filter.mp (hsub (by simp : u ∈ ({u, v} : B)))).2; unfold v0Of at this; by_contra c; simp [c] at this
            have hv : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) v := by have := (mem_filter.mp (hsub (by simp : v ∈ ({u, v} : B)))).2; unfold v0Of at this; by_contra c; simp [c] at this
            exact (suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) (mem_filter.mp he).1 (SubA2State.c0 D)).elim hu hv
        _ = (sc D) 0 := by rw [sum_const, smul_eq_mul, mul_one]; rfl
    have hW3_le : ∑ w ∈ Wlo0, (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card ≤ (sc D) 1 - (sc D) 20 := by
      have hsc1 := (SubA2State.sc1_eq_sum_W012 D); rw [(SubA2State.W012_split D)] at hsc1
      have hsub : ∑ w ∈ Wlo0, (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card ≤ ∑ w ∈ (W012_lo D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
      change (sc D) 1 = (sc D) 20 + _ at hsc1; omega
    rw [← sum_filter, show ∑ w ∈ Wlo0, (V0Rec.r ((v0Of D) w)) = (∑ w ∈ Wlo0, (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card) +
        (∑ w ∈ Wlo0, (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card) + ∑ w ∈ Wlo0, (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (Y D)).card from by
          rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl hper]
    have h20_1 := (SubA2State.ub_rw_cr_sound D).2.1; rw [hcard_Wlo0] at hY_le; omega
  · exact hPYC (W51 D) (filter_subset _ _)
  · rw [show (sc D) 9 + (sc D) 10 = _ from hPY_sp (W52c0 D) (filter_subset _ _)]; exact hPYC (W52c0 D) (filter_subset _ _)
  · rw [show (sc D) 11 + (sc D) 12 = _ from hPY_sp (W52c1 D) (filter_subset _ _)]; exact hPYC (W52c1 D) (filter_subset _ _)
  · exact hPYC (W6 D) (filter_subset _ _)
  · -- UW_P012
    intro hcond
    -- Find a forbidden pair {w1, w2} ⊆ W012 (w1 ≠ w2) that is neither in remaining M A nor an F-pair in A!
    have hforb : ∃ w1 ∈ (W012 D), ∃ w2 ∈ (W012 D), w1 ≠ w2 ∧
        ({w1, w2} : B) ∉ remaining (SubA2State.M D) (SubA2State.A D) ∧ ∀ f ∈ (F_cols D), (({w1, w2} : B), f) ∉ (SubA2State.A D) := by
      rcases hcond with h0 | h1
      · have hd : Disjoint (W52c0 D) (W51 D) := by rw [disjoint_left]; intro w a b; have := ((SubA2State.w52c0_props D) a).2.1; have := ((SubA2State.w51_props D) b).2.1; omega
        have hgt : 1 < ((W52c0 D) ∪ (W51 D)).card := by rw [card_union_of_disjoint hd]; change 2 ≤ (W52c0 D).card + (W51 D).card at h0; omega
        obtain ⟨w1, hw1, w2, hw2, hne⟩ := one_lt_card.mp hgt
        have hget : ∀ w ∈ (W52c0 D) ∪ (W51 D), w ∈ (W012 D) ∧ (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w := fun w hw => by
          rcases mem_union.mp hw with a | b
          · exact ⟨(mem_filter.mp a).1, by have := ((SubA2State.w52c0_props D) a).2.2; unfold v0Of at this; by_contra c; simp [c] at this⟩
          · exact ⟨(mem_filter.mp b).1, by have := ((SubA2State.w51_props D) b).2.2; unfold v0Of at this; by_contra c; simp [c] at this⟩
        exact ⟨w1, (hget w1 hw1).1, w2, (hget w2 hw2).1, hne, hno_pair_of_miss w1 w2 (hget w1 hw1).1 (hget w2 hw2).1 hne ⟨(SubA2State.c0 D), (hget w1 hw1).2, (hget w2 hw2).2⟩⟩
      · obtain ⟨w1, hw1, w2, hw2, hne⟩ := one_lt_card.mp (by change 2 ≤ (W52c1 D).card at h1; omega : 1 < (W52c1 D).card)
        have hw10 := (mem_filter.mp hw1).1; have hw20 := (mem_filter.mp hw2).1
        obtain ⟨o1, ho1O, hpo1, ho1eq⟩ := (SubA2State.wm2_used_O_eq D) (mem_filter.mpr ⟨hw10, by unfold V0Rec.isM2; simp [(mem_filter.mp hw1).2]⟩)
        obtain ⟨o2, ho2O, hpo2, ho2eq⟩ := (SubA2State.wm2_used_O_eq D) (mem_filter.mpr ⟨hw20, by unfold V0Rec.isM2; simp [(mem_filter.mp hw2).2]⟩)
        have ho12 : o1 ≠ o2 := fun heq => by
          have hdisj := ((SubA2State.hA D).2 _ hpo1 _ hpo2 (fun e => hne (by
            have h1 : w1 ∈ ({(SubA2State.x D), w2} : B) := by rw [← (by injection e : ({(SubA2State.x D), w1} : B) = {(SubA2State.x D), w2})]; simp
            exact (show w1 = (SubA2State.x D) ∨ w1 = w2 by simpa using h1).resolve_left (fun hx => (SubA2State.x_not_W012 D) (hx ▸ hw10))))).2 heq
          exact disjoint_left.mp hdisj (mem_insert_self (SubA2State.x D) _) (mem_insert_self (SubA2State.x D) _)
        obtain ⟨o3, ho3⟩ := card_pos.mp (show 0 < ((O_cols D) \ {o1, o2}).card by
          rw [card_sdiff_of_subset (by intro j hj; rcases (show j = o1 ∨ j = o2 by simpa using hj) with rfl | rfl; exact ho1O; exact ho2O), (SubA2State.card_O D), card_pair ho12]; omega)
        have ho3O := (mem_sdiff.mp ho3).1; have hne12 := (mem_sdiff.mp ho3).2
        have hnot1 : o3 ∉ used (SubA2State.c D) (SubA2State.A D) w1 := fun h => hne12 (by have : o3 ∈ used (SubA2State.c D) (SubA2State.A D) w1 ∩ (O_cols D) := mem_inter.mpr ⟨h, ho3O⟩; rw [ho1eq, mem_singleton] at this; simp [this])
        have hnot2 : o3 ∉ used (SubA2State.c D) (SubA2State.A D) w2 := fun h => hne12 (by have : o3 ∈ used (SubA2State.c D) (SubA2State.A D) w2 ∩ (O_cols D) := mem_inter.mpr ⟨h, ho3O⟩; rw [ho2eq, mem_singleton] at this; simp [this])
        exact ⟨w1, hw10, w2, hw20, hne, hno_pair_of_miss w1 w2 hw10 hw20 hne ⟨o3, hnot1, hnot2⟩⟩
    obtain ⟨w1, hw1, w2, hw2, hne, hnotE, hnotA⟩ := hforb
    -- Bound sc 0 + ∑_F (cw012 - cw012t) ≤ (W012.powersetCard 2).erase {w1, w2} | = 2!
    let E0 := (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2
    let AF0 := ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W012 D)).card = 2).image Prod.fst
    have hd : Disjoint E0 AF0 := by
      rw [disjoint_left]; intro e a b; obtain ⟨p, hp, rfl⟩ := mem_image.mp b
      exact (mem_sdiff.mp (mem_filter.mp a).1).2 (mem_image.mpr ⟨p, (mem_filter.mp hp).1, rfl⟩)
    have hAF_card : AF0.card = ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W012 D)).card = 2).card :=
      card_image_of_injOn fun p1 h1 p2 h2 heq => by by_contra hne'; exact ((SubA2State.hA D).2 p1 (mem_filter.mp h1).1 p2 (mem_filter.mp h2).1 hne').1 heq
    have hAF_eq : (∑ f ∈ (F_cols D), (V3Rec.cw012 ((v3Of D) f))) = (∑ f ∈ (F_cols D), (V3Rec.cw012t ((v3Of D) f))) + AF0.card := by
      rw [hAF_card]
      have hdisjF : Set.PairwiseDisjoint ((F_cols D) : Set I) (fun f => (SubA2State.A D).filter fun p => p.2 = f ∧ (p.1 ∩ (W012 D)).card = 2) :=
        fun f1 _ f2 _ hne' => by change Disjoint _ _; rw [disjoint_left]; intro p a b; exact hne' ((mem_filter.mp a).2.1.symm.trans (mem_filter.mp b).2.1)
      have hbi : (F_cols D).biUnion (fun f => (SubA2State.A D).filter fun p => p.2 = f ∧ (p.1 ∩ (W012 D)).card = 2) =
          (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W012 D)).card = 2 := by
        ext p; simp only [mem_biUnion, mem_filter]; exact ⟨fun ⟨f, hf, a, b, c⟩ => ⟨a, b ▸ hf, c⟩, fun ⟨a, b, c⟩ => ⟨p.2, b, a, rfl, c⟩⟩
      rw [← hbi, card_biUnion hdisjF, ← sum_add_distrib]
      refine sum_congr rfl fun f hf => ?_
      have hs := ((SubA2State.v3Of_spec D) hf).2
      have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
      have hPs : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter fun p => p.2 = f := by
        ext p; simp only [ApNoX, mem_filter]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, h1, hx, h2⟩))⟩⟩
      rw [hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hPs]
      congr 1; rw [filter_filter]; rfl
    have hsub : E0 ∪ AF0 ⊆ ((W012 D).powersetCard 2).erase {w1, w2} := union_subset
      (fun e he => mem_erase.mpr ⟨fun h => hnotE (h ▸ (mem_filter.mp he).1), mem_powersetCard.mpr ⟨
        subset_of_card_inter_eq (by rw [(mem_filter.mp he).2, pair2 (mem_sdiff.mp (mem_filter.mp he).1).1]),
        pair2 (mem_sdiff.mp (mem_filter.mp he).1).1⟩⟩)
      (fun e he => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp he; obtain ⟨hpA, hpF, hp2⟩ := mem_filter.mp hp
        exact mem_erase.mpr ⟨fun h => hnotA p.2 hpF (by have : (({w1, w2} : B), p.2) = p := Prod.ext h.symm rfl; rw [this]; exact hpA),
          mem_powersetCard.mpr ⟨subset_of_card_inter_eq (by rw [hp2, pair2 ((SubA2State.hA D).1 p hpA).1]), pair2 ((SubA2State.hA D).1 p hpA).1⟩⟩)
    have hle := card_le_card hsub
    have hmem12 : ({w1, w2} : B) ∈ (W012 D).powersetCard 2 := mem_powersetCard.mpr ⟨by intro z hz; rcases (show z = w1 ∨ z = w2 by simpa using hz) with rfl | rfl; exact hw1; exact hw2, card_pair hne⟩
    rw [card_union_of_disjoint hd, card_erase_of_mem hmem12, card_powersetCard, (SubA2State.card_W012 D)] at hle
    change (sc D) 0 + AF0.card ≤ 2 at hle; omega
  · -- UW_LIN
    rintro ⟨hnhw2, hnot11⟩
    obtain ⟨w1, w2, hne, hhi_eq⟩ := card_eq_two.mp hnhw2
    have hw1 : w1 ∈ (W012 D) := (SubA2State.W012_hi_sub D) (by rw [hhi_eq]; simp)
    have hw2 : w2 ∈ (W012 D) := (SubA2State.W012_hi_sub D) (by rw [hhi_eq]; simp)
    -- Show {w1, w2} ∉ remaining M A (either both uc0 = 0, or both in Wm2 so 3rd O-color missed by both!)
    have hnotE : ({w1, w2} : B) ∉ remaining (SubA2State.M D) (SubA2State.A D) := by
      have hmiss : ∃ j : I, j ∉ used (SubA2State.c D) (SubA2State.A D) w1 ∧ j ∉ used (SubA2State.c D) (SubA2State.A D) w2 := by
        by_cases h52c1_0 : (nw52c1 D) = 0
        · refine ⟨(SubA2State.c0 D), ?_, ?_⟩
          · intro hc; have hw1hi : (V0Rec.isHi ((v0Of D) w1)) = true := (mem_filter.mp (by rw [hhi_eq]; simp : w1 ∈ (W012_hi D))).2
            rcases (SubA2State.w012_hi_part D) w1 hw1 hw1hi with ⟨a, _, _, _⟩ | ⟨_, b, _, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, _, d⟩
            · have := ((SubA2State.w51_props D) (mem_filter.mpr ⟨hw1, a⟩)).2.2; unfold v0Of at this; simp [hc] at this
            · have := ((SubA2State.w52c0_props D) (mem_filter.mpr ⟨hw1, b⟩)).2.2; unfold v0Of at this; simp [hc] at this
            · have : 1 ≤ (nw52c1 D) := card_pos.mpr ⟨w1, mem_filter.mpr ⟨hw1, c⟩⟩; omega
            · have := ((SubA2State.w6_props D) (mem_filter.mpr ⟨hw1, d⟩)).2.2; unfold v0Of at this; simp [hc] at this
          · intro hc; have hw2hi : (V0Rec.isHi ((v0Of D) w2)) = true := (mem_filter.mp (by rw [hhi_eq]; simp : w2 ∈ (W012_hi D))).2
            rcases (SubA2State.w012_hi_part D) w2 hw2 hw2hi with ⟨a, _, _, _⟩ | ⟨_, b, _, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, _, d⟩
            · have := ((SubA2State.w51_props D) (mem_filter.mpr ⟨hw2, a⟩)).2.2; unfold v0Of at this; simp [hc] at this
            · have := ((SubA2State.w52c0_props D) (mem_filter.mpr ⟨hw2, b⟩)).2.2; unfold v0Of at this; simp [hc] at this
            · have : 1 ≤ (nw52c1 D) := card_pos.mpr ⟨w2, mem_filter.mpr ⟨hw2, c⟩⟩; omega
            · have := ((SubA2State.w6_props D) (mem_filter.mpr ⟨hw2, d⟩)).2.2; unfold v0Of at this; simp [hc] at this
        · -- nw52c1 ≥ 1 and ¬(nw52c0 = 1 ∧ nw52c1 = 1) with nhw = 2 => nw52c0 = 0 => both w1, w2 ∈ Wm2!
          have h52c0_0 : (nw52c0 D) = 0 := by
            have := (SubA2State.wSplits_mem D)
            have hpart : (SubA2State.nhw D) = (nw51 D) + (nw52c0 D) + (nw52c1 D) + (nw6 D) := by
              have hc := congrArg Finset.card hWm2_union
              rw [card_union_of_disjoint hWm2_disj] at hc
              have hm : (Wm2 D).card = (nw51 D) + (nw6 D) + (nw52c1 D) := by
                have h1 : ∀ w ∈ (Wm2 D), (1 : Nat) = (if (V0Rec.isW51 ((v0Of D) w)) then 1 else 0) + (if (V0Rec.isW6 ((v0Of D) w)) then 1 else 0) + (if (V0Rec.isW52c1 ((v0Of D) w)) then 1 else 0) := fun w hw => by
                  have hw_hi : w ∈ (W012_hi D) := hWm2_union ▸ mem_union_left (W52c0 D) hw; have hhi : (V0Rec.isHi ((v0Of D) w)) = true := (mem_filter.mp hw_hi).2
                  rcases (SubA2State.w012_hi_part D) w (mem_filter.mp hw).1 hhi with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
                  · simp [a, c, d]
                  · exfalso; exact disjoint_left.mp hWm2_disj hw (mem_filter.mpr ⟨(mem_filter.mp hw).1, b⟩)
                  · simp [a, c, d]
                  · simp [a, c, d]
                have hs := sum_congr rfl h1
                simp only [sum_const, smul_eq_mul, mul_one, sum_add_distrib, ← sum_filter] at hs
                have hf : ∀ p : V0Rec → Bool, (∀ x, p x = true → (V0Rec.isM2 x) = true) → ((Wm2 D).filter fun w => p ((v0Of D) w) = true) = (W012 D).filter fun w => p ((v0Of D) w) = true := fun p hp => by
                  ext w; simp only [Wm2, mem_filter]; exact ⟨fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨⟨a, hp _ b⟩, b⟩⟩
                rw [hf _ (fun x h => by unfold V0Rec.isM2; simp [h]), hf _ (fun x h => by unfold V0Rec.isM2; simp [h]), hf _ (fun x h => by unfold V0Rec.isM2; simp [h])] at hs
                exact hs
              change (Wm2 D).card + (nw52c0 D) = (SubA2State.nhw D) at hc; omega
            simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and] at hnot11; omega
          have hsub : (W012_hi D) ⊆ (Wm2 D) := fun w hw => by
            rcases mem_union.mp (hWm2_union.symm ▸ hw) with hm | h0
            · exact hm
            · exfalso; have : 1 ≤ (nw52c0 D) := card_pos.mpr ⟨w, h0⟩; omega
          obtain ⟨o1, ho1O, hpo1, ho1eq⟩ := (SubA2State.wm2_used_O_eq D) (hsub (by rw [hhi_eq]; simp : w1 ∈ (W012_hi D)))
          obtain ⟨o2, ho2O, hpo2, ho2eq⟩ := (SubA2State.wm2_used_O_eq D) (hsub (by rw [hhi_eq]; simp : w2 ∈ (W012_hi D)))
          have ho12 : o1 ≠ o2 := fun heq => by
            have hdisj := ((SubA2State.hA D).2 _ hpo1 _ hpo2 (fun e => hne (by
              have h1 : w1 ∈ ({(SubA2State.x D), w2} : B) := by rw [← (by injection e : ({(SubA2State.x D), w1} : B) = {(SubA2State.x D), w2})]; simp
              exact (show w1 = (SubA2State.x D) ∨ w1 = w2 by simpa using h1).resolve_left (fun hx => (SubA2State.x_not_W012 D) (hx ▸ hw1))))).2 heq
            exact disjoint_left.mp hdisj (mem_insert_self (SubA2State.x D) _) (mem_insert_self (SubA2State.x D) _)
          obtain ⟨o3, ho3⟩ := card_pos.mp (show 0 < ((O_cols D) \ {o1, o2}).card by
            rw [card_sdiff_of_subset (by intro j hj; rcases (show j = o1 ∨ j = o2 by simpa using hj) with rfl | rfl; exact ho1O; exact ho2O), (SubA2State.card_O D), card_pair ho12]; omega)
          have ho3O := (mem_sdiff.mp ho3).1; have hne12 := (mem_sdiff.mp ho3).2
          exact ⟨o3, fun h => hne12 (by have : o3 ∈ used (SubA2State.c D) (SubA2State.A D) w1 ∩ (O_cols D) := mem_inter.mpr ⟨h, ho3O⟩; rw [ho1eq, mem_singleton] at this; simp [this]),
            fun h => hne12 (by have : o3 ∈ used (SubA2State.c D) (SubA2State.A D) w2 ∩ (O_cols D) := mem_inter.mpr ⟨h, ho3O⟩; rw [ho2eq, mem_singleton] at this; simp [this])⟩
      exact (hno_pair_of_miss w1 w2 hw1 hw2 hne hmiss).1
    -- Every remaining edge in W012 AND every f with py1 = 1 ∧ 1 ≤ cw012 maps injectively into (W012.powersetCard 2).erase {w1, w2} (size 2)!
    -- Actually even simpler: by ub_lp1_sound / linear packing, each f with py1=1, cw012≥1 covers W012.erase w_f (w_f ∈ {w1, w2}) which is ≠ {w1, w2}!
    -- And remaining edges in W012 are also ≠ {w1, w2}! And by linear packing, no pair in W012.powersetCard 2 is covered twice!
    let P2 := ((W012 D).powersetCard 2).erase {w1, w2}
    have hP2c : P2.card = 2 := by
      have hm : ({w1, w2} : B) ∈ (W012 D).powersetCard 2 := mem_powersetCard.mpr ⟨by intro z hz; rcases (show z = w1 ∨ z = w2 by simpa using hz) with rfl | rfl; exact hw1; exact hw2, card_pair hne⟩
      rw [card_erase_of_mem hm, card_powersetCard, (SubA2State.card_W012 D)]; decide
    let E0 := (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2
    let F1 := (F_cols D).filter fun f => (V3Rec.py1 ((v3Of D) f)) = 1 ∧ 1 ≤ (V3Rec.cw012 ((v3Of D) f))
    -- Map each f ∈ F1 to its unique 2-subset W012.erase w_f ∈ P2:
    have hF1_pair : ∀ f ∈ F1, ∃ e ∈ P2, ∃ b ∈ (SubA2State.M D), e ⊆ b ∧ ((∃ T : ↑(Triples (SubA2State.M D)), T.1 = b ∧ (SubA2State.c D) T = f) ∨ (b, f) ∈ (SubA2State.A D)) := fun f hf => by
      obtain ⟨hfF, hpy1, hcw⟩ := mem_filter.mp hf
      have hs := ((SubA2State.v3Of_spec D) hfF).2
      have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hfF).2
      have hPs : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter fun p => p.2 = f := by
        ext p; simp only [ApNoX, mem_filter]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, h1, hx, h2⟩))⟩⟩
      have hcard : (((SubA2State.A D).filter fun p => p.2 = f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card = 1 := by
        rw [← hPs]; exact hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hpy1
      obtain ⟨p0, hp0⟩ := card_pos.mp (by omega : 0 < (((SubA2State.A D).filter fun p => p.2 = f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card)
      obtain ⟨hp01, hw1p, hy1p⟩ := mem_filter.mp hp0; obtain ⟨hp0A, hp0f⟩ := mem_filter.mp hp01
      obtain ⟨w, hwm⟩ := card_pos.mp (show 0 < (p0.1 ∩ (W012 D)).card by omega)
      obtain ⟨y, hym⟩ := card_pos.mp (show 0 < (p0.1 ∩ (Y D)).card by omega)
      have hne_wy : w ≠ y := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) (mem_inter.mp hwm).2 (e ▸ (mem_inter.mp hym).2)
      have hp0eq : p0.1 = {w, y} := (eq_of_subset_of_card_le (by intro v hv; rcases (show v = w ∨ v = y by simpa using hv) with rfl | rfl; exact (mem_inter.mp hwm).1; exact (mem_inter.mp hym).1)
        (by rw [card_pair hne_wy, pair2 ((SubA2State.hA D).1 p0 hp0A).1])).symm
      have hp0A' : (({w, y} : B), f) ∈ (SubA2State.A D) := by rwa [← hp0eq, ← hp0f]
      have hwhi : w ∈ (W012_hi D) := mem_filter.mpr ⟨(mem_inter.mp hwm).2, ((SubA2State.wy_f_pair_props D) (mem_inter.mp hwm).2 (mem_inter.mp hym).2 hfF hp0A').1⟩
      have heP2 : (W012 D).erase w ∈ P2 := by
        refine mem_erase.mpr ⟨fun heq => ?_, mem_powersetCard.mpr ⟨erase_subset _ _, by rw [card_erase_of_mem (mem_inter.mp hwm).2, (SubA2State.card_W012 D)]⟩⟩
        rw [hhi_eq] at hwhi; rcases (show w = w1 ∨ w = w2 by simpa using hwhi) with rfl | rfl
        · exact (mem_erase.mp (heq ▸ (by simp : w ∈ ({w, w2} : B)))).1 rfl
        · exact (mem_erase.mp (heq ▸ (by simp : w ∈ ({w1, w} : B)))).1 rfl
      rw [hs.2.2.2.2.2.2.2.2.1, hPs] at hcw
      change 1 ≤ (∑ T ∈ cblk (SubA2State.c D) f, c2 (T.1 ∩ (W012 D)).card) + (((SubA2State.A D).filter fun p => p.2 = f).filter fun p => (p.1 ∩ (W012 D)).card = 2).card at hcw
      have hsub_pair : ∀ b : B, w ∉ b → 1 ≤ c2 (b ∩ (W012 D)).card → (W012 D).erase w ⊆ b := fun b hnot hc2 => by
        have hge2 : 2 ≤ (b ∩ (W012 D)).card := by unfold c2 at hc2; by_contra h; interval_cases (b ∩ (W012 D)).card <;> omega
        have hsub : b ∩ (W012 D) ⊆ (W012 D).erase w := fun z hz => mem_erase.mpr ⟨fun e => hnot (e ▸ (mem_inter.mp hz).1), (mem_inter.mp hz).2⟩
        exact (eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem (mem_inter.mp hwm).2, (SubA2State.card_W012 D)]; omega)) ▸ inter_subset_left
      by_cases hT : 0 < ∑ T ∈ cblk (SubA2State.c D) f, c2 (T.1 ∩ (W012 D)).card
      · obtain ⟨T, hTm, hTc⟩ := exists_ne_zero_of_sum_ne_zero (by omega : (∑ T ∈ cblk (SubA2State.c D) f, c2 (T.1 ∩ (W012 D)).card) ≠ 0)
        have hnotw : w ∉ T.1 := fun h => disjoint_left.mp (((SubA2State.hA D).1 p0 hp0A).2 T ((mem_filter.mp hTm).2.trans hp0f.symm)) h (mem_inter.mp hwm).1
        exact ⟨(W012 D).erase w, heP2, T.1, (mem_filter.mp T.2).1, hsub_pair T.1 hnotw (by omega), Or.inl ⟨T, rfl, (mem_filter.mp hTm).2⟩⟩
      · obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < (((SubA2State.A D).filter fun p => p.2 = f).filter fun p => (p.1 ∩ (W012 D)).card = 2).card)
        obtain ⟨hpm, hp2⟩ := mem_filter.mp hp
        have hpne : p ≠ p0 := fun e => by subst e; omega
        have hnotw : w ∉ p.1 := fun h => disjoint_left.mp (((SubA2State.hA D).2 p (mem_filter.mp hpm).1 p0 hp0A hpne).2 ((mem_filter.mp hpm).2.trans hp0f.symm)) h (mem_inter.mp hwm).1
        have hpeq : (p.1, f) = p := Prod.ext rfl (mem_filter.mp hpm).2.symm
        exact ⟨(W012 D).erase w, heP2, p.1, (mem_filter.mp ((SubA2State.hA D).1 p (mem_filter.mp hpm).1).1).1, hsub_pair p.1 hnotw (by rw [hp2]; decide), Or.inr (hpeq ▸ (mem_filter.mp hpm).1)⟩
    let S_F := F1.image fun f => if h : f ∈ F1 then Classical.choose (hF1_pair f h) else ∅
    have hE0_sub : E0 ⊆ P2 := fun e he => mem_erase.mpr ⟨fun h => hnotE (h ▸ (mem_filter.mp he).1),
      mem_powersetCard.mpr ⟨subset_of_card_inter_eq (by rw [(mem_filter.mp he).2, pair2 (mem_sdiff.mp (mem_filter.mp he).1).1]),
        pair2 (mem_sdiff.mp (mem_filter.mp he).1).1⟩⟩
    have hSF_sub : S_F ⊆ P2 := fun e he => by obtain ⟨f, hf, rfl⟩ := mem_image.mp he; rw [dif_pos hf]; exact (Classical.choose_spec (hF1_pair f hf)).1
    have hd_EF : Disjoint E0 S_F := by
      rw [disjoint_left]; intro e h1 h2
      obtain ⟨f, hf, rfl⟩ := mem_image.mp h2; rw [dif_pos hf] at h1
      obtain ⟨heP2, b, hbM, hesub, hcol⟩ := Classical.choose_spec (hF1_pair f hf)
      have heR := (mem_filter.mp h1).1
      have h2 := pair2 (mem_sdiff.mp heR).1
      have hb_eq : Classical.choose (hF1_pair f hf) = b := by
        by_contra hneb
        have hlin := QuadFrame.linear (SubA2State.hL D) _ (QuadCore.subset (SubA2State.hM D) (mem_filter.mp (mem_sdiff.mp heR).1).1) b (QuadCore.subset (SubA2State.hM D) hbM) hneb
        have := card_le_card (subset_inter Subset.rfl hesub); omega
      subst hb_eq
      rcases hcol with ⟨T, hT, _⟩ | hA
      · have h3 := (mem_filter.mp T.2).2; rw [hT] at h3; omega
      · exact (mem_sdiff.mp heR).2 (mem_image.mpr ⟨_, hA, rfl⟩)
    have hF1_card : F1.card = S_F.card := by
      symm; refine card_image_of_injOn fun f1 h1 f2 h2 heq => ?_
      rw [dif_pos (mem_coe.mp h1), dif_pos (mem_coe.mp h2)] at heq
      obtain ⟨heP1, b1, hb1M, hsub1, hcol1⟩ := Classical.choose_spec (hF1_pair f1 h1)
      obtain ⟨_, b2, hb2M, hsub2, hcol2⟩ := Classical.choose_spec (hF1_pair f2 h2)
      rw [← heq] at hsub2
      have he2 : (Classical.choose (hF1_pair f1 h1)).card = 2 := (mem_powersetCard.mp (mem_erase.mp heP1).2).2
      have hb_eq : b1 = b2 := by
        by_contra hneb
        have hlin := QuadFrame.linear (SubA2State.hL D) b1 (QuadCore.subset (SubA2State.hM D) hb1M) b2 (QuadCore.subset (SubA2State.hM D) hb2M) hneb
        have := card_le_card (subset_inter hsub1 hsub2); omega
      subst hb_eq
      rcases hcol1 with ⟨T1, rfl, hc1⟩ | hA1 <;> rcases hcol2 with ⟨T2, hT2, hc2⟩ | hA2
      · have : T1 = T2 := Subtype.ext hT2.symm; rw [← hc1, ← hc2, this]
      · have h3 := (mem_filter.mp T1.2).2; have h2 : T1.1.card = 2 := pair2 ((SubA2State.hA D).1 _ hA2).1; omega
      · have h3 := (mem_filter.mp T2.2).2; rw [hT2] at h3; have h2 : b1.card = 2 := pair2 ((SubA2State.hA D).1 _ hA1).1; omega
      · by_contra hnef; exact ((SubA2State.hA D).2 _ hA1 _ hA2 (fun e => hnef (by injection e))).1 rfl
    have hle := card_le_card (union_subset hE0_sub hSF_sub)
    rw [card_union_of_disjoint hd_EF, ← hF1_card, hP2c] at hle; exact hle

/- ### 3. Compatibility-cap W-level UBs (`UW_CR_*`, `UW_CRA_*`, `UW_CY_52C0`, `UW_N3`, `UW_YR`, `UW_YRA`, `UW_W34C`, `UW_W0C`) -/

/-- Master compatibility cap: for `U ⊆ W012_hi` and `T ⊆ V \ {x}`, if every `w ∈ U` and `v ∈ T` joined by `EnoX` satisfies `compat w v`,
    then `∑ w ∈ U, (nb EnoX w ∩ T).card ≤ ∑ v ∈ T, min (U.filter (compat · v)).card (degNoX v)`! -/
private lemma compat_EnoX_cap (U T : B) (compat : V → V → Prop) [∀ w v, Decidable (compat w v)]
    (hcompat : ∀ w ∈ U, ∀ v ∈ T, ({w, v} : B) ∈ (EnoX D) → compat w v) :
    ∑ w ∈ U, (nb (EnoX D) w ∩ T).card ≤ ∑ v ∈ T, min (U.filter fun w => compat w v).card ((degNoX D) v) := by
  have hswap : ∑ w ∈ U, (nb (EnoX D) w ∩ T).card = ∑ v ∈ T, (nb (EnoX D) v ∩ U).card := by
    have h1 : ∀ w ∈ U, (nb (EnoX D) w ∩ T).card = ∑ v ∈ T, if ({w, v} : B) ∈ (EnoX D) then 1 else 0 := fun w _ => by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp [mem_inter, mem_nb]; tauto
    have h2 : ∀ v ∈ T, (nb (EnoX D) v ∩ U).card = ∑ w ∈ U, if ({w, v} : B) ∈ (EnoX D) then 1 else 0 := fun v _ => by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext w; simp only [mem_inter, mem_nb, mem_filter, Finset.pair_comm v w]; tauto
    rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
  rw [hswap]; refine sum_le_sum fun v hv => le_min ?_ (card_le_card inter_subset_left)
  exact card_le_card fun w hw => mem_filter.mpr ⟨(mem_inter.mp hw).2, hcompat w (mem_inter.mp hw).2 v hv (by rw [Finset.pair_comm]; exact mem_nb.mp (mem_inter.mp hw).1)⟩

/-- Master compatibility cap for `EnoX + F-pairs` between `U ⊆ W012` and `Y`! -/
private lemma compat_EY_cap (U : B) (hU : U ⊆ (W012 D)) (compat : V → V → Prop) [∀ w y, Decidable (compat w y)]
    (hcompatE : ∀ w ∈ U, ∀ y ∈ (Y D), ({w, y} : B) ∈ (EnoX D) → compat w y)
    (hcompatF : ∀ w ∈ U, ∀ y ∈ (Y D), ∀ f ∈ (F_cols D), (({w, y} : B), f) ∈ (SubA2State.A D) → compat w y) :
    (∑ w ∈ U, (nb (EnoX D) w ∩ (Y D)).card) + ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card ≤
    ∑ y ∈ (Y D), min (U.filter fun w => compat w y).card ((degNoX D) y + (V2Rec.fcap ((v2Of D) y))) := by
  let SF := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1
  have hswapE : ∑ w ∈ U, (nb (EnoX D) w ∩ (Y D)).card = ∑ y ∈ (Y D), (nb (EnoX D) y ∩ U).card := by
    have h1 : ∀ w ∈ U, (nb (EnoX D) w ∩ (Y D)).card = ∑ y ∈ (Y D), if ({w, y} : B) ∈ (EnoX D) then 1 else 0 := fun w _ => by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext y; simp [mem_inter, mem_nb]; tauto
    have h2 : ∀ y ∈ (Y D), (nb (EnoX D) y ∩ U).card = ∑ w ∈ U, if ({w, y} : B) ∈ (EnoX D) then 1 else 0 := fun y _ => by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext w; simp only [mem_inter, mem_nb, mem_filter, Finset.pair_comm y w]; tauto
    rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
  have hswapF : SF.card = ∑ y ∈ (Y D), (SF.filter fun p => y ∈ p.1).card := by
    rw [dbl_count_mem SF (Y D) Prod.fst]; rw [card_eq_sum_ones]; exact sum_congr rfl fun p hp => (mem_filter.mp hp).2.2.2.symm
  rw [hswapE, hswapF, ← sum_add_distrib]; refine sum_le_sum fun y hy => le_min ?_ ?_
  · -- Disjoint sets of w ∈ U.filter (compat · y): nb EnoX y ∩ U and F-pair partners!
    let S1 := nb (EnoX D) y ∩ U
    let S2 := (SF.filter fun p => y ∈ p.1).image fun p => if h : (p.1 ∩ U).Nonempty then Classical.choose h else (SubA2State.x D)
    have hd : Disjoint S1 S2 := by
      rw [disjoint_left]; intro w h1 h2; obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
      have hn : (p.1 ∩ U).Nonempty := card_pos.mp (by have := (mem_filter.mp (mem_filter.mp hp).1).2.2.1; omega)
      rw [dif_pos hn] at h1
      have hwy : y ≠ Classical.choose hn := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) (hU (mem_inter.mp (Classical.choose_spec hn)).2) (e ▸ hy)
      have hpeq : p.1 = {y, Classical.choose hn} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = y ∨ z = _ by simpa using hz) with rfl | rfl; exact (mem_filter.mp hp).2; exact (mem_inter.mp (Classical.choose_spec hn)).1)
        (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p (mem_filter.mp (mem_filter.mp hp).1).1).1])).symm
      exact (mem_sdiff.mp (mem_filter.mp (mem_nb.mp (mem_inter.mp h1).1)).1).2 (mem_image.mpr ⟨p, (mem_filter.mp (mem_filter.mp hp).1).1, hpeq⟩)
    have hS2c : (SF.filter fun p => y ∈ p.1).card = S2.card := by
      symm; refine card_image_of_injOn fun p1 h1 p2 h2 heq => ?_
      have hmk : ∀ p ∈ SF.filter fun p => y ∈ p.1, ∃ hn : (p.1 ∩ U).Nonempty, p.1 = {y, Classical.choose hn} := fun p hp => by
        have hn : (p.1 ∩ U).Nonempty := card_pos.mp (by have := (mem_filter.mp (mem_filter.mp hp).1).2.2.1; omega)
        have hwy : y ≠ Classical.choose hn := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) (hU (mem_inter.mp (Classical.choose_spec hn)).2) (e ▸ hy)
        exact ⟨hn, (eq_of_subset_of_card_le (by intro z hz; rcases (show z = y ∨ z = _ by simpa using hz) with rfl | rfl; exact (mem_filter.mp hp).2; exact (mem_inter.mp (Classical.choose_spec hn)).1)
          (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p (mem_filter.mp (mem_filter.mp hp).1).1).1])).symm⟩
      obtain ⟨hn1, he1⟩ := hmk p1 h1; obtain ⟨hn2, he2⟩ := hmk p2 h2
      rw [dif_pos hn1, dif_pos hn2] at heq
      by_contra hne; exact ((SubA2State.hA D).2 p1 (mem_filter.mp (mem_filter.mp h1).1).1 p2 (mem_filter.mp (mem_filter.mp h2).1).1 hne).1 (he1.trans (heq ▸ he2.symm))
    have hsub : S1 ∪ S2 ⊆ U.filter fun w => compat w y := union_subset
      (fun w hw => mem_filter.mpr ⟨(mem_inter.mp hw).2, hcompatE w (mem_inter.mp hw).2 y hy (by rw [Finset.pair_comm]; exact mem_nb.mp (mem_inter.mp hw).1)⟩)
      (fun w hw => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
        have hn : (p.1 ∩ U).Nonempty := card_pos.mp (by have := (mem_filter.mp (mem_filter.mp hp).1).2.2.1; omega)
        rw [dif_pos hn]; have hwU := (mem_inter.mp (Classical.choose_spec hn)).2
        have hwy : Classical.choose hn ≠ y := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) (hU hwU) (e ▸ hy)
        have hpeq : p.1 = {Classical.choose hn, y} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = _ ∨ z = y by simpa using hz) with rfl | rfl; exact (mem_inter.mp (Classical.choose_spec hn)).1; exact (mem_filter.mp hp).2)
          (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p (mem_filter.mp (mem_filter.mp hp).1).1).1])).symm
        have hpA' : (({Classical.choose hn, y} : B), p.2) ∈ (SubA2State.A D) := by have : (({Classical.choose hn, y} : B), p.2) = p := Prod.ext hpeq.symm rfl; rw [this]; exact (mem_filter.mp (mem_filter.mp hp).1).1
        exact mem_filter.mpr ⟨hwU, hcompatF _ hwU y hy p.2 (mem_filter.mp (mem_filter.mp hp).1).2.1 hpA'⟩)
    rw [hS2c, ← card_union_of_disjoint hd]; exact card_le_card hsub
  · refine Nat.add_le_add (card_le_card inter_subset_left) ?_
    exact (card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp (mem_filter.mp hp).1).2.1, (mem_filter.mp hp).2⟩).trans ((SubA2State.f_pairs_Y_le_fcap D) hy)

/-- Master compatibility cap for `F-pairs` only between `U ⊆ W012` and `Y`! -/
private lemma compat_FY_cap (U : B) (hU : U ⊆ (W012 D)) (compat : V → V → Prop) [∀ w y, Decidable (compat w y)]
    (hcompatF : ∀ w ∈ U, ∀ y ∈ (Y D), ∀ f ∈ (F_cols D), (({w, y} : B), f) ∈ (SubA2State.A D) → compat w y) :
    ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card ≤
    ∑ y ∈ (Y D), min (U.filter fun w => compat w y).card (V2Rec.fcap ((v2Of D) y)) := by
  let SF := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1
  have hswapF : SF.card = ∑ y ∈ (Y D), (SF.filter fun p => y ∈ p.1).card := by
    rw [dbl_count_mem SF (Y D) Prod.fst]; rw [card_eq_sum_ones]; exact sum_congr rfl fun p hp => (mem_filter.mp hp).2.2.2.symm
  rw [hswapF]; refine sum_le_sum fun y hy => le_min ?_ ?_
  · refine card_le_card_of_injOn (fun p => if h : (p.1 ∩ U).Nonempty then Classical.choose h else (SubA2State.x D)) ?_ ?_
    · intro p hp; have hn : (p.1 ∩ U).Nonempty := card_pos.mp (by have := (mem_filter.mp (mem_filter.mp hp).1).2.2.1; omega)
      dsimp only; rw [dif_pos hn]; have hwU := (mem_inter.mp (Classical.choose_spec hn)).2
      have hwy : Classical.choose hn ≠ y := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) (hU hwU) (e ▸ hy)
      have hpeq : p.1 = {Classical.choose hn, y} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = _ ∨ z = y by simpa using hz) with rfl | rfl; exact (mem_inter.mp (Classical.choose_spec hn)).1; exact (mem_filter.mp hp).2)
        (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p (mem_filter.mp (mem_filter.mp hp).1).1).1])).symm
      have hpA' : (({Classical.choose hn, y} : B), p.2) ∈ (SubA2State.A D) := by have : (({Classical.choose hn, y} : B), p.2) = p := Prod.ext hpeq.symm rfl; rw [this]; exact (mem_filter.mp (mem_filter.mp hp).1).1
      exact mem_filter.mpr ⟨hwU, hcompatF _ hwU y hy p.2 (mem_filter.mp (mem_filter.mp hp).1).2.1 hpA'⟩
    · intro p1 h1 p2 h2 heq
      have hmk : ∀ p ∈ SF.filter fun p => y ∈ p.1, ∃ hn : (p.1 ∩ U).Nonempty, p.1 = {y, Classical.choose hn} := fun p hp => by
        have hn : (p.1 ∩ U).Nonempty := card_pos.mp (by have := (mem_filter.mp (mem_filter.mp hp).1).2.2.1; omega)
        have hwy : y ≠ Classical.choose hn := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) (hU (mem_inter.mp (Classical.choose_spec hn)).2) (e ▸ hy)
        exact ⟨hn, (eq_of_subset_of_card_le (by intro z hz; rcases (show z = y ∨ z = _ by simpa using hz) with rfl | rfl; exact (mem_filter.mp hp).2; exact (mem_inter.mp (Classical.choose_spec hn)).1)
          (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p (mem_filter.mp (mem_filter.mp hp).1).1).1])).symm⟩
      obtain ⟨hn1, he1⟩ := hmk p1 h1; obtain ⟨hn2, he2⟩ := hmk p2 h2
      dsimp only at heq; rw [dif_pos hn1, dif_pos hn2] at heq
      by_contra hne; exact ((SubA2State.hA D).2 p1 (mem_filter.mp (mem_filter.mp h1).1).1 p2 (mem_filter.mp (mem_filter.mp h2).1).1 hne).1 (he1.trans (heq ▸ he2.symm))
  · exact (card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp (mem_filter.mp hp).1).2.1, (mem_filter.mp hp).2⟩).trans ((SubA2State.f_pairs_Y_le_fcap D) hy)

/-- Standard color-compatibility predicate between `w ∈ W012` and `v ≠ x`. -/
private def wvCompat (w v : V) : Prop :=
  4 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w + uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v ∧
  ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w ∨ (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v) ∧
  ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w → (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v → 5 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w + uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v)

private lemma wvCompat_of_EnoX {w v : V} (he : ({w, v} : B) ∈ (EnoX D)) : (wvCompat D) w v := (SubA2State.enox_uO_sum D) he

private lemma wvCompat_of_F {w y : V} (hw : w ∈ (W012 D)) (hy : y ∈ (Y D)) {f : I} (hf : f ∈ (F_cols D))
    (hp : (({w, y} : B), f) ∈ (SubA2State.A D)) : (wvCompat D) w y := by
  have h := (SubA2State.f_pair_WY_compat D) hp hf hw hy (by simp) (by simp)
  rw [← (SubA2State.uO_W012 D) hw, ← (SubA2State.uO_Y D) hy] at h
  refine ⟨h.1, ?_, fun h1 h2 => ?_⟩
  · rcases h.2.1 with h1 | h2
    · left; unfold v0Of at h1; by_contra c; simp [c] at h1
    · right; unfold v2Of at h2; by_contra c; simp [c] at h2
  · exact h.2.2 (by simp [v0Of, h1]) (by simp [v2Of, h2])

/-- Total degree of `w ∈ W012` splits across `W012`, `W34`, `Y`. -/
private lemma w012_degNoX_split {w : V} (hw : w ∈ (W012 D)) :
    (V0Rec.r ((v0Of D) w)) = (nb (EnoX D) w ∩ (W012 D)).card + (nb (EnoX D) w ∩ (W34 D)).card + (nb (EnoX D) w ∩ (Y D)).card := by
  rw [← (SubA2State.degNoX_W012 D) hw]; unfold degNoX
  have huniv : nb (EnoX D) w = (nb (EnoX D) w ∩ (W012 D)) ∪ (nb (EnoX D) w ∩ (W34 D)) ∪ (nb (EnoX D) w ∩ (Y D)) := by
    ext v; simp only [mem_union, mem_inter]
    refine ⟨fun hv => ?_, fun h => by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h⟩
    have hvx : v ≠ (SubA2State.x D) := fun e => (mem_filter.mp (mem_nb.mp hv)).2 (e ▸ by simp)
    by_cases hvY : v ∈ (Y D); exact Or.inr ⟨hv, hvY⟩
    have hvW : v ∈ ({(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D)), (SubA2Frame.w3 (SubA2State.F D)), (SubA2Frame.w4 (SubA2State.F D))} : B) := by
      rw [← (SubA2Frame.hWeq (SubA2State.F D))]; exact mem_sdiff.mpr ⟨mem_univ v, fun h => (mem_insert.mp h).elim hvx hvY⟩
    simp only [W012, W34, mem_insert, mem_singleton] at hvW ⊢; tauto
  conv_lhs => rw [huniv]
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨(SubA2State.disj_W012_Y D).mono inter_subset_right inter_subset_right,
      (SubA2State.disj_W34_Y D).mono inter_subset_right inter_subset_right⟩),
      card_union_of_disjoint ((SubA2State.disj_W012_W34 D).mono inter_subset_right inter_subset_right)]

open Classical in
/-- Helper: count of `w ∈ W012_hi` compatible with `v ≠ x`. -/
private lemma card_W012_hi_compat {v : V} (hv : v ≠ (SubA2State.x D)) :
    ((W012_hi D).filter fun w => (wvCompat D) w v).card ≤
      (if (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v then (nhi1 D) else 0) +
      (if (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v then (nw52c0 D) else 0) +
      (if ((SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) v ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v) ∨ ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v) then (nw52c1 D) else 0) := by
  have h1 : ∀ w ∈ (W012_hi D).filter (fun w => (wvCompat D) w v),
      (1 : Nat) ≤ (if (V0Rec.isW51 ((v0Of D) w)) ∨ (V0Rec.isW6 ((v0Of D) w)) then (if (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v then 1 else 0) else 0) +
        (if (V0Rec.isW52c0 ((v0Of D) w)) then (if (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v then 1 else 0) else 0) +
        (if (V0Rec.isW52c1 ((v0Of D) w)) then (if ((SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) v ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v) ∨ ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v) then 1 else 0) else 0) := fun w hw => by
    obtain ⟨hwhi, h4, hc0, h5⟩ := mem_filter.mp hw
    have hw0 := (SubA2State.W012_hi_sub D) hwhi; have huw := (SubA2State.uO_W012 D) hw0
    rcases (SubA2State.w012_hi_part D) w hw0 (mem_filter.mp hwhi).2 with ⟨a, _, _, _⟩ | ⟨_, b, _, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, _, d⟩
    · have hp := (SubA2State.w51_props D) (mem_filter.mpr ⟨hw0, a⟩); have hnot : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w := by have := hp.2.2; unfold v0Of at this; by_contra x; simp [x] at this
      have hv1 := hc0.resolve_left hnot; simp [a, hv1, show 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v by omega]; omega
    · have hp := (SubA2State.w52c0_props D) (mem_filter.mpr ⟨hw0, b⟩); have hnot : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w := by have := hp.2.2; unfold v0Of at this; by_contra x; simp [x] at this
      have hv1 := hc0.resolve_left hnot; simp [b, hv1, show 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v by omega]; omega
    · have hp := (SubA2State.w52c1_props D) (mem_filter.mpr ⟨hw0, c⟩); have h1 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w := by have := hp.2.2; unfold v0Of at this; by_contra x; simp [x] at this
      by_cases hv1 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v
      · have := h5 h1 hv1; simp [c, hv1, show 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v by omega]
      · simp [c, hv1, show 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v by omega]
    · have hp := (SubA2State.w6_props D) (mem_filter.mpr ⟨hw0, d⟩); have hnot : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w := by have := hp.2.2; unfold v0Of at this; by_contra x; simp [x] at this
      have hv1 := hc0.resolve_left hnot; simp [d, hv1, show 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v by omega]; omega
  calc ((W012_hi D).filter fun w => (wvCompat D) w v).card
      ≤ ∑ w ∈ (W012_hi D).filter (fun w => (wvCompat D) w v),
          ((if (V0Rec.isW51 ((v0Of D) w)) ∨ (V0Rec.isW6 ((v0Of D) w)) then (if (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v then 1 else 0) else 0) +
           (if (V0Rec.isW52c0 ((v0Of D) w)) then (if (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v then 1 else 0) else 0) +
           (if (V0Rec.isW52c1 ((v0Of D) w)) then (if ((SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) v ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v) ∨ ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v) then 1 else 0) else 0)) := by
        rw [card_eq_sum_ones]; exact sum_le_sum h1
    _ ≤ ∑ w ∈ (W012_hi D),
          ((if (V0Rec.isW51 ((v0Of D) w)) ∨ (V0Rec.isW6 ((v0Of D) w)) then (if (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v then 1 else 0) else 0) +
           (if (V0Rec.isW52c0 ((v0Of D) w)) then (if (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v then 1 else 0) else 0) +
           (if (V0Rec.isW52c1 ((v0Of D) w)) then (if ((SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) v ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v) ∨ ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v) then 1 else 0) else 0)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
    _ = _ := by
      simp only [sum_add_distrib]
      have h516 : ((W012_hi D).filter fun w => (V0Rec.isW51 ((v0Of D) w)) = true ∨ (V0Rec.isW6 ((v0Of D) w)) = true).card = (nhi1 D) := by
        have hd : Disjoint (W51 D) (W6 D) := by rw [disjoint_left]; intro w a b; have := ((SubA2State.w51_props D) a).1; have := ((SubA2State.w6_props D) b).1; omega
        rw [show (nhi1 D) = ((W51 D) ∪ (W6 D)).card from (card_union_of_disjoint hd).symm]
        congr 1; ext w; simp only [W012_hi, W51, W6, mem_filter, mem_union]
        exact ⟨fun ⟨⟨a, _⟩, h⟩ => h.elim (fun x => Or.inl ⟨a, x⟩) (fun x => Or.inr ⟨a, x⟩),
          fun h => h.elim (fun ⟨a, x⟩ => ⟨⟨a, by unfold V0Rec.isW51 at x; simp at x; exact x.2⟩, Or.inl x⟩)
            (fun ⟨a, x⟩ => ⟨⟨a, by unfold V0Rec.isW6 at x; simp at x; exact x.2⟩, Or.inr x⟩)⟩
      have h520 : ((W012_hi D).filter fun w => (V0Rec.isW52c0 ((v0Of D) w)) = true).card = (nw52c0 D) := by
        congr 1; ext w; simp only [W012_hi, W52c0, mem_filter]
        exact ⟨fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨⟨a, by unfold V0Rec.isW52c0 at b; simp at b; exact b.1.2⟩, b⟩⟩
      have h521 : ((W012_hi D).filter fun w => (V0Rec.isW52c1 ((v0Of D) w)) = true).card = (nw52c1 D) := by
        congr 1; ext w; simp only [W012_hi, W52c1, mem_filter]
        exact ⟨fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨⟨a, by unfold V0Rec.isW52c1 at b; simp at b; exact b.1.2⟩, b⟩⟩
      split_ifs <;> simp [← sum_filter, sum_const, smul_eq_mul, h516, h520, h521]

open Classical in
private lemma uw_compat_caps_sound :
    -- UW_CR_51, UW_CRA_51
    (5 * (nw51 D) ≤ (∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w)) then min (nw51 D) (V0Rec.r ((v0Of D) w)) else 0) +
      (∑ w ∈ (W34 D), if 3 ≤ (V1Rec.uO ((v1Of D) w)) then min (nw51 D) (V1Rec.r ((v1Of D) w)) else 0) +
      (∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) then min (nw51 D) ((V2Rec.r ((v2Of D) y)) - 1) else 0)) ∧
    (5 * (nw51 D) + (sc D) 8 ≤ (∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w)) then min (nw51 D) (V0Rec.r ((v0Of D) w)) else 0) +
      (∑ w ∈ (W34 D), if 3 ≤ (V1Rec.uO ((v1Of D) w)) then min (nw51 D) (V1Rec.r ((v1Of D) w)) else 0) +
      (∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) then min (nw51 D) ((V2Rec.r ((v2Of D) y)) - 1 + (V2Rec.fcap ((v2Of D) y))) else 0)) ∧
    -- UW_CR_6
    (6 * (nw6 D) ≤ (∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w)) then min (nw6 D) (V0Rec.r ((v0Of D) w)) else 0) +
      (∑ w ∈ (W34 D), if 3 ≤ (V1Rec.uO ((v1Of D) w)) then min (nw6 D) (V1Rec.r ((v1Of D) w)) else 0) +
      (∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) then min (nw6 D) ((V2Rec.r ((v2Of D) y)) - 1) else 0)) ∧
    -- UW_CR_52C0, UW_CRA_52C0, UW_CY_52C0
    (5 * (nw52c0 D) ≤ (∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 2 ≤ (V0Rec.uO ((v0Of D) w)) then min (nw52c0 D) (V0Rec.r ((v0Of D) w)) else 0) +
      (∑ w ∈ (W34 D), if 2 ≤ (V1Rec.uO ((v1Of D) w)) then min (nw52c0 D) (V1Rec.r ((v1Of D) w)) else 0) +
      (∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) then min (nw52c0 D) ((V2Rec.r ((v2Of D) y)) - 1) else 0)) ∧
    (5 * (nw52c0 D) + (sc D) 9 + (sc D) 10 ≤ (∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 2 ≤ (V0Rec.uO ((v0Of D) w)) then min (nw52c0 D) (V0Rec.r ((v0Of D) w)) else 0) +
      (∑ w ∈ (W34 D), if 2 ≤ (V1Rec.uO ((v1Of D) w)) then min (nw52c0 D) (V1Rec.r ((v1Of D) w)) else 0) +
      (∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) then min (nw52c0 D) ((V2Rec.r ((v2Of D) y)) - 1 + (V2Rec.fcap ((v2Of D) y))) else 0)) ∧
    ((sc D) 9 + (sc D) 10 ≤ ∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) then min (nw52c0 D) (V2Rec.fcap ((v2Of D) y)) else 0) ∧
    -- UW_CR_52C1, UW_CRA_52C1
    (5 * (nw52c1 D) ≤ (∑ w ∈ (W012 D), if ((V0Rec.uc0 ((v0Of D) w)) = 0 ∧ 2 ≤ (V0Rec.uO ((v0Of D) w))) ∨ ((V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w))) then min (nw52c1 D) (V0Rec.r ((v0Of D) w)) else 0) +
      (∑ w ∈ (W34 D), if 3 ≤ (V1Rec.uO ((v1Of D) w)) then min (nw52c1 D) (V1Rec.r ((v1Of D) w)) else 0) +
      (∑ y ∈ (Y D), if ((V2Rec.uc0 ((v2Of D) y)) = 0 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y))) ∨ ((V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y))) then min (nw52c1 D) ((V2Rec.r ((v2Of D) y)) - 1) else 0)) ∧
    (5 * (nw52c1 D) + (sc D) 11 + (sc D) 12 ≤ (∑ w ∈ (W012 D), if ((V0Rec.uc0 ((v0Of D) w)) = 0 ∧ 2 ≤ (V0Rec.uO ((v0Of D) w))) ∨ ((V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w))) then min (nw52c1 D) (V0Rec.r ((v0Of D) w)) else 0) +
      (∑ w ∈ (W34 D), if 3 ≤ (V1Rec.uO ((v1Of D) w)) then min (nw52c1 D) (V1Rec.r ((v1Of D) w)) else 0) +
      (∑ y ∈ (Y D), if ((V2Rec.uc0 ((v2Of D) y)) = 0 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y))) ∨ ((V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y))) then min (nw52c1 D) ((V2Rec.r ((v2Of D) y)) - 1 + (V2Rec.fcap ((v2Of D) y))) else 0)) ∧
    -- UW_N3
    ((sc D) 1 ≤ 2 * (3 - (nm2 D)) + ∑ w ∈ (W34 D), if 3 ≤ (V1Rec.uO ((v1Of D) w)) then min (nm2 D) (V1Rec.r ((v1Of D) w)) else 0) ∧
    -- UW_YR, UW_YRA, UW_W34C, UW_W0C
    ((∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w))) ≤ (sc D) 19 + (sc D) 20 + ∑ y ∈ (Y D),
      let ch := (if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) then (nhi1 D) else 0) +
        (if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) then (nw52c0 D) else 0) +
        (if ((V2Rec.uc0 ((v2Of D) y)) = 0 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y))) ∨ ((V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y))) then (nw52c1 D) else 0)
      min ch ((V2Rec.r ((v2Of D) y)) - 1)) ∧
    ((∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w))) + (∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f))) ≤ (sc D) 19 + (sc D) 20 + ∑ y ∈ (Y D),
      let ch := (if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) then (nhi1 D) else 0) +
        (if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) then (nw52c0 D) else 0) +
        (if ((V2Rec.uc0 ((v2Of D) y)) = 0 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y))) ∨ ((V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y))) then (nw52c1 D) else 0)
      min ch ((V2Rec.r ((v2Of D) y)) - 1 + (V2Rec.fcap ((v2Of D) y)))) ∧
    ((sc D) 20 ≤ ∑ w ∈ (W34 D),
      let ch := (if 3 ≤ (V1Rec.uO ((v1Of D) w)) then (nhi1 D) + (nw52c1 D) else 0) + (if 2 ≤ (V1Rec.uO ((v1Of D) w)) then (nw52c0 D) else 0)
      min ch (V1Rec.r ((v1Of D) w))) ∧
    ((SubA2State.nhw D) = 1 → (sc D) 19 ≤ ∑ w ∈ (W012_lo D),
      let ch := (if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w)) then (nhi1 D) else 0) +
        (if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 2 ≤ (V0Rec.uO ((v0Of D) w)) then (nw52c0 D) else 0) +
        (if ((V0Rec.uc0 ((v0Of D) w)) = 0 ∧ 2 ≤ (V0Rec.uO ((v0Of D) w))) ∨ ((V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w))) then (nw52c1 D) else 0)
      min ch (V0Rec.r ((v0Of D) w))) := by
  have hc0_W34 : ∀ w ∈ (W34 D), (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w := fun w hw =>
    mem_union_left _ (mem_tc.mpr ⟨(SubA2Frame.Tx (SubA2State.F D)), by rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; simp only [W34, mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> simp, (SubA2Frame.hTxc (SubA2State.F D))⟩)
  -- Helper: single-class CR / CRA bound for a uniform class U ⊆ W012 (all w ∈ U have r = d, and all compat neighbors satisfy P)!
  have hclass_cap : ∀ (U : B) (hU : U ⊆ (W012 D)) (d : Nat) (hr : ∀ w ∈ U, (V0Rec.r ((v0Of D) w)) = d)
      (P : V → Prop) [DecidablePred P]
      (hP : ∀ w ∈ U, ∀ v, (wvCompat D) w v → P v),
      (d * U.card ≤ (∑ w ∈ (W012 D), if P w then min U.card (V0Rec.r ((v0Of D) w)) else 0) +
        (∑ w ∈ (W34 D), if P w then min U.card (V1Rec.r ((v1Of D) w)) else 0) +
        (∑ y ∈ (Y D), if P y then min U.card ((V2Rec.r ((v2Of D) y)) - 1) else 0)) ∧
      (d * U.card + ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card ≤
        (∑ w ∈ (W012 D), if P w then min U.card (V0Rec.r ((v0Of D) w)) else 0) +
        (∑ w ∈ (W34 D), if P w then min U.card (V1Rec.r ((v1Of D) w)) else 0) +
        (∑ y ∈ (Y D), if P y then min U.card ((V2Rec.r ((v2Of D) y)) - 1 + (V2Rec.fcap ((v2Of D) y))) else 0)) := by
    intro U hU d hr P _ hP
    have hdU : d * U.card = (∑ w ∈ U, (nb (EnoX D) w ∩ (W012 D)).card) + (∑ w ∈ U, (nb (EnoX D) w ∩ (W34 D)).card) + ∑ w ∈ U, (nb (EnoX D) w ∩ (Y D)).card := by
      rw [← sum_add_distrib, ← sum_add_distrib, show d * U.card = ∑ _w ∈ U, d by rw [sum_const, smul_eq_mul, mul_comm]]
      exact sum_congr rfl fun w hw => by rw [← hr w hw, (SubA2State.w012_degNoX_split D) (hU hw)]
    have hW0 : ∑ w ∈ U, (nb (EnoX D) w ∩ (W012 D)).card ≤ ∑ v ∈ (W012 D), if P v then min U.card (V0Rec.r ((v0Of D) v)) else 0 :=
      ((SubA2State.compat_EnoX_cap D) U (W012 D) (fun _ v => P v) (fun w hw v _ he => hP w hw v ((SubA2State.wvCompat_of_EnoX D) he))).trans
      (sum_le_sum fun v hv => by rw [(SubA2State.degNoX_W012 D) hv]; by_cases hPv : P v <;> simp [hPv])
    have hW3 : ∑ w ∈ U, (nb (EnoX D) w ∩ (W34 D)).card ≤ ∑ v ∈ (W34 D), if P v then min U.card (V1Rec.r ((v1Of D) v)) else 0 :=
      ((SubA2State.compat_EnoX_cap D) U (W34 D) (fun _ v => P v) (fun w hw v _ he => hP w hw v ((SubA2State.wvCompat_of_EnoX D) he))).trans
      (sum_le_sum fun v hv => by rw [(SubA2State.degNoX_W34 D) hv]; by_cases hPv : P v <;> simp [hPv])
    have hYE : ∑ w ∈ U, (nb (EnoX D) w ∩ (Y D)).card ≤ ∑ v ∈ (Y D), if P v then min U.card ((V2Rec.r ((v2Of D) v)) - 1) else 0 :=
      ((SubA2State.compat_EnoX_cap D) U (Y D) (fun _ v => P v) (fun w hw v _ he => hP w hw v ((SubA2State.wvCompat_of_EnoX D) he))).trans
      (sum_le_sum fun v hv => by rw [(SubA2State.degNoX_Y D) hv]; by_cases hPv : P v <;> simp [hPv])
    have hYEF : (∑ w ∈ U, (nb (EnoX D) w ∩ (Y D)).card) + ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card ≤
        ∑ v ∈ (Y D), if P v then min U.card ((V2Rec.r ((v2Of D) v)) - 1 + (V2Rec.fcap ((v2Of D) v))) else 0 :=
      ((SubA2State.compat_EY_cap D) U hU (fun _ v => P v) (fun w hw v _ he => hP w hw v ((SubA2State.wvCompat_of_EnoX D) he))
      (fun w hw v hv f hf hp => hP w hw v ((SubA2State.wvCompat_of_F D) (hU hw) hv hf hp))).trans
      (sum_le_sum fun v hv => by rw [(SubA2State.degNoX_Y D) hv]; by_cases hPv : P v <;> simp [hPv])
    exact ⟨by omega, by omega⟩
  have h51_P : ∀ w ∈ (W51 D), ∀ v, (wvCompat D) w v → (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v := fun w hw v ⟨h4, hc0, _⟩ => by
    have hp := (SubA2State.w51_props D) hw; have hnot : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w := by have := hp.2.2; unfold v0Of at this; by_contra c; simp [c] at this
    have hu := (SubA2State.uO_W012 D) (mem_filter.mp hw).1; exact ⟨hc0.resolve_left hnot, by omega⟩
  have h6_P : ∀ w ∈ (W6 D), ∀ v, (wvCompat D) w v → (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v := fun w hw v ⟨h4, hc0, _⟩ => by
    have hp := (SubA2State.w6_props D) hw; have hnot : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w := by have := hp.2.2; unfold v0Of at this; by_contra c; simp [c] at this
    have hu := (SubA2State.uO_W012 D) (mem_filter.mp hw).1; exact ⟨hc0.resolve_left hnot, by omega⟩
  have h520_P : ∀ w ∈ (W52c0 D), ∀ v, (wvCompat D) w v → (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v := fun w hw v ⟨h4, hc0, _⟩ => by
    have hp := (SubA2State.w52c0_props D) hw; have hnot : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w := by have := hp.2.2; unfold v0Of at this; by_contra c; simp [c] at this
    have hu := (SubA2State.uO_W012 D) (mem_filter.mp hw).1; exact ⟨hc0.resolve_left hnot, by omega⟩
  have h521_P : ∀ w ∈ (W52c1 D), ∀ v, (wvCompat D) w v → ((SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) v ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v) ∨ ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v) := fun w hw v ⟨h4, _, h5⟩ => by
    have hp := (SubA2State.w52c1_props D) hw; have h1 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w := by have := hp.2.2; unfold v0Of at this; by_contra c; simp [c] at this
    have hu := (SubA2State.uO_W012 D) (mem_filter.mp hw).1
    by_cases hv1 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v
    · exact Or.inr ⟨hv1, by have := h5 h1 hv1; omega⟩
    · exact Or.inl ⟨hv1, by omega⟩
  -- Helper: PY split for W52c0/W52c1
  have hPY_sp : ∀ U : B, U ⊆ (W012 D) →
      ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1).card +
      ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1).card =
      ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card := by
    intro U hU
    have hsp : ∀ p : Entry, (p.1 ∩ (Y D)).card = (p.1 ∩ (Y52 D)).card + (p.1 ∩ ((Y D) \ (Y52 D))).card := fun p => by
      rw [← card_union_of_disjoint (by rw [disjoint_left]; intro z a b; exact (mem_sdiff.mp (mem_inter.mp b).2).2 (mem_inter.mp a).2)]
      congr 1; ext z; simp only [mem_inter, mem_union, mem_sdiff]; have hsub : (Y52 D) ⊆ (Y D) := filter_subset _ _
      exact ⟨fun ⟨a, b⟩ => if h : z ∈ (Y52 D) then Or.inl ⟨a, h⟩ else Or.inr ⟨a, b, h⟩, fun h => h.elim (fun ⟨a, b⟩ => ⟨a, hsub b⟩) (fun ⟨a, b, _⟩ => ⟨a, b⟩)⟩
    have hd : Disjoint ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1)
        ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1) := by
      rw [disjoint_left]; intro p h1 h2; have h2p := pair2 ((SubA2State.hA D).1 p (mem_filter.mp h1).1).1
      have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ U ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
      rw [card_union_of_disjoint (((SubA2State.disj_W012_Y D).mono_left hU).mono inter_subset_right inter_subset_right), hsp p] at hu
      have := (mem_filter.mp h1).2.2.1; have := (mem_filter.mp h1).2.2.2; have := (mem_filter.mp h2).2.2.2; omega
    rw [← card_union_of_disjoint hd]; congr 1; ext p; simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨hpA, hpF, hU1, h1⟩ | ⟨hpA, hpF, hU1, h2⟩) <;> refine ⟨hpA, hpF, hU1, ?_⟩
      · have h2p := pair2 ((SubA2State.hA D).1 p hpA).1; have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ U ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
        rw [card_union_of_disjoint (((SubA2State.disj_W012_Y D).mono_left hU).mono inter_subset_right inter_subset_right)] at hu; have := hsp p; omega
      · have h2p := pair2 ((SubA2State.hA D).1 p hpA).1; have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ U ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
        rw [card_union_of_disjoint (((SubA2State.disj_W012_Y D).mono_left hU).mono inter_subset_right inter_subset_right)] at hu; have := hsp p; omega
    · rintro ⟨hpA, hpF, hU1, hY1⟩; have := hsp p; by_cases h1 : (p.1 ∩ (Y52 D)).card = 1; exact Or.inl ⟨hpA, hpF, hU1, h1⟩; exact Or.inr ⟨hpA, hpF, hU1, by omega⟩
  have hconv_W0 : ∀ (k : Nat) (f : V → Nat),
      (∑ w ∈ (W012 D), if (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w ∧ k ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w then f w else 0) =
      ∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ k ≤ (V0Rec.uO ((v0Of D) w)) then f w else 0 := fun k f =>
    sum_congr rfl fun w hw => by rw [(SubA2State.uO_W012 D) hw]; by_cases hc : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w <;> simp [v0Of, hc]
  have hconv_W3 : ∀ (k : Nat) (f : V → Nat),
      (∑ w ∈ (W34 D), if (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w ∧ k ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w then f w else 0) =
      ∑ w ∈ (W34 D), if k ≤ (V1Rec.uO ((v1Of D) w)) then f w else 0 := fun k f =>
    sum_congr rfl fun w hw => by rw [(SubA2State.uO_W34 D) hw]; simp [hc0_W34 w hw]
  have hconv_Y : ∀ (k : Nat) (f : V → Nat),
      (∑ y ∈ (Y D), if (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y ∧ k ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y then f y else 0) =
      ∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ k ≤ (V2Rec.uO ((v2Of D) y)) then f y else 0 := fun k f =>
    sum_congr rfl fun y hy => by rw [(SubA2State.uO_Y D) hy]; by_cases hc : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y <;> simp [v2Of, hc]
  have h51 := hclass_cap (W51 D) (filter_subset _ _) 5 (fun w hw => ((SubA2State.w51_props D) hw).1) _ h51_P
  have h6  := hclass_cap (W6 D) (filter_subset _ _) 6 (fun w hw => ((SubA2State.w6_props D) hw).1) _ h6_P
  have h520 := hclass_cap (W52c0 D) (filter_subset _ _) 5 (fun w hw => ((SubA2State.w52c0_props D) hw).1) _ h520_P
  have h521 := hclass_cap (W52c1 D) (filter_subset _ _) 5 (fun w hw => ((SubA2State.w52c1_props D) hw).1) _ h521_P
  -- Helper: nb EnoX w ∩ T = nb (remaining M A) w ∩ T for w ∈ W012!
  have hnb_EnoX_W012 : ∀ w ∈ (W012 D), nb (EnoX D) w = nb (remaining (SubA2State.M D) (SubA2State.A D)) w := by
    intro w hw
    ext v; simp only [mem_nb, EnoX, mem_filter]
    refine ⟨fun h => h.1, fun h => ⟨h, fun hx => ?_⟩⟩
    obtain ⟨o, _, ho, _⟩ := (SubA2State.w012_own_o D) hw
    rcases (show (SubA2State.x D) = w ∨ (SubA2State.x D) = v by simpa using hx) with e | e
    · exact (SubA2State.x_not_W012 D) (e ▸ hw)
    · exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨_, ho, e ▸ Finset.pair_comm (SubA2State.x D) w⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [nw51, hconv_W0, hconv_W3, hconv_Y] using h51.1
  · have h := h51.2; change 5 * (nw51 D) + (sc D) 8 ≤ _ at h; simpa [nw51, hconv_W0, hconv_W3, hconv_Y] using h
  · simpa [nw6, hconv_W0, hconv_W3, hconv_Y] using h6.1
  · simpa [nw52c0, hconv_W0, hconv_W3, hconv_Y] using h520.1
  · have h := h520.2; rw [← hPY_sp (W52c0 D) (filter_subset _ _)] at h
    change 5 * (nw52c0 D) + ((sc D) 9 + (sc D) 10) ≤ _ at h
    rw [Nat.add_assoc]; simpa [nw52c0, hconv_W0, hconv_W3, hconv_Y] using h
  · have h := (SubA2State.compat_FY_cap D) (W52c0 D) (filter_subset _ _) (fun _ v => (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v)
      (fun w hw y hy f hf hp => h520_P w hw y ((SubA2State.wvCompat_of_F D) (filter_subset _ _ hw) hy hf hp))
    rw [← hPY_sp (W52c0 D) (filter_subset _ _)] at h
    change (sc D) 9 + (sc D) 10 ≤ _ at h
    refine h.trans (sum_le_sum fun y hy => ?_)
    have huc : (V2Rec.uc0 ((v2Of D) y)) = if (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y then 1 else 0 := rfl; rw [(SubA2State.uO_Y D) hy, huc]; by_cases hc : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y <;> by_cases h2 : 2 ≤ (V2Rec.uO ((v2Of D) y)) <;> simp [hc, h2, nw52c0]
  · have h := h521.1
    change 5 * (nw52c1 D) ≤ (∑ w ∈ (W012 D), if ((SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w) ∨ ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w) then min (nw52c1 D) (V0Rec.r ((v0Of D) w)) else 0) +
      (∑ w ∈ (W34 D), if ((SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w) ∨ ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w) then min (nw52c1 D) (V1Rec.r ((v1Of D) w)) else 0) +
      (∑ y ∈ (Y D), if ((SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) y ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y) ∨ ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y) then min (nw52c1 D) ((V2Rec.r ((v2Of D) y)) - 1) else 0) at h
    have c1 : ∀ w ∈ (W012 D), (if ((SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w) ∨ ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w) then min (nw52c1 D) (V0Rec.r ((v0Of D) w)) else 0) =
        (if ((V0Rec.uc0 ((v0Of D) w)) = 0 ∧ 2 ≤ (V0Rec.uO ((v0Of D) w))) ∨ ((V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w))) then min (nw52c1 D) (V0Rec.r ((v0Of D) w)) else 0) := fun w hw => by
      rw [(SubA2State.uO_W012 D) hw]; by_cases hc : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w <;> simp [v0Of, hc]
    have c2 : ∀ w ∈ (W34 D), (if ((SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w) ∨ ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w) then min (nw52c1 D) (V1Rec.r ((v1Of D) w)) else 0) =
        (if 3 ≤ (V1Rec.uO ((v1Of D) w)) then min (nw52c1 D) (V1Rec.r ((v1Of D) w)) else 0) := fun w hw => by rw [(SubA2State.uO_W34 D) hw]; simp [hc0_W34 w hw]
    have c3 : ∀ y ∈ (Y D), (if ((SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) y ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y) ∨ ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y) then min (nw52c1 D) ((V2Rec.r ((v2Of D) y)) - 1) else 0) =
        (if ((V2Rec.uc0 ((v2Of D) y)) = 0 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y))) ∨ ((V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y))) then min (nw52c1 D) ((V2Rec.r ((v2Of D) y)) - 1) else 0) := fun y hy => by
      rw [(SubA2State.uO_Y D) hy]; by_cases hc : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y <;> simp [v2Of, hc]
    rw [sum_congr rfl c1, sum_congr rfl c2, sum_congr rfl c3] at h; exact h
  · have h := h521.2; rw [← hPY_sp (W52c1 D) (filter_subset _ _)] at h
    change 5 * (nw52c1 D) + ((sc D) 11 + (sc D) 12) ≤ (∑ w ∈ (W012 D), if ((SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w) ∨ ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w) then min (nw52c1 D) (V0Rec.r ((v0Of D) w)) else 0) +
      (∑ w ∈ (W34 D), if ((SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w) ∨ ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w) then min (nw52c1 D) (V1Rec.r ((v1Of D) w)) else 0) +
      (∑ y ∈ (Y D), if ((SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) y ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y) ∨ ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y) then min (nw52c1 D) ((V2Rec.r ((v2Of D) y)) - 1 + (V2Rec.fcap ((v2Of D) y))) else 0) at h
    have c1 : ∀ w ∈ (W012 D), (if ((SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w) ∨ ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w) then min (nw52c1 D) (V0Rec.r ((v0Of D) w)) else 0) =
        (if ((V0Rec.uc0 ((v0Of D) w)) = 0 ∧ 2 ≤ (V0Rec.uO ((v0Of D) w))) ∨ ((V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w))) then min (nw52c1 D) (V0Rec.r ((v0Of D) w)) else 0) := fun w hw => by
      rw [(SubA2State.uO_W012 D) hw]; by_cases hc : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w <;> simp [v0Of, hc]
    have c2 : ∀ w ∈ (W34 D), (if ((SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w) ∨ ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w) then min (nw52c1 D) (V1Rec.r ((v1Of D) w)) else 0) =
        (if 3 ≤ (V1Rec.uO ((v1Of D) w)) then min (nw52c1 D) (V1Rec.r ((v1Of D) w)) else 0) := fun w hw => by rw [(SubA2State.uO_W34 D) hw]; simp [hc0_W34 w hw]
    have c3 : ∀ y ∈ (Y D), (if ((SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) y ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y) ∨ ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y) then min (nw52c1 D) ((V2Rec.r ((v2Of D) y)) - 1 + (V2Rec.fcap ((v2Of D) y))) else 0) =
        (if ((V2Rec.uc0 ((v2Of D) y)) = 0 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y))) ∨ ((V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y))) then min (nw52c1 D) ((V2Rec.r ((v2Of D) y)) - 1 + (V2Rec.fcap ((v2Of D) y))) else 0) := fun y hy => by
      rw [(SubA2State.uO_Y D) hy]; by_cases hc : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y <;> simp [v2Of, hc]
    rw [sum_congr rfl c1, sum_congr rfl c2, sum_congr rfl c3] at h; rw [Nat.add_assoc]; exact h
  · -- UW_N3
    have hWm2_card : (Wm2 D).card = (nm2 D) := by
      have hd1 : Disjoint (W51 D) (W6 D) := by rw [disjoint_left]; intro w a b; have := ((SubA2State.w51_props D) a).1; have := ((SubA2State.w6_props D) b).1; omega
      have hd2 : Disjoint ((W51 D) ∪ (W6 D)) (W52c1 D) := disjoint_union_left.mpr ⟨by rw [disjoint_left]; intro w a b; have := ((SubA2State.w51_props D) a).2.1; have := ((SubA2State.w52c1_props D) b).2.1; omega,
        by rw [disjoint_left]; intro w a b; have := ((SubA2State.w6_props D) a).1; have := ((SubA2State.w52c1_props D) b).1; omega⟩
      have heq : (Wm2 D) = (W51 D) ∪ (W6 D) ∪ (W52c1 D) := by ext w; simp only [Wm2, W51, W6, W52c1, mem_filter, mem_union, V0Rec.isM2, Bool.or_eq_true]; exact ⟨fun ⟨hw, h⟩ => h.elim (fun h1 => h1.elim (fun a => Or.inl (Or.inl ⟨hw, a⟩)) (fun b => Or.inl (Or.inr ⟨hw, b⟩))) (fun c => Or.inr ⟨hw, c⟩), fun h => h.elim (fun h1 => h1.elim (fun ⟨hw, a⟩ => ⟨hw, Or.inl (Or.inl a)⟩) (fun ⟨hw, b⟩ => ⟨hw, Or.inl (Or.inr b)⟩)) (fun ⟨hw, c⟩ => ⟨hw, Or.inr c⟩)⟩
      rw [heq, card_union_of_disjoint hd2, card_union_of_disjoint hd1]; rfl
    rw [(SubA2State.sc1_eq_sum_W012 D), show (W012 D) = ((W012 D) \ (Wm2 D)) ∪ (Wm2 D) from (sdiff_union_of_subset (filter_subset _ _)).symm,
        sum_union disjoint_sdiff_self_left]
    refine Nat.add_le_add ?_ ?_
    · calc ∑ w ∈ (W012 D) \ (Wm2 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card
          ≤ ∑ _w ∈ (W012 D) \ (Wm2 D), 2 := sum_le_sum fun w _ => (card_le_card inter_subset_right).trans (Nat.le_of_eq (SubA2State.card_W34 D))
        _ = 2 * (3 - (nm2 D)) := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset (show (Wm2 D) ⊆ (W012 D) from filter_subset _ _), (SubA2State.card_W012 D), hWm2_card, mul_comm]
    · have h1 : ∑ w ∈ (Wm2 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card = ∑ w ∈ (Wm2 D), (nb (EnoX D) w ∩ (W34 D)).card :=
        sum_congr rfl fun w hw => by rw [hnb_EnoX_W012 w (filter_subset _ _ hw)]
      rw [h1]
      refine ((SubA2State.compat_EnoX_cap D) (Wm2 D) (W34 D) (fun _ v => 3 ≤ (V1Rec.uO ((v1Of D) v))) fun w hw v hv he => ?_).trans (sum_le_sum fun v hv => ?_)
      · have hc := (SubA2State.wvCompat_of_EnoX D) he; have h3 := hc0_W34 v hv; have hu := (SubA2State.uO_W34 D) hv
        have hm := (mem_filter.mp hw).2; unfold V0Rec.isM2 at hm; simp only [Bool.or_eq_true] at hm
        rcases hm with (a | b) | c
        · have := (h51_P w (mem_filter.mpr ⟨(mem_filter.mp hw).1, a⟩) v hc).2; omega
        · have := (h6_P w (mem_filter.mpr ⟨(mem_filter.mp hw).1, b⟩) v hc).2; omega
        · rcases h521_P w (mem_filter.mpr ⟨(mem_filter.mp hw).1, c⟩) v hc with ⟨hnot, _⟩ | ⟨_, hge⟩
          · exact (hnot h3).elim
          · omega
      · rw [(SubA2State.degNoX_W34 D) hv]; by_cases h3 : 3 ≤ (V1Rec.uO ((v1Of D) v)) <;> simp [h3, hWm2_card]
  · -- UW_YR
    have hL : ∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w)) = (sc D) 19 + (sc D) 20 + ∑ w ∈ (W012_hi D), (nb (EnoX D) w ∩ (Y D)).card := by
      have h1 : ∀ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w)) = (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card +
          (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card + (nb (EnoX D) w ∩ (Y D)).card := fun w hw => by
        rw [(SubA2State.w012_degNoX_split D) ((SubA2State.W012_hi_sub D) hw), hnb_EnoX_W012 w ((SubA2State.W012_hi_sub D) hw)]
      rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib]; rfl
    rw [hL]; refine Nat.add_le_add_left (((SubA2State.compat_EnoX_cap D) (W012_hi D) (Y D) (wvCompat D) (fun _ _ _ _ he => (SubA2State.wvCompat_of_EnoX D) he)).trans (sum_le_sum fun y hy => ?_)) _
    rw [(SubA2State.degNoX_Y D) hy]; refine min_le_min_right _ (((SubA2State.card_W012_hi_compat D) (fun h => (SubA2State.x_not_Y D) (h ▸ hy))).trans_eq ?_)
    rw [(SubA2State.uO_Y D) hy]; by_cases hc : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y <;> simp [v2Of, hc]
  · -- UW_YRA
    have hL : ∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w)) = (sc D) 19 + (sc D) 20 + ∑ w ∈ (W012_hi D), (nb (EnoX D) w ∩ (Y D)).card := by
      have h1 : ∀ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w)) = (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card +
          (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card + (nb (EnoX D) w ∩ (Y D)).card := fun w hw => by
        rw [(SubA2State.w012_degNoX_split D) ((SubA2State.W012_hi_sub D) hw), hnb_EnoX_W012 w ((SubA2State.W012_hi_sub D) hw)]
      rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib]; rfl
    have hpy1 : ∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f)) = ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W012_hi D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card := by
      have hdisj : Set.PairwiseDisjoint ((F_cols D) : Set I) (fun f => ((SubA2State.A D).filter fun p => p.2 = f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1) :=
        fun f1 _ f2 _ hne => by change Disjoint _ _; rw [disjoint_left]; intro p a b; exact hne ((mem_filter.mp (mem_filter.mp a).1).2.symm.trans (mem_filter.mp (mem_filter.mp b).1).2)
      have hbi : (F_cols D).biUnion (fun f => ((SubA2State.A D).filter fun p => p.2 = f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1) =
          (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W012_hi D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1 := by
        ext p; simp only [mem_biUnion, mem_filter]
        constructor
        · rintro ⟨f, hf, ⟨hpA, hpf⟩, hw1, hy1⟩
          obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (p.1 ∩ (W012 D)).card)
          obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (p.1 ∩ (Y D)).card)
          have hwy : w ≠ y := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) (mem_inter.mp hw).2 (e ▸ (mem_inter.mp hy).2)
          have hpeq : p.1 = {w, y} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = y by simpa using hz) with rfl | rfl; exact (mem_inter.mp hw).1; exact (mem_inter.mp hy).1)
            (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p hpA).1])).symm
          have hpA' : (({w, y} : B), f) ∈ (SubA2State.A D) := by rwa [← hpeq, ← hpf]
          have hwhi : w ∈ (W012_hi D) := mem_filter.mpr ⟨(mem_inter.mp hw).2, ((SubA2State.wy_f_pair_props D) (mem_inter.mp hw).2 (mem_inter.mp hy).2 hf hpA').1⟩
          have hge1 : 1 ≤ (p.1 ∩ (W012_hi D)).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1, hwhi⟩⟩
          have hle1 : (p.1 ∩ (W012_hi D)).card ≤ 1 := (card_le_card (inter_subset_inter_left (SubA2State.W012_hi_sub D))).trans (Nat.le_of_eq hw1)
          exact ⟨hpA, hpf ▸ hf, by omega, hy1⟩
        · rintro ⟨hpA, hpF, hwhi1, hy1⟩
          have h2p := pair2 ((SubA2State.hA D).1 p hpA).1
          have hge1 : 1 ≤ (p.1 ∩ (W012 D)).card := (by omega : 1 ≤ (p.1 ∩ (W012_hi D)).card).trans (card_le_card (inter_subset_inter_left (SubA2State.W012_hi_sub D)))
          have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W012 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
          rw [card_union_of_disjoint ((SubA2State.disj_W012_Y D).mono inter_subset_right inter_subset_right)] at hu
          exact ⟨p.2, hpF, ⟨hpA, rfl⟩, by omega, hy1⟩
      rw [← hbi, card_biUnion hdisj]; refine sum_congr rfl fun f hf => ?_
      have hs := ((SubA2State.v3Of_spec D) hf).2
      have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
      have hPs : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter fun p => p.2 = f := by
        ext p; simp only [ApNoX, mem_filter]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, h1, hx, h2⟩))⟩⟩
      rw [← hPs]; exact hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hL, hpy1, add_assoc]
    refine Nat.add_le_add_left (((SubA2State.compat_EY_cap D) (W012_hi D) (SubA2State.W012_hi_sub D) (wvCompat D)
      (fun _ _ _ _ he => (SubA2State.wvCompat_of_EnoX D) he) (fun w hw y hy f hf hp => (SubA2State.wvCompat_of_F D) ((SubA2State.W012_hi_sub D) hw) hy hf hp)).trans (sum_le_sum fun y hy => ?_)) _
    rw [(SubA2State.degNoX_Y D) hy]; refine min_le_min_right _ (((SubA2State.card_W012_hi_compat D) (fun h => (SubA2State.x_not_Y D) (h ▸ hy))).trans_eq ?_)
    rw [(SubA2State.uO_Y D) hy]; by_cases hc : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y <;> simp [v2Of, hc]
  · -- UW_W34C
    have h20 : (sc D) 20 = ∑ w ∈ (W012_hi D), (nb (EnoX D) w ∩ (W34 D)).card :=
      sum_congr rfl fun w hw => by rw [hnb_EnoX_W012 w ((SubA2State.W012_hi_sub D) hw)]
    rw [h20]; refine ((SubA2State.compat_EnoX_cap D) (W012_hi D) (W34 D) (wvCompat D) (fun _ _ _ _ he => (SubA2State.wvCompat_of_EnoX D) he)).trans (sum_le_sum fun w hw => ?_)
    rw [(SubA2State.degNoX_W34 D) hw]; refine min_le_min_right _ (((SubA2State.card_W012_hi_compat D) (fun h => (SubA2State.x_not_W34 D) (h ▸ hw))).trans_eq ?_)
    rw [(SubA2State.uO_W34 D) hw]; simp only [hc0_W34 w hw, not_true_eq_false, false_and, false_or, true_and]
    split_ifs <;> omega
  · -- UW_W0C
    intro hnhw1
    have h19 : (sc D) 19 = ∑ w ∈ (W012_hi D), (nb (EnoX D) w ∩ (W012_lo D)).card := by
      obtain ⟨w0, hw0⟩ := card_eq_one.mp hnhw1
      change ∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card = _
      rw [hw0, sum_singleton, sum_singleton, hnb_EnoX_W012 w0 ((SubA2State.W012_hi_sub D) (by rw [hw0]; simp))]
      congr 1; ext v; simp only [mem_inter, W012_lo, mem_filter]
      refine ⟨fun ⟨hnb, hvW⟩ => ⟨hnb, hvW, ?_⟩, fun ⟨hnb, hvW, _⟩ => ⟨hnb, hvW⟩⟩
      by_contra hhi; have hvhi : v ∈ (W012_hi D) := mem_filter.mpr ⟨hvW, by cases h : (V0Rec.isHi ((v0Of D) v)); exact absurd (by simp [h]) hhi; rfl⟩
      rw [hw0, mem_singleton] at hvhi
      exact mem_pair_ne (mem_sdiff.mp (mem_nb.mp hnb)).1 hvhi.symm
    rw [h19]; refine ((SubA2State.compat_EnoX_cap D) (W012_hi D) (W012_lo D) (wvCompat D) (fun _ _ _ _ he => (SubA2State.wvCompat_of_EnoX D) he)).trans (sum_le_sum fun w hw => ?_)
    have hw0 := filter_subset _ _ hw
    rw [(SubA2State.degNoX_W012 D) hw0]; refine min_le_min_right _ (((SubA2State.card_W012_hi_compat D) (fun h => (SubA2State.x_not_W012 D) (h ▸ hw0))).trans_eq ?_)
    rw [(SubA2State.uO_W012 D) hw0]; by_cases hc : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w <;> simp [v0Of, hc]

/- ### 4. `UW_M2`, `UW_C2`, `UW_NO2A` (missing `O`-color bounds for `Wm2`) -/

/-- For `w ∈ Wm2` and `o ∈ O_cols` with `o ≠ o_w`, `o ∉ used w`, so `o.w012u ≤ 1`,
    `r w + py1(w) ≤ (v4Of o).cMissPos`, and `deg(w, Y) + py1(w) ≤ (v4Of o).yMissPos`! -/
private lemma wm2_miss_o_bounds {w : V} (hw : w ∈ (Wm2 D)) {o : I} (ho : o ∈ (O_cols D)) (hnot : o ∉ used (SubA2State.c D) (SubA2State.A D) w) :
    (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧
    (V0Rec.r ((v0Of D) w)) + ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ w ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1).card ≤ (V4Rec.cMissPos ((v4Of D) o)) ∧
    (nb (EnoX D) w ∩ (Y D)).card + ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ w ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1).card ≤ (V4Rec.yMissPos ((v4Of D) o)) := by
  have hw0 := (mem_filter.mp hw).1
  -- 1. Show (v4Of o).w012u ≤ 1 (since w ∈ W012 \ {w_o} does NOT use o!)
  have hw012u_eq : (V4Rec.w012u ((v4Of D) o)) = (((W012 D).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u).card) - 1 := by
    obtain ⟨wo, hwoW, hnot_wo, hfilt_wo⟩ := (SubA2State.filter_Ao_eq D) ho
    have hwo_in : wo ∈ (W012 D).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u := by
      have hpo : (({(SubA2State.x D), wo} : B), o) ∈ (SubA2State.A D) := by
        have hm : (({(SubA2State.x D), wo} : B), o) ∈ (SubA2State.A D).filter fun p => p.2 = o := by rw [hfilt_wo]; simp
        exact (mem_filter.mp hm).1
      exact mem_filter.mpr ⟨hwoW, mem_union_right _ (mem_pc.mpr ⟨_, hpo, by simp, rfl⟩)⟩
    have hcov := suba2_color_used_card (SubA2State.hc D) (SubA2State.hA D) o (W012 D)
    have hPs := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) o) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
    have hxw1 : (({(SubA2State.x D), wo} : B) ∩ (W012 D)).card = 1 := by
      have : ({(SubA2State.x D), wo} : B) ∩ (W012 D) = {wo} := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨a, b⟩ => a.elim (fun h => ((SubA2State.x_not_W012 D) (h ▸ b)).elim) id, fun h => ⟨Or.inr h, h ▸ hwoW⟩⟩
      rw [this, card_singleton]
    have hs := ((SubA2State.v4Of_spec D) ho).2
    have hsumA : ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = o), (p.1 ∩ (W012 D)).card = 1 + ((V4Rec.wA ((v4Of D) o)) - (V4Rec.wA34 ((v4Of D) o))) := by
      rw [hfilt_wo, sum_insert hnot_wo, hxw1]; congr 1
      change ∑ p ∈ ApNoX (SubA2State.A D) (SubA2State.x D) o, (p.1 ∩ (W012 D)).card = _
      have h1 : (V4Rec.wA ((v4Of D) o)) = (∑ p ∈ ApNoX (SubA2State.A D) (SubA2State.x D) o, (p.1 ∩ (W012 D)).card) + (∑ p ∈ ApNoX (SubA2State.A D) (SubA2State.x D) o, (p.1 ∩ (W34 D)).card) := hs.2.2.2.2.2.1
      have h2 : (V4Rec.wA34 ((v4Of D) o)) = ∑ p ∈ ApNoX (SubA2State.A D) (SubA2State.x D) o, (p.1 ∩ (W34 D)).card := hs.2.2.2.2.2.2.2.2.2.2.1
      omega
    have hwt012 : ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012 D)).card = (V4Rec.wT ((v4Of D) o)) - (V4Rec.w34t ((v4Of D) o)) := ((SubA2State.v4_w012t_eq D) ho).symm
    rw [hsumA, hwt012] at hcov
    unfold V4Rec.w012u; omega
  have hw012u_le1 : (V4Rec.w012u ((v4Of D) o)) ≤ 1 := by
    have hsub : (W012 D).filter (fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u) ⊆ (W012 D).erase w := fun u hu =>
      mem_erase.mpr ⟨fun h => hnot (h ▸ (mem_filter.mp hu).2), (mem_filter.mp hu).1⟩
    have hle := card_le_card hsub; rw [card_erase_of_mem hw0, (SubA2State.card_W012 D)] at hle; omega
  -- 2. Show (v4Of o).yO = (D.Y.filter (o ∈ used ·)).card and (v4Of o).covO = ((univ.erase x).filter (o ∈ used ·)).card!
  have hyO_eq : (V4Rec.yO ((v4Of D) o)) = ((Y D).filter fun y => o ∈ used (SubA2State.c D) (SubA2State.A D) y).card := by
    have hcov := suba2_color_used_card (SubA2State.hc D) (SubA2State.hA D) o (Y D)
    obtain ⟨wo, hwoW, hnot_wo, hfilt_wo⟩ := (SubA2State.filter_Ao_eq D) ho
    have hxw0 : (({(SubA2State.x D), wo} : B) ∩ (Y D)).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv; obtain ⟨a, b⟩ := mem_inter.mp hv
      rcases (show v = (SubA2State.x D) ∨ v = wo by simpa using a) with rfl | rfl; exact (SubA2State.x_not_Y D) b; exact disjoint_left.mp (SubA2State.disj_W012_Y D) hwoW b
    have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) o) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
    have hs := ((SubA2State.v4Of_spec D) ho).2
    have hT_Y : ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (Y D)).card = (V4Rec.yT ((v4Of D) o)) := by
      have h1 : ∀ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (Y D)).card + ((T.1 ∩ (W012 D)).card + (T.1 ∩ (W34 D)).card) = 3 + if T.1.card = 4 then 1 else 0 := fun T hT => by
        have hxT : (SubA2State.x D) ∉ T.1 := (SubA2State.triple_x_not_of_ne_c0 D) (fun h => (SubA2State.c0_not_O D) (by rwa [← (mem_filter.mp hT).2, h] at ho))
        have hsp : T.1.card = (T.1 ∩ (W012 D)).card + (T.1 ∩ (W34 D)).card + (T.1 ∩ (Y D)).card := suba2_block_card_split (SubA2State.F D) hxT
        have h3 := (mem_filter.mp T.2).2; have h4 := QuadFrame.maxSize (SubA2State.hL D) T.1 (QuadCore.subset (SubA2State.hM D) (mem_filter.mp T.2).1)
        split_ifs <;> omega
      have htot := sum_congr rfl h1
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm] at htot
      have hq : ∑ T ∈ cblk (SubA2State.c D) o, (if T.1.card = 4 then 1 else 0) = (V4Rec.q ((v4Of D) o)) := by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; exact hs.2.1.symm
      have hwt : (∑ x ∈ cblk (SubA2State.c D) o, (x.1 ∩ (W012 D)).card) + (∑ x ∈ cblk (SubA2State.c D) o, (x.1 ∩ (W34 D)).card) = (V4Rec.wT ((v4Of D) o)) := hs.2.2.1.symm
      change _ + ((∑ x ∈ cblk (SubA2State.c D) o, (x.1 ∩ (W012 D)).card) + (∑ x ∈ cblk (SubA2State.c D) o, (x.1 ∩ (W34 D)).card)) = 3 * csz (SubA2State.c D) o + _ at htot
      rw [hq, ← hs.1, hwt] at htot; unfold V4Rec.yT; omega
    have hya : ∑ p ∈ ApNoX (SubA2State.A D) (SubA2State.x D) o, (p.1 ∩ (Y D)).card = (V4Rec.yA ((v4Of D) o)) := hs.2.2.2.2.2.2.1.symm
    rw [hfilt_wo, sum_insert hnot_wo, hxw0, zero_add, hya, hT_Y] at hcov
    unfold V4Rec.yO V4Rec.yT at *; omega
  have hcovO_eq : (V4Rec.covO ((v4Of D) o)) = (((univ : Finset V).erase (SubA2State.x D)).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u).card := by
    have hsp := (SubA2State.sum_noX_split D) (((univ : Finset V).erase (SubA2State.x D)).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u) (by simp) (fun _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one] at hsp
    have hF1 : (W012 D).filter (· ∈ ((univ : Finset V).erase (SubA2State.x D)).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u) = (W012 D).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u := by
      ext u; simp only [mem_filter, mem_erase, mem_univ, and_true]; exact ⟨fun ⟨a, _, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, fun h => (SubA2State.x_not_W012 D) (h ▸ a), b⟩⟩
    have hF2 : (W34 D).filter (· ∈ ((univ : Finset V).erase (SubA2State.x D)).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u) = (W34 D).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u := by
      ext u; simp only [mem_filter, mem_erase, mem_univ, and_true]; exact ⟨fun ⟨a, _, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, fun h => (SubA2State.x_not_W34 D) (h ▸ a), b⟩⟩
    have hF3 : (Y D).filter (· ∈ ((univ : Finset V).erase (SubA2State.x D)).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u) = (Y D).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u := by
      ext u; simp only [mem_filter, mem_erase, mem_univ, and_true]; exact ⟨fun ⟨a, _, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, fun h => (SubA2State.x_not_Y D) (h ▸ a), b⟩⟩
    rw [hF1, hF2, hF3] at hsp
    have hw34u_eq : (V4Rec.w34u ((v4Of D) o)) = ((W34 D).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u).card := by
      have hcov := suba2_color_used_card (SubA2State.hc D) (SubA2State.hA D) o (W34 D)
      obtain ⟨wo, hwoW, hnot_wo, hfilt_wo⟩ := (SubA2State.filter_Ao_eq D) ho
      have hxw0 : (({(SubA2State.x D), wo} : B) ∩ (W34 D)).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv; obtain ⟨a, b⟩ := mem_inter.mp hv
        rcases (show v = (SubA2State.x D) ∨ v = wo by simpa using a) with rfl | rfl; exact (SubA2State.x_not_W34 D) b; exact disjoint_left.mp (SubA2State.disj_W012_W34 D) hwoW b
      have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) o) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
      have hs := ((SubA2State.v4Of_spec D) ho).2
      have ht34 : ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W34 D)).card = (V4Rec.w34t ((v4Of D) o)) := hs.2.2.2.2.2.2.2.2.2.1.symm
      have ha34 : ∑ p ∈ ApNoX (SubA2State.A D) (SubA2State.x D) o, (p.1 ∩ (W34 D)).card = (V4Rec.wA34 ((v4Of D) o)) := hs.2.2.2.2.2.2.2.2.2.2.1.symm
      rw [hfilt_wo, sum_insert hnot_wo, hxw0, zero_add, ht34, ha34] at hcov
      exact hcov.symm
    have hw0_ge1 : 1 ≤ ((W012 D).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u).card := by
      obtain ⟨wo, hwoW, _, hfilt_wo⟩ := (SubA2State.filter_Ao_eq D) ho
      have hpo : (({(SubA2State.x D), wo} : B), o) ∈ (SubA2State.A D) := (mem_filter.mp (by rw [hfilt_wo]; simp)).1
      exact card_pos.mpr ⟨wo, mem_filter.mpr ⟨hwoW, mem_union_right _ (mem_pc.mpr ⟨_, hpo, by simp, rfl⟩)⟩⟩
    have hs := ((SubA2State.v4Of_spec D) ho).2
    have hle_wt : (V4Rec.w34t ((v4Of D) o)) ≤ (V4Rec.wT ((v4Of D) o)) := by rw [hs.2.2.1, hs.2.2.2.2.2.2.2.2.2.1]; omega
    have hle_wa : (V4Rec.wA34 ((v4Of D) o)) ≤ (V4Rec.wA ((v4Of D) o)) := by rw [hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1]; omega
    unfold V4Rec.covO V4Rec.w012u V4Rec.w34u at *; omega
  -- 3. Disjoint subsets of o-using vertices: nb EnoX w and F-pair Y-partners of w!
  let Sp := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ w ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1
  let Sy := Sp.image fun p => if h : (p.1 ∩ (Y D)).Nonempty then Classical.choose h else (SubA2State.x D)
  have hSy_card : Sp.card = Sy.card := by
    symm; refine card_image_of_injOn fun p1 h1 p2 h2 heq => ?_
    have hmk : ∀ p ∈ Sp, ∃ hn : (p.1 ∩ (Y D)).Nonempty, p.1 = {w, Classical.choose hn} := fun p hp => by
      have hn : (p.1 ∩ (Y D)).Nonempty := card_pos.mp (by have := (mem_filter.mp hp).2.2.2; omega)
      have hwy : w ≠ Classical.choose hn := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) hw0 (e ▸ (mem_inter.mp (Classical.choose_spec hn)).2)
      exact ⟨hn, (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = _ by simpa using hz) with rfl | rfl; exact (mem_filter.mp hp).2.2.1; exact (mem_inter.mp (Classical.choose_spec hn)).1)
        (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p (mem_filter.mp hp).1).1])).symm⟩
    obtain ⟨hn1, he1⟩ := hmk p1 h1; obtain ⟨hn2, he2⟩ := hmk p2 h2
    rw [dif_pos hn1, dif_pos hn2] at heq
    by_contra hne; exact ((SubA2State.hA D).2 p1 (mem_filter.mp h1).1 p2 (mem_filter.mp h2).1 hne).1 (he1.trans (heq ▸ he2.symm))
  have hd : Disjoint (nb (EnoX D) w) Sy := by
    rw [disjoint_left]; intro y h1 h2; obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
    have hn : (p.1 ∩ (Y D)).Nonempty := card_pos.mp (by have := (mem_filter.mp hp).2.2.2; omega)
    rw [dif_pos hn] at h1
    have hwy : w ≠ Classical.choose hn := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) hw0 (e ▸ (mem_inter.mp (Classical.choose_spec hn)).2)
    have hpeq : p.1 = {w, Classical.choose hn} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = _ by simpa using hz) with rfl | rfl; exact (mem_filter.mp hp).2.2.1; exact (mem_inter.mp (Classical.choose_spec hn)).1)
      (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p (mem_filter.mp hp).1).1])).symm
    exact (mem_sdiff.mp (mem_filter.mp (mem_nb.mp h1)).1).2 (mem_image.mpr ⟨p, (mem_filter.mp hp).1, hpeq⟩)
  have hnb_sub : nb (EnoX D) w ⊆ ((univ : Finset V).erase (SubA2State.x D)).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u := fun u hu => by
    have he := mem_nb.mp hu
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun hx => (mem_filter.mp he).2 (hx ▸ by simp), mem_univ _⟩,
      (suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) (mem_filter.mp he).1 o).resolve_left hnot⟩
  have hSy_subY : Sy ⊆ (Y D).filter fun y => o ∈ used (SubA2State.c D) (SubA2State.A D) y := fun u hu => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu; obtain ⟨hpA, hpF, hwp, hy1⟩ := mem_filter.mp hp
    have hn : (p.1 ∩ (Y D)).Nonempty := card_pos.mp (by omega); rw [dif_pos hn]; have hy := Classical.choose_spec hn
    have hwy : w ≠ Classical.choose hn := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) hw0 (e ▸ (mem_inter.mp hy).2)
    have hpeq : p.1 = {w, Classical.choose hn} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = _ by simpa using hz) with rfl | rfl; exact hwp; exact (mem_inter.mp hy).1)
      (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p hpA).1])).symm
    have hcov := (SubA2State.f_pair_cov_univ D) hpA hpF hpeq (mem_inter.mp hy).2
    exact mem_filter.mpr ⟨(mem_inter.mp hy).2, (mem_union.mp (hcov.symm ▸ mem_univ o)).resolve_left hnot⟩
  have hSy_subAll : Sy ⊆ ((univ : Finset V).erase (SubA2State.x D)).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u := fun u hu =>
    let h := mem_filter.mp (hSy_subY hu); mem_filter.mpr ⟨mem_erase.mpr ⟨fun hx => (SubA2State.x_not_Y D) (hx ▸ h.1), mem_univ _⟩, h.2⟩
  have hc1 := card_le_card (union_subset hnb_sub hSy_subAll)
  rw [card_union_of_disjoint hd, ← hSy_card, show (nb (EnoX D) w).card = (degNoX D) w from rfl, (SubA2State.degNoX_W012 D) hw0, ← hcovO_eq] at hc1
  have hc2 := card_le_card (union_subset (fun u hu => mem_filter.mpr ⟨(mem_inter.mp hu).2, (mem_filter.mp (hnb_sub (mem_inter.mp hu).1)).2⟩) hSy_subY)
  rw [card_union_of_disjoint (hd.mono_left inter_subset_left), ← hSy_card, ← hyO_eq] at hc2
  unfold V4Rec.cMissPos V4Rec.yMissPos; rw [if_pos (Nat.ble_eq.mpr hw012u_le1), if_pos (Nat.ble_eq.mpr hw012u_le1)]
  exact ⟨hw012u_le1, hc1, hc2⟩

private lemma uw_m2_c2_no2a_sound :
    -- UW_M2 & UW_C2 (when nm2 ≥ 1)
    (1 ≤ (nm2 D) →
      let lc := if (nm2 D) = 1 then 2 else if (nm2 D) = 2 then 3 else 1
      let rc := if (nm2 D) = 1 then 1 else if (nm2 D) = 2 then 2 else 1
      (lc * ((∑ w ∈ (Wm2 D), (V0Rec.r ((v0Of D) w))) + (sc D) 8 + (sc D) 11 + (sc D) 12 + (sc D) 13) ≤
        lc * ((sc D) 19 + (sc D) 20) + rc * ∑ o ∈ (O_cols D), (V4Rec.yMissPos ((v4Of D) o))) ∧
      (lc * ((∑ w ∈ (Wm2 D), (V0Rec.r ((v0Of D) w))) + (sc D) 8 + (sc D) 11 + (sc D) 12 + (sc D) 13) ≤
        rc * ∑ o ∈ (O_cols D), (V4Rec.cMissPos ((v4Of D) o)))) ∧
    -- UW_NO2A (when nm2 ≥ 2)
    (2 ≤ (nm2 D) → ∑ o ∈ (O_cols D), (if (V4Rec.w012u ((v4Of D) o)) = 2 then 1 else 0) = 0) := by
  have hWm2_card : (Wm2 D).card = (nm2 D) := by
    have hd1 : Disjoint (W51 D) (W6 D) := by rw [disjoint_left]; intro w a b; have := ((SubA2State.w51_props D) a).1; have := ((SubA2State.w6_props D) b).1; omega
    have hd2 : Disjoint ((W51 D) ∪ (W6 D)) (W52c1 D) := disjoint_union_left.mpr ⟨by rw [disjoint_left]; intro w a b; have := ((SubA2State.w51_props D) a).2.1; have := ((SubA2State.w52c1_props D) b).2.1; omega,
      by rw [disjoint_left]; intro w a b; have := ((SubA2State.w6_props D) a).1; have := ((SubA2State.w52c1_props D) b).1; omega⟩
    have heq : (Wm2 D) = (W51 D) ∪ (W6 D) ∪ (W52c1 D) := by ext w; simp only [Wm2, W51, W6, W52c1, mem_filter, mem_union, V0Rec.isM2, Bool.or_eq_true]; exact ⟨fun ⟨hw, h⟩ => h.elim (fun h1 => h1.elim (fun a => Or.inl (Or.inl ⟨hw, a⟩)) (fun b => Or.inl (Or.inr ⟨hw, b⟩))) (fun c => Or.inr ⟨hw, c⟩), fun h => h.elim (fun h1 => h1.elim (fun ⟨hw, a⟩ => ⟨hw, Or.inl (Or.inl a)⟩) (fun ⟨hw, b⟩ => ⟨hw, Or.inl (Or.inr b)⟩)) (fun ⟨hw, c⟩ => ⟨hw, Or.inr c⟩)⟩
    rw [heq, card_union_of_disjoint hd2, card_union_of_disjoint hd1]; rfl
  have hWm2_le3 : (nm2 D) ≤ 3 := by rw [← hWm2_card]; exact (card_filter_le _ _).trans (Nat.le_of_eq (SubA2State.card_W012 D))
  -- Helper: own O-color map `w ↦ ow` is injective on W012!
  have hown_inj : ∀ w1 ∈ (Wm2 D), ∀ w2 ∈ (Wm2 D), ∀ o1 o2,
      (({(SubA2State.x D), w1} : B), o1) ∈ (SubA2State.A D) → (({(SubA2State.x D), w2} : B), o2) ∈ (SubA2State.A D) → o1 = o2 → w1 = w2 := fun w1 hw1 w2 hw2 o1 o2 hp1 hp2 heq => by
    by_contra hne
    have hdisj := ((SubA2State.hA D).2 _ hp1 _ hp2 (fun e => hne (by
      have h1 : w1 ∈ ({(SubA2State.x D), w2} : B) := by rw [← (by injection e : ({(SubA2State.x D), w1} : B) = {(SubA2State.x D), w2})]; simp
      exact (show w1 = (SubA2State.x D) ∨ w1 = w2 by simpa using h1).resolve_left (fun hx => (SubA2State.x_not_W012 D) (hx ▸ (mem_filter.mp hw1).1))))).2 heq
    exact disjoint_left.mp hdisj (mem_insert_self (SubA2State.x D) _) (mem_insert_self (SubA2State.x D) _)
  -- Express sc8 + sc11 + sc12 + sc13 = ∑ w ∈ Wm2, (A.filter (p.2 ∈ F_cols ∧ w ∈ p.1 ∧ (p.1 ∩ Y).card = 1)).card!
  have hpy_Wm2 : (sc D) 8 + (sc D) 11 + (sc D) 12 + (sc D) 13 =
      ∑ w ∈ (Wm2 D), ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ w ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1).card := by
    have h1112 : (sc D) 11 + (sc D) 12 = ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card := by
      have hsp : ∀ p : Entry, (p.1 ∩ (Y D)).card = (p.1 ∩ (Y52 D)).card + (p.1 ∩ ((Y D) \ (Y52 D))).card := fun p => by
        rw [← card_union_of_disjoint (by rw [disjoint_left]; intro z a b; exact (mem_sdiff.mp (mem_inter.mp b).2).2 (mem_inter.mp a).2)]
        congr 1; ext z; simp only [mem_inter, mem_union, mem_sdiff]; have hsub : (Y52 D) ⊆ (Y D) := filter_subset _ _
        exact ⟨fun ⟨a, b⟩ => if h : z ∈ (Y52 D) then Or.inl ⟨a, h⟩ else Or.inr ⟨a, b, h⟩, fun h => h.elim (fun ⟨a, b⟩ => ⟨a, hsub b⟩) (fun ⟨a, b, _⟩ => ⟨a, b⟩)⟩
      have hd : Disjoint ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1)
          ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1) := by
        rw [disjoint_left]; intro p h1 h2; have h2p := pair2 ((SubA2State.hA D).1 p (mem_filter.mp h1).1).1
        have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c1 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
        have hdj : Disjoint (p.1 ∩ (W52c1 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right
        rw [card_union_of_disjoint hdj, hsp p] at hu
        have := (mem_filter.mp h1).2.2.1; have := (mem_filter.mp h1).2.2.2; have := (mem_filter.mp h2).2.2.2; omega
      change ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1).card + ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1).card = _; rw [← card_union_of_disjoint hd]; congr 1; ext p; simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨hpA, hpF, h1, h2⟩ | ⟨hpA, hpF, h1, h2⟩) <;> refine ⟨hpA, hpF, h1, ?_⟩
        · have h2p := pair2 ((SubA2State.hA D).1 p hpA).1; have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c1 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
          have hdj : Disjoint (p.1 ∩ (W52c1 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right
          rw [card_union_of_disjoint hdj] at hu; have := hsp p; omega
        · have h2p := pair2 ((SubA2State.hA D).1 p hpA).1; have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c1 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
          have hdj : Disjoint (p.1 ∩ (W52c1 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right
          rw [card_union_of_disjoint hdj] at hu; have := hsp p; omega
      · rintro ⟨hpA, hpF, h1, h2⟩; have := hsp p; by_cases h52 : (p.1 ∩ (Y52 D)).card = 1; exact Or.inl ⟨hpA, hpF, h1, h52⟩; exact Or.inr ⟨hpA, hpF, h1, by omega⟩
    have hdbl : ∀ U : B, U ⊆ (W012 D) →
        ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card =
        ∑ w ∈ U, ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ w ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1).card := fun U hU => by
      let S := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1
      calc S.card = ∑ p ∈ S, (p.1 ∩ U).card := by rw [card_eq_sum_ones]; exact sum_congr rfl fun p hp => (mem_filter.mp hp).2.2.1.symm
        _ = ∑ w ∈ U, (S.filter fun p => w ∈ p.1).card := (dbl_count_mem S U Prod.fst).symm
        _ = ∑ w ∈ U, ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ w ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1).card := sum_congr rfl fun w hw => by
            congr 1; ext p; simp only [S, mem_filter]
            refine ⟨fun ⟨⟨a, b, _, d⟩, e⟩ => ⟨a, b, e, d⟩, fun ⟨a, b, e, d⟩ => ⟨⟨a, b, by
              have h2p := pair2 ((SubA2State.hA D).1 p a).1; have hge1 : 1 ≤ (p.1 ∩ U).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨e, hw⟩⟩
              have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ U ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
              rw [card_union_of_disjoint (((SubA2State.disj_W012_Y D).mono_left hU).mono inter_subset_right inter_subset_right)] at hu; omega, d⟩, e⟩⟩
    have hd1 : Disjoint (W51 D) (W6 D) := by rw [disjoint_left]; intro w a b; have := ((SubA2State.w51_props D) a).1; have := ((SubA2State.w6_props D) b).1; omega
    have hd2 : Disjoint ((W51 D) ∪ (W6 D)) (W52c1 D) := disjoint_union_left.mpr ⟨by rw [disjoint_left]; intro w a b; have := ((SubA2State.w51_props D) a).2.1; have := ((SubA2State.w52c1_props D) b).2.1; omega,
      by rw [disjoint_left]; intro w a b; have := ((SubA2State.w6_props D) a).1; have := ((SubA2State.w52c1_props D) b).1; omega⟩
    have heq : (Wm2 D) = (W51 D) ∪ (W6 D) ∪ (W52c1 D) := by ext w; simp only [Wm2, W51, W6, W52c1, mem_filter, mem_union, V0Rec.isM2, Bool.or_eq_true]; exact ⟨fun ⟨hw, h⟩ => h.elim (fun h1 => h1.elim (fun a => Or.inl (Or.inl ⟨hw, a⟩)) (fun b => Or.inl (Or.inr ⟨hw, b⟩))) (fun c => Or.inr ⟨hw, c⟩), fun h => h.elim (fun h1 => h1.elim (fun ⟨hw, a⟩ => ⟨hw, Or.inl (Or.inl a)⟩) (fun ⟨hw, b⟩ => ⟨hw, Or.inl (Or.inr b)⟩)) (fun ⟨hw, c⟩ => ⟨hw, Or.inr c⟩)⟩
    rw [heq, sum_union hd2, sum_union hd1, ← hdbl (W51 D) (filter_subset _ _), ← hdbl (W6 D) (filter_subset _ _), ← hdbl (W52c1 D) (filter_subset _ _)]
    have hsc8 : (sc D) 8 = ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W51 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card := rfl
    have hsc13 : (sc D) 13 = ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W6 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card := rfl
    omega
  have hY_Wm2 : (∑ w ∈ (Wm2 D), (V0Rec.r ((v0Of D) w))) ≤ (sc D) 19 + (sc D) 20 + ∑ w ∈ (Wm2 D), (nb (EnoX D) w ∩ (Y D)).card := by
    have hsub : (Wm2 D) ⊆ (W012_hi D) := fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1, by
      have hm := (mem_filter.mp hw).2; unfold V0Rec.isM2 at hm; simp only [Bool.or_eq_true] at hm
      rcases hm with (a | b) | c
      · unfold V0Rec.isW51 at a; simp at a; exact a.2
      · unfold V0Rec.isW6 at b; simp at b; exact b.2
      · unfold V0Rec.isW52c1 at c; simp at c; exact c.1.2⟩
    have hnb_eq : ∀ w ∈ (W012 D), nb (EnoX D) w = nb (remaining (SubA2State.M D) (SubA2State.A D)) w := fun w hw => by
      ext v; simp only [mem_nb, EnoX, mem_filter]
      refine ⟨fun h => h.1, fun h => ⟨h, fun hx => ?_⟩⟩
      obtain ⟨o, _, ho, _⟩ := (SubA2State.w012_own_o D) hw
      rcases (show (SubA2State.x D) = w ∨ (SubA2State.x D) = v by simpa using hx) with e | e
      · exact (SubA2State.x_not_W012 D) (e ▸ hw)
      · exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨_, ho, e ▸ Finset.pair_comm (SubA2State.x D) w⟩)
    have h1 : ∑ w ∈ (Wm2 D), (V0Rec.r ((v0Of D) w)) = (∑ w ∈ (Wm2 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card) +
        (∑ w ∈ (Wm2 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card) + ∑ w ∈ (Wm2 D), (nb (EnoX D) w ∩ (Y D)).card := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun w hw => by rw [(SubA2State.w012_degNoX_split D) (mem_filter.mp hw).1, hnb_eq w (mem_filter.mp hw).1]
    have h19 : ∑ w ∈ (Wm2 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card ≤ (sc D) 19 := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    have h20 : ∑ w ∈ (Wm2 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card ≤ (sc D) 20 := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    omega
  -- Helper: given any `valW : V → Nat` and `valO : I → Nat` with `∀ w ∈ Wm2, ∀ o ∈ O_cols, o ∉ used w → valW w ≤ valO o`,
  -- prove `lc * ∑ w ∈ Wm2, valW w ≤ rc * ∑ o ∈ O_cols, valO o`!
  have hcombine : ∀ (valW : V → Nat) (valO : I → Nat),
      (∀ w ∈ (Wm2 D), ∀ o ∈ (O_cols D), o ∉ used (SubA2State.c D) (SubA2State.A D) w → valW w ≤ valO o) →
      1 ≤ (nm2 D) →
      (if (nm2 D) = 1 then 2 else if (nm2 D) = 2 then 3 else 1) * (∑ w ∈ (Wm2 D), valW w) ≤
      (if (nm2 D) = 1 then 1 else if (nm2 D) = 2 then 2 else 1) * (∑ o ∈ (O_cols D), valO o) := fun valW valO hbd hge1 => by
    interval_cases hnm : (nm2 D)
    · -- nm2 = 1: Wm2 = {w1}, misses 2 distinct colors o2, o3 in O_cols!
      simp only [↓reduceIte, one_mul]
      obtain ⟨w1, hw1⟩ := card_eq_one.mp hWm2_card
      have hw1m : w1 ∈ (Wm2 D) := by rw [hw1]; simp
      obtain ⟨o1, ho1O, _, ho1eq⟩ := (SubA2State.wm2_used_O_eq D) hw1m
      obtain ⟨o2, o3, h23, hOer⟩ := card_eq_two.mp (show ((O_cols D).erase o1).card = 2 by rw [card_erase_of_mem ho1O, (SubA2State.card_O D)])
      have ho2O : o2 ∈ (O_cols D) := (mem_erase.mp (by rw [hOer]; simp)).2
      have ho3O : o3 ∈ (O_cols D) := (mem_erase.mp (by rw [hOer]; simp)).2
      have hne2 : o2 ≠ o1 := (mem_erase.mp (by rw [hOer]; simp)).1
      have hne3 : o3 ≠ o1 := (mem_erase.mp (by rw [hOer]; simp)).1
      have hnot2 : o2 ∉ used (SubA2State.c D) (SubA2State.A D) w1 := fun h => hne2 (mem_singleton.mp (ho1eq ▸ mem_inter.mpr ⟨h, ho2O⟩))
      have hnot3 : o3 ∉ used (SubA2State.c D) (SubA2State.A D) w1 := fun h => hne3 (mem_singleton.mp (ho1eq ▸ mem_inter.mpr ⟨h, ho3O⟩))
      have hOeq : (O_cols D) = insert o1 {o2, o3} := by rw [← hOer, insert_erase ho1O]
      rw [hw1, sum_singleton, hOeq, sum_insert (by simp [hne2.symm, hne3.symm]), sum_pair h23]
      have b2 := hbd w1 hw1m o2 ho2O hnot2; have b3 := hbd w1 hw1m o3 ho3O hnot3; omega
    · -- nm2 = 2: Wm2 = {w1, w2}, O_cols = {o1, o2, o3} with w1 misses o2,o3 and w2 misses o1,o3!
      simp only [OfNat.ofNat_ne_one, ↓reduceIte]
      obtain ⟨w1, w2, hw12, hWm2_eq⟩ := card_eq_two.mp hWm2_card
      have hw1m : w1 ∈ (Wm2 D) := by rw [hWm2_eq]; simp
      have hw2m : w2 ∈ (Wm2 D) := by rw [hWm2_eq]; simp
      obtain ⟨o1, ho1O, hpo1, ho1eq⟩ := (SubA2State.wm2_used_O_eq D) hw1m
      obtain ⟨o2, ho2O, hpo2, ho2eq⟩ := (SubA2State.wm2_used_O_eq D) hw2m
      have ho12 : o1 ≠ o2 := fun h => hw12 (hown_inj w1 hw1m w2 hw2m o1 o2 hpo1 hpo2 h)
      obtain ⟨o3, ho3⟩ := card_eq_one.mp (show ((O_cols D) \ {o1, o2}).card = 1 by
        rw [card_sdiff_of_subset (by intro j hj; rcases (show j = o1 ∨ j = o2 by simpa using hj) with rfl | rfl; exact ho1O; exact ho2O), (SubA2State.card_O D), card_pair ho12])
      have ho3m : o3 ∈ (O_cols D) \ {o1, o2} := by rw [ho3]; simp
      have ho3O := (mem_sdiff.mp ho3m).1
      have hne13 : o1 ≠ o3 := fun h => (mem_sdiff.mp ho3m).2 (by simp [h])
      have hne23 : o2 ≠ o3 := fun h => (mem_sdiff.mp ho3m).2 (by simp [h])
      have hOeq : (O_cols D) = insert o1 (insert o2 {o3}) := by
        have hsub : ({o1, o2} : Finset I) ⊆ (O_cols D) := by intro j hj; rcases (show j = o1 ∨ j = o2 by simpa using hj) with rfl | rfl; exact ho1O; exact ho2O
        ext j; rw [← sdiff_union_of_subset hsub, ho3]; simp; tauto
      have h12 := hbd w1 hw1m o2 ho2O (fun h => ho12.symm (mem_singleton.mp (ho1eq ▸ mem_inter.mpr ⟨h, ho2O⟩)))
      have h13 := hbd w1 hw1m o3 ho3O (fun h => hne13.symm (mem_singleton.mp (ho1eq ▸ mem_inter.mpr ⟨h, ho3O⟩)))
      have h21 := hbd w2 hw2m o1 ho1O (fun h => ho12 (mem_singleton.mp (ho2eq ▸ mem_inter.mpr ⟨h, ho1O⟩)))
      have h23 := hbd w2 hw2m o3 ho3O (fun h => hne23.symm (mem_singleton.mp (ho2eq ▸ mem_inter.mpr ⟨h, ho3O⟩)))
      rw [hWm2_eq, sum_pair hw12, hOeq, sum_insert (by simp [ho12, hne13]), sum_insert (by simp [hne23]), sum_singleton]
      omega
    · -- nm2 = 3: Wm2 = W012 = {w0, w1, w2}, O_cols = {i0, i1, i2}!
      simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte, one_mul]
      have hWm2_eq : (Wm2 D) = (W012 D) := eq_of_subset_of_card_le (filter_subset _ _) (by rw [hWm2_card, (SubA2State.card_W012 D)])
      have hw0m : (SubA2Frame.w0 (SubA2State.F D)) ∈ (Wm2 D) := hWm2_eq ▸ by simp [W012]
      have hw1m : (SubA2Frame.w1 (SubA2State.F D)) ∈ (Wm2 D) := hWm2_eq ▸ by simp [W012]
      have hw2m : (SubA2Frame.w2 (SubA2State.F D)) ∈ (Wm2 D) := hWm2_eq ▸ by simp [W012]
      obtain ⟨o0, _, hp0, h0eq⟩ := (SubA2State.wm2_used_O_eq D) hw0m
      obtain ⟨o1, _, hp1, h1eq⟩ := (SubA2State.wm2_used_O_eq D) hw1m
      obtain ⟨o2, _, hp2, h2eq⟩ := (SubA2State.wm2_used_O_eq D) hw2m
      have he0 : o0 = (SubA2Frame.i0 (SubA2State.F D)) := by by_contra h; exact ((SubA2State.hA D).2 _ hp0 _ (SubA2Frame.hp0 (SubA2State.F D)) (fun e => h (by injection e))).1 rfl
      have he1 : o1 = (SubA2Frame.i1 (SubA2State.F D)) := by by_contra h; exact ((SubA2State.hA D).2 _ hp1 _ (SubA2Frame.hp1 (SubA2State.F D)) (fun e => h (by injection e))).1 rfl
      have he2 : o2 = (SubA2Frame.i2 (SubA2State.F D)) := by by_contra h; exact ((SubA2State.hA D).2 _ hp2 _ (SubA2Frame.hp2 (SubA2State.F D)) (fun e => h (by injection e))).1 rfl
      subst he0; subst he1; subst he2
      have b01 := hbd (SubA2Frame.w0 (SubA2State.F D)) hw0m (SubA2Frame.i1 (SubA2State.F D)) (by simp [O_cols]) (fun h => (SubA2Frame.hi01 (SubA2State.F D)).symm (mem_singleton.mp (h0eq ▸ mem_inter.mpr ⟨h, by simp [O_cols]⟩)))
      have b12 := hbd (SubA2Frame.w1 (SubA2State.F D)) hw1m (SubA2Frame.i2 (SubA2State.F D)) (by simp [O_cols]) (fun h => (SubA2Frame.hi12 (SubA2State.F D)).symm (mem_singleton.mp (h1eq ▸ mem_inter.mpr ⟨h, by simp [O_cols]⟩)))
      have b20 := hbd (SubA2Frame.w2 (SubA2State.F D)) hw2m (SubA2Frame.i0 (SubA2State.F D)) (by simp [O_cols]) (fun h => (SubA2Frame.hi02 (SubA2State.F D)) (mem_singleton.mp (h2eq ▸ mem_inter.mpr ⟨h, by simp [O_cols]⟩)))
      rw [hWm2_eq]; unfold W012 O_cols
      rw [sum_insert (by simp [(SubA2Frame.hw01 (SubA2State.F D)), (SubA2Frame.hw02 (SubA2State.F D))]), sum_pair (SubA2Frame.hw12 (SubA2State.F D)), sum_insert (by simp [(SubA2Frame.hi01 (SubA2State.F D)), (SubA2Frame.hi02 (SubA2State.F D))]), sum_pair (SubA2Frame.hi12 (SubA2State.F D))]
      omega
  refine ⟨fun hge1 => ?_, fun hge2 => ?_⟩
  · have hC := hcombine (fun w => (V0Rec.r ((v0Of D) w)) + ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ w ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1).card)
      (fun o => (V4Rec.cMissPos ((v4Of D) o))) (fun w hw o ho hnot => ((SubA2State.wm2_miss_o_bounds D) hw ho hnot).2.1) hge1
    have hY := hcombine (fun w => (nb (EnoX D) w ∩ (Y D)).card + ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ w ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1).card)
      (fun o => (V4Rec.yMissPos ((v4Of D) o))) (fun w hw o ho hnot => ((SubA2State.wm2_miss_o_bounds D) hw ho hnot).2.2) hge1
    rw [sum_add_distrib, ← hpy_Wm2, ← add_assoc, ← add_assoc, ← add_assoc] at hC hY
    refine ⟨?_, hC⟩
    have hlc : 1 ≤ (if (nm2 D) = 1 then 2 else if (nm2 D) = 2 then 3 else 1) := by split_ifs <;> omega
    have hm := Nat.mul_le_mul_left (if (nm2 D) = 1 then 2 else if (nm2 D) = 2 then 3 else 1) hY_Wm2
    nlinarith
  · -- UW_NO2A: every o ∈ O_cols is missed by at least one w ∈ Wm2, so w012u ≤ 1!
    refine sum_eq_zero fun o ho => ?_
    obtain ⟨w1, hw1, w2, hw2, hne⟩ := one_lt_card.mp (by omega : 1 < (Wm2 D).card)
    obtain ⟨o1, _, hp1, h1eq⟩ := (SubA2State.wm2_used_O_eq D) hw1
    obtain ⟨o2, _, hp2, h2eq⟩ := (SubA2State.wm2_used_O_eq D) hw2
    have ho12 : o1 ≠ o2 := fun h => hne (hown_inj w1 hw1 w2 hw2 o1 o2 hp1 hp2 h)
    have hle1 : (V4Rec.w012u ((v4Of D) o)) ≤ 1 := by
      by_cases h : o = o1
      · have hnot : o ∉ used (SubA2State.c D) (SubA2State.A D) w2 := fun hm => ho12 (h.symm.trans (mem_singleton.mp (h2eq ▸ mem_inter.mpr ⟨hm, ho⟩)))
        exact ((SubA2State.wm2_miss_o_bounds D) hw2 ho hnot).1
      · have hnot : o ∉ used (SubA2State.c D) (SubA2State.A D) w1 := fun hm => h (mem_singleton.mp (h1eq ▸ mem_inter.mpr ⟨hm, ho⟩))
        exact ((SubA2State.wm2_miss_o_bounds D) hw1 ho hnot).1
    rw [if_neg (by omega)]

/- ### 5. Y-level inequalities (`UY_S2`, `UY_P55`, `UY_PY0`, `UY_PY1`, `UY_P66`) -/

private lemma uy_sound :
    ((sc D) 14 + (sc D) 4 + (sc D) 9 + (sc D) 11 ≤ ((nw52c0 D) + (n52c0 D)) * ((nw52c1 D) + (n52c1 D))) ∧
    ((sc D) 4 ≤ (n52c0 D) * (n52c1 D)) ∧
    ((sc D) 9 ≤ (nw52c0 D) * (n52c1 D)) ∧
    ((sc D) 11 ≤ (nw52c1 D) * (n52c0 D)) ∧
    ((sc D) 5 ≤ c2n (n6 D)) := by
  -- Helper: any family of distinct 2-element sets each having 1 element in U0 and 1 element in U1 (Disjoint U0 U1) has card ≤ U0.card * U1.card!
  have hbip_pairs : ∀ (P : Finset B) (U0 U1 : B), Disjoint U0 U1 →
      (∀ e ∈ P, e.card = 2 ∧ (e ∩ U0).card = 1 ∧ (e ∩ U1).card = 1) → P.card ≤ U0.card * U1.card := by
    intro P U0 U1 hd hP
    rw [← card_product]
    refine card_le_card_of_injOn (fun e => if h : (e ∩ U0).Nonempty ∧ (e ∩ U1).Nonempty then (Classical.choose h.1, Classical.choose h.2) else ((SubA2State.x D), (SubA2State.x D))) ?_ ?_
    · intro e he; have hp := hP e he; have hn : (e ∩ U0).Nonempty ∧ (e ∩ U1).Nonempty := ⟨card_pos.mp (by omega), card_pos.mp (by omega)⟩
      dsimp only; rw [dif_pos hn]; exact mem_product.mpr ⟨(mem_inter.mp (Classical.choose_spec hn.1)).2, (mem_inter.mp (Classical.choose_spec hn.2)).2⟩
    · intro e1 h1 e2 h2 heq
      have hmk : ∀ e ∈ P, ∃ hn : (e ∩ U0).Nonempty ∧ (e ∩ U1).Nonempty, e = {Classical.choose hn.1, Classical.choose hn.2} := fun e he => by
        have hp := hP e he; have hn : (e ∩ U0).Nonempty ∧ (e ∩ U1).Nonempty := ⟨card_pos.mp (by omega), card_pos.mp (by omega)⟩
        have hne : Classical.choose hn.1 ≠ Classical.choose hn.2 := fun h =>
          disjoint_left.mp hd (mem_inter.mp (Classical.choose_spec hn.1)).2 (h ▸ (mem_inter.mp (Classical.choose_spec hn.2)).2)
        exact ⟨hn, (eq_of_subset_of_card_le (by intro z hz; rcases (show z = Classical.choose hn.1 ∨ z = Classical.choose hn.2 by simpa using hz) with rfl | rfl; exact (mem_inter.mp (Classical.choose_spec hn.1)).1; exact (mem_inter.mp (Classical.choose_spec hn.2)).1) (by rw [card_pair hne, hp.1])).symm⟩
      obtain ⟨hn1, he1⟩ := hmk e1 h1; obtain ⟨hn2, he2⟩ := hmk e2 h2
      dsimp only at heq; rw [dif_pos hn1, dif_pos hn2] at heq; injection heq with a b; rw [he1, he2, a, b]
  have hd_W0Y0 : Disjoint (W52c0 D) (Y52c0 D) := (SubA2State.disj_W012_Y D).mono (filter_subset _ _) (filter_subset _ _)
  have hd_W1Y1 : Disjoint (W52c1 D) (Y52c1 D) := (SubA2State.disj_W012_Y D).mono (filter_subset _ _) (filter_subset _ _)
  have hd_S01 : Disjoint ((W52c0 D) ∪ (Y52c0 D)) ((W52c1 D) ∪ (Y52c1 D)) := by
    rw [disjoint_left]; intro v h1 h2
    have h0 : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) v := by
      rcases mem_union.mp h1 with a | b
      · have := ((SubA2State.w52c0_props D) a).2.2; unfold v0Of at this; by_contra c; simp [c] at this
      · have := (mem_filter.mp b).2; unfold V2Rec.isY52c0 at this; simp only [Bool.and_eq_true, beq_iff_eq] at this
        have := this.2; unfold v2Of at this; by_contra c; simp [c] at this
    have h1' : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v := by
      rcases mem_union.mp h2 with a | b
      · have := ((SubA2State.w52c1_props D) a).2.2; unfold v0Of at this; by_contra c; simp [c] at this
      · have := (mem_filter.mp b).2; unfold V2Rec.isY52c1 at this; simp only [Bool.and_eq_true, beq_iff_eq] at this
        have := this.2; unfold v2Of at this; by_contra c; simp [c] at this
    exact h0 h1'
  -- Helper: any pair {u, v} ⊆ S2 = W52 ∪ Y52 with used u ∪ used v = univ has one vertex in S0 and one in S1!
  have hS2_bip : ∀ {e : B}, e.card = 2 → e ⊆ (W52 D) ∪ (Y52 D) →
      (∀ u v, e = {u, v} → used (SubA2State.c D) (SubA2State.A D) u ∪ used (SubA2State.c D) (SubA2State.A D) v = univ) →
      (e ∩ ((W52c0 D) ∪ (Y52c0 D))).card = 1 ∧ (e ∩ ((W52c1 D) ∪ (Y52c1 D))).card = 1 := fun {e} he2 heS2 hcov => by
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
    have hcov' := hcov u v rfl
    have hmem : ∀ z ∈ ({u, v} : B), z ∈ (W52c0 D) ∪ (Y52c0 D) ∨ z ∈ (W52c1 D) ∪ (Y52c1 D) := fun z hz => by
      rcases mem_union.mp (heS2 hz) with hW | hY
      · have hw := (mem_filter.mp hW).1; have h52 := (mem_filter.mp hW).2
        unfold V0Rec.isW52 at h52; rcases Bool.or_eq_true _ _ |>.mp h52 with a | b
        · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨hw, a⟩))
        · exact Or.inr (mem_union_left _ (mem_filter.mpr ⟨hw, b⟩))
      · have hy := (mem_filter.mp hY).1; have h52 := (mem_filter.mp hY).2
        by_cases hc : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) z
        · exact Or.inr (mem_union_right _ (mem_filter.mpr ⟨hy, by unfold V2Rec.isY52c1; simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨h52, by unfold v2Of; simp [hc]⟩⟩))
        · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨hy, by unfold V2Rec.isY52c0; simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨h52, by unfold v2Of; simp [hc]⟩⟩))
    have huO2 : ∀ z ∈ (W52 D) ∪ (Y52 D), uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) z = 2 := fun z hz => by
      rcases mem_union.mp hz with hW | hY
      · rw [(SubA2State.uO_W012 D) (mem_filter.mp hW).1]; have h := (mem_filter.mp hW).2
        unfold V0Rec.isW52 at h; rcases Bool.or_eq_true _ _ |>.mp h with a | b
        · exact ((SubA2State.w52c0_props D) (mem_filter.mpr ⟨(mem_filter.mp hW).1, a⟩)).2.1
        · exact ((SubA2State.w52c1_props D) (mem_filter.mpr ⟨(mem_filter.mp hW).1, b⟩)).2.1
      · rw [(SubA2State.uO_Y D) (mem_filter.mp hY).1]; have h := (mem_filter.mp hY).2
        unfold V2Rec.isY52 at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2
    have hnot_both0 : ¬((SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) u ∧ (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) v) := fun ⟨a, b⟩ =>
      (mem_union.mp (hcov'.symm ▸ mem_univ (SubA2State.c0 D))).elim a b
    have hnot_both1 : ¬((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) u ∧ (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v) := fun ⟨hu1, hv1⟩ => by
      have hOcov : (univ : Finset I) \ (F_cols D) = (used (SubA2State.c D) (SubA2State.A D) u \ (F_cols D)) ∪ (used (SubA2State.c D) (SubA2State.A D) v \ (F_cols D)) := by
        ext j; simp only [mem_sdiff, mem_union, mem_univ, true_and]
        exact ⟨fun hF => (mem_union.mp (hcov'.symm ▸ mem_univ j)).elim (fun h => Or.inl ⟨h, hF⟩) (fun h => Or.inr ⟨h, hF⟩), fun h => h.elim (fun x => x.2) (fun x => x.2)⟩
      have hcard4 : ((univ : Finset I) \ (F_cols D)).card = 4 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, (SubA2State.card_F D)]
      have hcu := card_union_add_card_inter (used (SubA2State.c D) (SubA2State.A D) u \ (F_cols D)) (used (SubA2State.c D) (SubA2State.A D) v \ (F_cols D))
      rw [← hOcov, hcard4] at hcu
      have h1i : 1 ≤ ((used (SubA2State.c D) (SubA2State.A D) u \ (F_cols D)) ∩ (used (SubA2State.c D) (SubA2State.A D) v \ (F_cols D))).card :=
        card_pos.mpr ⟨(SubA2State.c0 D), mem_inter.mpr ⟨mem_sdiff.mpr ⟨hu1, (SubA2State.c0_not_F D)⟩, mem_sdiff.mpr ⟨hv1, (SubA2State.c0_not_F D)⟩⟩⟩
      have hu2 := huO2 u (heS2 (by simp)); have hv2 := huO2 v (heS2 (by simp)); unfold uOOf at hu2 hv2; omega
    have h01 : (u ∈ (W52c0 D) ∪ (Y52c0 D) ∧ v ∈ (W52c1 D) ∪ (Y52c1 D)) ∨ (v ∈ (W52c0 D) ∪ (Y52c0 D) ∧ u ∈ (W52c1 D) ∪ (Y52c1 D)) := by
      have hc0_iff : ∀ z ∈ (W52 D) ∪ (Y52 D), (z ∈ (W52c0 D) ∪ (Y52c0 D) ↔ (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) z) ∧ (z ∈ (W52c1 D) ∪ (Y52c1 D) ↔ (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) z) := fun z hz => by
        constructor
        · constructor
          · intro h; rcases mem_union.mp h with a | b
            · have := ((SubA2State.w52c0_props D) a).2.2; unfold v0Of at this; by_contra c; simp [c] at this
            · have := (mem_filter.mp b).2; unfold V2Rec.isY52c0 at this; simp only [Bool.and_eq_true, beq_iff_eq] at this
              have := this.2; unfold v2Of at this; by_contra c; simp [c] at this
          · intro h
            rcases mem_union.mp hz with hW | hY
            · have hw := (mem_filter.mp hW).1; have h52 := (mem_filter.mp hW).2
              unfold V0Rec.isW52 at h52; rcases Bool.or_eq_true _ _ |>.mp h52 with a | b
              · exact mem_union_left _ (mem_filter.mpr ⟨hw, a⟩)
              · exfalso; have := ((SubA2State.w52c1_props D) (mem_filter.mpr ⟨hw, b⟩)).2.2; unfold v0Of at this; simp [h] at this
            · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hY).1, by unfold V2Rec.isY52c0; simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨(mem_filter.mp hY).2, by unfold v2Of; simp [h]⟩⟩)
        · constructor
          · intro h; rcases mem_union.mp h with a | b
            · have := ((SubA2State.w52c1_props D) a).2.2; unfold v0Of at this; by_contra c; simp [c] at this
            · have := (mem_filter.mp b).2; unfold V2Rec.isY52c1 at this; simp only [Bool.and_eq_true, beq_iff_eq] at this
              have := this.2; unfold v2Of at this; by_contra c; simp [c] at this
          · intro h; rcases mem_union.mp hz with hW | hY
            · have hw := (mem_filter.mp hW).1; have h52 := (mem_filter.mp hW).2
              unfold V0Rec.isW52 at h52; rcases Bool.or_eq_true _ _ |>.mp h52 with a | b
              · exfalso; have := ((SubA2State.w52c0_props D) (mem_filter.mpr ⟨hw, a⟩)).2.2; unfold v0Of at this; simp [h] at this
              · exact mem_union_left _ (mem_filter.mpr ⟨hw, b⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hY).1, by unfold V2Rec.isY52c1; simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨(mem_filter.mp hY).2, by unfold v2Of; simp [h]⟩⟩)
      have hu := hc0_iff u (heS2 (by simp)); have hv := hc0_iff v (heS2 (by simp))
      by_cases huc : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) u
      · right; exact ⟨hv.1.mpr (fun hvc => hnot_both1 ⟨huc, hvc⟩), hu.2.mpr huc⟩
      · left; exact ⟨hu.1.mpr huc, hv.2.mpr (by by_contra hvc; exact hnot_both0 ⟨huc, hvc⟩)⟩
    rcases h01 with ⟨hu0, hv1⟩ | ⟨hv0, hu1⟩
    · have h0 : ({u, v} : B) ∩ ((W52c0 D) ∪ (Y52c0 D)) = {u} := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨a, b⟩ => a.elim id (fun h => (disjoint_left.mp hd_S01 b (h ▸ hv1)).elim), fun h => ⟨Or.inl h, h ▸ hu0⟩⟩
      have h1 : ({u, v} : B) ∩ ((W52c1 D) ∪ (Y52c1 D)) = {v} := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨a, b⟩ => a.elim (fun h => (disjoint_left.mp hd_S01 (h ▸ hu0) b).elim) id, fun h => ⟨Or.inr h, h ▸ hv1⟩⟩
      rw [h0, h1, card_singleton, card_singleton]; exact ⟨rfl, rfl⟩
    · have h0 : ({u, v} : B) ∩ ((W52c0 D) ∪ (Y52c0 D)) = {v} := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨a, b⟩ => a.elim (fun h => (disjoint_left.mp hd_S01 b (h ▸ hu1)).elim) id, fun h => ⟨Or.inr h, h ▸ hv0⟩⟩
      have h1 : ({u, v} : B) ∩ ((W52c1 D) ∪ (Y52c1 D)) = {u} := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨a, b⟩ => a.elim id (fun h => (disjoint_left.mp hd_S01 (h ▸ hv0) b).elim), fun h => ⟨Or.inl h, h ▸ hu1⟩⟩
      rw [h0, h1, card_singleton, card_singleton]; exact ⟨rfl, rfl⟩
  let S4 := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (Y D)).card = 2
  let S9 := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c0 D)).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1
  let S11 := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1
  have hinjA : ∀ T : Finset Entry, T ⊆ (SubA2State.A D) → (T.image Prod.fst).card = T.card := fun T hT =>
    card_image_of_injOn fun p1 h1 p2 h2 heq => by by_contra hne; exact ((SubA2State.hA D).2 p1 (hT h1) p2 (hT h2) hne).1 heq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- UY_S2
    let E14 := (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ ((W52 D) ∪ (Y52 D))).card = 2
    let P_A := (S4 ∪ S9 ∪ S11).image Prod.fst
    have hd_EA : Disjoint E14 P_A := by
      rw [disjoint_left]; intro e a b; obtain ⟨p, hp, rfl⟩ := mem_image.mp b
      have hpA : p ∈ (SubA2State.A D) := by rcases mem_union.mp hp with h | h; rcases mem_union.mp h with h | h <;> exact (mem_filter.mp h).1; exact (mem_filter.mp h).1
      exact (mem_sdiff.mp (mem_filter.mp a).1).2 (mem_image.mpr ⟨p, hpA, rfl⟩)
    have hd49 : Disjoint S4 S9 := by
      rw [disjoint_left]; intro p a b; have h2p := pair2 ((SubA2State.hA D).1 p (mem_filter.mp a).1).1
      have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c0 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
      have hdj : Disjoint (p.1 ∩ (W52c0 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right
      rw [card_union_of_disjoint hdj] at hu
      have := (mem_filter.mp a).2.2; have := (mem_filter.mp b).2.2.1; omega
    have hd411 : Disjoint S4 S11 := by
      rw [disjoint_left]; intro p a b; have h2p := pair2 ((SubA2State.hA D).1 p (mem_filter.mp a).1).1
      have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c1 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
      have hdj : Disjoint (p.1 ∩ (W52c1 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right
      rw [card_union_of_disjoint hdj] at hu
      have := (mem_filter.mp a).2.2; have := (mem_filter.mp b).2.2.1; omega
    have hd911 : Disjoint S9 S11 := by
      rw [disjoint_left]; intro p a b; have h2p := pair2 ((SubA2State.hA D).1 p (mem_filter.mp a).1).1
      have hdW : Disjoint (W52c0 D) (W52c1 D) := by rw [disjoint_left]; intro w x y; have := ((SubA2State.w52c0_props D) x).2.2; have := ((SubA2State.w52c1_props D) y).2.2; omega
      have hu := card_le_card (union_subset (union_subset (inter_subset_left : p.1 ∩ (W52c0 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (W52c1 D) ⊆ p.1)) (inter_subset_left : p.1 ∩ (Y52 D) ⊆ p.1))
      have hd12 : Disjoint (p.1 ∩ (W52c0 D)) (p.1 ∩ (W52c1 D)) := hdW.mono inter_subset_right inter_subset_right
      have hd12Y : Disjoint ((p.1 ∩ (W52c0 D)) ∪ (p.1 ∩ (W52c1 D))) (p.1 ∩ (Y52 D)) :=
        disjoint_union_left.mpr ⟨((SubA2State.disj_W012_Y D).mono (filter_subset _ _) (filter_subset _ _)).mono inter_subset_right inter_subset_right,
          ((SubA2State.disj_W012_Y D).mono (filter_subset _ _) (filter_subset _ _)).mono inter_subset_right inter_subset_right⟩
      rw [card_union_of_disjoint hd12Y, card_union_of_disjoint hd12] at hu
      have := (mem_filter.mp a).2.2.1; have := (mem_filter.mp b).2.2.1; have := (mem_filter.mp a).2.2.2; omega
    have hPA_card : P_A.card = (sc D) 4 + (sc D) 9 + (sc D) 11 := by
      rw [hinjA _ (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)),
          card_union_of_disjoint (disjoint_union_left.mpr ⟨hd411, hd911⟩), card_union_of_disjoint hd49]; rfl
    have hcard_all : (E14 ∪ P_A).card = (sc D) 14 + (sc D) 4 + (sc D) 9 + (sc D) 11 := by
      rw [card_union_of_disjoint hd_EA, hPA_card]; change (sc D) 14 + ((sc D) 4 + (sc D) 9 + (sc D) 11) = _; omega
    rw [← hcard_all, show ((nw52c0 D) + (n52c0 D)) * ((nw52c1 D) + (n52c1 D)) = ((W52c0 D) ∪ (Y52c0 D)).card * ((W52c1 D) ∪ (Y52c1 D)).card from by
      rw [card_union_of_disjoint hd_W0Y0, card_union_of_disjoint hd_W1Y1]; rfl]
    refine hbip_pairs (E14 ∪ P_A) ((W52c0 D) ∪ (Y52c0 D)) ((W52c1 D) ∪ (Y52c1 D)) hd_S01 fun e he => ?_
    rcases mem_union.mp he with h14 | hA
    · obtain ⟨heR, he2⟩ := mem_filter.mp h14; have h2 := pair2 (mem_sdiff.mp heR).1
      have hsub : e ⊆ (W52 D) ∪ (Y52 D) := subset_of_card_inter_eq (by rw [he2, h2])
      exact ⟨h2, hS2_bip h2 hsub (fun u v huv => (SubA2State.edge_cov_univ D) (huv ▸ heR))⟩
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hA
      rcases mem_union.mp hp with h49 | h11
      · rcases mem_union.mp h49 with h4 | h9
        · obtain ⟨hpA, hpF, hY2⟩ := mem_filter.mp h4; have h2 := pair2 ((SubA2State.hA D).1 p hpA).1
          have hpY : p.1 ⊆ (Y D) := subset_of_card_inter_eq (by rw [hY2, h2])
          obtain ⟨y1, y2, _, hpeq⟩ := card_eq_two.mp h2
          have hpr := (SubA2State.yy_f_pair_props D) hpA hpF hpeq (hpY (hpeq ▸ by simp)) (hpY (hpeq ▸ by simp))
          have hsub : p.1 ⊆ (W52 D) ∪ (Y52 D) := fun z hz => by
            rw [hpeq] at hz; rcases (show z = y1 ∨ z = y2 by simpa using hz) with rfl | rfl
            · exact mem_union_right _ (mem_filter.mpr ⟨hpY (hpeq ▸ by simp), by unfold V2Rec.isY52 v2Of; simp [hpr.1, hpr.2.2.1, hpr.2.2.2.2.1]⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨hpY (hpeq ▸ by simp), by unfold V2Rec.isY52 v2Of; simp [hpr.2.1, hpr.2.2.2.1, hpr.2.2.2.2.2.1]⟩)
          exact ⟨h2, hS2_bip h2 hsub (fun u v huv => (SubA2State.f_pair_cov_univ D) hpA hpF huv (hpY (huv ▸ by simp)))⟩
        · obtain ⟨hpA, hpF, hw1, hy1⟩ := mem_filter.mp h9; have h2 := pair2 ((SubA2State.hA D).1 p hpA).1
          obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (p.1 ∩ (W52c0 D)).card)
          obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (p.1 ∩ (Y52 D)).card)
          have hne : w ≠ y := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) (filter_subset _ _ (mem_inter.mp hw).2) (filter_subset _ _ (e ▸ (mem_inter.mp hy).2))
          have hpeq : p.1 = {w, y} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = y by simpa using hz) with rfl | rfl; exact (mem_inter.mp hw).1; exact (mem_inter.mp hy).1)
            (by rw [card_pair hne, h2])).symm
          have hsub : p.1 ⊆ (W52 D) ∪ (Y52 D) := fun z hz => by
            rw [hpeq] at hz; rcases (show z = w ∨ z = y by simpa using hz) with rfl | rfl
            · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp hw).2).1, by unfold V0Rec.isW52; simp [(mem_filter.mp (mem_inter.mp hw).2).2]⟩)
            · exact mem_union_right _ (mem_inter.mp hy).2
          exact ⟨h2, hS2_bip h2 hsub (fun u v huv => by
            have hu_or : u ∈ (Y D) ∨ v ∈ (Y D) := by
              have : y ∈ ({u, v} : B) := huv ▸ hpeq ▸ by simp
              rcases (show y = u ∨ y = v by simpa using this) with rfl | rfl; exact Or.inl (filter_subset _ _ (mem_inter.mp hy).2); exact Or.inr (filter_subset _ _ (mem_inter.mp hy).2)
            rcases hu_or with huY | hvY
            · rw [union_comm]; exact (SubA2State.f_pair_cov_univ D) hpA hpF (huv.trans (Finset.pair_comm u v)) huY
            · exact (SubA2State.f_pair_cov_univ D) hpA hpF huv hvY)⟩
      · obtain ⟨hpA, hpF, hw1, hy1⟩ := mem_filter.mp h11; have h2 := pair2 ((SubA2State.hA D).1 p hpA).1
        obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (p.1 ∩ (W52c1 D)).card)
        obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (p.1 ∩ (Y52 D)).card)
        have hne : w ≠ y := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) (filter_subset _ _ (mem_inter.mp hw).2) (filter_subset _ _ (e ▸ (mem_inter.mp hy).2))
        have hpeq : p.1 = {w, y} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = y by simpa using hz) with rfl | rfl; exact (mem_inter.mp hw).1; exact (mem_inter.mp hy).1)
          (by rw [card_pair hne, h2])).symm
        have hsub : p.1 ⊆ (W52 D) ∪ (Y52 D) := fun z hz => by
          rw [hpeq] at hz; rcases (show z = w ∨ z = y by simpa using hz) with rfl | rfl
          · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp hw).2).1, by unfold V0Rec.isW52; simp [(mem_filter.mp (mem_inter.mp hw).2).2]⟩)
          · exact mem_union_right _ (mem_inter.mp hy).2
        exact ⟨h2, hS2_bip h2 hsub (fun u v huv => by
          have hu_or : u ∈ (Y D) ∨ v ∈ (Y D) := by
            have : y ∈ ({u, v} : B) := huv ▸ hpeq ▸ by simp
            rcases (show y = u ∨ y = v by simpa using this) with rfl | rfl; exact Or.inl (filter_subset _ _ (mem_inter.mp hy).2); exact Or.inr (filter_subset _ _ (mem_inter.mp hy).2)
          rcases hu_or with huY | hvY
          · rw [union_comm]; exact (SubA2State.f_pair_cov_univ D) hpA hpF (huv.trans (Finset.pair_comm u v)) huY
          · exact (SubA2State.f_pair_cov_univ D) hpA hpF huv hvY)⟩
  · -- UY_P55: sc 4 ≤ n52c0 * n52c1
    change S4.card ≤ (Y52c0 D).card * (Y52c1 D).card
    rw [← hinjA S4 (filter_subset _ _)]
    refine hbip_pairs (S4.image Prod.fst) (Y52c0 D) (Y52c1 D) (hd_S01.mono subset_union_right subset_union_right) fun e he => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he; obtain ⟨hpA, hpF, hY2⟩ := mem_filter.mp hp
    have h2 := pair2 ((SubA2State.hA D).1 p hpA).1
    have hpY : p.1 ⊆ (Y D) := subset_of_card_inter_eq (by rw [hY2, h2])
    obtain ⟨y1, y2, _, hpeq⟩ := card_eq_two.mp h2
    have hpr := (SubA2State.yy_f_pair_props D) hpA hpF hpeq (hpY (hpeq ▸ by simp)) (hpY (hpeq ▸ by simp))
    have hsub : p.1 ⊆ (W52 D) ∪ (Y52 D) := fun z hz => by
      rw [hpeq] at hz; rcases (show z = y1 ∨ z = y2 by simpa using hz) with rfl | rfl
      · exact mem_union_right _ (mem_filter.mpr ⟨hpY (hpeq ▸ by simp), by unfold V2Rec.isY52 v2Of; simp [hpr.1, hpr.2.2.1, hpr.2.2.2.2.1]⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hpY (hpeq ▸ by simp), by unfold V2Rec.isY52 v2Of; simp [hpr.2.1, hpr.2.2.2.1, hpr.2.2.2.2.2.1]⟩)
    have hb := hS2_bip h2 hsub (fun u v huv => (SubA2State.f_pair_cov_univ D) hpA hpF huv (hpY (huv ▸ by simp)))
    have h0 : p.1 ∩ ((W52c0 D) ∪ (Y52c0 D)) = p.1 ∩ (Y52c0 D) := by
      ext z; simp only [mem_inter, mem_union]; exact ⟨fun ⟨a, b⟩ => ⟨a, b.resolve_left (fun h => disjoint_left.mp (SubA2State.disj_W012_Y D) (filter_subset _ _ h) (hpY a))⟩, fun ⟨a, b⟩ => ⟨a, Or.inr b⟩⟩
    have h1 : p.1 ∩ ((W52c1 D) ∪ (Y52c1 D)) = p.1 ∩ (Y52c1 D) := by
      ext z; simp only [mem_inter, mem_union]; exact ⟨fun ⟨a, b⟩ => ⟨a, b.resolve_left (fun h => disjoint_left.mp (SubA2State.disj_W012_Y D) (filter_subset _ _ h) (hpY a))⟩, fun ⟨a, b⟩ => ⟨a, Or.inr b⟩⟩
    rw [← h0, ← h1]; exact ⟨h2, hb⟩
  · -- UY_PY0: sc 9 ≤ nw52c0 * n52c1
    change S9.card ≤ (W52c0 D).card * (Y52c1 D).card
    rw [← hinjA S9 (filter_subset _ _)]
    refine hbip_pairs (S9.image Prod.fst) (W52c0 D) (Y52c1 D) (hd_S01.mono subset_union_left subset_union_right) fun e he => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he; obtain ⟨hpA, hpF, hw1, hy1⟩ := mem_filter.mp hp
    have h2 := pair2 ((SubA2State.hA D).1 p hpA).1
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (p.1 ∩ (W52c0 D)).card)
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (p.1 ∩ (Y52 D)).card)
    have hne : w ≠ y := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) (filter_subset _ _ (mem_inter.mp hw).2) (filter_subset _ _ (e ▸ (mem_inter.mp hy).2))
    have hpeq : p.1 = {w, y} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = y by simpa using hz) with rfl | rfl; exact (mem_inter.mp hw).1; exact (mem_inter.mp hy).1)
      (by rw [card_pair hne, h2])).symm
    have hcompat := (SubA2State.f_pair_WY_compat D) hpA hpF (filter_subset _ _ (mem_inter.mp hw).2) (filter_subset _ _ (mem_inter.mp hy).2) (mem_inter.mp hw).1 (mem_inter.mp hy).1
    have hwc0 := ((SubA2State.w52c0_props D) (mem_inter.mp hw).2).2.2
    have hyc1 : (V2Rec.uc0 ((v2Of D) y)) = 1 := by rcases hcompat.2.1 with h | h; omega; exact h
    have hy521 : y ∈ (Y52c1 D) := mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp hy).2).1, by unfold V2Rec.isY52c1; simp [(mem_filter.mp (mem_inter.mp hy).2).2, hyc1]⟩
    have h1 : p.1 ∩ (Y52c1 D) = {y} := by
      rw [hpeq]; ext z; simp only [mem_inter, mem_insert, mem_singleton]
      exact ⟨fun ⟨a, b⟩ => a.elim (fun h => (disjoint_left.mp (SubA2State.disj_W012_Y D) (filter_subset _ _ (h ▸ (mem_inter.mp hw).2)) (filter_subset _ _ b)).elim) id, fun h => ⟨Or.inr h, h ▸ hy521⟩⟩
    exact ⟨h2, hw1, by rw [h1, card_singleton]⟩
  · -- UY_PY1: sc 11 ≤ nw52c1 * n52c0
    change S11.card ≤ (W52c1 D).card * (Y52c0 D).card
    rw [← hinjA S11 (filter_subset _ _)]
    refine hbip_pairs (S11.image Prod.fst) (W52c1 D) (Y52c0 D) (hd_S01.symm.mono subset_union_left subset_union_right) fun e he => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he; obtain ⟨hpA, hpF, hw1, hy1⟩ := mem_filter.mp hp
    have h2 := pair2 ((SubA2State.hA D).1 p hpA).1
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (p.1 ∩ (W52c1 D)).card)
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (p.1 ∩ (Y52 D)).card)
    have hne : w ≠ y := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) (filter_subset _ _ (mem_inter.mp hw).2) (filter_subset _ _ (e ▸ (mem_inter.mp hy).2))
    have hpeq : p.1 = {w, y} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = y by simpa using hz) with rfl | rfl; exact (mem_inter.mp hw).1; exact (mem_inter.mp hy).1)
      (by rw [card_pair hne, h2])).symm
    have hcompat := (SubA2State.f_pair_WY_compat D) hpA hpF (filter_subset _ _ (mem_inter.mp hw).2) (filter_subset _ _ (mem_inter.mp hy).2) (mem_inter.mp hw).1 (mem_inter.mp hy).1
    have hw1p := (SubA2State.w52c1_props D) (mem_inter.mp hw).2
    have hyu2 : (V2Rec.uO ((v2Of D) y)) = 2 := by have := (mem_filter.mp (mem_inter.mp hy).2).2; unfold V2Rec.isY52 at this; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.2
    have hyc0 : (V2Rec.uc0 ((v2Of D) y)) = 0 := by by_contra h; have h1 : (V2Rec.uc0 ((v2Of D) y)) = 1 := (by unfold v2Of at h ⊢; dsimp only at h ⊢; split_ifs at h ⊢ <;> omega); have := hcompat.2.2 hw1p.2.2 h1; omega
    have hy520 : y ∈ (Y52c0 D) := mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp hy).2).1, by unfold V2Rec.isY52c0; simp [(mem_filter.mp (mem_inter.mp hy).2).2, hyc0]⟩
    have h1 : p.1 ∩ (Y52c0 D) = {y} := by
      rw [hpeq]; ext z; simp only [mem_inter, mem_insert, mem_singleton]
      exact ⟨fun ⟨a, b⟩ => a.elim (fun h => (disjoint_left.mp (SubA2State.disj_W012_Y D) (filter_subset _ _ (h ▸ (mem_inter.mp hw).2)) (filter_subset _ _ b)).elim) id, fun h => ⟨Or.inr h, h ▸ hy520⟩⟩
    exact ⟨h2, hw1, by rw [h1, card_singleton]⟩
  · -- UY_P66: sc 5 = 0 ≤ c2n n6
    exact Nat.zero_le _

end SubA2State

end SubA2Setup

/- === SubA2SoundBr === -/

/- Soundness of all branch-level equalities and inequalities (`n1`, `n2`, `n3`)
    for SubA2 c0=1, plus `ctxValid` witnesses. -/



namespace SubA2Setup

open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 SubA2Farkas

namespace SubA2State

variable (D : SubA2State)

/- ### 1. Master branch helpers: `o_miss_stats` and `fb2_of_r2_eq_2` -/

/-- Exact vertex-incidence formulas for an `O`-color `o ∈ O_cols`. -/
private lemma o_counts_eq {o : I} (ho : o ∈ (O_cols D)) :
    (V4Rec.w012u ((v4Of D) o)) + 1 = ((W012 D).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u).card ∧
    (V4Rec.w34u ((v4Of D) o)) = ((W34 D).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u).card ∧
    (V4Rec.yO ((v4Of D) o)) = ((Y D).filter fun y => o ∈ used (SubA2State.c D) (SubA2State.A D) y).card ∧
    (V4Rec.covO ((v4Of D) o)) = (((univ : Finset V).erase (SubA2State.x D)).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u).card ∧
    1 ≤ (V4Rec.w34u ((v4Of D) o)) ∧ (V4Rec.w34u ((v4Of D) o)) ≤ 2 ∧ (V4Rec.yO ((v4Of D) o)) ≤ 6 := by
  obtain ⟨wo, hwoW, hnot_wo, hfilt_wo⟩ := (SubA2State.filter_Ao_eq D) ho
  have hpo : (({(SubA2State.x D), wo} : B), o) ∈ (SubA2State.A D) := (mem_filter.mp (by rw [hfilt_wo]; simp)).1
  have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) o) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
  have hs := ((SubA2State.v4Of_spec D) ho).2
  have hw012u : (V4Rec.w012u ((v4Of D) o)) + 1 = ((W012 D).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u).card := by
    have hcov := suba2_color_used_card (SubA2State.hc D) (SubA2State.hA D) o (W012 D)
    have hxw1 : (({(SubA2State.x D), wo} : B) ∩ (W012 D)).card = 1 := by
      have : ({(SubA2State.x D), wo} : B) ∩ (W012 D) = {wo} := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨a, b⟩ => a.elim (fun h => ((SubA2State.x_not_W012 D) (h ▸ b)).elim) id, fun h => ⟨Or.inr h, h ▸ hwoW⟩⟩
      rw [this, card_singleton]
    have hsumA : ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = o), (p.1 ∩ (W012 D)).card = 1 + ((V4Rec.wA ((v4Of D) o)) - (V4Rec.wA34 ((v4Of D) o))) := by
      rw [hfilt_wo, sum_insert hnot_wo, hxw1]; congr 1
      change ∑ p ∈ ApNoX (SubA2State.A D) (SubA2State.x D) o, (p.1 ∩ (W012 D)).card = _
      have h1 : (V4Rec.wA ((v4Of D) o)) = (∑ p ∈ ApNoX (SubA2State.A D) (SubA2State.x D) o, (p.1 ∩ (W012 D)).card) + (∑ p ∈ ApNoX (SubA2State.A D) (SubA2State.x D) o, (p.1 ∩ (W34 D)).card) := hs.2.2.2.2.2.1
      have h2 : (V4Rec.wA34 ((v4Of D) o)) = ∑ p ∈ ApNoX (SubA2State.A D) (SubA2State.x D) o, (p.1 ∩ (W34 D)).card := hs.2.2.2.2.2.2.2.2.2.2.1
      omega
    have hwt012 : ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012 D)).card = (V4Rec.wT ((v4Of D) o)) - (V4Rec.w34t ((v4Of D) o)) := ((SubA2State.v4_w012t_eq D) ho).symm
    rw [hsumA, hwt012] at hcov; unfold V4Rec.w012u; omega
  have hw34u : (V4Rec.w34u ((v4Of D) o)) = ((W34 D).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u).card := by
    have hcov := suba2_color_used_card (SubA2State.hc D) (SubA2State.hA D) o (W34 D)
    have hxw0 : (({(SubA2State.x D), wo} : B) ∩ (W34 D)).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv; obtain ⟨a, b⟩ := mem_inter.mp hv
      rcases (show v = (SubA2State.x D) ∨ v = wo by simpa using a) with rfl | rfl; exact (SubA2State.x_not_W34 D) b; exact disjoint_left.mp (SubA2State.disj_W012_W34 D) hwoW b
    have ht34 : ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W34 D)).card = (V4Rec.w34t ((v4Of D) o)) := hs.2.2.2.2.2.2.2.2.2.1.symm
    have ha34 : ∑ p ∈ ApNoX (SubA2State.A D) (SubA2State.x D) o, (p.1 ∩ (W34 D)).card = (V4Rec.wA34 ((v4Of D) o)) := hs.2.2.2.2.2.2.2.2.2.2.1.symm
    rw [hfilt_wo, sum_insert hnot_wo, hxw0, zero_add, ht34, ha34] at hcov
    exact hcov.symm
  have hyO : (V4Rec.yO ((v4Of D) o)) = ((Y D).filter fun y => o ∈ used (SubA2State.c D) (SubA2State.A D) y).card := by
    have hcov := suba2_color_used_card (SubA2State.hc D) (SubA2State.hA D) o (Y D)
    have hxw0 : (({(SubA2State.x D), wo} : B) ∩ (Y D)).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv; obtain ⟨a, b⟩ := mem_inter.mp hv
      rcases (show v = (SubA2State.x D) ∨ v = wo by simpa using a) with rfl | rfl; exact (SubA2State.x_not_Y D) b; exact disjoint_left.mp (SubA2State.disj_W012_Y D) hwoW b
    have hT_Y : ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (Y D)).card = (V4Rec.yT ((v4Of D) o)) := by
      have h1 : ∀ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (Y D)).card + ((T.1 ∩ (W012 D)).card + (T.1 ∩ (W34 D)).card) = 3 + if T.1.card = 4 then 1 else 0 := fun T hT => by
        have hxT : (SubA2State.x D) ∉ T.1 := (SubA2State.triple_x_not_of_ne_c0 D) (fun h => (SubA2State.c0_not_O D) (by rwa [← (mem_filter.mp hT).2, h] at ho))
        have hsp : T.1.card = (T.1 ∩ (W012 D)).card + (T.1 ∩ (W34 D)).card + (T.1 ∩ (Y D)).card := suba2_block_card_split (SubA2State.F D) hxT
        have h3 := (mem_filter.mp T.2).2; have h4 := QuadFrame.maxSize (SubA2State.hL D) T.1 (QuadCore.subset (SubA2State.hM D) (mem_filter.mp T.2).1)
        split_ifs <;> omega
      have htot := sum_congr rfl h1
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm] at htot
      have hq : ∑ T ∈ cblk (SubA2State.c D) o, (if T.1.card = 4 then 1 else 0) = (V4Rec.q ((v4Of D) o)) := by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; exact hs.2.1.symm
      have hwt : (∑ x ∈ cblk (SubA2State.c D) o, (x.1 ∩ (W012 D)).card) + (∑ x ∈ cblk (SubA2State.c D) o, (x.1 ∩ (W34 D)).card) = (V4Rec.wT ((v4Of D) o)) := hs.2.2.1.symm
      change _ + ((∑ x ∈ cblk (SubA2State.c D) o, (x.1 ∩ (W012 D)).card) + (∑ x ∈ cblk (SubA2State.c D) o, (x.1 ∩ (W34 D)).card)) = 3 * csz (SubA2State.c D) o + _ at htot
      rw [hq, ← hs.1, hwt] at htot; unfold V4Rec.yT; omega
    have hya : ∑ p ∈ ApNoX (SubA2State.A D) (SubA2State.x D) o, (p.1 ∩ (Y D)).card = (V4Rec.yA ((v4Of D) o)) := hs.2.2.2.2.2.2.1.symm
    rw [hfilt_wo, sum_insert hnot_wo, hxw0, zero_add, hya, hT_Y] at hcov
    unfold V4Rec.yO V4Rec.yT at *; omega
  have hcovO : (V4Rec.covO ((v4Of D) o)) = (((univ : Finset V).erase (SubA2State.x D)).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u).card := by
    have hsp := (SubA2State.sum_noX_split D) (((univ : Finset V).erase (SubA2State.x D)).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u) (by simp) (fun _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one] at hsp
    have hF1 : (W012 D).filter (· ∈ ((univ : Finset V).erase (SubA2State.x D)).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u) = (W012 D).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u := by
      ext u; simp only [mem_filter, mem_erase, mem_univ, and_true]; exact ⟨fun ⟨a, _, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, fun h => (SubA2State.x_not_W012 D) (h ▸ a), b⟩⟩
    have hF2 : (W34 D).filter (· ∈ ((univ : Finset V).erase (SubA2State.x D)).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u) = (W34 D).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u := by
      ext u; simp only [mem_filter, mem_erase, mem_univ, and_true]; exact ⟨fun ⟨a, _, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, fun h => (SubA2State.x_not_W34 D) (h ▸ a), b⟩⟩
    have hF3 : (Y D).filter (· ∈ ((univ : Finset V).erase (SubA2State.x D)).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u) = (Y D).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u := by
      ext u; simp only [mem_filter, mem_erase, mem_univ, and_true]; exact ⟨fun ⟨a, _, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, fun h => (SubA2State.x_not_Y D) (h ▸ a), b⟩⟩
    rw [hF1, hF2, hF3] at hsp
    have hle_wt : (V4Rec.w34t ((v4Of D) o)) ≤ (V4Rec.wT ((v4Of D) o)) := by rw [hs.2.2.1, hs.2.2.2.2.2.2.2.2.2.1]; omega
    have hle_wa : (V4Rec.wA34 ((v4Of D) o)) ≤ (V4Rec.wA ((v4Of D) o)) := by rw [hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1]; omega
    unfold V4Rec.covO V4Rec.w012u V4Rec.w34u at *; omega
  have hw34_ge1 : 1 ≤ (V4Rec.w34u ((v4Of D) o)) := by
    have hhit := suba2_c01_hit_W34 (SubA2State.hM D) (SubA2State.hno6 D) (SubA2State.hc D) (SubA2State.F D) (SubA2State.hcsz1 D) (show o ≠ (SubA2Frame.i3 (SubA2State.F D)) from fun h => (SubA2State.c0_not_O D) (by change (SubA2Frame.i3 (SubA2State.F D)) ∈ (O_cols D); rw [← h]; exact ho))
    have h1 : 1 ≤ (V4Rec.w34t ((v4Of D) o)) := by rw [hs.2.2.2.2.2.2.2.2.2.1]; exact hhit
    unfold V4Rec.w34u; omega
  have hw34_le2 : (V4Rec.w34u ((v4Of D) o)) ≤ 2 := hw34u ▸ (card_filter_le _ _).trans (Nat.le_of_eq (SubA2State.card_W34 D))
  have hyO_le6 : (V4Rec.yO ((v4Of D) o)) ≤ 6 := hyO ▸ (card_filter_le _ _).trans (Nat.le_of_eq (SubA2State.card_Y D))
  exact ⟨hw012u, hw34u, hyO, hcovO, hw34_ge1, hw34_le2, hyO_le6⟩

/-- Helper: `py1Of w` = number of `F`-pairs `{w, y}` (`y ∈ Y`) at `w ∈ W012`. -/
private def py1Of (w : V) : Nat := ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ w ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1).card

/-- Master missing-O-color coverage lemma for ANY `w ∈ W012` and `o ∈ O_cols` with `o ∉ used w`! -/
private lemma o_miss_stats {w : V} (hw : w ∈ (W012 D)) {o : I} (ho : o ∈ (O_cols D)) (hnot : o ∉ used (SubA2State.c D) (SubA2State.A D) w) :
    (V4Rec.w012u ((v4Of D) o)) ≤ 1 ∧
    (nb (EnoX D) w ∩ (W012 D)).card ≤ 1 + (V4Rec.w012u ((v4Of D) o)) ∧
    (nb (EnoX D) w ∩ (W34 D)).card ≤ (V4Rec.w34u ((v4Of D) o)) ∧
    (nb (EnoX D) w ∩ (Y D)).card + (py1Of D) w ≤ (V4Rec.yO ((v4Of D) o)) ∧
    (V0Rec.r ((v0Of D) w)) + (py1Of D) w ≤ (V4Rec.covO ((v4Of D) o)) ∧
    (nb (EnoX D) w ∩ (Y D)).card + (py1Of D) w ≤ 6 := by
  have hcnt := (SubA2State.o_counts_eq D) ho
  have hw012u_le1 : (V4Rec.w012u ((v4Of D) o)) ≤ 1 := by
    have hsub : (W012 D).filter (fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u) ⊆ (W012 D).erase w := fun u hu =>
      mem_erase.mpr ⟨fun h => hnot (h ▸ (mem_filter.mp hu).2), (mem_filter.mp hu).1⟩
    have hle := card_le_card hsub; rw [card_erase_of_mem hw, (SubA2State.card_W012 D)] at hle; omega
  have hr1 : (nb (EnoX D) w ∩ (W012 D)).card ≤ 1 + (V4Rec.w012u ((v4Of D) o)) := by
    rw [add_comm, hcnt.1]
    exact card_le_card fun u hu => mem_filter.mpr ⟨(mem_inter.mp hu).2,
      (suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) (mem_filter.mp (mem_nb.mp (mem_inter.mp hu).1)).1 o).resolve_left hnot⟩
  have hr2 : (nb (EnoX D) w ∩ (W34 D)).card ≤ (V4Rec.w34u ((v4Of D) o)) := by
    rw [hcnt.2.1]
    exact card_le_card fun u hu => mem_filter.mpr ⟨(mem_inter.mp hu).2,
      (suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) (mem_filter.mp (mem_nb.mp (mem_inter.mp hu).1)).1 o).resolve_left hnot⟩
  -- Disjoint subsets of Y: nb EnoX w ∩ Y and F-pair Y-partners of w!
  let Sp := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ w ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1
  let Sy := Sp.image fun p => if h : (p.1 ∩ (Y D)).Nonempty then Classical.choose h else (SubA2State.x D)
  have hSy_card : Sp.card = Sy.card := by
    symm; refine card_image_of_injOn fun p1 h1 p2 h2 heq => ?_
    have hmk : ∀ p ∈ Sp, ∃ hn : (p.1 ∩ (Y D)).Nonempty, p.1 = {w, Classical.choose hn} := fun p hp => by
      have hn : (p.1 ∩ (Y D)).Nonempty := card_pos.mp (by have := (mem_filter.mp hp).2.2.2; omega)
      have hwy : w ≠ Classical.choose hn := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) hw (e ▸ (mem_inter.mp (Classical.choose_spec hn)).2)
      exact ⟨hn, (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = _ by simpa using hz) with rfl | rfl; exact (mem_filter.mp hp).2.2.1; exact (mem_inter.mp (Classical.choose_spec hn)).1)
        (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p (mem_filter.mp hp).1).1])).symm⟩
    obtain ⟨hn1, he1⟩ := hmk p1 h1; obtain ⟨hn2, he2⟩ := hmk p2 h2
    rw [dif_pos hn1, dif_pos hn2] at heq
    by_contra hne; exact ((SubA2State.hA D).2 p1 (mem_filter.mp h1).1 p2 (mem_filter.mp h2).1 hne).1 (he1.trans (heq ▸ he2.symm))
  have hd : Disjoint (nb (EnoX D) w) Sy := by
    rw [disjoint_left]; intro y h1 h2; obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
    have hn : (p.1 ∩ (Y D)).Nonempty := card_pos.mp (by have := (mem_filter.mp hp).2.2.2; omega)
    rw [dif_pos hn] at h1
    have hwy : w ≠ Classical.choose hn := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) hw (e ▸ (mem_inter.mp (Classical.choose_spec hn)).2)
    have hpeq : p.1 = {w, Classical.choose hn} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = _ by simpa using hz) with rfl | rfl; exact (mem_filter.mp hp).2.2.1; exact (mem_inter.mp (Classical.choose_spec hn)).1)
      (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p (mem_filter.mp hp).1).1])).symm
    exact (mem_sdiff.mp (mem_filter.mp (mem_nb.mp h1)).1).2 (mem_image.mpr ⟨p, (mem_filter.mp hp).1, hpeq⟩)
  have hnb_sub : nb (EnoX D) w ⊆ ((univ : Finset V).erase (SubA2State.x D)).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u := fun u hu => by
    have he := mem_nb.mp hu
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun hx => (mem_filter.mp he).2 (hx ▸ by simp), mem_univ _⟩,
      (suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) (mem_filter.mp he).1 o).resolve_left hnot⟩
  have hSy_subY : Sy ⊆ (Y D).filter fun y => o ∈ used (SubA2State.c D) (SubA2State.A D) y := fun u hu => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu; obtain ⟨hpA, hpF, hwp, hy1⟩ := mem_filter.mp hp
    have hn : (p.1 ∩ (Y D)).Nonempty := card_pos.mp (by omega); rw [dif_pos hn]; have hy := Classical.choose_spec hn
    have hwy : w ≠ Classical.choose hn := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) hw (e ▸ (mem_inter.mp hy).2)
    have hpeq : p.1 = {w, Classical.choose hn} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = _ by simpa using hz) with rfl | rfl; exact hwp; exact (mem_inter.mp hy).1)
      (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p hpA).1])).symm
    have hcov := (SubA2State.f_pair_cov_univ D) hpA hpF hpeq (mem_inter.mp hy).2
    exact mem_filter.mpr ⟨(mem_inter.mp hy).2, (mem_union.mp (hcov.symm ▸ mem_univ o)).resolve_left hnot⟩
  have hSy_subAll : Sy ⊆ ((univ : Finset V).erase (SubA2State.x D)).filter fun u => o ∈ used (SubA2State.c D) (SubA2State.A D) u := fun u hu =>
    let h := mem_filter.mp (hSy_subY hu); mem_filter.mpr ⟨mem_erase.mpr ⟨fun hx => (SubA2State.x_not_Y D) (hx ▸ h.1), mem_univ _⟩, h.2⟩
  have hY_le := card_le_card (union_subset (fun u hu => mem_filter.mpr ⟨(mem_inter.mp hu).2, (mem_filter.mp (hnb_sub (mem_inter.mp hu).1)).2⟩) hSy_subY)
  rw [card_union_of_disjoint (hd.mono_left inter_subset_left), ← hSy_card, ← hcnt.2.2.1] at hY_le
  have hall_le := card_le_card (union_subset hnb_sub hSy_subAll)
  rw [card_union_of_disjoint hd, ← hSy_card, show (nb (EnoX D) w).card = (degNoX D) w from rfl, (SubA2State.degNoX_W012 D) hw, ← hcnt.2.2.2.1] at hall_le
  exact ⟨hw012u_le1, hr1, hr2, hY_le, hall_le, hY_le.trans hcnt.2.2.2.2.2.2⟩

/-- Count of `O`-colors missed by `w ∈ W012_hi`: `2` if `w ∈ Wm2`, `1` if `w ∈ W52c0`. -/
private lemma w012_hi_miss_O {w : V} (hw : w ∈ (W012_hi D)) :
    ((O_cols D).filter fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) w).card = if w ∈ (Wm2 D) then 2 else 1 := by
  have hw0 := (SubA2State.W012_hi_sub D) hw
  by_cases hm : w ∈ (Wm2 D)
  · rw [if_pos hm]
    obtain ⟨ow, howO, _, hOeq⟩ := (SubA2State.wm2_used_O_eq D) hm
    have heq : (O_cols D).filter (fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) w) = (O_cols D).erase ow := by
      ext o; simp only [mem_filter, mem_erase]
      refine ⟨fun ⟨ho, hnot⟩ => ⟨fun h => hnot (by have : ow ∈ used (SubA2State.c D) (SubA2State.A D) w ∩ (O_cols D) := hOeq ▸ (by simp); exact h ▸ (mem_inter.mp this).1), ho⟩,
              fun ⟨hne, ho⟩ => ⟨ho, fun hu => hne (mem_singleton.mp (hOeq ▸ mem_inter.mpr ⟨hu, ho⟩))⟩⟩
    rw [heq, card_erase_of_mem howO, (SubA2State.card_O D)]
  · rw [if_neg hm]
    have h520 : w ∈ (W52c0 D) := by
      rcases (SubA2State.w012_hi_part D) w hw0 (mem_filter.mp hw).2 with ⟨a, _, _, _⟩ | ⟨_, b, _, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, _, d⟩
      · exact (hm (mem_filter.mpr ⟨hw0, by unfold V0Rec.isM2; simp [a]⟩)).elim
      · exact mem_filter.mpr ⟨hw0, b⟩
      · exact (hm (mem_filter.mpr ⟨hw0, by unfold V0Rec.isM2; simp [c]⟩)).elim
      · exact (hm (mem_filter.mpr ⟨hw0, by unfold V0Rec.isM2; simp [d]⟩)).elim
    have hp := (SubA2State.w52c0_props D) h520
    have hc0_not : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w := by have := hp.2.2; unfold v0Of at this; by_contra c; simp [c] at this
    have huO_eq : used (SubA2State.c D) (SubA2State.A D) w ∩ (O_cols D) = used (SubA2State.c D) (SubA2State.A D) w \ (F_cols D) := by
      ext j; simp only [mem_inter, mem_sdiff]
      refine ⟨fun ⟨a, b⟩ => ⟨a, fun hF => (mem_sdiff.mp hF).2 (by simp only [O_cols, mem_insert, mem_singleton] at b ⊢; tauto)⟩, fun ⟨a, b⟩ => ⟨a, ?_⟩⟩
      have hne : j ≠ (SubA2State.c0 D) := fun h => hc0_not (h ▸ a)
      by_contra hnotO; exact b (mem_sdiff.mpr ⟨mem_univ _, fun h4 => by simp [O_cols, SubA2State.c0] at hnotO hne h4; tauto⟩)
    have h2 : (used (SubA2State.c D) (SubA2State.A D) w ∩ (O_cols D)).card = 2 := by rw [huO_eq]; have := (SubA2State.uO_W012 D) hw0; unfold uOOf at this; omega
    have hpart := card_filter_add_card_filter_not (s := (O_cols D)) (p := fun o => o ∈ used (SubA2State.c D) (SubA2State.A D) w)
    have hfilt : ((O_cols D).filter fun o => o ∈ used (SubA2State.c D) (SubA2State.A D) w) = used (SubA2State.c D) (SubA2State.A D) w ∩ (O_cols D) := by ext o; simp [mem_inter]; tauto
    rw [hfilt, h2, (SubA2State.card_O D)] at hpart; change 2 + ((O_cols D).filter fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) w).card = 3 at hpart; omega

/-- Master `FB2` lemma: if `w ∈ W012` has `r(w) = 5`, `(nb EnoX w ∩ W34).card = 2`, and `({w, y}, f) ∈ A` (`f ∈ F_cols, y ∈ Y`),
    then `(v3Of f).b = 2`! -/
private lemma fb2_of_r2_eq_2 {w y : V} {f : I} (hw : w ∈ (W012 D)) (hy : y ∈ (Y D)) (hf : f ∈ (F_cols D))
    (hr5 : (V0Rec.r ((v0Of D) w)) = 5) (hr2 : (nb (EnoX D) w ∩ (W34 D)).card = 2) (hp : (({w, y} : B), f) ∈ (SubA2State.A D)) :
    (V3Rec.b ((v3Of D) f)) = 2 := by
  have hW34_sub : (W34 D) ⊆ nb (EnoX D) w := eq_of_subset_of_card_le inter_subset_right (by rw [(SubA2State.card_W34 D), hr2]) ▸ inter_subset_left
  have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
  have hmem_W34 : ∀ u ∈ (W34 D), f ∈ used (SubA2State.c D) (SubA2State.A D) u := fun u hu => by
    by_contra hfu
    have he_wu : ({w, u} : B) ∈ remaining (SubA2State.M D) (SubA2State.A D) := (mem_filter.mp (mem_nb.mp (hW34_sub hu))).1
    have he_xy : ({(SubA2State.x D), y} : B) ∈ remaining (SubA2State.M D) (SubA2State.A D) := mem_nb.mp hy
    have hxy_ne_wu : ({(SubA2State.x D), y} : B) ≠ ({w, u} : B) := fun heq => by
      have : (SubA2State.x D) ∈ ({w, u} : B) := heq ▸ by simp
      rcases (show (SubA2State.x D) = w ∨ (SubA2State.x D) = u by simpa using this) with h | h
      · exact (SubA2State.x_not_W012 D) (h ▸ hw)
      · exact (SubA2State.x_not_W34 D) (h ▸ hu)
    have hdisj_xy_wu : Disjoint ({(SubA2State.x D), y} : B) ({w, u} : B) := by
      rw [disjoint_left]; intro v h1 h2
      rcases (show v = (SubA2State.x D) ∨ v = y by simpa using h1) with h1' | h1' <;>
      rcases (show v = w ∨ v = u by simpa using h2) with h2' | h2'
      · exact (SubA2State.x_not_W012 D) (h1' ▸ h2' ▸ hw)
      · exact (SubA2State.x_not_W34 D) (h1' ▸ h2' ▸ hu)
      · exact disjoint_left.mp (SubA2State.disj_W012_Y D) (h1' ▸ h2' ▸ hw) hy
      · exact disjoint_left.mp (SubA2State.disj_W34_Y D) (h1' ▸ h2' ▸ hu) hy
    -- Build A' = insert ({x, y}, f) (insert ({w, u}, f) (A.erase ({w, y}, f))): Valid and |A'| = |A| + 1!
    let A0 : Assign := (SubA2State.A D).erase (({w, y} : B), f)
    let A1 : Assign := insert (({w, u} : B), f) A0
    let A2 : Assign := insert (({(SubA2State.x D), y} : B), f) A1
    have hf_free_A0 : ∀ z ∈ ({w, y} : B), ∀ q ∈ A0, q.2 = f → z ∉ q.1 := fun z hz q hq hqf hzq =>
      disjoint_left.mp (((SubA2State.hA D).2 q (mem_erase.mp hq).2 _ hp (mem_erase.mp hq).1).2 hqf) hzq hz
    have hf_free_tc : ∀ z ∈ ({(SubA2State.x D), y, w, u} : B), ∀ T : ↑(Triples (SubA2State.M D)), (SubA2State.c D) T = f → z ∉ T.1 := fun z hz T hTf hzT => by
      rcases (show z = (SubA2State.x D) ∨ z = y ∨ z = w ∨ z = u by simpa using hz) with rfl | rfl | rfl | rfl
      · exact hfx (mem_union_left _ (mem_tc.mpr ⟨T, hzT, hTf⟩))
      · exact disjoint_left.mp (((SubA2State.hA D).1 _ hp).2 T hTf) hzT (by simp)
      · exact disjoint_left.mp (((SubA2State.hA D).1 _ hp).2 T hTf) hzT (by simp)
      · exact hfu (mem_union_left _ (mem_tc.mpr ⟨T, hzT, hTf⟩))
    have hf_free_A0_all : ∀ z ∈ ({(SubA2State.x D), y, w, u} : B), ∀ q ∈ A0, q.2 = f → z ∉ q.1 := fun z hz q hq hqf hzq => by
      rcases (show z = (SubA2State.x D) ∨ z = y ∨ z = w ∨ z = u by simpa using hz) with rfl | rfl | rfl | rfl
      · exact hfx (mem_union_right _ (mem_pc.mpr ⟨q, (mem_erase.mp hq).2, hzq, hqf⟩))
      · exact hf_free_A0 z (by simp : z ∈ ({w, z} : B)) q hq hqf hzq
      · exact hf_free_A0 z (by simp : z ∈ ({z, y} : B)) q hq hqf hzq
      · exact hfu (mem_union_right _ (mem_pc.mpr ⟨q, (mem_erase.mp hq).2, hzq, hqf⟩))
    have hA2 : Valid (SubA2State.c D) A2 := by
      constructor
      · intro q hq
        rcases mem_insert.mp hq with rfl | hq1
        · exact ⟨(mem_sdiff.mp he_xy).1, fun T hTf => by rw [disjoint_left]; intro z hzT hz; exact hf_free_tc z (by simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)) T hTf hzT⟩
        · rcases mem_insert.mp hq1 with rfl | hq0
          · exact ⟨(mem_sdiff.mp he_wu).1, fun T hTf => by rw [disjoint_left]; intro z hzT hz; exact hf_free_tc z (by simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))) T hTf hzT⟩
          · exact (SubA2State.hA D).1 q (mem_erase.mp hq0).2
      · intro q1 hq1 q2 hq2 hne
        have hstep : ∀ (e : B) (he : e ∈ remaining (SubA2State.M D) (SubA2State.A D)) (hsub : e ⊆ {(SubA2State.x D), y, w, u}) (q : Entry), q ∈ A0 →
            e ≠ q.1 ∧ (f = q.2 → Disjoint e q.1) := fun e he hsub q hq =>
          ⟨fun h => (mem_sdiff.mp he).2 (mem_image.mpr ⟨q, (mem_erase.mp hq).2, h.symm⟩),
           fun hfq => by rw [disjoint_left]; intro z hz; exact hf_free_A0_all z (hsub hz) q hq hfq.symm⟩
        rcases mem_insert.mp hq1 with rfl | h1 <;> rcases mem_insert.mp hq2 with rfl | h2
        · exact (hne rfl).elim
        · rcases mem_insert.mp h2 with rfl | h0
          · exact ⟨hxy_ne_wu, fun _ => hdisj_xy_wu⟩
          · exact hstep _ he_xy (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)) q2 h0
        · rcases mem_insert.mp h1 with rfl | h0
          · exact ⟨hxy_ne_wu.symm, fun _ => hdisj_xy_wu.symm⟩
          · have h := hstep _ he_xy (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)) q1 h0
            exact ⟨h.1.symm, fun hc => (h.2 hc.symm).symm⟩
        · rcases mem_insert.mp h1 with rfl | h01 <;> rcases mem_insert.mp h2 with rfl | h02
          · exact (hne rfl).elim
          · exact hstep _ he_wu (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))) q2 h02
          · have h := hstep _ he_wu (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))) q1 h01
            exact ⟨h.1.symm, fun hc => (h.2 hc.symm).symm⟩
          · exact (SubA2State.hA D).2 q1 (mem_erase.mp h01).2 q2 (mem_erase.mp h02).2 hne
    -- Strictly decreases phi (rdeg drops by 1 at x and u, stays same at w and y, all others unchanged!)
    have hnot_wu : ({w, u} : B) ∉ (SubA2State.A D).image Prod.fst := (mem_sdiff.mp he_wu).2
    have hnot_xy : ({(SubA2State.x D), y} : B) ∉ (SubA2State.A D).image Prod.fst := (mem_sdiff.mp he_xy).2
    have hrem2 : remaining (SubA2State.M D) A2 = insert ({w, y} : B) (((remaining (SubA2State.M D) (SubA2State.A D)).erase {w, u}).erase {(SubA2State.x D), y}) := by
      ext e; simp only [remaining, A2, A1, A0, mem_sdiff, mem_image, mem_insert, mem_erase]
      constructor
      · rintro ⟨heP, hnot⟩
        by_cases hwy : e = {w, y}
        · exact Or.inl hwy
        · right; refine ⟨fun h => hnot ⟨_, Or.inl rfl, h.symm⟩, fun h => hnot ⟨_, Or.inr (Or.inl rfl), h.symm⟩, heP, ?_⟩
          rintro ⟨q, hqA, rfl⟩
          have hqne : q ≠ (({w, y} : B), f) := fun h => hwy (by rw [h])
          exact hnot ⟨q, Or.inr (Or.inr ⟨hqne, hqA⟩), rfl⟩
      · rintro (rfl | ⟨hne1, hne2, heP, hnot⟩)
        · refine ⟨((SubA2State.hA D).1 _ hp).1, ?_⟩
          rintro ⟨q, rfl | rfl | ⟨hqne, hqA⟩, heq⟩
          · exact hnot_xy (mem_image.mpr ⟨_, hp, heq.symm⟩)
          · exact hnot_wu (mem_image.mpr ⟨_, hp, heq.symm⟩)
          · exact ((SubA2State.hA D).2 q hqA _ hp hqne).1 heq
        · refine ⟨heP, ?_⟩
          rintro ⟨q, rfl | rfl | ⟨_, hqA⟩, heq⟩
          · exact hne1 heq.symm
          · exact hne2 heq.symm
          · exact hnot ⟨q, hqA, heq⟩
    -- Compute rdeg change: at x drops by 1 (6->5), at u drops by 1 (≤6), at w and y unchanged!
    have hcard_lt : (remaining (SubA2State.M D) A2).card < (remaining (SubA2State.M D) (SubA2State.A D)).card := by
      have hwy_not : ({w, y} : B) ∉ ((remaining (SubA2State.M D) (SubA2State.A D)).erase {w, u}).erase {(SubA2State.x D), y} := fun h =>
        (mem_sdiff.mp (mem_erase.mp (mem_erase.mp h).2).2).2 (mem_image.mpr ⟨_, hp, rfl⟩)
      have hxy_in : ({(SubA2State.x D), y} : B) ∈ (remaining (SubA2State.M D) (SubA2State.A D)).erase {w, u} := mem_erase.mpr ⟨hxy_ne_wu, he_xy⟩
      rw [hrem2, card_insert_of_notMem hwy_not, card_erase_of_mem hxy_in, card_erase_of_mem he_wu]
      have hge2 : 2 ≤ (remaining (SubA2State.M D) (SubA2State.A D)).card := by
        rw [← card_pair hxy_ne_wu]; exact card_le_card fun e he => by rcases (show e = _ ∨ e = _ by simpa using he) with rfl | rfl; exact he_xy; exact he_wu
      omega
    have hphi_lt : phi (SubA2State.M D) A2 < phi (SubA2State.M D) (SubA2State.A D) := by
      unfold phi
      -- phi M A = ∑ v, rdeg v * (rdeg v + 1) ... wait: check exact phi definition!
      -- Even better: for EVERY v, rdeg M A2 v ≤ rdeg M A v, AND strict at x (6 -> 5)!
      have hle_v : ∀ v : V, rdeg (SubA2State.M D) A2 v ≤ rdeg (SubA2State.M D) (SubA2State.A D) v := fun v => by
        unfold rdeg PairDegree; rw [hrem2]
        have hwy_not : ({w, y} : B) ∉ ((remaining (SubA2State.M D) (SubA2State.A D)).erase {w, u}).erase {(SubA2State.x D), y} := fun h =>
          (mem_sdiff.mp (mem_erase.mp (mem_erase.mp h).2).2).2 (mem_image.mpr ⟨_, hp, rfl⟩)
        have hxy_in : ({(SubA2State.x D), y} : B) ∈ (remaining (SubA2State.M D) (SubA2State.A D)).erase {w, u} := mem_erase.mpr ⟨hxy_ne_wu, he_xy⟩
        by_cases hvw : v = w
        · subst v
          have h1 : (((insert ({w, y} : B) (((remaining (SubA2State.M D) (SubA2State.A D)).erase {w, u}).erase {(SubA2State.x D), y})).filter (w ∈ ·)).card) =
              1 + ((((remaining (SubA2State.M D) (SubA2State.A D)).erase {w, u}).erase {(SubA2State.x D), y}).filter (w ∈ ·)).card := by
            rw [filter_insert, if_pos (by simp), card_insert_of_notMem (fun h => hwy_not (mem_filter.mp h).1)]; omega
          have h2 : w ∉ ({(SubA2State.x D), y} : B) := fun h => (show w = (SubA2State.x D) ∨ w = y by simpa using h).elim (fun e => (SubA2State.x_not_W012 D) (e ▸ hw)) (fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) hw (e ▸ hy))
          have h3 : ((((remaining (SubA2State.M D) (SubA2State.A D)).erase {w, u}).erase {(SubA2State.x D), y}).filter (w ∈ ·)) = ((remaining (SubA2State.M D) (SubA2State.A D)).filter (w ∈ ·)).erase {w, u} := by
            ext e; simp only [mem_filter, mem_erase]; exact ⟨fun ⟨⟨_, a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨fun e => h2 (e ▸ c), a, b⟩, c⟩⟩
          rw [h1, h3, card_erase_of_mem (mem_filter.mpr ⟨he_wu, by simp⟩)]
          have hpos : 1 ≤ ((remaining (SubA2State.M D) (SubA2State.A D)).filter (w ∈ ·)).card := card_pos.mpr ⟨{w, u}, mem_filter.mpr ⟨he_wu, by simp⟩⟩
          omega
        · by_cases hvy : v = y
          · subst v
            have h1 : (((insert ({w, y} : B) (((remaining (SubA2State.M D) (SubA2State.A D)).erase {w, u}).erase {(SubA2State.x D), y})).filter (y ∈ ·)).card) =
                1 + ((((remaining (SubA2State.M D) (SubA2State.A D)).erase {w, u}).erase {(SubA2State.x D), y}).filter (y ∈ ·)).card := by
              rw [filter_insert, if_pos (by simp), card_insert_of_notMem (fun h => hwy_not (mem_filter.mp h).1)]; omega
            have h2 : y ∉ ({w, u} : B) := fun h => (show y = w ∨ y = u by simpa using h).elim (fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) hw (e ▸ hy)) (fun e => disjoint_left.mp (SubA2State.disj_W34_Y D) hu (e ▸ hy))
            have h3 : ((((remaining (SubA2State.M D) (SubA2State.A D)).erase {w, u}).erase {(SubA2State.x D), y}).filter (y ∈ ·)) = ((remaining (SubA2State.M D) (SubA2State.A D)).filter (y ∈ ·)).erase {(SubA2State.x D), y} := by
              ext e; simp only [mem_filter, mem_erase]; exact ⟨fun ⟨⟨a, _, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, fun e => h2 (e ▸ c), b⟩, c⟩⟩
            rw [h1, h3, card_erase_of_mem (mem_filter.mpr ⟨he_xy, by simp⟩)]
            have hpos : 1 ≤ ((remaining (SubA2State.M D) (SubA2State.A D)).filter (y ∈ ·)).card := card_pos.mpr ⟨{(SubA2State.x D), y}, mem_filter.mpr ⟨he_xy, by simp⟩⟩
            omega
          · have hnot : v ∉ ({w, y} : B) := by simp [hvw, hvy]
            rw [filter_insert, if_neg hnot]
            exact card_le_card fun e he => mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp he).1).2).2, (mem_filter.mp he).2⟩
      have hlt_x : rdeg (SubA2State.M D) A2 (SubA2State.x D) < rdeg (SubA2State.M D) (SubA2State.A D) (SubA2State.x D) := by
        unfold rdeg PairDegree; rw [hrem2]
        have hnot : (SubA2State.x D) ∉ ({w, y} : B) := fun h => (show (SubA2State.x D) = w ∨ (SubA2State.x D) = y by simpa using h).elim (fun e => (SubA2State.x_not_W012 D) (e ▸ hw)) (fun e => (SubA2State.x_not_Y D) (e ▸ hy))
        rw [filter_insert, if_neg hnot]
        have hsub : (((remaining (SubA2State.M D) (SubA2State.A D)).erase {w, u}).erase {(SubA2State.x D), y}).filter ((SubA2State.x D) ∈ ·) ⊆ ((remaining (SubA2State.M D) (SubA2State.A D)).filter ((SubA2State.x D) ∈ ·)).erase {(SubA2State.x D), y} := fun e he =>
          mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp he).1).1, mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp he).1).2).2, (mem_filter.mp he).2⟩⟩
        have hle := card_le_card hsub; rw [card_erase_of_mem (mem_filter.mpr ⟨he_xy, by simp⟩)] at hle
        have hpos : 1 ≤ ((remaining (SubA2State.M D) (SubA2State.A D)).filter ((SubA2State.x D) ∈ ·)).card := card_pos.mpr ⟨{(SubA2State.x D), y}, mem_filter.mpr ⟨he_xy, by simp⟩⟩
        omega
      exact sum_lt_sum (fun v _ => Nat.mul_le_mul (hle_v v) (hle_v v)) ⟨(SubA2State.x D), mem_univ _, Nat.mul_lt_mul_of_lt_of_lt hlt_x hlt_x⟩
    have := (SubA2State.hmin D) A2 hA2; omega
  have hcov := suba2_color_used_card (SubA2State.hc D) (SubA2State.hA D) f (W34 D)
  have hsub : (W34 D).filter (fun u => f ∈ used (SubA2State.c D) (SubA2State.A D) u) = (W34 D) := by ext u; simp only [mem_filter, and_iff_left_iff_imp]; exact hmem_W34 u
  rw [((SubA2State.v3Of_spec D) hf).2.1]; change ((W34 D).filter fun u => f ∈ used (SubA2State.c D) (SubA2State.A D) u).card = 2; rw [hsub, (SubA2State.card_W34 D)]

/- ### 2. `nhw = 2` mode 0 & mode 1 lemmas (`m0*`, `m1*`) -/

private lemma n2_mode0_sound (hnhw2 : (SubA2State.nhw D) = 2)
    (hno_edge : ∀ w1 ∈ (W012_hi D), ∀ w2 ∈ (W012_hi D), ({w1, w2} : B) ∉ remaining (SubA2State.M D) (SubA2State.A D)) :
    ((sc D) 19 = (sc D) 0) ∧
    ((sc D) 0 + 2 * ((O_cols D).filter fun o => (V4Rec.cw012t ((v4Of D) o)) = 1).card ≤ 2 + (sc D) 16) ∧
    ((sc D) 0 + 2 * ((O_cols D).filter fun o => (V4Rec.cw012t ((v4Of D) o)) = 1 ∧ (V4Rec.cwCrt ((v4Of D) o)) = 2).card ≤ 2 + (sc D) 18) ∧
    ((sc D) 0 ≤ ∑ w ∈ (W012_lo D), (V0Rec.r ((v0Of D) w))) ∧
    ((sc D) 1 + (sc D) 0 + (∑ f ∈ (F_cols D), ((V3Rec.cwCrt ((v3Of D) f)) + if (V3Rec.cwCrt ((v3Of D) f)) = 0 then ((V3Rec.w012t ((v3Of D) f)) + (V3Rec.py1 ((v3Of D) f)) - 2) else 0)) +
      (∑ o ∈ (O_cols D), (V4Rec.cwCrt ((v4Of D) o))) ≤ 4 + ∑ w ∈ (W012_lo D), ((V0Rec.r ((v0Of D) w)) + (V0Rec.td ((v0Of D) w)))) ∧
    ((sc D) 1 + (sc D) 0 ≤ (∑ w ∈ (W34 D), if 1 ≤ (V1Rec.r ((v1Of D) w)) then 2 else 0) + ∑ w ∈ (W012_lo D), (V0Rec.r ((v0Of D) w))) ∧
    ((sc D) 0 + ((F_cols D).filter fun f => (V3Rec.py1 ((v3Of D) f)) = 1 ∧ 1 ≤ (V3Rec.cw012 ((v3Of D) f))).card ≤ 2) := by
  obtain ⟨w1, w2, hw12, hhi_eq⟩ := card_eq_two.mp hnhw2
  obtain ⟨wlo, hwlo_eq⟩ := card_eq_one.mp (show (W012_lo D).card = 1 by rw [(SubA2State.card_W012_lo D), hnhw2])
  have hw1 : w1 ∈ (W012 D) := (SubA2State.W012_hi_sub D) (by rw [hhi_eq]; simp)
  have hw2 : w2 ∈ (W012 D) := (SubA2State.W012_hi_sub D) (by rw [hhi_eq]; simp)
  have hwlo : wlo ∈ (W012 D) := filter_subset _ _ (by rw [hwlo_eq]; simp : wlo ∈ (W012_lo D))
  have hwlo_ne1 : wlo ≠ w1 := fun h => by
    have a := (mem_filter.mp (by rw [hwlo_eq]; simp : wlo ∈ (W012_lo D))).2
    have b := (mem_filter.mp (by rw [hhi_eq]; simp : w1 ∈ (W012_hi D))).2; subst h; simp [b] at a
  have hwlo_ne2 : wlo ≠ w2 := fun h => by
    have a := (mem_filter.mp (by rw [hwlo_eq]; simp : wlo ∈ (W012_lo D))).2
    have b := (mem_filter.mp (by rw [hhi_eq]; simp : w2 ∈ (W012_hi D))).2; subst h; simp [b] at a
  have hnot12 : ({w1, w2} : B) ∉ remaining (SubA2State.M D) (SubA2State.A D) := hno_edge w1 (by rw [hhi_eq]; simp) w2 (by rw [hhi_eq]; simp)
  have hsc19_eq_sc0 : (sc D) 19 = (sc D) 0 := by
    have hnb_lo : (nb (remaining (SubA2State.M D) (SubA2State.A D)) wlo ∩ (W012 D)).card = (sc D) 0 := by
      refine card_nbij (fun v => ({wlo, v} : B)) ?_ ?_ ?_
      · intro v hv; obtain ⟨hnb, hvW⟩ := mem_inter.mp hv; have he := mem_nb.mp hnb; have hne := mem_pair_ne (mem_sdiff.mp he).1
        refine mem_filter.mpr ⟨he, ?_⟩
        rw [inter_eq_left.mpr (by intro z hz; rcases (show z = wlo ∨ z = v by simpa using hz) with rfl | rfl; exact hwlo; exact hvW), card_pair hne]
      · intro v1 h1 v2 h2 heq
        have hne := mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).1
        dsimp only at heq; have hm : v1 ∈ ({wlo, v2} : B) := heq ▸ (by simp : v1 ∈ ({wlo, v1} : B)); exact (show v1 = wlo ∨ v1 = v2 by simpa using hm).resolve_left hne.symm
      · intro e he; obtain ⟨heR, he2⟩ := mem_filter.mp he; have h2 := pair2 (mem_sdiff.mp heR).1
        have heW : e ⊆ (W012 D) := subset_of_card_inter_eq (by rw [he2, h2])
        have hwlo_e : wlo ∈ e := by
          by_contra hnot
          have hsub : e ⊆ (W012_hi D) := fun z hz => by
            have hzW := heW hz; by_contra hnhi
            have hzlo : z ∈ (W012_lo D) := mem_filter.mpr ⟨hzW, by cases h : (V0Rec.isHi ((v0Of D) z)); rfl; exact absurd (mem_filter.mpr ⟨hzW, h⟩) hnhi⟩
            rw [hwlo_eq, mem_singleton] at hzlo; exact hnot (hzlo ▸ hz)
          have heq : e = {w1, w2} := (eq_of_subset_of_card_le (hhi_eq ▸ hsub) (by rw [card_pair hw12, h2]))
          exact hnot12 (heq ▸ heR)
        obtain ⟨v, hve, hne⟩ : ∃ v ∈ e, v ≠ wlo := by
          have : 0 < (e.erase wlo).card := by rw [card_erase_of_mem hwlo_e, h2]; omega
          obtain ⟨v, hv⟩ := card_pos.mp this; exact ⟨v, (mem_erase.mp hv).2, (mem_erase.mp hv).1⟩
        have heq : e = {wlo, v} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = wlo ∨ z = v by simpa using hz) with rfl | rfl; exact hwlo_e; exact hve)
          (by rw [card_pair hne.symm, h2])).symm
        exact ⟨v, mem_inter.mpr ⟨mem_nb.mpr (heq ▸ heR), heW hve⟩, heq.symm⟩
    have h2sc0 : ∑ w ∈ (W012 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card = 2 * (sc D) 0 := by
      have h1 : ∀ w ∈ (W012 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card =
          (((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2).filter fun e => w ∈ e).card := fun w hw => by
        refine card_nbij (fun v => ({w, v} : B)) ?_ ?_ ?_
        · intro v hv; obtain ⟨hnb, hvW⟩ := mem_inter.mp hv; have he := mem_nb.mp hnb; have hne := mem_pair_ne (mem_sdiff.mp he).1
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨he, ?_⟩, by simp⟩
          rw [inter_eq_left.mpr (by intro z hz; rcases (show z = w ∨ z = v by simpa using hz) with rfl | rfl; exact hw; exact hvW), card_pair hne]
        · intro v1 h1 v2 h2 heq
          have hne := mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).1
          dsimp only at heq; have hm : v1 ∈ ({w, v2} : B) := heq ▸ (by simp : v1 ∈ ({w, v1} : B)); exact (show v1 = w ∨ v1 = v2 by simpa using hm).resolve_left hne.symm
        · intro e he; obtain ⟨heF, hwe⟩ := mem_filter.mp he; obtain ⟨heR, he2⟩ := mem_filter.mp heF
          have hsub : e ⊆ (W012 D) := subset_of_card_inter_eq (by rw [he2, pair2 (mem_sdiff.mp heR).1])
          obtain ⟨v, hve, hne⟩ : ∃ v ∈ e, v ≠ w := by
            have : 0 < (e.erase w).card := by rw [card_erase_of_mem hwe, pair2 (mem_sdiff.mp heR).1]; omega
            obtain ⟨v, hv⟩ := card_pos.mp this; exact ⟨v, (mem_erase.mp hv).2, (mem_erase.mp hv).1⟩
          have heq : e = {w, v} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = v by simpa using hz) with rfl | rfl; exact hwe; exact hve)
            (by rw [card_pair hne.symm, pair2 (mem_sdiff.mp heR).1])).symm
          exact ⟨v, mem_inter.mpr ⟨mem_nb.mpr (heq ▸ heR), hsub hve⟩, heq.symm⟩
      rw [sum_congr rfl h1]; change ∑ x ∈ (W012 D), (((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2).filter fun e => x ∈ id e).card = _; rw [dbl_count_mem _ (W012 D) id]; dsimp only [id]
      calc _ = ∑ _e ∈ (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2, 2 := sum_congr rfl fun e he => (mem_filter.mp he).2
        _ = 2 * (sc D) 0 := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
    have hsp := (SubA2State.W012_split D) (fun w => (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card)
    rw [h2sc0, hwlo_eq, sum_singleton, hnb_lo] at hsp; change _ = (sc D) 19 + _ at hsp; omega
  have hP2c : (((W012 D).powersetCard 2).erase {w1, w2}).card = 2 := by
    have hm : ({w1, w2} : B) ∈ (W012 D).powersetCard 2 := mem_powersetCard.mpr ⟨by intro z hz; rcases (show z = w1 ∨ z = w2 by simpa using hz) with rfl | rfl; exact hw1; exact hw2, card_pair hw12⟩
    rw [card_erase_of_mem hm, card_powersetCard, (SubA2State.card_W012 D)]; decide
  -- Helper for UM0_TDO2 and UM0_CRO2!
  have hTo_gen : ∀ (P : V4Rec → Prop) [DecidablePred P] (val : I → Nat),
      (∀ o ∈ (O_cols D), (V4Rec.cw012t ((v4Of D) o)) = 1 → P ((v4Of D) o) →
        ∃ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012 D)).card = 2 ∧
          ((T.1 ∩ (W012_hi D)).card = 2 ∧ 2 ≤ val o ∨ (T.1 ∩ (W012_hi D)).card = 1 ∧ 1 ≤ val o ∧ T.1 ∩ (W012 D) ∈ ((W012 D).powersetCard 2).erase {w1, w2})) →
      (sc D) 0 + 2 * ((O_cols D).filter fun o => (V4Rec.cw012t ((v4Of D) o)) = 1 ∧ P ((v4Of D) o)).card ≤ 2 + ∑ o ∈ (O_cols D), val o := by
    intro P _ val hP
    let Oc := (O_cols D).filter fun o => (V4Rec.cw012t ((v4Of D) o)) = 1 ∧ P ((v4Of D) o)
    let Oa := Oc.filter fun o => ∃ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012 D)).card = 2 ∧ (T.1 ∩ (W012_hi D)).card = 2
    let Ob := Oc.filter fun o => ¬ ∃ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012 D)).card = 2 ∧ (T.1 ∩ (W012_hi D)).card = 2
    have hpart : Oc.card = Oa.card + Ob.card := (card_filter_add_card_filter_not ..).symm
    have hval_ge : 2 * Oa.card + Ob.card ≤ ∑ o ∈ (O_cols D), val o := by
      have hd : Disjoint Oa Ob := by rw [disjoint_left]; intro o a b; exact (mem_filter.mp b).2 (mem_filter.mp a).2
      have hsum : 2 * Oa.card + Ob.card = (∑ _o ∈ Oa, 2) + ∑ _o ∈ Ob, 1 := by simp [sum_const, smul_eq_mul, mul_comm]
      rw [hsum]
      have h1 : ∑ _o ∈ Oa, 2 ≤ ∑ o ∈ Oa, val o := sum_le_sum fun o ho => by
        have hOc := (mem_filter.mp ho).1
        obtain ⟨T, hTm, hT2, hcas⟩ := hP o (mem_filter.mp hOc).1 (mem_filter.mp hOc).2.1 (mem_filter.mp hOc).2.2
        rcases hcas with ⟨_, h2⟩ | ⟨h1, _, _⟩
        · exact h2
        · exfalso; obtain ⟨T', hT'm, hT'2, hT'hi⟩ := (mem_filter.mp ho).2
          have hTne : T = T' := by
            by_contra hne
            have hcw : (V4Rec.cw012t ((v4Of D) o)) = ∑ Z ∈ cblk (SubA2State.c D) o, c2 (Z.1 ∩ (W012 D)).card := ((SubA2State.v4Of_spec D) (mem_filter.mp hOc).1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            have h1' : 1 ≤ c2 (T.1 ∩ (W012 D)).card := by rw [hT2]; decide
            have h2' : 1 ≤ c2 (T'.1 ∩ (W012 D)).card := by rw [hT'2]; decide
            have hge2 : 2 ≤ ∑ Z ∈ cblk (SubA2State.c D) o, c2 (Z.1 ∩ (W012 D)).card := by
              have hsub : ({T, T'} : Finset _) ⊆ cblk (SubA2State.c D) o := by intro Z hZ; rcases (show Z = T ∨ Z = T' by simpa using hZ) with rfl | rfl; exact hTm; exact hT'm
              have := sum_le_sum_of_subset_of_nonneg (f := fun Z : ↑(Triples (SubA2State.M D)) => c2 (Z.1 ∩ (W012 D)).card) hsub fun _ _ _ => Nat.zero_le _
              rw [sum_pair hne] at this; omega
            have := (mem_filter.mp hOc).2.1; omega
          subst hTne; omega
      have h2 : ∑ _o ∈ Ob, 1 ≤ ∑ o ∈ Ob, val o := sum_le_sum fun o ho => by
        have hOc := (mem_filter.mp ho).1
        obtain ⟨T, hTm, hT2, hcas⟩ := hP o (mem_filter.mp hOc).1 (mem_filter.mp hOc).2.1 (mem_filter.mp hOc).2.2
        rcases hcas with ⟨hhi, h2⟩ | ⟨_, h1, _⟩
        · exact ((mem_filter.mp ho).2 ⟨T, hTm, hT2, hhi⟩).elim
        · exact h1
      exact (Nat.add_le_add h1 h2).trans (by rw [← sum_union hd]; exact sum_le_sum_of_subset_of_nonneg (union_subset ((filter_subset _ _).trans (filter_subset _ _)) ((filter_subset _ _).trans (filter_subset _ _))) fun _ _ _ => Nat.zero_le _)
    have hpack_b : (sc D) 0 + Ob.card ≤ 2 := by
      let P2 := ((W012 D).powersetCard 2).erase {w1, w2}
      let E0 := (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2
      have hOb_wit : ∀ o ∈ Ob, ∃ T ∈ cblk (SubA2State.c D) o, T.1 ∩ (W012 D) ∈ P2 := fun o ho => by
        have hOc := (mem_filter.mp ho).1
        obtain ⟨T, hTm, hT2, hcas⟩ := hP o (mem_filter.mp hOc).1 (mem_filter.mp hOc).2.1 (mem_filter.mp hOc).2.2
        rcases hcas with ⟨hhi, _⟩ | ⟨_, _, hmem⟩
        · exact ((mem_filter.mp ho).2 ⟨T, hTm, hT2, hhi⟩).elim
        · exact ⟨T, hTm, hmem⟩
      let S_Ob := Ob.image fun o => if h : o ∈ Ob then (Classical.choose (hOb_wit o h)).1 ∩ (W012 D) else ∅
      have hE0_sub : E0 ⊆ P2 := fun e he => mem_erase.mpr ⟨fun h => hnot12 (h ▸ (mem_filter.mp he).1),
        mem_powersetCard.mpr ⟨subset_of_card_inter_eq (by rw [(mem_filter.mp he).2, pair2 (mem_sdiff.mp (mem_filter.mp he).1).1]),
          pair2 (mem_sdiff.mp (mem_filter.mp he).1).1⟩⟩
      have hOb_sub : S_Ob ⊆ P2 := fun e he => by obtain ⟨o, ho, rfl⟩ := mem_image.mp he; rw [dif_pos ho]; exact (Classical.choose_spec (hOb_wit o ho)).2
      have hd_EO : Disjoint E0 S_Ob := by
        rw [disjoint_left]; intro e a b; obtain ⟨o, ho, rfl⟩ := mem_image.mp b; rw [dif_pos ho] at a
        obtain ⟨hTm, hP2⟩ := Classical.choose_spec (hOb_wit o ho)
        have h2 := (mem_powersetCard.mp (mem_erase.mp hP2).2).2
        have h3 := (mem_filter.mp (Classical.choose (hOb_wit o ho)).2).2
        have hne : (Classical.choose (hOb_wit o ho)).1 ∩ (W012 D) ≠ (Classical.choose (hOb_wit o ho)).1 := fun h => by rw [h] at h2; omega
        have hlin := QuadFrame.linear (SubA2State.hL D) _ (QuadCore.subset (SubA2State.hM D) (mem_filter.mp (mem_sdiff.mp (mem_filter.mp a).1).1).1)
          (Classical.choose (hOb_wit o ho)).1 (QuadCore.subset (SubA2State.hM D) (mem_filter.mp (Classical.choose (hOb_wit o ho)).2).1) hne
        have := card_le_card (subset_inter (Subset.rfl : (Classical.choose (hOb_wit o ho)).1 ∩ (W012 D) ⊆ _) (inter_subset_left : (Classical.choose (hOb_wit o ho)).1 ∩ (W012 D) ⊆ _)); omega
      have hOb_inj : Ob.card = S_Ob.card := by
        symm; refine card_image_of_injOn fun o1 h1 o2 h2 heq => ?_
        rw [dif_pos (mem_coe.mp h1), dif_pos (mem_coe.mp h2)] at heq
        obtain ⟨hT1, hP1⟩ := Classical.choose_spec (hOb_wit o1 (mem_coe.mp h1))
        obtain ⟨hT2, _⟩ := Classical.choose_spec (hOb_wit o2 (mem_coe.mp h2))
        have h2c := (mem_powersetCard.mp (mem_erase.mp hP1).2).2
        have hTeq : Classical.choose (hOb_wit o1 (mem_coe.mp h1)) = Classical.choose (hOb_wit o2 (mem_coe.mp h2)) := by
          apply Subtype.ext; by_contra hne
          have hlin := QuadFrame.linear (SubA2State.hL D) _ (QuadCore.subset (SubA2State.hM D) (mem_filter.mp (Classical.choose (hOb_wit o1 (mem_coe.mp h1))).2).1)
            _ (QuadCore.subset (SubA2State.hM D) (mem_filter.mp (Classical.choose (hOb_wit o2 (mem_coe.mp h2))).2).1) hne
          have := card_le_card (subset_inter (inter_subset_left : (Classical.choose (hOb_wit o1 (mem_coe.mp h1))).1 ∩ (W012 D) ⊆ _) (heq ▸ (inter_subset_left : (Classical.choose (hOb_wit o2 (mem_coe.mp h2))).1 ∩ (W012 D) ⊆ _))); omega
        rw [← (mem_filter.mp hT1).2, ← (mem_filter.mp hT2).2, hTeq]
      have hle := card_le_card (union_subset hE0_sub hOb_sub)
      rw [card_union_of_disjoint hd_EO, ← hOb_inj, hP2c] at hle; exact hle
    change (sc D) 0 + 2 * Oc.card ≤ 2 + _; omega
  refine ⟨hsc19_eq_sc0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- UM0_TDO2
    have h16 : (sc D) 16 = ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_hi D)).card :=
      ((SubA2State.sum_cblk_inter_eq_sum_ti D) (O_cols D) (W012_hi D)).symm
    rw [h16]
    have h := hTo_gen (fun _ => True) (fun o => ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_hi D)).card) fun o ho hcw1 _ => by
      have hcw : (V4Rec.cw012t ((v4Of D) o)) = ∑ Z ∈ cblk (SubA2State.c D) o, c2 (Z.1 ∩ (W012 D)).card := ((SubA2State.v4Of_spec D) ho).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [hcw1] at hcw
      obtain ⟨T, hTm, hTc⟩ := exists_ne_zero_of_sum_ne_zero (by omega : ∑ T ∈ cblk (SubA2State.c D) o, c2 (T.1 ∩ (W012 D)).card ≠ 0)
      have hT2 : (T.1 ∩ (W012 D)).card = 2 := by
        have hle3 : (T.1 ∩ (W012 D)).card ≤ 3 := (card_le_card inter_subset_right).trans (Nat.le_of_eq (SubA2State.card_W012 D))
        have hle1 : c2 (T.1 ∩ (W012 D)).card ≤ 1 := by
          have := single_le_sum (fun Z _ => Nat.zero_le (c2 (Z.1 ∩ (W012 D)).card)) hTm; omega
        have hTc' : 1 ≤ c2 (T.1 ∩ (W012 D)).card := Nat.pos_of_ne_zero hTc; revert hTc' hle1 hle3; generalize (T.1 ∩ (W012 D)).card = k; intro h1 h2 h3; interval_cases k <;> first | rfl | (exfalso; revert h1 h2 h3; decide)
      have hsp : (T.1 ∩ (W012 D)).card = (T.1 ∩ (W012_hi D)).card + (T.1 ∩ (W012_lo D)).card := by
        rw [← card_union_of_disjoint (by rw [disjoint_left]; intro z a b; have x := (mem_filter.mp (mem_inter.mp a).2).2; have y := (mem_filter.mp (mem_inter.mp b).2).2; simp [x] at y)]
        congr 1; ext z; simp only [mem_inter, mem_union, W012_hi, W012_lo, mem_filter]; exact ⟨fun ⟨a, b⟩ => by cases h : (V0Rec.isHi ((v0Of D) z)); exact Or.inr ⟨a, b, rfl⟩; exact Or.inl ⟨a, b, rfl⟩, fun h => h.elim (fun ⟨a, b, _⟩ => ⟨a, b⟩) (fun ⟨a, b, _⟩ => ⟨a, b⟩)⟩
      have hlo_le1 : (T.1 ∩ (W012_lo D)).card ≤ 1 := (card_le_card inter_subset_right).trans (by rw [hwlo_eq, card_singleton])
      have hsing := single_le_sum (fun Z _ => Nat.zero_le (Z.1 ∩ (W012_hi D)).card) hTm
      refine ⟨T, hTm, hT2, ?_⟩
      by_cases hhi2 : (T.1 ∩ (W012_hi D)).card = 2
      · left; exact ⟨hhi2, by omega⟩
      · right; refine ⟨by omega, by omega, mem_erase.mpr ⟨fun heq => ?_, mem_powersetCard.mpr ⟨inter_subset_right, hT2⟩⟩⟩
        have : (T.1 ∩ (W012_hi D)).card = 2 := by
          have hsub : ({w1, w2} : B) ⊆ T.1 ∩ (W012_hi D) := fun z hz => mem_inter.mpr ⟨(mem_inter.mp (heq ▸ hz)).1, hhi_eq ▸ hz⟩
          have := card_le_card hsub; rw [card_pair hw12] at this; omega
        omega
    simpa only [and_true] using h
  · -- UM0_CRO2
    have h18 : (sc D) 18 = ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card := rfl
    rw [h18]
    exact hTo_gen (fun r => (V4Rec.cwCrt r) = 2) (fun o => ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card) fun o ho hcw1 hcr2 => by
      have hcw : (V4Rec.cw012t ((v4Of D) o)) = ∑ Z ∈ cblk (SubA2State.c D) o, c2 (Z.1 ∩ (W012 D)).card := ((SubA2State.v4Of_spec D) ho).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [hcw1] at hcw
      have hcr : (V4Rec.cwCrt ((v4Of D) o)) = ∑ Z ∈ cblk (SubA2State.c D) o, (Z.1 ∩ (W012 D)).card * (Z.1 ∩ (W34 D)).card := ((SubA2State.v4Of_spec D) ho).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [hcr2] at hcr
      obtain ⟨T, hTm, hTc⟩ := exists_ne_zero_of_sum_ne_zero (by omega : ∑ T ∈ cblk (SubA2State.c D) o, c2 (T.1 ∩ (W012 D)).card ≠ 0)
      have hT2 : (T.1 ∩ (W012 D)).card = 2 := by
        have hle3 : (T.1 ∩ (W012 D)).card ≤ 3 := (card_le_card inter_subset_right).trans (Nat.le_of_eq (SubA2State.card_W012 D))
        have hle1 : c2 (T.1 ∩ (W012 D)).card ≤ 1 := (single_le_sum (fun Z _ => Nat.zero_le (c2 (Z.1 ∩ (W012 D)).card)) hTm).trans (by omega)
        have hTc' : 1 ≤ c2 (T.1 ∩ (W012 D)).card := Nat.pos_of_ne_zero hTc; revert hTc' hle1 hle3; generalize (T.1 ∩ (W012 D)).card = k; intro h1 h2 h3; interval_cases k <;> first | rfl | (exfalso; revert h1 h2 h3; decide)
      -- Since csz o ≤ 2 and all other blocks Z ≠ T have (Z ∩ W012).card ≤ 1 and (Z ∩ W34).card ≤ 1, T MUST have (T ∩ W34).card = 1!
      have hT34 : (T.1 ∩ (W34 D)).card = 1 := by
        have hle1 : ∀ Z ∈ cblk (SubA2State.c D) o, (Z.1 ∩ (W34 D)).card ≤ 1 := fun Z hZ => (SubA2State.triple_le1_W34 D) (fun h => (SubA2State.c0_not_O D) (by rwa [← (mem_filter.mp hZ).2, h] at ho))
        have hTle := hle1 T hTm
        by_contra hne1
        have hT0 : (T.1 ∩ (W34 D)).card = 0 := by omega
        have hcsz2 : (cblk (SubA2State.c D) o).card ≤ 2 := by
          have := suba2_c01_csz (SubA2State.hM D) (SubA2State.hno6 D) (SubA2State.hc D) (SubA2State.hbal D) (SubA2Frame.hTx_eq (SubA2State.F D)) (SubA2Frame.hTxc (SubA2State.F D)) (SubA2State.hcsz1 D) (SubA2Frame.hx_not (SubA2State.F D))
          have hmem := ((SubA2State.v4Of_spec D) ho).1
          -- Even simpler: (cblk D.c o).erase T has card ≤ 1!
          have hne_c0 : o ≠ (SubA2Frame.i3 (SubA2State.F D)) := fun h => (SubA2State.c0_not_O D) (by change (SubA2Frame.i3 (SubA2State.F D)) ∈ (O_cols D); rw [← h]; exact ho)
          exact this.2.2.2.2 o hne_c0
        have hrest : ∑ Z ∈ (cblk (SubA2State.c D) o).erase T, (Z.1 ∩ (W012 D)).card * (Z.1 ∩ (W34 D)).card ≤ 1 := by
          have hcard1 : ((cblk (SubA2State.c D) o).erase T).card ≤ 1 := by rw [card_erase_of_mem hTm]; omega
          calc _ ≤ ∑ _Z ∈ (cblk (SubA2State.c D) o).erase T, 1 := sum_le_sum fun Z hZ => by
                have hZm := (mem_erase.mp hZ).2; have hZne := (mem_erase.mp hZ).1
                have hZ0 : c2 (Z.1 ∩ (W012 D)).card = 0 := by
                  have hadd := add_sum_erase (cblk (SubA2State.c D) o) (fun X => c2 (X.1 ∩ (W012 D)).card) hTm
                  have hs := single_le_sum (fun X _ => Nat.zero_le (c2 (X.1 ∩ (W012 D)).card)) hZ
                  have : c2 (T.1 ∩ (W012 D)).card = 1 := by rw [hT2]; decide
                  omega
                have hZle1 : (Z.1 ∩ (W012 D)).card ≤ 1 := by have hle3 := (card_le_card (inter_subset_right : Z.1 ∩ (W012 D) ⊆ (W012 D))).trans (Nat.le_of_eq (SubA2State.card_W012 D)); revert hZ0 hle3; generalize (Z.1 ∩ (W012 D)).card = k; intro h1 h3; interval_cases k <;> simp [c2] at h1 <;> omega
                have hZ34 := hle1 Z hZm; nlinarith
            _ = ((cblk (SubA2State.c D) o).erase T).card := by rw [sum_const, smul_eq_mul, mul_one]
            _ ≤ 1 := hcard1
        have hadd := add_sum_erase (cblk (SubA2State.c D) o) (fun X => (X.1 ∩ (W012 D)).card * (X.1 ∩ (W34 D)).card) hTm
        rw [hT0, mul_zero, zero_add] at hadd; omega
      have hsp : (T.1 ∩ (W012 D)).card = (T.1 ∩ (W012_hi D)).card + (T.1 ∩ (W012_lo D)).card := by
        rw [← card_union_of_disjoint (by rw [disjoint_left]; intro z a b; have x := (mem_filter.mp (mem_inter.mp a).2).2; have y := (mem_filter.mp (mem_inter.mp b).2).2; simp [x] at y)]
        congr 1; ext z; simp only [mem_inter, mem_union, W012_hi, W012_lo, mem_filter]; exact ⟨fun ⟨a, b⟩ => by cases h : (V0Rec.isHi ((v0Of D) z)); exact Or.inr ⟨a, b, rfl⟩; exact Or.inl ⟨a, b, rfl⟩, fun h => h.elim (fun ⟨a, b, _⟩ => ⟨a, b⟩) (fun ⟨a, b, _⟩ => ⟨a, b⟩)⟩
      have hlo_le1 : (T.1 ∩ (W012_lo D)).card ≤ 1 := (card_le_card inter_subset_right).trans (by rw [hwlo_eq, card_singleton])
      have hsing := single_le_sum (fun Z _ => Nat.zero_le ((Z.1 ∩ (W012_hi D)).card * (Z.1 ∩ (W34 D)).card)) hTm
      rw [hT34, mul_one] at hsing
      refine ⟨T, hTm, hT2, ?_⟩
      by_cases hhi2 : (T.1 ∩ (W012_hi D)).card = 2
      · left; exact ⟨hhi2, by omega⟩
      · right; refine ⟨by omega, by omega, mem_erase.mpr ⟨fun heq => ?_, mem_powersetCard.mpr ⟨inter_subset_right, hT2⟩⟩⟩
        have : (T.1 ∩ (W012_hi D)).card = 2 := by
          have hsub : ({w1, w2} : B) ⊆ T.1 ∩ (W012_hi D) := fun z hz => mem_inter.mpr ⟨(mem_inter.mp (heq ▸ hz)).1, hhi_eq ▸ hz⟩
          have := card_le_card hsub; rw [card_pair hw12] at this; omega
        omega
  · -- UM0_E2: sc 0 ≤ r(wlo)
    have h4 := (SubA2State.ub_rw_cr_sound D).2.2.2.2.2.2.2.2.2.1
    have hle : ∑ w ∈ (W012_lo D), min 2 (V0Rec.r ((v0Of D) w)) ≤ ∑ w ∈ (W012_lo D), (V0Rec.r ((v0Of D) w)) := sum_le_sum fun w _ => min_le_right _ _
    omega
  · -- UM0_V11
    have hflc := (SubA2State.ub_rw_cr_sound D).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hnhw2] at hflc
    -- Actually in ub_rw_cr_sound, UB_F_LO_CR bounded (sc 1 - sc 20) ≤ r(wlo), while here we have (sc 1 - sc 20) + sc 0 ≤ r(wlo)!
    -- Prove directly: sc 20 + sc 17 + sc 18 ≤ 4, (sc 1 - sc 20) + sc 0 ≤ r(wlo), and lo-triples ≤ td(wlo)!
    have h1 := (SubA2State.ub_rw_cr_sound D).2.2.1; rw [hnhw2] at h1
    have hlo_r : ((sc D) 1 - (sc D) 20) + (sc D) 0 ≤ (V0Rec.r ((v0Of D) wlo)) := by
      have hsc1 := (SubA2State.sc1_eq_sum_W012 D); rw [(SubA2State.W012_split D), hwlo_eq, sum_singleton] at hsc1
      have hsc0_nb : (sc D) 0 = (nb (remaining (SubA2State.M D) (SubA2State.A D)) wlo ∩ (W012 D)).card := by
        have h2sc0 : ∑ w ∈ (W012 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card = 2 * (sc D) 0 := by
          have h1' : ∀ w ∈ (W012 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card =
              (((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2).filter fun e => w ∈ e).card := fun w hw => by
            refine card_nbij (fun v => ({w, v} : B)) ?_ ?_ ?_
            · intro v hv; obtain ⟨hnb, hvW⟩ := mem_inter.mp hv; have he := mem_nb.mp hnb; have hne := mem_pair_ne (mem_sdiff.mp he).1
              refine mem_filter.mpr ⟨mem_filter.mpr ⟨he, ?_⟩, by simp⟩
              rw [inter_eq_left.mpr (by intro z hz; rcases (show z = w ∨ z = v by simpa using hz) with rfl | rfl; exact hw; exact hvW), card_pair hne]
            · intro v1 h1 v2 h2 heq
              have hne := mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).1
              dsimp only at heq; have hm : v1 ∈ ({w, v2} : B) := heq ▸ (by simp : v1 ∈ ({w, v1} : B)); exact (show v1 = w ∨ v1 = v2 by simpa using hm).resolve_left hne.symm
            · intro e he; obtain ⟨heF, hwe⟩ := mem_filter.mp he; obtain ⟨heR, he2⟩ := mem_filter.mp heF
              have hsub : e ⊆ (W012 D) := subset_of_card_inter_eq (by rw [he2, pair2 (mem_sdiff.mp heR).1])
              obtain ⟨v, hve, hne⟩ : ∃ v ∈ e, v ≠ w := by
                have : 0 < (e.erase w).card := by rw [card_erase_of_mem hwe, pair2 (mem_sdiff.mp heR).1]; omega
                obtain ⟨v, hv⟩ := card_pos.mp this; exact ⟨v, (mem_erase.mp hv).2, (mem_erase.mp hv).1⟩
              have heq : e = {w, v} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = v by simpa using hz) with rfl | rfl; exact hwe; exact hve)
                (by rw [card_pair hne.symm, pair2 (mem_sdiff.mp heR).1])).symm
              exact ⟨v, mem_inter.mpr ⟨mem_nb.mpr (heq ▸ heR), hsub hve⟩, heq.symm⟩
          rw [sum_congr rfl h1']; change ∑ x ∈ (W012 D), (((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2).filter fun e => x ∈ id e).card = _; rw [dbl_count_mem _ (W012 D) id]; dsimp only [id]
          calc _ = ∑ _e ∈ (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2, 2 := sum_congr rfl fun e he => (mem_filter.mp he).2
            _ = 2 * (sc D) 0 := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
        have hsp := (SubA2State.W012_split D) (fun w => (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card)
        rw [h2sc0, hwlo_eq, sum_singleton] at hsp; change _ = (sc D) 19 + _ at hsp; omega
      have hd : Disjoint (nb (remaining (SubA2State.M D) (SubA2State.A D)) wlo ∩ (W34 D)) (nb (remaining (SubA2State.M D) (SubA2State.A D)) wlo ∩ (W012 D)) :=
        (SubA2State.disj_W012_W34 D).symm.mono inter_subset_right inter_subset_right
      have hle := (card_union_of_disjoint hd).symm ▸ (card_le_card (union_subset inter_subset_left inter_subset_left)).trans
        (Nat.le_of_eq (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) wlo))
      change _ ≤ (V0Rec.r ((v0Of D) wlo)) at hle
      change (sc D) 1 = (sc D) 20 + _ at hsc1; omega
    -- Reuse the lo-triples bound ≤ td(wlo) from UB_F_LO_CR!
    have hlo_td : (∑ f ∈ (F_cols D), ((V3Rec.cwCrt ((v3Of D) f)) + if (V3Rec.cwCrt ((v3Of D) f)) = 0 then ((V3Rec.w012t ((v3Of D) f)) + (V3Rec.py1 ((v3Of D) f)) - 2) else 0)) +
        (∑ o ∈ (O_cols D), (V4Rec.cwCrt ((v4Of D) o))) ≤ (sc D) 17 + (sc D) 18 + (V0Rec.td ((v0Of D) wlo)) := by
      have hW012_sp : ∀ b : B, (b ∩ (W012 D)).card = (b ∩ (W012_hi D)).card + (b ∩ (W012_lo D)).card := fun b => by
        rw [← card_union_of_disjoint (by rw [disjoint_left]; intro z a c; have x := (mem_filter.mp (mem_inter.mp a).2).2; have y := (mem_filter.mp (mem_inter.mp c).2).2; simp [x] at y)]
        congr 1; ext z; simp only [mem_inter, mem_union, W012_hi, W012_lo, mem_filter]; exact ⟨fun ⟨a, b⟩ => by cases h : (V0Rec.isHi ((v0Of D) z)); exact Or.inr ⟨a, b, rfl⟩; exact Or.inl ⟨a, b, rfl⟩, fun h => h.elim (fun ⟨a, b, _⟩ => ⟨a, b⟩) (fun ⟨a, b, _⟩ => ⟨a, b⟩)⟩
      have hF_sp : ∀ f ∈ (F_cols D), (V3Rec.cwCrt ((v3Of D) f)) + (if (V3Rec.cwCrt ((v3Of D) f)) = 0 then ((V3Rec.w012t ((v3Of D) f)) + (V3Rec.py1 ((v3Of D) f)) - 2) else 0) ≤
          (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card) + ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_lo D)).card := fun f hf => by
        by_cases h0 : (V3Rec.cwCrt ((v3Of D) f)) = 0
        · rw [h0, if_pos rfl, zero_add]
          have hhi := (SubA2State.f_cblk_hi_le_nhw_sub_py1 D) hf (W012_hi D) Subset.rfl (fun _ => True); simp only [filter_true, hnhw2] at hhi
          have hpy : (V3Rec.py1 ((v3Of D) f)) ≤ 2 := by
            have hle := (SubA2State.hg3_mem D) ((finEnum (F_cols D) (SubA2State.card_F D)).symm ⟨f, hf⟩)
            have : (g3 D) ((finEnum (F_cols D) (SubA2State.card_F D)).symm ⟨f, hf⟩) = (v3Of D) f := by unfold g3; simp
            rw [this] at hle; have := Nat.ble_eq.mp (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hle).2).1; omega
          have hsp : (V3Rec.w012t ((v3Of D) f)) = (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_hi D)).card) + ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_lo D)).card := by
            rw [(SubA2State.v3_w012t_eq D) hf, ← sum_add_distrib]; exact sum_congr rfl fun T _ => hW012_sp T.1
          omega
        · rw [if_neg h0, add_zero, ((SubA2State.v3Of_spec D) hf).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← sum_add_distrib]
          refine sum_le_sum fun T hT => ?_
          have h1 := (SubA2State.triple_le1_W34 D) (fun h => (SubA2State.c0_not_F D) (by rwa [← (mem_filter.mp hT).2, h] at hf))
          change (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card ≤ _; rw [hW012_sp T.1, add_mul]; nlinarith
      have hO_sp : ∀ o ∈ (O_cols D), (V4Rec.cwCrt ((v4Of D) o)) ≤
          (∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card) + ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_lo D)).card := fun o ho => by
        rw [((SubA2State.v4Of_spec D) ho).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← sum_add_distrib]
        refine sum_le_sum fun T hT => ?_
        have h1 := (SubA2State.triple_le1_W34 D) (fun h => (SubA2State.c0_not_O D) (by rwa [← (mem_filter.mp hT).2, h] at ho))
        change (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card ≤ _; rw [hW012_sp T.1, add_mul]; nlinarith
      have htot := Nat.add_le_add (sum_le_sum hF_sp) (sum_le_sum hO_sp)
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, (SubA2State.sum_cblk_inter_eq_sum_ti D) (F_cols D) (W012_lo D), (SubA2State.sum_cblk_inter_eq_sum_ti D) (O_cols D) (W012_lo D),
          hwlo_eq, sum_singleton, sum_singleton] at htot
      have htd_lo : ((ti (M := (SubA2State.M D)) wlo).filter fun T => (SubA2State.c D) T ∈ (F_cols D)).card + ((ti (M := (SubA2State.M D)) wlo).filter fun T => (SubA2State.c D) T ∈ (O_cols D)).card ≤ (V0Rec.td ((v0Of D) wlo)) := by
        have hd : Disjoint ((ti (M := (SubA2State.M D)) wlo).filter fun T => (SubA2State.c D) T ∈ (F_cols D)) ((ti (M := (SubA2State.M D)) wlo).filter fun T => (SubA2State.c D) T ∈ (O_cols D)) := by
          rw [disjoint_left]; intro T a b; have b' := (mem_filter.mp b).2; exact (mem_sdiff.mp (mem_filter.mp a).2).2 (by simp only [O_cols, mem_insert, mem_singleton] at b' ⊢; rcases b' with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)))
        rw [← card_union_of_disjoint hd]; exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (Nat.le_of_eq (ti_card (M := (SubA2State.M D)) wlo))
      have hsplit_lhs : (∑ f ∈ (F_cols D), ((V3Rec.cwCrt ((v3Of D) f)) + if (V3Rec.cwCrt ((v3Of D) f)) = 0 then (V3Rec.w012t ((v3Of D) f)) + (V3Rec.py1 ((v3Of D) f)) - 2 else 0)) =
          (∑ f ∈ (F_cols D), (V3Rec.cwCrt ((v3Of D) f))) + ∑ f ∈ (F_cols D), (if (V3Rec.cwCrt ((v3Of D) f)) = 0 then (V3Rec.w012t ((v3Of D) f)) + (V3Rec.py1 ((v3Of D) f)) - 2 else 0) := sum_add_distrib
      change _ ≤ ((sc D) 17 + _) + ((sc D) 18 + _) at htot; omega
    have h20_1 := (SubA2State.ub_rw_cr_sound D).2.1
    rw [hwlo_eq, sum_singleton]; omega
  · -- UM0_CR2
    have h20 : (sc D) 20 ≤ ∑ w ∈ (W34 D), if 1 ≤ (V1Rec.r ((v1Of D) w)) then 2 else 0 := by
      rw [(SubA2State.sc20_eq_sum_W34 D)]; refine sum_le_sum fun w _ => ?_
      have hle2 : (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012_hi D)).card ≤ 2 := (card_le_card inter_subset_right).trans (Nat.le_of_eq hnhw2)
      have hler : (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012_hi D)).card ≤ (V1Rec.r ((v1Of D) w)) :=
        (card_le_card inter_subset_left).trans (Nat.le_of_eq (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) w))
      split_ifs <;> omega
    have hlo_r : ((sc D) 1 - (sc D) 20) + (sc D) 0 ≤ ∑ w ∈ (W012_lo D), (V0Rec.r ((v0Of D) w)) := by
      rw [hwlo_eq, sum_singleton]
      have hsc1 := (SubA2State.sc1_eq_sum_W012 D); rw [(SubA2State.W012_split D), hwlo_eq, sum_singleton] at hsc1
      have h4 := (SubA2State.ub_rw_cr_sound D).2.2.2.2.2.2.2.2.2.1
      have hnb_lo : (sc D) 0 = (nb (remaining (SubA2State.M D) (SubA2State.A D)) wlo ∩ (W012 D)).card := by
        have h2sc0 : ∑ w ∈ (W012 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card = 2 * (sc D) 0 := by
          have h1' : ∀ w ∈ (W012 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card =
              (((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2).filter fun e => w ∈ e).card := fun w hw => by
            refine card_nbij (fun v => ({w, v} : B)) ?_ ?_ ?_
            · intro v hv; obtain ⟨hnb, hvW⟩ := mem_inter.mp hv; have he := mem_nb.mp hnb; have hne := mem_pair_ne (mem_sdiff.mp he).1
              refine mem_filter.mpr ⟨mem_filter.mpr ⟨he, ?_⟩, by simp⟩
              rw [inter_eq_left.mpr (by intro z hz; rcases (show z = w ∨ z = v by simpa using hz) with rfl | rfl; exact hw; exact hvW), card_pair hne]
            · intro v1 h1 v2 h2 heq
              have hne := mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).1
              dsimp only at heq; have hm : v1 ∈ ({w, v2} : B) := heq ▸ (by simp : v1 ∈ ({w, v1} : B)); exact (show v1 = w ∨ v1 = v2 by simpa using hm).resolve_left hne.symm
            · intro e he; obtain ⟨heF, hwe⟩ := mem_filter.mp he; obtain ⟨heR, he2⟩ := mem_filter.mp heF
              have hsub : e ⊆ (W012 D) := subset_of_card_inter_eq (by rw [he2, pair2 (mem_sdiff.mp heR).1])
              obtain ⟨v, hve, hne⟩ : ∃ v ∈ e, v ≠ w := by
                have : 0 < (e.erase w).card := by rw [card_erase_of_mem hwe, pair2 (mem_sdiff.mp heR).1]; omega
                obtain ⟨v, hv⟩ := card_pos.mp this; exact ⟨v, (mem_erase.mp hv).2, (mem_erase.mp hv).1⟩
              have heq : e = {w, v} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = v by simpa using hz) with rfl | rfl; exact hwe; exact hve)
                (by rw [card_pair hne.symm, pair2 (mem_sdiff.mp heR).1])).symm
              exact ⟨v, mem_inter.mpr ⟨mem_nb.mpr (heq ▸ heR), hsub hve⟩, heq.symm⟩
          rw [sum_congr rfl h1']; change ∑ x ∈ (W012 D), (((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2).filter fun e => x ∈ id e).card = _; rw [dbl_count_mem _ (W012 D) id]; dsimp only [id]
          calc _ = ∑ _e ∈ (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2, 2 := sum_congr rfl fun e he => (mem_filter.mp he).2
            _ = 2 * (sc D) 0 := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
        have hsp := (SubA2State.W012_split D) (fun w => (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card)
        rw [h2sc0, hwlo_eq, sum_singleton] at hsp; change _ = (sc D) 19 + _ at hsp; omega
      have hd : Disjoint (nb (remaining (SubA2State.M D) (SubA2State.A D)) wlo ∩ (W34 D)) (nb (remaining (SubA2State.M D) (SubA2State.A D)) wlo ∩ (W012 D)) :=
        (SubA2State.disj_W012_W34 D).symm.mono inter_subset_right inter_subset_right
      have hle := (card_union_of_disjoint hd).symm ▸ (card_le_card (union_subset inter_subset_left inter_subset_left)).trans
        (Nat.le_of_eq (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) wlo))
      change _ ≤ (V0Rec.r ((v0Of D) wlo)) at hle
      change (sc D) 1 = (sc D) 20 + _ at hsc1; omega
    have h20_1 := (SubA2State.ub_rw_cr_sound D).2.1; omega
  · -- UM0_LIN (identical packing into P2 = (W012.powersetCard 2).erase {w1, w2} since {w1, w2} ∉ E!)
    let P2 := ((W012 D).powersetCard 2).erase {w1, w2}
    let E0 := (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2
    let F1 := (F_cols D).filter fun f => (V3Rec.py1 ((v3Of D) f)) = 1 ∧ 1 ≤ (V3Rec.cw012 ((v3Of D) f))
    have hF1_pair : ∀ f ∈ F1, ∃ e ∈ P2, ∃ b ∈ (SubA2State.M D), e ⊆ b ∧ ((∃ T : ↑(Triples (SubA2State.M D)), T.1 = b ∧ (SubA2State.c D) T = f) ∨ (b, f) ∈ (SubA2State.A D)) := fun f hf => by
      obtain ⟨hfF, hpy1, hcw⟩ := mem_filter.mp hf; have hs := ((SubA2State.v3Of_spec D) hfF).2
      have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hfF).2
      have hPs : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter fun p => p.2 = f := by
        ext p; simp only [ApNoX, mem_filter]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, h1, hx, h2⟩))⟩⟩
      have hcard : (((SubA2State.A D).filter fun p => p.2 = f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card = 1 := by
        rw [← hPs]; exact hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hpy1
      obtain ⟨p0, hp0⟩ := card_pos.mp (show 0 < (((SubA2State.A D).filter fun p => p.2 = f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card by omega)
      obtain ⟨hp01, hw1p, hy1p⟩ := mem_filter.mp hp0; obtain ⟨hp0A, hp0f⟩ := mem_filter.mp hp01
      obtain ⟨w, hwm⟩ := card_pos.mp (show 0 < (p0.1 ∩ (W012 D)).card by omega)
      obtain ⟨y, hym⟩ := card_pos.mp (show 0 < (p0.1 ∩ (Y D)).card by omega)
      have hne_wy : w ≠ y := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) (mem_inter.mp hwm).2 (e ▸ (mem_inter.mp hym).2)
      have hp0eq : p0.1 = {w, y} := (eq_of_subset_of_card_le (by intro v hv; rcases (show v = w ∨ v = y by simpa using hv) with rfl | rfl; exact (mem_inter.mp hwm).1; exact (mem_inter.mp hym).1)
        (by rw [card_pair hne_wy, pair2 ((SubA2State.hA D).1 p0 hp0A).1])).symm
      have hp0A' : (({w, y} : B), f) ∈ (SubA2State.A D) := by rwa [← hp0eq, ← hp0f]
      have hwhi : w ∈ (W012_hi D) := mem_filter.mpr ⟨(mem_inter.mp hwm).2, ((SubA2State.wy_f_pair_props D) (mem_inter.mp hwm).2 (mem_inter.mp hym).2 hfF hp0A').1⟩
      have heP2 : (W012 D).erase w ∈ P2 := by
        refine mem_erase.mpr ⟨fun heq => ?_, mem_powersetCard.mpr ⟨erase_subset _ _, by rw [card_erase_of_mem (mem_inter.mp hwm).2, (SubA2State.card_W012 D)]⟩⟩
        rw [hhi_eq] at hwhi; rcases (show w = w1 ∨ w = w2 by simpa using hwhi) with rfl | rfl
        · exact (mem_erase.mp (heq ▸ (by simp : w ∈ ({w, w2} : B)))).1 rfl
        · exact (mem_erase.mp (heq ▸ (by simp : w ∈ ({w1, w} : B)))).1 rfl
      have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) f) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
      rw [hs.2.2.2.2.2.2.2.2.1, ← hps.2.2.2.1, hPs] at hcw
      change 1 ≤ (∑ T ∈ cblk (SubA2State.c D) f, c2 (T.1 ∩ (W012 D)).card) + ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), c2 (p.1 ∩ (W012 D)).card at hcw
      have hsub_pair : ∀ b : B, w ∉ b → 1 ≤ c2 (b ∩ (W012 D)).card → (W012 D).erase w ⊆ b := fun b hnot hc2 => by
        have hge2 : 2 ≤ (b ∩ (W012 D)).card := by unfold c2 at hc2; by_contra h; interval_cases (b ∩ (W012 D)).card <;> omega
        have hsub : b ∩ (W012 D) ⊆ (W012 D).erase w := fun z hz => mem_erase.mpr ⟨fun e => hnot (e ▸ (mem_inter.mp hz).1), (mem_inter.mp hz).2⟩
        exact (eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem (mem_inter.mp hwm).2, (SubA2State.card_W012 D)]; omega)) ▸ inter_subset_left
      by_cases hT : 0 < ∑ T ∈ cblk (SubA2State.c D) f, c2 (T.1 ∩ (W012 D)).card
      · obtain ⟨T, hTm, hTc⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hT)
        have hnotw : w ∉ T.1 := fun h => disjoint_left.mp (((SubA2State.hA D).1 p0 hp0A).2 T ((mem_filter.mp hTm).2.trans hp0f.symm)) h (mem_inter.mp hwm).1
        exact ⟨(W012 D).erase w, heP2, T.1, (mem_filter.mp T.2).1, hsub_pair T.1 hnotw (Nat.pos_of_ne_zero hTc), Or.inl ⟨T, rfl, (mem_filter.mp hTm).2⟩⟩
      · have hP : 0 < ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), c2 (p.1 ∩ (W012 D)).card := by omega
        obtain ⟨p, hpm, hpc⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hP)
        have hpne : p ≠ p0 := fun e => by rw [e, hw1p] at hpc; simp [c2] at hpc
        have hnotw : w ∉ p.1 := fun h => disjoint_left.mp (((SubA2State.hA D).2 p (mem_filter.mp hpm).1 p0 hp0A hpne).2 ((mem_filter.mp hpm).2.trans hp0f.symm)) h (mem_inter.mp hwm).1
        have hpeq : (p.1, f) = p := Prod.ext rfl (mem_filter.mp hpm).2.symm
        exact ⟨(W012 D).erase w, heP2, p.1, (mem_filter.mp ((SubA2State.hA D).1 p (mem_filter.mp hpm).1).1).1, hsub_pair p.1 hnotw (Nat.pos_of_ne_zero hpc), Or.inr (hpeq ▸ (mem_filter.mp hpm).1)⟩
    let S_F := F1.image fun f => if h : f ∈ F1 then Classical.choose (hF1_pair f h) else ∅
    have hE0_sub : E0 ⊆ P2 := fun e he => mem_erase.mpr ⟨fun h => hnot12 (h ▸ (mem_filter.mp he).1),
      mem_powersetCard.mpr ⟨subset_of_card_inter_eq (by rw [(mem_filter.mp he).2, pair2 (mem_sdiff.mp (mem_filter.mp he).1).1]),
        pair2 (mem_sdiff.mp (mem_filter.mp he).1).1⟩⟩
    have hSF_sub : S_F ⊆ P2 := fun e he => by obtain ⟨f, hf, rfl⟩ := mem_image.mp he; rw [dif_pos hf]; exact (Classical.choose_spec (hF1_pair f hf)).1
    have hd_EF : Disjoint E0 S_F := by
      rw [disjoint_left]; intro e h1 h2; obtain ⟨f, hf, rfl⟩ := mem_image.mp h2; rw [dif_pos hf] at h1
      obtain ⟨_, b, hbM, hesub, hcol⟩ := Classical.choose_spec (hF1_pair f hf)
      have heR := (mem_filter.mp h1).1; have h2 := pair2 (mem_sdiff.mp heR).1
      have hb_eq : Classical.choose (hF1_pair f hf) = b := by
        by_contra hneb
        have hlin := QuadFrame.linear (SubA2State.hL D) _ (QuadCore.subset (SubA2State.hM D) (mem_filter.mp (mem_sdiff.mp heR).1).1) b (QuadCore.subset (SubA2State.hM D) hbM) hneb
        have := card_le_card (subset_inter Subset.rfl hesub); omega
      subst hb_eq
      rcases hcol with ⟨T, hT, _⟩ | hA
      · have h3 := (mem_filter.mp T.2).2; rw [hT] at h3; omega
      · exact (mem_sdiff.mp heR).2 (mem_image.mpr ⟨_, hA, rfl⟩)
    have hF1_card : F1.card = S_F.card := by
      symm; refine card_image_of_injOn fun f1 h1 f2 h2 heq => ?_
      rw [dif_pos (mem_coe.mp h1), dif_pos (mem_coe.mp h2)] at heq
      obtain ⟨heP1, b1, hb1M, hsub1, hcol1⟩ := Classical.choose_spec (hF1_pair f1 h1)
      obtain ⟨_, b2, hb2M, hsub2, hcol2⟩ := Classical.choose_spec (hF1_pair f2 h2)
      rw [← heq] at hsub2
      have he2 : (Classical.choose (hF1_pair f1 h1)).card = 2 := (mem_powersetCard.mp (mem_erase.mp heP1).2).2
      have hb_eq : b1 = b2 := by
        by_contra hneb
        have hlin := QuadFrame.linear (SubA2State.hL D) b1 (QuadCore.subset (SubA2State.hM D) hb1M) b2 (QuadCore.subset (SubA2State.hM D) hb2M) hneb
        have := card_le_card (subset_inter hsub1 hsub2); omega
      subst hb_eq
      rcases hcol1 with ⟨T1, rfl, hc1⟩ | hA1 <;> rcases hcol2 with ⟨T2, hT2, hc2⟩ | hA2
      · have : T1 = T2 := Subtype.ext hT2.symm; rw [← hc1, ← hc2, this]
      · have h3 := (mem_filter.mp T1.2).2; have h2 := pair2 ((SubA2State.hA D).1 _ hA2).1; dsimp only at h2; omega
      · have h3 := (mem_filter.mp T2.2).2; rw [hT2] at h3; have h2 := pair2 ((SubA2State.hA D).1 _ hA1).1; dsimp only at h2; omega
      · by_contra hnef; exact ((SubA2State.hA D).2 _ hA1 _ hA2 (fun e => hnef (by injection e))).1 rfl
    have hle := card_le_card (union_subset hE0_sub hSF_sub)
    rw [card_union_of_disjoint hd_EF, ← hF1_card, hP2c] at hle; exact hle

/-- Mode 1 (`nhw = 2, nw52c0 = 1, nw52c1 = 1, {w0, w1} ∈ remaining M A`): `UM1_R1/R2/NO2/E1/DC/DY` + all 3 O-colors missed! -/
private lemma n2_mode1_sound (hnhw2 : (SubA2State.nhw D) = 2) (hw0c : (nw52c0 D) = 1) (hw1c : (nw52c1 D) = 1)
    {w0 w1 : V} (hw0 : w0 ∈ (W52c0 D)) (hw1 : w1 ∈ (W52c1 D)) (hedge : ({w0, w1} : B) ∈ remaining (SubA2State.M D) (SubA2State.A D)) :
    ((sc D) 19 = (sc D) 0 + 1) ∧
    (1 ≤ (sc D) 0) ∧
    (∑ o ∈ (O_cols D), (if (V4Rec.w012u ((v4Of D) o)) = 2 then 1 else 0) = 0) ∧
    (∀ o ∈ (O_cols D), o ∉ used (SubA2State.c D) (SubA2State.A D) w0 ∨ o ∉ used (SubA2State.c D) (SubA2State.A D) w1) ∧
    ((∑ w ∈ (W012 D), if (V0Rec.isW52c0 ((v0Of D) w)) then (V0Rec.r ((v0Of D) w)) else if (V0Rec.isW52c1 ((v0Of D) w)) then 2 * (V0Rec.r ((v0Of D) w)) else 0) +
      (sc D) 9 + (sc D) 10 + 2 * (sc D) 11 + 2 * (sc D) 12 ≤ ∑ o ∈ (O_cols D), (V4Rec.cMissPos ((v4Of D) o))) ∧
    ((∑ w ∈ (W012 D), if (V0Rec.isW52c0 ((v0Of D) w)) then (V0Rec.r ((v0Of D) w)) else if (V0Rec.isW52c1 ((v0Of D) w)) then 2 * (V0Rec.r ((v0Of D) w)) else 0) +
      (sc D) 9 + (sc D) 10 + 2 * (sc D) 11 + 2 * (sc D) 12 ≤ 2 * (sc D) 19 + 2 * (sc D) 20 + ∑ o ∈ (O_cols D), (V4Rec.yMissPos ((v4Of D) o))) := by
  have hw0W := (mem_filter.mp hw0).1; have hw1W := (mem_filter.mp hw1).1
  have hne : w0 ≠ w1 := fun h => by subst h; have := ((SubA2State.w52c0_props D) hw0).2.2; have := ((SubA2State.w52c1_props D) hw1).2.2; omega
  have hhi_eq : (W012_hi D) = {w0, w1} := by
    have hsub : ({w0, w1} : B) ⊆ (W012_hi D) := fun z hz => by
      rcases (show z = w0 ∨ z = w1 by simpa using hz) with rfl | rfl
      · exact mem_filter.mpr ⟨hw0W, by have := (mem_filter.mp hw0).2; unfold V0Rec.isW52c0 at this; simp at this; exact this.1.2⟩
      · exact mem_filter.mpr ⟨hw1W, by have := (mem_filter.mp hw1).2; unfold V0Rec.isW52c1 at this; simp at this; exact this.1.2⟩
    exact (eq_of_subset_of_card_le hsub (by rw [card_pair hne]; change (W012_hi D).card = 2 at hnhw2; omega)).symm
  have hW520_eq : (W52c0 D) = {w0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hw0) (by rw [card_singleton]; exact Nat.le_of_eq hw0c)).symm
  have hW521_eq : (W52c1 D) = {w1} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hw1) (by rw [card_singleton]; exact Nat.le_of_eq hw1c)).symm
  obtain ⟨wlo, hwlo_eq⟩ := card_eq_one.mp (show (W012_lo D).card = 1 by rw [(SubA2State.card_W012_lo D), hnhw2])
  have hwloW : wlo ∈ (W012 D) := filter_subset _ _ (by rw [hwlo_eq]; simp : wlo ∈ (W012_lo D))
  -- Show sc 0 ≥ 1 and sc 19 = sc 0 + 1!
  have hsc0_ge1 : 1 ≤ (sc D) 0 := card_pos.mpr ⟨{w0, w1}, mem_filter.mpr ⟨hedge, by
    rw [inter_eq_left.mpr (by intro z hz; rcases (show z = w0 ∨ z = w1 by simpa using hz) with rfl | rfl; exact hw0W; exact hw1W), card_pair hne]⟩⟩
  have hsc19_eq : (sc D) 19 = (sc D) 0 + 1 := by
    have hnb_lo : (nb (remaining (SubA2State.M D) (SubA2State.A D)) wlo ∩ (W012 D)).card = (sc D) 0 - 1 := by
      have hmem12 : ({w0, w1} : B) ∈ (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2 := mem_filter.mpr ⟨hedge, by
        rw [inter_eq_left.mpr (by intro z hz; rcases (show z = w0 ∨ z = w1 by simpa using hz) with rfl | rfl; exact hw0W; exact hw1W), card_pair hne]⟩
      rw [show (sc D) 0 - 1 = (((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2).erase {w0, w1}).card from (card_erase_of_mem hmem12).symm]
      refine card_nbij (fun v => ({wlo, v} : B)) ?_ ?_ ?_
      · intro v hv; obtain ⟨hnb, hvW⟩ := mem_inter.mp hv; have he := mem_nb.mp hnb; have hnev := mem_pair_ne (mem_sdiff.mp he).1
        refine mem_erase.mpr ⟨fun heq => ?_, mem_filter.mpr ⟨he, by
          rw [inter_eq_left.mpr (by intro z hz; rcases (show z = wlo ∨ z = v by simpa using hz) with rfl | rfl; exact hwloW; exact hvW), card_pair hnev]⟩⟩
        have hlo_hi : wlo ∈ (W012_hi D) := by rw [hhi_eq, ← heq]; simp
        have a := (mem_filter.mp (by rw [hwlo_eq]; simp : wlo ∈ (W012_lo D))).2; have b := (mem_filter.mp hlo_hi).2; simp [b] at a
      · intro v1 h1 v2 h2 heq
        have hne1 := mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).1
        dsimp only at heq; have hm : v1 ∈ ({wlo, v2} : B) := heq ▸ (by simp : v1 ∈ ({wlo, v1} : B)); exact (show v1 = wlo ∨ v1 = v2 by simpa using hm).resolve_left hne1.symm
      · intro e he; obtain ⟨hne12, heF⟩ := mem_erase.mp he; obtain ⟨heR, he2⟩ := mem_filter.mp heF
        have h2 := pair2 (mem_sdiff.mp heR).1
        have heW : e ⊆ (W012 D) := subset_of_card_inter_eq (by rw [he2, h2])
        have hwlo_e : wlo ∈ e := by
          by_contra hnot
          have hsub : e ⊆ (W012_hi D) := fun z hz => by
            have hzW := heW hz; by_contra hnhi
            have hzlo : z ∈ (W012_lo D) := mem_filter.mpr ⟨hzW, by cases h : (V0Rec.isHi ((v0Of D) z)); rfl; exact absurd (mem_filter.mpr ⟨hzW, h⟩) hnhi⟩
            rw [hwlo_eq, mem_singleton] at hzlo; exact hnot (hzlo ▸ hz)
          exact hne12 (eq_of_subset_of_card_le (hhi_eq ▸ hsub) (by rw [card_pair hne, h2]))
        obtain ⟨v, hve, hnev⟩ : ∃ v ∈ e, v ≠ wlo := by
          have : 0 < (e.erase wlo).card := by rw [card_erase_of_mem hwlo_e, h2]; omega
          obtain ⟨v, hv⟩ := card_pos.mp this; exact ⟨v, (mem_erase.mp hv).2, (mem_erase.mp hv).1⟩
        have heq : e = {wlo, v} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = wlo ∨ z = v by simpa using hz) with rfl | rfl; exact hwlo_e; exact hve)
          (by rw [card_pair hnev.symm, h2])).symm
        exact ⟨v, mem_inter.mpr ⟨mem_nb.mpr (heq ▸ heR), heW hve⟩, heq.symm⟩
    have h2sc0 : ∑ w ∈ (W012 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card = 2 * (sc D) 0 := by
      have h1' : ∀ w ∈ (W012 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card =
          (((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2).filter fun e => w ∈ e).card := fun w hw => by
        refine card_nbij (fun v => ({w, v} : B)) ?_ ?_ ?_
        · intro v hv; obtain ⟨hnb, hvW⟩ := mem_inter.mp hv; have he := mem_nb.mp hnb; have hnev := mem_pair_ne (mem_sdiff.mp he).1
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨he, ?_⟩, by simp⟩
          rw [inter_eq_left.mpr (by intro z hz; rcases (show z = w ∨ z = v by simpa using hz) with rfl | rfl; exact hw; exact hvW), card_pair hnev]
        · intro v1 h1 v2 h2 heq
          have hne1 := mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).1
          dsimp only at heq; have hm : v1 ∈ ({w, v2} : B) := heq ▸ (by simp : v1 ∈ ({w, v1} : B)); exact (show v1 = w ∨ v1 = v2 by simpa using hm).resolve_left hne1.symm
        · intro e he; obtain ⟨heF, hwe⟩ := mem_filter.mp he; obtain ⟨heR, he2⟩ := mem_filter.mp heF
          have hsub : e ⊆ (W012 D) := subset_of_card_inter_eq (by rw [he2, pair2 (mem_sdiff.mp heR).1])
          obtain ⟨v, hve, hnev⟩ : ∃ v ∈ e, v ≠ w := by
            have : 0 < (e.erase w).card := by rw [card_erase_of_mem hwe, pair2 (mem_sdiff.mp heR).1]; omega
            obtain ⟨v, hv⟩ := card_pos.mp this; exact ⟨v, (mem_erase.mp hv).2, (mem_erase.mp hv).1⟩
          have heq : e = {w, v} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = v by simpa using hz) with rfl | rfl; exact hwe; exact hve)
            (by rw [card_pair hnev.symm, pair2 (mem_sdiff.mp heR).1])).symm
          exact ⟨v, mem_inter.mpr ⟨mem_nb.mpr (heq ▸ heR), hsub hve⟩, heq.symm⟩
      rw [sum_congr rfl h1']; change ∑ x ∈ (W012 D), (((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2).filter fun e => x ∈ id e).card = _; rw [dbl_count_mem _ (W012 D) id]; dsimp only [id]
      calc _ = ∑ _e ∈ (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2, 2 := sum_congr rfl fun e he => (mem_filter.mp he).2
        _ = 2 * (sc D) 0 := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
    have hsp := (SubA2State.W012_split D) (fun w => (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card)
    rw [h2sc0, hwlo_eq, sum_singleton, hnb_lo] at hsp; change _ = (sc D) 19 + _ at hsp; omega
  -- Color-missing structure: w1 ∈ W52c1 uses ONLY o1 ∈ O_cols; since {w0, w1} ∈ E, w0 uses O_cols \ {o1} and misses o1!
  obtain ⟨o1, ho1O, _, ho1eq⟩ := (SubA2State.wm2_used_O_eq D) (mem_filter.mpr ⟨hw1W, by unfold V0Rec.isM2; simp [(mem_filter.mp hw1).2]⟩)
  have hcov := (SubA2State.edge_cov_univ D) hedge
  have ho1_not_w0 : o1 ∉ used (SubA2State.c D) (SubA2State.A D) w0 := by
    have hw0_2 : (used (SubA2State.c D) (SubA2State.A D) w0 ∩ (O_cols D)).card = 2 := by
      have hmiss1 := (SubA2State.w012_hi_miss_O D) (by rw [hhi_eq]; simp : w0 ∈ (W012_hi D))
      have hnotm : w0 ∉ (Wm2 D) := fun hm => by
        have := (mem_filter.mp hm).2; unfold V0Rec.isM2 at this
        have hp := (SubA2State.w012_hi_part D) w0 hw0W (by have : w0 ∈ (W012_hi D) := (by rw [hhi_eq]; simp); exact (mem_filter.mp this).2)
        have h520 := (mem_filter.mp hw0).2
        rcases hp with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> simp_all
      rw [if_neg hnotm] at hmiss1
      have hpart := card_filter_add_card_filter_not (s := (O_cols D)) (p := fun o => o ∈ used (SubA2State.c D) (SubA2State.A D) w0)
      have hf : ((O_cols D).filter fun o => o ∈ used (SubA2State.c D) (SubA2State.A D) w0) = used (SubA2State.c D) (SubA2State.A D) w0 ∩ (O_cols D) := by ext j; simp [mem_inter]; tauto
      rw [hf, hmiss1, (SubA2State.card_O D)] at hpart; omega
    have hsub : (O_cols D).erase o1 ⊆ used (SubA2State.c D) (SubA2State.A D) w0 ∩ (O_cols D) := fun o ho => by
      obtain ⟨hne, hoO⟩ := mem_erase.mp ho
      have hnot1 : o ∉ used (SubA2State.c D) (SubA2State.A D) w1 := fun hu => hne (mem_singleton.mp (ho1eq ▸ mem_inter.mpr ⟨hu, hoO⟩))
      exact mem_inter.mpr ⟨(mem_union.mp (hcov.symm ▸ mem_univ o)).resolve_right hnot1, hoO⟩
    have heq := eq_of_subset_of_card_le hsub (by rw [hw0_2, card_erase_of_mem ho1O, (SubA2State.card_O D)])
    intro h; have : o1 ∈ (O_cols D).erase o1 := heq ▸ mem_inter.mpr ⟨h, ho1O⟩; exact (mem_erase.mp this).1 rfl
  have hall_miss : ∀ o ∈ (O_cols D), o ∉ used (SubA2State.c D) (SubA2State.A D) w0 ∨ o ∉ used (SubA2State.c D) (SubA2State.A D) w1 := fun o ho => by
    by_cases h : o = o1
    · exact Or.inl (h ▸ ho1_not_w0)
    · exact Or.inr fun hu => h (mem_singleton.mp (ho1eq ▸ mem_inter.mpr ⟨hu, ho⟩))
  -- Partition O_cols = {o1} ∪ {o2, o3}
  obtain ⟨o2, o3, h23, hOer⟩ := card_eq_two.mp (show ((O_cols D).erase o1).card = 2 by rw [card_erase_of_mem ho1O, (SubA2State.card_O D)])
  have ho2O : o2 ∈ (O_cols D) := (mem_erase.mp (by rw [hOer]; simp)).2
  have ho3O : o3 ∈ (O_cols D) := (mem_erase.mp (by rw [hOer]; simp)).2
  have hne2 : o2 ≠ o1 := (mem_erase.mp (by rw [hOer]; simp)).1
  have hne3 : o3 ≠ o1 := (mem_erase.mp (by rw [hOer]; simp)).1
  have hnot2_w1 : o2 ∉ used (SubA2State.c D) (SubA2State.A D) w1 := fun h => hne2 (mem_singleton.mp (ho1eq ▸ mem_inter.mpr ⟨h, ho2O⟩))
  have hnot3_w1 : o3 ∉ used (SubA2State.c D) (SubA2State.A D) w1 := fun h => hne3 (mem_singleton.mp (ho1eq ▸ mem_inter.mpr ⟨h, ho3O⟩))
  have hm01 := (SubA2State.o_miss_stats D) hw0W ho1O ho1_not_w0
  have hm12 := (SubA2State.o_miss_stats D) hw1W ho2O hnot2_w1
  have hm13 := (SubA2State.o_miss_stats D) hw1W ho3O hnot3_w1
  have hOeq : (O_cols D) = insert o1 {o2, o3} := by rw [← hOer, insert_erase ho1O]
  -- Evaluate LHS sums cleanly!
  have hW_sum : (∑ w ∈ (W012 D), if (V0Rec.isW52c0 ((v0Of D) w)) then (V0Rec.r ((v0Of D) w)) else if (V0Rec.isW52c1 ((v0Of D) w)) then 2 * (V0Rec.r ((v0Of D) w)) else 0) =
      (V0Rec.r ((v0Of D) w0)) + 2 * (V0Rec.r ((v0Of D) w1)) := by
    have h1 : ∀ w ∈ (W012 D), (if (V0Rec.isW52c0 ((v0Of D) w)) then (V0Rec.r ((v0Of D) w)) else if (V0Rec.isW52c1 ((v0Of D) w)) then 2 * (V0Rec.r ((v0Of D) w)) else 0) =
        (if (V0Rec.isW52c0 ((v0Of D) w)) then (V0Rec.r ((v0Of D) w)) else 0) + (if (V0Rec.isW52c1 ((v0Of D) w)) then 2 * (V0Rec.r ((v0Of D) w)) else 0) := fun w hw => by
      by_cases h0 : (V0Rec.isW52c0 ((v0Of D) w)) = true
      · have h1 : (V0Rec.isW52c1 ((v0Of D) w)) = false := by
          by_contra c; have a := ((SubA2State.w52c0_props D) (mem_filter.mpr ⟨hw, h0⟩)).2.2; have b := ((SubA2State.w52c1_props D) (mem_filter.mpr ⟨hw, by cases x : (V0Rec.isW52c1 ((v0Of D) w)); exact absurd x c; rfl⟩)).2.2; omega
        simp [h0, h1]
      · simp [h0]
    rw [sum_congr rfl h1, sum_add_distrib, ← sum_filter, ← sum_filter]
    change (∑ w ∈ (W52c0 D), (V0Rec.r ((v0Of D) w))) + ∑ w ∈ (W52c1 D), 2 * (V0Rec.r ((v0Of D) w)) = _
    rw [hW520_eq, hW521_eq, sum_singleton, sum_singleton]
  have hpy_eq : ∀ U : B, U ⊆ (W012 D) →
      ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1).card +
      ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1).card =
      ∑ w ∈ U, (py1Of D) w := fun U hU => by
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
    have hcomb : ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1).card +
        ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1).card =
        ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card := by
      rw [← card_union_of_disjoint hd]; congr 1; ext p; simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) <;> refine ⟨a, b, c, ?_⟩
        · have h2p := pair2 ((SubA2State.hA D).1 p a).1; have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ U ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
          rw [card_union_of_disjoint (((SubA2State.disj_W012_Y D).mono_left hU).mono inter_subset_right inter_subset_right)] at hu; have := hsp p; omega
        · have h2p := pair2 ((SubA2State.hA D).1 p a).1; have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ U ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
          rw [card_union_of_disjoint (((SubA2State.disj_W012_Y D).mono_left hU).mono inter_subset_right inter_subset_right)] at hu; have := hsp p; omega
      · rintro ⟨a, b, c, d⟩; have := hsp p; by_cases h52 : (p.1 ∩ (Y52 D)).card = 1; exact Or.inl ⟨a, b, c, h52⟩; exact Or.inr ⟨a, b, c, by omega⟩
    rw [hcomb]; let S := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1
    calc S.card = ∑ p ∈ S, (p.1 ∩ U).card := by rw [card_eq_sum_ones]; exact sum_congr rfl fun p hp => (mem_filter.mp hp).2.2.1.symm
      _ = ∑ w ∈ U, (S.filter fun p => w ∈ p.1).card := (dbl_count_mem S U Prod.fst).symm
      _ = ∑ w ∈ U, (py1Of D) w := sum_congr rfl fun w hw => by
          congr 1; ext p; simp only [S, mem_filter]
          refine ⟨fun ⟨⟨a, b, _, d⟩, e⟩ => ⟨a, b, e, d⟩, fun ⟨a, b, e, d⟩ => ⟨⟨a, b, ?_, d⟩, e⟩⟩
          have h2p := pair2 ((SubA2State.hA D).1 p a).1; have hge1 : 1 ≤ (p.1 ∩ U).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨e, hw⟩⟩
          have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ U ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
          rw [card_union_of_disjoint (((SubA2State.disj_W012_Y D).mono_left hU).mono inter_subset_right inter_subset_right)] at hu; omega
  have hpy0 : (sc D) 9 + (sc D) 10 = (py1Of D) w0 := by
    have h := hpy_eq (W52c0 D) (filter_subset _ _)
    rw [show ∑ w ∈ (W52c0 D), (py1Of D) w = (py1Of D) w0 by rw [hW520_eq, sum_singleton]] at h; exact h
  have hpy1 : (sc D) 11 + (sc D) 12 = (py1Of D) w1 := by
    have h := hpy_eq (W52c1 D) (filter_subset _ _)
    rw [show ∑ w ∈ (W52c1 D), (py1Of D) w = (py1Of D) w1 by rw [hW521_eq, sum_singleton]] at h; exact h
  have hdeg_split : ∀ w ∈ (W012 D), nb (EnoX D) w = nb (remaining (SubA2State.M D) (SubA2State.A D)) w := fun w hw => by
    ext v; simp only [mem_nb, EnoX, mem_filter]
    refine ⟨fun h => h.1, fun h => ⟨h, fun hx => ?_⟩⟩
    obtain ⟨o, _, ho, _⟩ := (SubA2State.w012_own_o D) hw
    rcases (show (SubA2State.x D) = w ∨ (SubA2State.x D) = v by simpa using hx) with e | e
    · exact (SubA2State.x_not_W012 D) (e ▸ hw)
    · exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨_, ho, e ▸ Finset.pair_comm (SubA2State.x D) w⟩)
  have hr0_sp := (SubA2State.w012_degNoX_split D) hw0W; have hr1_sp := (SubA2State.w012_degNoX_split D) hw1W
  rw [hdeg_split w0 hw0W] at hr0_sp; rw [hdeg_split w1 hw1W] at hr1_sp
  have hsc19_sp : (sc D) 19 = (nb (remaining (SubA2State.M D) (SubA2State.A D)) w0 ∩ (W012 D)).card + (nb (remaining (SubA2State.M D) (SubA2State.A D)) w1 ∩ (W012 D)).card := by
    change ∑ w ∈ (W012_hi D), _ = _; rw [hhi_eq, sum_pair hne]
  have hsc20_sp : (sc D) 20 = (nb (remaining (SubA2State.M D) (SubA2State.A D)) w0 ∩ (W34 D)).card + (nb (remaining (SubA2State.M D) (SubA2State.A D)) w1 ∩ (W34 D)).card := by
    change ∑ w ∈ (W012_hi D), _ = _; rw [hhi_eq, sum_pair hne]
  refine ⟨hsc19_eq, hsc0_ge1, ?_, hall_miss, ?_, ?_⟩
  · refine sum_eq_zero fun o ho => ?_
    have hle1 : (V4Rec.w012u ((v4Of D) o)) ≤ 1 := by
      rcases hall_miss o ho with h0 | h1
      · exact ((SubA2State.o_miss_stats D) hw0W ho h0).1
      · exact ((SubA2State.o_miss_stats D) hw1W ho h1).1
    rw [if_neg (by omega)]
  · rw [hW_sum, hOeq, sum_insert (by simp [hne2.symm, hne3.symm]), sum_pair h23]
    unfold V4Rec.cMissPos; rw [if_pos (Nat.ble_eq.mpr hm01.1), if_pos (Nat.ble_eq.mpr hm12.1), if_pos (Nat.ble_eq.mpr hm13.1)]
    omega
  · rw [hW_sum, hOeq, sum_insert (by simp [hne2.symm, hne3.symm]), sum_pair h23]
    unfold V4Rec.yMissPos; rw [if_pos (Nat.ble_eq.mpr hm01.1), if_pos (Nat.ble_eq.mpr hm12.1), if_pos (Nat.ble_eq.mpr hm13.1)]
    rw [hdeg_split w0 hw0W] at hm01; rw [hdeg_split w1 hw1W] at hm12 hm13
    omega

/- ### 3. `n2Same`, `n2Diff`, `n2Conn`, `n2MO1`, `n3` branch lemmas -/

/-- `US_E0O`: in `nhw = 2, nm2 = 0, same_o`, `sc 0 + ∑_F (cw012 - cw012t) + ∑_O cw012 + v5.cw012 ≤ 2`. -/
private lemma n2_same_e0o_sound (hnhw2 : (SubA2State.nhw D) = 2) (hnm2 : (nm2 D) = 0)
    {w1 w2 : V} (hw1 : w1 ∈ (W52c0 D)) (hw2 : w2 ∈ (W52c0 D)) (hne : w1 ≠ w2)
    {os : I} (hos : os ∈ (O_cols D)) (hnot1 : os ∉ used (SubA2State.c D) (SubA2State.A D) w1) (hnot2 : os ∉ used (SubA2State.c D) (SubA2State.A D) w2) :
    (sc D) 0 + (∑ f ∈ (F_cols D), (V3Rec.cw012 ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.cw012 ((v4Of D) o))) + (V5Rec.cw012 (v5Of D)) ≤
      2 + ∑ f ∈ (F_cols D), (V3Rec.cw012t ((v3Of D) f)) := by
  have hw1W := (mem_filter.mp hw1).1; have hw2W := (mem_filter.mp hw2).1
  have hc0_1 : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w1 := by have := ((SubA2State.w52c0_props D) hw1).2.2; unfold v0Of at this; by_contra c; simp [c] at this
  have hc0_2 : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w2 := by have := ((SubA2State.w52c0_props D) hw2).2.2; unfold v0Of at this; by_contra c; simp [c] at this
  -- No remaining edge, F-pair, O-block/pair, or c0-pair contains {w1, w2}!
  -- Proof via linear packing on P2 = (W012.powersetCard 2).erase {w1, w2} (card 2)!
  -- Even simpler: by lin_pack_within W012 (sum of c2(b ∩ W012) over ALL b ∈ M ≤ 3),
  -- wait: if NO b ∈ (remaining ∪ F-pairs ∪ O-blocks ∪ O-pairs ∪ c0-pairs) contains {w1, w2}, then
  -- ∑_{b in that set} c2 (b ∩ W012) = ∑_{e ∈ P2} #{b in that set containing e} ≤ P2.card = 2!!
  have hlin := lin_pack_within (SubA2State.hL D) (SubA2State.hM D) (W012 D)
  -- Directly count pairs in P2 = (W012.powersetCard 2).erase {w1, w2}:
  let P2 := ((W012 D).powersetCard 2).erase {w1, w2}
  have hP2c : P2.card = 2 := by
    have hm : ({w1, w2} : B) ∈ (W012 D).powersetCard 2 := mem_powersetCard.mpr ⟨by intro z hz; rcases (show z = w1 ∨ z = w2 by simpa using hz) with rfl | rfl; exact hw1W; exact hw2W, card_pair hne⟩
    rw [card_erase_of_mem hm, card_powersetCard, (SubA2State.card_W012 D)]; decide
  have hc2_P2 : ∀ b : B, ¬({w1, w2} ⊆ b) → c2 (b ∩ (W012 D)).card = (P2.filter fun e => e ⊆ b).card := fun b hnot => by
    rw [← c2_eq_card_powersetCard]; congr 1; ext e; simp only [P2, mem_powersetCard, mem_filter, mem_erase]
    constructor
    · rintro ⟨hsub, h2⟩
      refine ⟨⟨fun heq => hnot (heq ▸ hsub.trans inter_subset_left), hsub.trans inter_subset_right, h2⟩, hsub.trans inter_subset_left⟩
    · rintro ⟨⟨_, hW, h2⟩, hb⟩; exact ⟨subset_inter hb hW, h2⟩
  -- Check ¬({w1, w2} ⊆ b) for each class:
  have hno_E : ∀ e ∈ remaining (SubA2State.M D) (SubA2State.A D), ¬({w1, w2} ⊆ e) := fun e he hsub => by
    have h2 := pair2 (mem_sdiff.mp he).1
    have heq : {w1, w2} = e := eq_of_subset_of_card_le hsub (by rw [card_pair hne, h2])
    exact (suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) (heq ▸ he) (SubA2State.c0 D)).elim hc0_1 hc0_2
  have hno_O_blk : ∀ o ∈ (O_cols D), ∀ T ∈ cblk (SubA2State.c D) o, ¬({w1, w2} ⊆ T.1) := fun o ho T hT hsub => by
    obtain ⟨o1, ho1O, hp1, _⟩ := (SubA2State.w012_own_o D) hw1W
    obtain ⟨o2, ho2O, hp2, _⟩ := (SubA2State.w012_own_o D) hw2W
    have hne12 : o1 ≠ o2 := fun h => by
      have hd := ((SubA2State.hA D).2 _ hp1 _ hp2 (fun e => hne (by
        have : w1 ∈ ({(SubA2State.x D), w2} : B) := by rw [← (by injection e : ({(SubA2State.x D), w1} : B) = {(SubA2State.x D), w2})]; simp
        exact (show w1 = (SubA2State.x D) ∨ w1 = w2 by simpa using this).resolve_left (fun hx => (SubA2State.x_not_W012 D) (hx ▸ hw1W))))).2 h
      exact disjoint_left.mp hd (mem_insert_self (SubA2State.x D) _) (mem_insert_self (SubA2State.x D) _)
    have hne1s : o1 ≠ os := fun h => hnot1 (h ▸ mem_union_right _ (mem_pc.mpr ⟨_, hp1, by simp, rfl⟩))
    have hne2s : o2 ≠ os := fun h => hnot2 (h ▸ mem_union_right _ (mem_pc.mpr ⟨_, hp2, by simp, rfl⟩))
    have hO3 : (O_cols D) = {o1, o2, os} := (eq_of_subset_of_card_le (by intro j hj; rcases (show j = o1 ∨ j = o2 ∨ j = os by simpa using hj) with rfl | rfl | rfl; exact ho1O; exact ho2O; exact hos)
      (by rw [card_insert_of_notMem (by simp [hne12, hne1s]), card_pair hne2s, (SubA2State.card_O D)])).symm
    rw [hO3] at ho; rcases (show o = o1 ∨ o = o2 ∨ o = os by simpa using ho) with rfl | rfl | rfl
    · exact disjoint_left.mp (((SubA2State.hA D).1 _ hp1).2 T (mem_filter.mp hT).2) (hsub (mem_insert_self w1 _)) (by simp)
    · exact disjoint_left.mp (((SubA2State.hA D).1 _ hp2).2 T (mem_filter.mp hT).2) (hsub (mem_insert_of_mem (mem_singleton_self w2))) (by simp)
    · exact hnot1 (mem_union_left _ (mem_tc.mpr ⟨T, hsub (by simp), (mem_filter.mp hT).2⟩))
  have hno_O_pair : ∀ o ∈ (O_cols D), ∀ p ∈ (SubA2State.A D).filter (fun p => p.2 = o), ¬({w1, w2} ⊆ p.1) := fun o ho p hp hsub => by
    obtain ⟨o1, ho1O, hp1, _⟩ := (SubA2State.w012_own_o D) hw1W
    obtain ⟨o2, ho2O, hp2, _⟩ := (SubA2State.w012_own_o D) hw2W
    have hne12 : o1 ≠ o2 := fun h => by
      have hd := ((SubA2State.hA D).2 _ hp1 _ hp2 (fun e => hne (by
        have : w1 ∈ ({(SubA2State.x D), w2} : B) := by rw [← (by injection e : ({(SubA2State.x D), w1} : B) = {(SubA2State.x D), w2})]; simp
        exact (show w1 = (SubA2State.x D) ∨ w1 = w2 by simpa using this).resolve_left (fun hx => (SubA2State.x_not_W012 D) (hx ▸ hw1W))))).2 h
      exact disjoint_left.mp hd (mem_insert_self (SubA2State.x D) _) (mem_insert_self (SubA2State.x D) _)
    have hne1s : o1 ≠ os := fun h => hnot1 (h ▸ mem_union_right _ (mem_pc.mpr ⟨_, hp1, by simp, rfl⟩))
    have hne2s : o2 ≠ os := fun h => hnot2 (h ▸ mem_union_right _ (mem_pc.mpr ⟨_, hp2, by simp, rfl⟩))
    have hO3 : (O_cols D) = {o1, o2, os} := (eq_of_subset_of_card_le (by intro j hj; rcases (show j = o1 ∨ j = o2 ∨ j = os by simpa using hj) with rfl | rfl | rfl; exact ho1O; exact ho2O; exact hos)
      (by rw [card_insert_of_notMem (by simp [hne12, hne1s]), card_pair hne2s, (SubA2State.card_O D)])).symm
    have hpA := (mem_filter.mp hp).1; have hpo := (mem_filter.mp hp).2
    have h2p := pair2 ((SubA2State.hA D).1 p hpA).1
    have hpeq : p.1 = {w1, w2} := (eq_of_subset_of_card_le hsub (by rw [card_pair hne, h2p])).symm
    rw [hO3] at ho; rcases (show o = o1 ∨ o = o2 ∨ o = os by simpa using ho) with rfl | rfl | rfl
    · have hpne : p ≠ (({(SubA2State.x D), w1} : B), o) := fun h => (SubA2State.x_not_W012 D) (by
        have : (SubA2State.x D) ∈ ({w1, w2} : B) := hpeq ▸ h ▸ by simp
        rcases (show (SubA2State.x D) = w1 ∨ (SubA2State.x D) = w2 by simpa using this) with e | e; exact e ▸ hw1W; exact e ▸ hw2W)
      exact disjoint_left.mp (((SubA2State.hA D).2 p hpA _ hp1 hpne).2 hpo) (hsub (mem_insert_self w1 _)) (by simp)
    · have hpne : p ≠ (({(SubA2State.x D), w2} : B), o) := fun h => (SubA2State.x_not_W012 D) (by
        have : (SubA2State.x D) ∈ ({w1, w2} : B) := hpeq ▸ h ▸ by simp
        rcases (show (SubA2State.x D) = w1 ∨ (SubA2State.x D) = w2 by simpa using this) with e | e; exact e ▸ hw1W; exact e ▸ hw2W)
      exact disjoint_left.mp (((SubA2State.hA D).2 p hpA _ hp2 hpne).2 hpo) (hsub (mem_insert_of_mem (mem_singleton_self w2))) (by simp)
    · exact hnot1 (mem_union_right _ (mem_pc.mpr ⟨p, hpA, hsub (by simp), hpo⟩))
  have hno_c0_pair : ∀ p ∈ (SubA2State.A D).filter (fun p => p.2 = (SubA2State.c0 D)), ¬({w1, w2} ⊆ p.1) := fun p hp hsub =>
    hc0_1 (mem_union_right _ (mem_pc.mpr ⟨p, (mem_filter.mp hp).1, hsub (by simp), (mem_filter.mp hp).2⟩))
  -- Also no F-pair contains {w1, w2}: reuse UW_P012's recoloring proof!
  have hno_F_pair : ∀ f ∈ (F_cols D), ∀ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), ¬({w1, w2} ⊆ p.1) := fun f hf p hp hsub => by
    have hpA := (mem_filter.mp hp).1; have hpf := (mem_filter.mp hp).2
    have h2p := pair2 ((SubA2State.hA D).1 p hpA).1
    have hpeq : p.1 = {w1, w2} := (eq_of_subset_of_card_le hsub (by rw [card_pair hne, h2p])).symm
    have hp' : (({w1, w2} : B), f) ∈ (SubA2State.A D) := by have : (({w1, w2} : B), f) = p := Prod.ext hpeq.symm hpf.symm; rw [this]; exact hpA
    -- Wait: we already know 2 ≤ nw52c0 + nw51, OR just use the 1-line recolor with c0 (both w1, w2 miss c0)!
    -- Actually, let's check: does `uw_basic_sound` already give us the bound for F-pairs? No, we want sum with O-blocks too!
    -- Recolor ({w1, w2}, f) -> ({w1, w2}, c0), identical to hno_pair_of_miss!
    have hne_cf : (SubA2State.c0 D) ≠ f := fun h => (SubA2State.c0_not_F D) (h ▸ hf)
    let A' : Assign := insert (({w1, w2} : B), (SubA2State.c0 D)) ((SubA2State.A D).erase (({w1, w2} : B), f))
    have hA' : Valid (SubA2State.c D) A' := by
      constructor
      · intro q hq; rcases mem_insert.mp hq with rfl | hqe
        · refine ⟨((SubA2State.hA D).1 _ hp').1, fun T hTc => ?_⟩
          rw [disjoint_left]; intro v hvT hv
          rcases (show v = w1 ∨ v = w2 by simpa using hv) with rfl | rfl
          · exact hc0_1 (mem_union_left _ (mem_tc.mpr ⟨T, hvT, hTc⟩))
          · exact hc0_2 (mem_union_left _ (mem_tc.mpr ⟨T, hvT, hTc⟩))
        · exact (SubA2State.hA D).1 q (mem_erase.mp hqe).2
      · intro q1 hq1 q2 hq2 hne'
        rcases mem_insert.mp hq1 with rfl | hq1e <;> rcases mem_insert.mp hq2 with rfl | hq2e
        · exact (hne' rfl).elim
        · refine ⟨fun h1 => ((SubA2State.hA D).2 _ hp' q2 (mem_erase.mp hq2e).2 (mem_erase.mp hq2e).1.symm).1 h1, fun hc => ?_⟩
          rw [disjoint_left]; intro v hv hv2
          rcases (show v = w1 ∨ v = w2 by simpa using hv) with rfl | rfl
          · exact hc0_1 (mem_union_right _ (mem_pc.mpr ⟨q2, (mem_erase.mp hq2e).2, hv2, hc.symm⟩))
          · exact hc0_2 (mem_union_right _ (mem_pc.mpr ⟨q2, (mem_erase.mp hq2e).2, hv2, hc.symm⟩))
        · refine ⟨fun h1 => ((SubA2State.hA D).2 q1 (mem_erase.mp hq1e).2 _ hp' (mem_erase.mp hq1e).1).1 h1, fun hc => ?_⟩
          rw [disjoint_left]; intro v hv1 hv
          rcases (show v = w1 ∨ v = w2 by simpa using hv) with rfl | rfl
          · exact hc0_1 (mem_union_right _ (mem_pc.mpr ⟨q1, (mem_erase.mp hq1e).2, hv1, hc⟩))
          · exact hc0_2 (mem_union_right _ (mem_pc.mpr ⟨q1, (mem_erase.mp hq1e).2, hv1, hc⟩))
        · exact (SubA2State.hA D).2 q1 (mem_erase.mp hq1e).2 q2 (mem_erase.mp hq2e).2 hne'
    have himg : A'.image Prod.fst = (SubA2State.A D).image Prod.fst := by
      ext e; simp only [A', image_insert, mem_insert, mem_image, mem_erase]
      constructor
      · rintro (rfl | ⟨q, ⟨_, hqA⟩, rfl⟩); exact ⟨_, hp', rfl⟩; exact ⟨q, hqA, rfl⟩
      · rintro ⟨q, hqA, rfl⟩; by_cases hqp : q = (({w1, w2} : B), f); exact Or.inl (by rw [hqp]); exact Or.inr ⟨q, ⟨hqp, hqA⟩, rfl⟩
    have hrem : remaining (SubA2State.M D) A' = remaining (SubA2State.M D) (SubA2State.A D) := by unfold remaining; rw [himg]
    have hphi : phi (SubA2State.M D) A' = phi (SubA2State.M D) (SubA2State.A D) := by unfold phi rdeg; rw [hrem]
    have hrx' : rdeg (SubA2State.M D) A' (SubA2State.x D) = 6 := by unfold rdeg; rw [hrem]; exact (SubA2State.hrx D)
    have hxnot12 : (SubA2State.x D) ∉ ({w1, w2} : B) := fun hx => (show (SubA2State.x D) = w1 ∨ (SubA2State.x D) = w2 by simpa using hx).elim (fun e => (SubA2State.x_not_W012 D) (e ▸ hw1W)) (fun e => (SubA2State.x_not_W012 D) (e ▸ hw2W))
    have hacx' : ac A' (SubA2State.x D) = 3 := by
      have heq : A'.filter (fun q => (SubA2State.x D) ∈ q.1) = (SubA2State.A D).filter (fun q => (SubA2State.x D) ∈ q.1) := by
        ext q; simp only [A', mem_filter, mem_insert, mem_erase]
        exact ⟨fun ⟨h, hxq⟩ => h.elim (fun e => (hxnot12 (by rw [e] at hxq; exact hxq)).elim) (fun ⟨_, a⟩ => ⟨a, hxq⟩),
               fun ⟨a, hxq⟩ => ⟨Or.inr ⟨fun e => hxnot12 (by rw [e] at hxq; exact hxq), a⟩, hxq⟩⟩
      unfold ac ai; rw [heq]; exact (SubA2State.hacx D)
    obtain ⟨ow1, _, hpow1, _⟩ := (SubA2State.w012_own_o D) hw1W
    have hpow1' : (({(SubA2State.x D), w1} : B), ow1) ∈ A' := mem_insert_of_mem (mem_erase.mpr ⟨fun e => hxnot12 (by rw [← (by injection e : ({(SubA2State.x D), w1} : B) = {w1, w2})]; simp), hpow1⟩)
    have hfx' : f ∉ used (SubA2State.c D) A' (SubA2State.x D) := by
      have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
      intro h; rcases mem_union.mp h with htc | hpc
      · exact hfx (mem_union_left _ htc)
      · obtain ⟨q, hqA', hxq, hqf⟩ := mem_pc.mp hpc
        rcases mem_insert.mp hqA' with rfl | hqe
        · exact hne_cf hqf
        · exact hfx (mem_union_right _ (mem_pc.mpr ⟨q, (mem_erase.mp hqe).2, hxq, hqf⟩))
    have hfw1' := (SubA2State.hb0 D) A' hA' (fun G hG => hphi ▸ (SubA2State.hmin D) G hG) (SubA2State.x D) hrx' hacx' (SubA2State.htdx D) _ hpow1' (by simp) w1 (by simp) (fun e => (SubA2State.x_not_W012 D) (e ▸ hw1W)) f hfx'
    rcases mem_union.mp hfw1' with htc | hpc
    · obtain ⟨T, hw1T, hTf⟩ := mem_tc.mp htc; exact disjoint_left.mp (((SubA2State.hA D).1 _ hp').2 T hTf) hw1T (by simp)
    · obtain ⟨q, hqA', hw1q, hqf⟩ := mem_pc.mp hpc
      rcases mem_insert.mp hqA' with rfl | hqe
      · exact hne_cf hqf
      · exact disjoint_left.mp (((SubA2State.hA D).2 q (mem_erase.mp hqe).2 _ hp' (mem_erase.mp hqe).1).2 hqf) hw1q (by simp)
  -- Now pack all these into P2 (size 2)!
  have hsum_P2 : ∑ b ∈ (SubA2State.M D), (P2.filter fun e => e ⊆ b).card ≤ 2 := by
    have h1 : ∑ b ∈ (SubA2State.M D), (P2.filter fun e => e ⊆ b).card = ∑ e ∈ P2, ((SubA2State.M D).filter fun b => e ⊆ b).card := by
      have ha : ∀ b ∈ (SubA2State.M D), (P2.filter fun e => e ⊆ b).card = ∑ e ∈ P2, if e ⊆ b then 1 else 0 := fun b _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      have hb : ∀ e ∈ P2, ((SubA2State.M D).filter fun b => e ⊆ b).card = ∑ b ∈ (SubA2State.M D), if e ⊆ b then 1 else 0 := fun e _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      rw [sum_congr rfl ha, sum_comm, sum_congr rfl hb]
    rw [h1]
    calc _ ≤ ∑ _e ∈ P2, 1 := sum_le_sum fun e he => by
          by_contra hgt; obtain ⟨b1, hb1, b2, hb2, hneb⟩ := one_lt_card.mp (by omega : 1 < ((SubA2State.M D).filter fun b => e ⊆ b).card)
          have hlin := QuadFrame.linear (SubA2State.hL D) b1 (QuadCore.subset (SubA2State.hM D) (mem_filter.mp hb1).1) b2 (QuadCore.subset (SubA2State.hM D) (mem_filter.mp hb2).1) hneb
          have := card_le_card (subset_inter (mem_filter.mp hb1).2 (mem_filter.mp hb2).2)
          rw [(mem_powersetCard.mp (mem_erase.mp he).2).2] at this; omega
      _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, hP2c]
  have hsp := suba2_sum_M_split (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (fun b => (P2.filter fun e => e ⊆ b).card)
  rw [suba2_sum_I_split (SubA2State.F D), suba2_sum_I_split (SubA2State.F D)] at hsp
  have hF_p : ∑ f ∈ (F_cols D), ((V3Rec.cw012 ((v3Of D) f)) - (V3Rec.cw012t ((v3Of D) f))) =
      ∑ f ∈ (F_cols D), ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), (P2.filter fun e => e ⊆ p.1).card := by
    refine sum_congr rfl fun f hf => ?_
    have hs := ((SubA2State.v3Of_spec D) hf).2
    have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
    have hPs : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter fun p => p.2 = f := by
      ext p; simp only [ApNoX, mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, h1, hx, h2⟩))⟩⟩
    have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) f) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
    rw [hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Nat.add_sub_cancel_left, ← hps.2.2.2.1, hPs]
    exact sum_congr rfl fun p hp => hc2_P2 p.1 (hno_F_pair f hf p hp)
  have hO_all : ∑ o ∈ (O_cols D), (V4Rec.cw012 ((v4Of D) o)) =
      (∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (P2.filter fun e => e ⊆ T.1).card) +
      (∑ o ∈ (O_cols D), ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = o), (P2.filter fun e => e ⊆ p.1).card) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun o ho => ?_
    have hs := ((SubA2State.v4Of_spec D) ho).2
    obtain ⟨wo, hwoW, hnot, hfilt⟩ := (SubA2State.filter_Ao_eq D) ho
    have hxw0 : (P2.filter fun e => e ⊆ {(SubA2State.x D), wo}).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro e he
      have hsub := (mem_filter.mp he).2; have hW := (mem_powersetCard.mp (mem_erase.mp (mem_filter.mp he).1).2).1
      have h2 := (mem_powersetCard.mp (mem_erase.mp (mem_filter.mp he).1).2).2
      have hne_xw : (SubA2State.x D) ≠ wo := fun h => (SubA2State.x_not_W012 D) (h ▸ hwoW)
      have heq := eq_of_subset_of_card_le hsub (by rw [card_pair hne_xw, h2])
      exact (SubA2State.x_not_W012 D) (hW (heq ▸ by simp))
    have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) o) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
    rw [hs.2.2.2.2.2.2.2.1, hfilt, sum_insert hnot, hxw0, zero_add, ← hps.2.2.2.1]
    congr 1
    · exact sum_congr rfl fun T hT => hc2_P2 T.1 (hno_O_blk o ho T hT)
    · exact sum_congr rfl fun p hp => hc2_P2 p.1 (hno_O_pair o ho p (mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩))
  have hC0_all : (V5Rec.cw012 (v5Of D)) = ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = (SubA2State.c0 D)), (P2.filter fun e => e ⊆ p.1).card := by
    have hPs : ApNoX (SubA2State.A D) (SubA2State.x D) (SubA2State.c0 D) = (SubA2State.A D).filter fun p => p.2 = (SubA2State.c0 D) := by
      ext p; simp only [ApNoX, mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx =>
        disjoint_left.mp (((SubA2State.hA D).1 p h1).2 (SubA2Frame.Tx (SubA2State.F D)) ((SubA2Frame.hTxc (SubA2State.F D)).trans h2.symm)) (by rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; simp) hx⟩⟩
    have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) (SubA2State.c0 D)) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
    have hv5 : (V5Rec.cw012 (v5Of D)) = ((ApNoX (SubA2State.A D) (SubA2State.x D) (SubA2State.c0 D)).filter fun p => (p.1 ∩ {(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D))}).card = 2).card := (SubA2State.v5Of_spec D).2.2.2.1
    rw [hv5, ← hps.2.2.2.1, hPs]
    exact sum_congr rfl fun p hp => hc2_P2 p.1 (hno_c0_pair p hp)
  have hE_all : (sc D) 0 ≤ ∑ e ∈ remaining (SubA2State.M D) (SubA2State.A D), (P2.filter fun e' => e' ⊆ e).card := by
    change ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2).card ≤ _; rw [card_eq_sum_ones]
    refine (sum_le_sum fun e he => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _)
    rw [← hc2_P2 e (hno_E e (mem_filter.mp he).1), (mem_filter.mp he).2]; decide
  have hF_le : ∑ f ∈ (F_cols D), (V3Rec.cw012t ((v3Of D) f)) ≤ ∑ f ∈ (F_cols D), (V3Rec.cw012 ((v3Of D) f)) := sum_le_sum fun f hf => by
    have hs := ((SubA2State.v3Of_spec D) hf).2; rw [hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega
  have hF_sub : (∑ f ∈ (F_cols D), (V3Rec.cw012 ((v3Of D) f))) - (∑ f ∈ (F_cols D), (V3Rec.cw012t ((v3Of D) f))) =
      ∑ f ∈ (F_cols D), ((V3Rec.cw012 ((v3Of D) f)) - (V3Rec.cw012t ((v3Of D) f))) := by
    have hadd : (∑ f ∈ (F_cols D), ((V3Rec.cw012 ((v3Of D) f)) - (V3Rec.cw012t ((v3Of D) f)))) + ∑ f ∈ (F_cols D), (V3Rec.cw012t ((v3Of D) f)) = ∑ f ∈ (F_cols D), (V3Rec.cw012 ((v3Of D) f)) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun f hf => Nat.sub_add_cancel (by
        have hs := ((SubA2State.v3Of_spec D) hf).2; rw [hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)
    omega
  change _ = ((∑ f ∈ (F_cols D), _) + (∑ o ∈ (O_cols D), _) + ∑ T ∈ cblk (SubA2State.c D) (SubA2State.c0 D), _) +
    ((∑ f ∈ (F_cols D), _) + (∑ o ∈ (O_cols D), _) + ∑ p ∈ (SubA2State.A D).filter fun p => p.2 = (SubA2State.c0 D), _) +
    ∑ e ∈ remaining (SubA2State.M D) (SubA2State.A D), _ at hsp
  omega

/-- `U3_WCO`: when `nhw = 3`, `∑_{w ∈ W012} (if w ∈ Wm2 then 2 else 1) * (r w + py1 w) ≤ ∑_O (2 - w012u) * covO`. -/
private lemma n3_wco_sound (hnhw3 : (SubA2State.nhw D) = 3) :
    (∑ w ∈ (W012 D), if (V0Rec.isM2 ((v0Of D) w)) then 2 * (V0Rec.r ((v0Of D) w)) else (V0Rec.r ((v0Of D) w))) +
      (sc D) 9 + (sc D) 10 + 2 * ((sc D) 8 + (sc D) 11 + (sc D) 12 + (sc D) 13) ≤
    ∑ o ∈ (O_cols D), if (V4Rec.w012u ((v4Of D) o)) ≤ 2 then (2 - (V4Rec.w012u ((v4Of D) o))) * (V4Rec.covO ((v4Of D) o)) else 0 := by
  have hhi_eq : (W012_hi D) = (W012 D) := eq_of_subset_of_card_le (SubA2State.W012_hi_sub D) (by change (W012_hi D).card = 3 at hnhw3; rw [hnhw3, (SubA2State.card_W012 D)])
  have hdbl : ∑ w ∈ (W012 D), ((O_cols D).filter fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) w).card * ((V0Rec.r ((v0Of D) w)) + (py1Of D) w) ≤
      ∑ o ∈ (O_cols D), ((W012 D).filter fun w => o ∉ used (SubA2State.c D) (SubA2State.A D) w).card * (V4Rec.covO ((v4Of D) o)) := by
    have hL : ∀ w ∈ (W012 D), ((O_cols D).filter fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) w).card * ((V0Rec.r ((v0Of D) w)) + (py1Of D) w) =
        ∑ o ∈ (O_cols D), if o ∉ used (SubA2State.c D) (SubA2State.A D) w then (V0Rec.r ((v0Of D) w)) + (py1Of D) w else 0 := fun w _ => by
      rw [← sum_filter, sum_const, smul_eq_mul]
    have hR : ∀ o ∈ (O_cols D), ((W012 D).filter fun w => o ∉ used (SubA2State.c D) (SubA2State.A D) w).card * (V4Rec.covO ((v4Of D) o)) =
        ∑ w ∈ (W012 D), if o ∉ used (SubA2State.c D) (SubA2State.A D) w then (V4Rec.covO ((v4Of D) o)) else 0 := fun o _ => by
      rw [← sum_filter, sum_const, smul_eq_mul]
    rw [sum_congr rfl hL, sum_congr rfl hR, sum_comm]
    refine sum_le_sum fun o ho => sum_le_sum fun w hw => ?_
    by_cases hnot : o ∉ used (SubA2State.c D) (SubA2State.A D) w
    · simp only [hnot, ↓reduceIte]; exact ((SubA2State.o_miss_stats D) hw ho hnot).2.2.2.2.1
    · simp only [hnot, ↓reduceIte]; exact le_rfl
  have hR_eq : ∀ o ∈ (O_cols D), ((W012 D).filter fun w => o ∉ used (SubA2State.c D) (SubA2State.A D) w).card * (V4Rec.covO ((v4Of D) o)) =
      if (V4Rec.w012u ((v4Of D) o)) ≤ 2 then (2 - (V4Rec.w012u ((v4Of D) o))) * (V4Rec.covO ((v4Of D) o)) else 0 := fun o ho => by
    have hcnt := ((SubA2State.o_counts_eq D) ho).1
    have hpart := card_filter_add_card_filter_not (s := (W012 D)) (p := fun w => o ∈ used (SubA2State.c D) (SubA2State.A D) w)
    rw [(SubA2State.card_W012 D)] at hpart
    have hle2 : (V4Rec.w012u ((v4Of D) o)) ≤ 2 := by omega
    rw [if_pos hle2]; congr 1; omega
  have hL_eq : ∑ w ∈ (W012 D), ((O_cols D).filter fun o => o ∉ used (SubA2State.c D) (SubA2State.A D) w).card * ((V0Rec.r ((v0Of D) w)) + (py1Of D) w) =
      (∑ w ∈ (W012 D), if (V0Rec.isM2 ((v0Of D) w)) then 2 * (V0Rec.r ((v0Of D) w)) else (V0Rec.r ((v0Of D) w))) +
      (∑ w ∈ (W012 D), if (V0Rec.isM2 ((v0Of D) w)) then 2 * (py1Of D) w else (py1Of D) w) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun w hw => ?_
    have hm := (SubA2State.w012_hi_miss_O D) (hhi_eq ▸ hw)
    rw [hm]; by_cases h : (V0Rec.isM2 ((v0Of D) w)) = true
    · have hwm : w ∈ (Wm2 D) := mem_filter.mpr ⟨hw, h⟩; simp [hwm, h]; ring
    · have hwm : w ∉ (Wm2 D) := fun hm' => h (mem_filter.mp hm').2; simp [hwm, h]
  -- Split ∑_{W012} (if isM2 then 2*py1 else py1) = (sc9+sc10) + 2*(sc8+sc11+sc12+sc13)
  have hpy_sum : ∑ w ∈ (W012 D), (if (V0Rec.isM2 ((v0Of D) w)) then 2 * (py1Of D) w else (py1Of D) w) =
      (sc D) 9 + (sc D) 10 + 2 * ((sc D) 8 + (sc D) 11 + (sc D) 12 + (sc D) 13) := by
    -- Reuse W012 = W012_hi = Wm2 ∪ W52c0!
    have hdisj : Disjoint (Wm2 D) (W52c0 D) := by
      rw [disjoint_left]; intro w a b; have h0 := (mem_filter.mp b).2; have hm := (mem_filter.mp a).2
      have hp := (SubA2State.w012_hi_part D) w (mem_filter.mp b).1 (by unfold V0Rec.isW52c0 at h0; simp at h0; exact h0.1.2)
      unfold V0Rec.isM2 at hm; simp only [Bool.or_eq_true] at hm
      rcases hp with ⟨x, y, z, t⟩ | ⟨x, y, z, t⟩ | ⟨x, y, z, t⟩ | ⟨x, y, z, t⟩ <;> simp_all
    have hunion : (Wm2 D) ∪ (W52c0 D) = (W012 D) := by
      rw [← hhi_eq]; ext w; simp only [mem_union, Wm2, W52c0, W012_hi, mem_filter, V0Rec.isM2, Bool.or_eq_true]
      constructor
      · rintro (⟨hw, (a | b) | c⟩ | ⟨hw, d⟩)
        · exact ⟨hw, by unfold V0Rec.isW51 at a; simp at a; exact a.2⟩
        · exact ⟨hw, by unfold V0Rec.isW6 at b; simp at b; exact b.2⟩
        · exact ⟨hw, by unfold V0Rec.isW52c1 at c; simp at c; exact c.1.2⟩
        · exact ⟨hw, by unfold V0Rec.isW52c0 at d; simp at d; exact d.1.2⟩
      · rintro ⟨hw, hhi⟩; rcases (SubA2State.w012_hi_part D) w hw hhi with ⟨a, _, _, _⟩ | ⟨_, b, _, _⟩ | ⟨_, _, c, _⟩ | ⟨_, _, _, d⟩
        · exact Or.inl ⟨hw, Or.inl (Or.inl a)⟩
        · exact Or.inr ⟨hw, b⟩
        · exact Or.inl ⟨hw, Or.inr c⟩
        · exact Or.inl ⟨hw, Or.inl (Or.inr d)⟩
    have hpy_U : ∀ U : B, U ⊆ (W012 D) →
        ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card = ∑ w ∈ U, (py1Of D) w := fun U hU => by
      let S := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1
      calc S.card = ∑ p ∈ S, (p.1 ∩ U).card := by rw [card_eq_sum_ones]; exact sum_congr rfl fun p hp => (mem_filter.mp hp).2.2.1.symm
        _ = ∑ w ∈ U, (S.filter fun p => w ∈ p.1).card := (dbl_count_mem S U Prod.fst).symm
        _ = ∑ w ∈ U, (py1Of D) w := sum_congr rfl fun w hw => by
            congr 1; ext p; simp only [S, mem_filter]
            refine ⟨fun ⟨⟨a, b, _, d⟩, e⟩ => ⟨a, b, e, d⟩, fun ⟨a, b, e, d⟩ => ⟨⟨a, b, by
              have h2p := pair2 ((SubA2State.hA D).1 p a).1; have hge1 : 1 ≤ (p.1 ∩ U).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨e, hw⟩⟩
              have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ U ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
              rw [card_union_of_disjoint (((SubA2State.disj_W012_Y D).mono_left hU).mono inter_subset_right inter_subset_right)] at hu; omega, d⟩, e⟩⟩
    have hPY_sp : ∀ U : B, U ⊆ (W012 D) →
        ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1).card +
        ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1).card =
        ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card := fun U hU => by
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
    have hpy_520 : (sc D) 9 + (sc D) 10 = ∑ w ∈ (W52c0 D), (py1Of D) w := by rw [← hpy_U (W52c0 D) (filter_subset _ _)]; exact hPY_sp (W52c0 D) (filter_subset _ _)
    have hpy_m2 : (sc D) 8 + (sc D) 11 + (sc D) 12 + (sc D) 13 = ∑ w ∈ (Wm2 D), (py1Of D) w := by
      have hd1 : Disjoint (W51 D) (W6 D) := by rw [disjoint_left]; intro w a b; have := ((SubA2State.w51_props D) a).1; have := ((SubA2State.w6_props D) b).1; omega
      have hd2 : Disjoint ((W51 D) ∪ (W6 D)) (W52c1 D) := disjoint_union_left.mpr ⟨by rw [disjoint_left]; intro w a b; have := ((SubA2State.w51_props D) a).2.1; have := ((SubA2State.w52c1_props D) b).2.1; omega,
        by rw [disjoint_left]; intro w a b; have := ((SubA2State.w6_props D) a).1; have := ((SubA2State.w52c1_props D) b).1; omega⟩
      have heq : (Wm2 D) = (W51 D) ∪ (W6 D) ∪ (W52c1 D) := by ext w; simp only [Wm2, W51, W6, W52c1, mem_filter, mem_union, V0Rec.isM2, Bool.or_eq_true]; exact ⟨fun ⟨hw, h⟩ => h.elim (fun h1 => h1.elim (fun a => Or.inl (Or.inl ⟨hw, a⟩)) (fun b => Or.inl (Or.inr ⟨hw, b⟩))) (fun c => Or.inr ⟨hw, c⟩), fun h => h.elim (fun h1 => h1.elim (fun ⟨hw, a⟩ => ⟨hw, Or.inl (Or.inl a)⟩) (fun ⟨hw, b⟩ => ⟨hw, Or.inl (Or.inr b)⟩)) (fun ⟨hw, c⟩ => ⟨hw, Or.inr c⟩)⟩
      rw [heq, sum_union hd2, sum_union hd1, ← hpy_U (W51 D) (filter_subset _ _), ← hpy_U (W6 D) (filter_subset _ _),
          ← hpy_U (W52c1 D) (filter_subset _ _), ← hPY_sp (W52c1 D) (filter_subset _ _)]
      change (sc D) 8 + (sc D) 11 + (sc D) 12 + (sc D) 13 = (sc D) 8 + (sc D) 13 + ((sc D) 11 + (sc D) 12); omega
    rw [← hunion, sum_union hdisj]
    have h1 : ∑ w ∈ (Wm2 D), (if (V0Rec.isM2 ((v0Of D) w)) then 2 * (py1Of D) w else (py1Of D) w) = 2 * ∑ w ∈ (Wm2 D), (py1Of D) w := by
      rw [mul_sum]; exact sum_congr rfl fun w hw => by simp [(mem_filter.mp hw).2]
    have h2 : ∑ w ∈ (W52c0 D), (if (V0Rec.isM2 ((v0Of D) w)) then 2 * (py1Of D) w else (py1Of D) w) = ∑ w ∈ (W52c0 D), (py1Of D) w :=
      sum_congr rfl fun w hw => by have hnot : (V0Rec.isM2 ((v0Of D) w)) = false := (by cases x : (V0Rec.isM2 ((v0Of D) w)); rfl; exact absurd (mem_filter.mpr ⟨(mem_filter.mp hw).1, x⟩) (fun hm => disjoint_left.mp hdisj hm hw)); simp [hnot]
    rw [h1, h2, ← hpy_m2, ← hpy_520]; omega
  rw [hL_eq, hpy_sum, sum_congr rfl hR_eq, ← add_assoc, ← add_assoc] at hdbl; exact hdbl

/-- Median of 3 `Nat` values `cMissPos` on `O_cols` when `nm2 ≥ 1`. -/
private lemma exists_co2_median (hnm2 : 1 ≤ (nm2 D)) :
    ∃ co2 ∈ co2Splits,
      ((O_cols D).filter fun o => co2 < (V4Rec.cMissPos ((v4Of D) o))).card ≤ 1 ∧
      ((O_cols D).filter fun o => (V4Rec.cMissPos ((v4Of D) o)) < co2).card ≤ 1 ∧
      (∑ w ∈ (Wm2 D), (V0Rec.r ((v0Of D) w))) + (sc D) 8 + (sc D) 11 + (sc D) 12 + (sc D) 13 ≤ co2 * (nm2 D) := by
  let a0 := (V4Rec.cMissPos ((v4Of D) (SubA2Frame.i0 (SubA2State.F D))))
  let a1 := (V4Rec.cMissPos ((v4Of D) (SubA2Frame.i1 (SubA2State.F D))))
  let a2 := (V4Rec.cMissPos ((v4Of D) (SubA2Frame.i2 (SubA2State.F D))))
  let co2 := max (min a0 a1) (min (max a0 a1) a2)
  have hO3 : (O_cols D) = {(SubA2Frame.i0 (SubA2State.F D)), (SubA2Frame.i1 (SubA2State.F D)), (SubA2Frame.i2 (SubA2State.F D))} := rfl
  have hgt : ((O_cols D).filter fun o => co2 < (V4Rec.cMissPos ((v4Of D) o))).card ≤ 1 := by
    rw [card_eq_sum_ones, sum_filter, hO3, sum_insert (by simp [(SubA2Frame.hi01 (SubA2State.F D)), (SubA2Frame.hi02 (SubA2State.F D))]), sum_pair (SubA2Frame.hi12 (SubA2State.F D))]
    change (if co2 < a0 then 1 else 0) + ((if co2 < a1 then 1 else 0) + (if co2 < a2 then 1 else 0)) ≤ 1
    dsimp only [co2]; split_ifs <;> omega
  have hlt : ((O_cols D).filter fun o => (V4Rec.cMissPos ((v4Of D) o)) < co2).card ≤ 1 := by
    rw [card_eq_sum_ones, sum_filter, hO3, sum_insert (by simp [(SubA2Frame.hi01 (SubA2State.F D)), (SubA2Frame.hi02 (SubA2State.F D))]), sum_pair (SubA2Frame.hi12 (SubA2State.F D))]
    change (if a0 < co2 then 1 else 0) + ((if a1 < co2 then 1 else 0) + (if a2 < co2 then 1 else 0)) ≤ 1
    dsimp only [co2]; split_ifs <;> omega
  -- Every w ∈ Wm2 misses 2 colors in O_cols, at least one has cMissPos ≤ co2!
  have hWm2_card : (Wm2 D).card = (nm2 D) := by
    have hd1 : Disjoint (W51 D) (W6 D) := by rw [disjoint_left]; intro w a b; have := ((SubA2State.w51_props D) a).1; have := ((SubA2State.w6_props D) b).1; omega
    have hd2 : Disjoint ((W51 D) ∪ (W6 D)) (W52c1 D) := disjoint_union_left.mpr ⟨by rw [disjoint_left]; intro w a b; have := ((SubA2State.w51_props D) a).2.1; have := ((SubA2State.w52c1_props D) b).2.1; omega,
      by rw [disjoint_left]; intro w a b; have := ((SubA2State.w6_props D) a).1; have := ((SubA2State.w52c1_props D) b).1; omega⟩
    have heq : (Wm2 D) = (W51 D) ∪ (W6 D) ∪ (W52c1 D) := by ext w; simp only [Wm2, W51, W6, W52c1, mem_filter, mem_union, V0Rec.isM2, Bool.or_eq_true]; exact ⟨fun ⟨hw, h⟩ => h.elim (fun h1 => h1.elim (fun a => Or.inl (Or.inl ⟨hw, a⟩)) (fun b => Or.inl (Or.inr ⟨hw, b⟩))) (fun c => Or.inr ⟨hw, c⟩), fun h => h.elim (fun h1 => h1.elim (fun ⟨hw, a⟩ => ⟨hw, Or.inl (Or.inl a)⟩) (fun ⟨hw, b⟩ => ⟨hw, Or.inl (Or.inr b)⟩)) (fun ⟨hw, c⟩ => ⟨hw, Or.inr c⟩)⟩
    rw [heq, card_union_of_disjoint hd2, card_union_of_disjoint hd1]; rfl
  have hper_w : ∀ w ∈ (Wm2 D), (V0Rec.r ((v0Of D) w)) + (py1Of D) w ≤ co2 := fun w hw => by
    obtain ⟨ow, howO, _, hOeq⟩ := (SubA2State.wm2_used_O_eq D) hw
    have h2 : ((O_cols D).erase ow).card = 2 := by rw [card_erase_of_mem howO, (SubA2State.card_O D)]
    have hex : ∃ o ∈ (O_cols D).erase ow, (V4Rec.cMissPos ((v4Of D) o)) ≤ co2 := by
      by_contra hnone; push_neg at hnone
      have hsub : (O_cols D).erase ow ⊆ (O_cols D).filter fun o => co2 < (V4Rec.cMissPos ((v4Of D) o)) := fun o ho => mem_filter.mpr ⟨(mem_erase.mp ho).2, hnone o ho⟩
      have := card_le_card hsub; omega
    obtain ⟨o, ho, hle⟩ := hex
    have hnot : o ∉ used (SubA2State.c D) (SubA2State.A D) w := fun hu => (mem_erase.mp ho).1 (mem_singleton.mp (hOeq ▸ mem_inter.mpr ⟨hu, (mem_erase.mp ho).2⟩))
    exact ((SubA2State.wm2_miss_o_bounds D) hw (mem_erase.mp ho).2 hnot).2.1.trans hle
  -- Bound co2 ∈ [4..11] = co2Splits!
  obtain ⟨w0, hw0⟩ := card_pos.mp (by omega : 0 < (Wm2 D).card)
  have hco2_ge5 : 5 ≤ co2 := by
    have hle := hper_w w0 hw0
    have hr5 : 5 ≤ (V0Rec.r ((v0Of D) w0)) := by
      have hm := (mem_filter.mp hw0).2; unfold V0Rec.isM2 at hm; simp only [Bool.or_eq_true] at hm
      rcases hm with (a | b) | c
      · have := ((SubA2State.w51_props D) (mem_filter.mpr ⟨(mem_filter.mp hw0).1, a⟩)).1; omega
      · have := ((SubA2State.w6_props D) (mem_filter.mpr ⟨(mem_filter.mp hw0).1, b⟩)).1; omega
      · have := ((SubA2State.w52c1_props D) (mem_filter.mpr ⟨(mem_filter.mp hw0).1, c⟩)).1; omega
    omega
  have hle11 : ∀ o ∈ (O_cols D), (V4Rec.cMissPos ((v4Of D) o)) ≤ 11 := fun o ho => by
    unfold V4Rec.cMissPos; split_ifs
    · rw [((SubA2State.o_counts_eq D) ho).2.2.2.1]
      exact (card_filter_le _ _).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
    · omega
  have hco2_le11 : co2 ≤ 11 := by
    have h0 := hle11 (SubA2Frame.i0 (SubA2State.F D)) (by simp [O_cols]); have h1 := hle11 (SubA2Frame.i1 (SubA2State.F D)) (by simp [O_cols]); have h2 := hle11 (SubA2Frame.i2 (SubA2State.F D)) (by simp [O_cols])
    dsimp only [co2]; omega
  have hmem_sp : co2 ∈ co2Splits := by unfold co2Splits; interval_cases co2 <;> decide
  have hsum_w := sum_le_sum hper_w
  rw [sum_add_distrib, sum_const, smul_eq_mul, hWm2_card, mul_comm] at hsum_w
  -- Convert ∑_{Wm2} py1Of = sc8 + sc11 + sc12 + sc13 (same as uw_m2_c2_no2a_sound):
  have hpy_Wm2 : (sc D) 8 + (sc D) 11 + (sc D) 12 + (sc D) 13 = ∑ w ∈ (Wm2 D), (py1Of D) w := by
    have hpy_U : ∀ U : B, U ⊆ (W012 D) → ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card = ∑ w ∈ U, (py1Of D) w := fun U hU => by
      let S := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1
      calc S.card = ∑ p ∈ S, (p.1 ∩ U).card := by rw [card_eq_sum_ones]; exact sum_congr rfl fun p hp => (mem_filter.mp hp).2.2.1.symm
        _ = ∑ w ∈ U, (S.filter fun p => w ∈ p.1).card := (dbl_count_mem S U Prod.fst).symm
        _ = ∑ w ∈ U, (py1Of D) w := sum_congr rfl fun w hw => by
            congr 1; ext p; simp only [S, mem_filter]
            refine ⟨fun ⟨⟨a, b, _, d⟩, e⟩ => ⟨a, b, e, d⟩, fun ⟨a, b, e, d⟩ => ⟨⟨a, b, by
              have h2p := pair2 ((SubA2State.hA D).1 p a).1; have hge1 : 1 ≤ (p.1 ∩ U).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨e, hw⟩⟩
              have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ U ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
              rw [card_union_of_disjoint (((SubA2State.disj_W012_Y D).mono_left hU).mono inter_subset_right inter_subset_right)] at hu; omega, d⟩, e⟩⟩
    have h1112 : (sc D) 11 + (sc D) 12 = ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card := by
      have hsp : ∀ p : Entry, (p.1 ∩ (Y D)).card = (p.1 ∩ (Y52 D)).card + (p.1 ∩ ((Y D) \ (Y52 D))).card := fun p => by
        rw [← card_union_of_disjoint (by rw [disjoint_left]; intro z a b; exact (mem_sdiff.mp (mem_inter.mp b).2).2 (mem_inter.mp a).2)]
        congr 1; ext z; simp only [mem_inter, mem_union, mem_sdiff]; have hsub : (Y52 D) ⊆ (Y D) := filter_subset _ _
        exact ⟨fun ⟨a, b⟩ => if h : z ∈ (Y52 D) then Or.inl ⟨a, h⟩ else Or.inr ⟨a, b, h⟩, fun h => h.elim (fun ⟨a, b⟩ => ⟨a, hsub b⟩) (fun ⟨a, b, _⟩ => ⟨a, b⟩)⟩
      have hd : Disjoint ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1)
          ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1) := by
        rw [disjoint_left]; intro p a b; have h2p := pair2 ((SubA2State.hA D).1 p (mem_filter.mp a).1).1
        have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c1 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
        have hdj : Disjoint (p.1 ∩ (W52c1 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right
        rw [card_union_of_disjoint hdj, hsp p] at hu
        have := (mem_filter.mp a).2.2.1; have := (mem_filter.mp a).2.2.2; have := (mem_filter.mp b).2.2.2; omega
      change ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1).card + ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1).card = _; rw [← card_union_of_disjoint hd]; congr 1; ext p; simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) <;> refine ⟨a, b, c, ?_⟩
        · have h2p := pair2 ((SubA2State.hA D).1 p a).1; have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c1 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
          have hdj : Disjoint (p.1 ∩ (W52c1 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right
          rw [card_union_of_disjoint hdj] at hu; have := hsp p; omega
        · have h2p := pair2 ((SubA2State.hA D).1 p a).1; have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c1 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
          have hdj : Disjoint (p.1 ∩ (W52c1 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right
          rw [card_union_of_disjoint hdj] at hu; have := hsp p; omega
      · rintro ⟨a, b, c, d⟩; have := hsp p; by_cases h52 : (p.1 ∩ (Y52 D)).card = 1; exact Or.inl ⟨a, b, c, h52⟩; exact Or.inr ⟨a, b, c, by omega⟩
    have hd1 : Disjoint (W51 D) (W6 D) := by rw [disjoint_left]; intro w a b; have := ((SubA2State.w51_props D) a).1; have := ((SubA2State.w6_props D) b).1; omega
    have hd2 : Disjoint ((W51 D) ∪ (W6 D)) (W52c1 D) := disjoint_union_left.mpr ⟨by rw [disjoint_left]; intro w a b; have := ((SubA2State.w51_props D) a).2.1; have := ((SubA2State.w52c1_props D) b).2.1; omega,
      by rw [disjoint_left]; intro w a b; have := ((SubA2State.w6_props D) a).1; have := ((SubA2State.w52c1_props D) b).1; omega⟩
    have heq : (Wm2 D) = (W51 D) ∪ (W6 D) ∪ (W52c1 D) := by ext w; simp only [Wm2, W51, W6, W52c1, mem_filter, mem_union, V0Rec.isM2, Bool.or_eq_true]; exact ⟨fun ⟨hw, h⟩ => h.elim (fun h1 => h1.elim (fun a => Or.inl (Or.inl ⟨hw, a⟩)) (fun b => Or.inl (Or.inr ⟨hw, b⟩))) (fun c => Or.inr ⟨hw, c⟩), fun h => h.elim (fun h1 => h1.elim (fun ⟨hw, a⟩ => ⟨hw, Or.inl (Or.inl a)⟩) (fun ⟨hw, b⟩ => ⟨hw, Or.inl (Or.inr b)⟩)) (fun ⟨hw, c⟩ => ⟨hw, Or.inr c⟩)⟩
    rw [heq, sum_union hd2, sum_union hd1, ← hpy_U (W51 D) (filter_subset _ _), ← hpy_U (W6 D) (filter_subset _ _), ← hpy_U (W52c1 D) (filter_subset _ _)]
    change (sc D) 8 + (sc D) 11 + (sc D) 12 + (sc D) 13 = (sc D) 8 + (sc D) 13 + _; omega
  exact ⟨co2, hmem_sp, hgt, hlt, by omega⟩

end SubA2State

end SubA2Setup

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x : V, pd M x = 9) →
    (¬ ∃ c6 : Paint M 6, Proper c6) →
    ∀ (c : Paint M 7), Proper c →
    (∀ c' : Paint M 7, Proper c' →
      balScore c ≤ balScore c') →
    (∀ i : I, 1 ≤ csz c i) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v ≤ 6) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 →
        td M v = 0 → False) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → td M v = 1 →
      ∀ p ∈ D, v ∈ p.1 → ∀ w ∈ p.1, w ≠ v →
      ∀ f : I, f ∉ used c D v → f ∈ used c D w) →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    ∀ x : V, rdeg M A x = 6 →
      ac A x = 3 → td M x = 1 →
      ∀ T0 : ↑(Triples M), x ∈ T0.1 →
      csz c (c T0) = 1 →
      2 * (Triples M).card + 3 * ((Triples M).filter fun T => T.card = 4).card ≤ 30 →
      (Triples M).card < 8 → False

def H2 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x : V, pd M x = 9) →
    (¬ ∃ c6 : Paint M 6, Proper c6) →
    ∀ (c : Paint M 7), Proper c →
    (∀ c' : Paint M 7, Proper c' →
      balScore c ≤ balScore c') →
    (∀ i : I, 1 ≤ csz c i) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v ≤ 6) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 →
        td M v = 0 → False) →
    (∀ (D : Assign), Valid c D →
      (∀ F, Valid c F → phi M D ≤ phi M F) →
      ∀ v, rdeg M D v = 6 → ac D v = 3 → td M v = 1 →
      ∀ p ∈ D, v ∈ p.1 → ∀ w ∈ p.1, w ≠ v →
      ∀ f : I, f ∉ used c D v → f ∈ used c D w) →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    ∀ x : V, rdeg M A x = 6 →
      ac A x = 3 → td M x = 1 →
      ∀ T0 : ↑(Triples M), x ∈ T0.1 →
      csz c (c T0) = 1 →
      2 * (Triples M).card + 3 * ((Triples M).filter fun T => T.card = 4).card ≤ 30 →
      8 ≤ (Triples M).card → False

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0 hb0 A hA hmin x hrx hac htd T0 hxT0 hc1 hle30
  by_cases h8 : 8 ≤ (Triples M).card
  · exact h2 L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0 hb0 A hA hmin x hrx hac htd T0 hxT0 hc1 hle30 h8
  · exact h1 L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0 hb0 A hA hmin x hrx hac htd T0 hxT0 hc1 hle30 (by omega)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
