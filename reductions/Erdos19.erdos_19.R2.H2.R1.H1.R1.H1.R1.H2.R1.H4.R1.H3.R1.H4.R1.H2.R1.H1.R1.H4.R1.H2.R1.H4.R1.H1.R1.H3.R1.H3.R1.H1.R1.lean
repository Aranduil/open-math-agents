import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

/-! SubA2 c0=1 Tier 2: base equalities & UBs (SoundEq..SoundUb3), split on 2*Lm + 3*qM <= 30. -/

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
  c2n pnVal genV0 genV0Raw v0Full_eq vFAll vOAll vC0All p suba2_edge_cov suba2_no_r5_td0_wy tdpM suba2_tc_sum_ge
  suba2_c01_csz c2 lin_pack_within lin_pack_cross suba2_sum_M_split suba2_used_x suba2_full_Y
  suba2_full_W012 suba2_pdp_tdp_W012_Y suba2_pdp_tdp_W34 suba2_rY_sum suba2_block_le1_W34 suba2_block_card_split
  suba2_pairs_summary suba2_y_swap_rdeg suba2_k6_wt_bound suba2_f_pair_rdeg_ge5 suba2_f_pair_cov_all
  suba2_w34_y_f_false qdM uFOf uOOf uF_add_uO suba2_sum_qdM suba2_sum_c2_qdM finEnum finEnum_sum
  suba2_yy_f_pair_props ApNoX v3Spec suba2_c01_hit_W34 suba2_color_used_card extract_v3 dbl_count_mem
  suba2_sum_V_split suba2_sum_I_split V0Rec V0Rec.mk V0Rec.r V0Rec.ac V0Rec.td V0Rec.qd V0Rec.uc0
  V1Rec V1Rec.mk V1Rec.r V1Rec.ac V1Rec.td V1Rec.qd V1Rec.uF V2Rec V2Rec.mk V2Rec.r V2Rec.uO V2Rec.td
  V2Rec.qd V2Rec.uc0 V3Rec V3Rec.mk V3Rec.b V3Rec.Lf V3Rec.qf V3Rec.wT V3Rec.w34t V3Rec.qW012
  V3Rec.qW34 V3Rec.cw012 V3Rec.cwCr V3Rec.k6wt V3Rec.ewy012 V3Rec.ewy34 V3Rec.py1 V3Rec.py3 V3Rec.cw012t
  V3Rec.cwCrt V3Rec.cyt V4Rec V4Rec.mk V4Rec.k V4Rec.q V4Rec.wT V4Rec.qW012 V4Rec.qW34 V4Rec.wA
  V4Rec.yA V4Rec.cw012 V4Rec.cwCr V4Rec.w34t V4Rec.ewy012 V4Rec.ewy34 V4Rec.k6wt V4Rec.cw012t
  V4Rec.cwCrt V4Rec.cy V5Rec V5Rec.mk V5Rec.wA V5Rec.yA V5Rec.cw012 V5Rec.cwCr V5Rec.ewy012 V5Rec.cy
  Ctx.mk W1 W0 SubA2Frame SubA2Frame.mk SubA2Frame.w0 SubA2Frame.w1 SubA2Frame.w2 SubA2Frame.w3
  SubA2Frame.w4 SubA2Frame.i0 SubA2Frame.i1 SubA2Frame.i2 SubA2Frame.i3 SubA2Frame.Tx SubA2Frame.hw01
  SubA2Frame.hw02 SubA2Frame.hw03 SubA2Frame.hw04 SubA2Frame.hw12 SubA2Frame.hw13 SubA2Frame.hw14
  SubA2Frame.hw23 SubA2Frame.hw24 SubA2Frame.hw34 SubA2Frame.hw0x SubA2Frame.hw1x SubA2Frame.hw2x
  SubA2Frame.hw3x SubA2Frame.hw4x SubA2Frame.hi01 SubA2Frame.hi02 SubA2Frame.hi03 SubA2Frame.hi12
  SubA2Frame.hi13 SubA2Frame.hi23 SubA2Frame.hp0 SubA2Frame.hp1 SubA2Frame.hp2 SubA2Frame.hTx_eq
  SubA2Frame.hTxc SubA2Frame.hWeq SubA2Frame.hx_not SubA2State SubA2State.mk SubA2State.L SubA2State.M
  SubA2State.hL SubA2State.hM SubA2State.hno6 SubA2State.c SubA2State.hc SubA2State.hbal SubA2State.hr6
  SubA2State.hnoA0 SubA2State.hb0 SubA2State.A SubA2State.hA SubA2State.hmin SubA2State.x SubA2State.hrx
  SubA2State.hacx SubA2State.htdx SubA2State.F SubA2State.hcsz1 RowTag.hC0 hC0 CertTree.c0 V0Rec.uO
  V0Rec.acFcap V0Rec.isHi V0Rec.pyw V0Rec.cap012 V0Rec.tc V0Rec.isW52c0 V0Rec.isW52c1 V0Rec.isW52
  V0Rec.isW51 V0Rec.isW6 V1Rec.uO V1Rec.tc V2Rec.ac V2Rec.isHi V2Rec.isY52 V2Rec.isY52c0 V2Rec.isY52c1
  V2Rec.ru V2Rec.fcap V2Rec.pyy55cap V2Rec.pyy66cap V2Rec.tc V3Rec.w012t V3Rec.yT V3Rec.yP V4Rec.w012t
  V4Rec.w012u V4Rec.w34u V4Rec.yT V4Rec.yO V4Rec.w012tnc W012 W34 Y O_cols F_cols SubA2State.c0
  SubA2State.qM SubA2State.Lm v0Of v1Of v2Of W012_hi W51 W52c0 W52c1 W52 W6 Y_hi Y52 Y52c0 Y52c1
  SubA2State.nhw SubA2State.ny SubA2State.wA0 SubA2State.yA0 SubA2State.Nc0 v3Of v4Of v5Of g0
  g1 g2 g3 g4 g5 sc SubA2State.card_W012 SubA2State.card_W34 SubA2State.card_Y SubA2State.card_O
  SubA2State.card_F SubA2State.v3Of_spec SubA2State.v4Of_spec SubA2State.v5Of_spec SubA2State.Nc0_eq_card_used
  SubA2State.hg0_mem
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

/- === SubA2SoundEq === -/

/- Membership proofs `hg3..hg5`, partition lemmas for `W012_hi`/`Y_hi`,
    and soundness of all 27 base equalities (`EQ_*`) for SubA2 c0=1. -/



namespace SubA2Setup

open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 SubA2Farkas

namespace SubA2State

variable (D : SubA2State)

/-- Helper: rewrite `∑ i : Fin 3, ... (D.g0 i)` as `∑ w ∈ D.W012, ... (D.v0Of w)`. -/
private lemma sum_g0 {β : Type*} [AddCommMonoid β] (f : V0Rec → β) :
    ∑ i : Fin 3, f ((g0 D) i) = ∑ w ∈ (W012 D), f ((v0Of D) w) :=
  finEnum_sum (W012 D) (SubA2State.card_W012 D) (fun w => f ((v0Of D) w))

private lemma sum_g1 {β : Type*} [AddCommMonoid β] (f : V1Rec → β) :
    ∑ i : Fin 2, f ((g1 D) i) = ∑ w ∈ (W34 D), f ((v1Of D) w) :=
  finEnum_sum (W34 D) (SubA2State.card_W34 D) (fun w => f ((v1Of D) w))

private lemma sum_g2 {β : Type*} [AddCommMonoid β] (f : V2Rec → β) :
    ∑ i : Fin 6, f ((g2 D) i) = ∑ y ∈ (Y D), f ((v2Of D) y) :=
  finEnum_sum (Y D) (SubA2State.card_Y D) (fun y => f ((v2Of D) y))

private lemma sum_g3 {β : Type*} [AddCommMonoid β] (f : V3Rec → β) :
    ∑ i : Fin 3, f ((g3 D) i) = ∑ j ∈ (F_cols D), f ((v3Of D) j) :=
  finEnum_sum (F_cols D) (SubA2State.card_F D) (fun j => f ((v3Of D) j))

private lemma sum_g4 {β : Type*} [AddCommMonoid β] (f : V4Rec → β) :
    ∑ i : Fin 3, f ((g4 D) i) = ∑ j ∈ (O_cols D), f ((v4Of D) j) :=
  finEnum_sum (O_cols D) (SubA2State.card_O D) (fun j => f ((v4Of D) j))

private lemma sum_g5 {β : Type*} [AddCommMonoid β] (f : V5Rec → β) :
    ∑ i : Fin 1, f ((g5 D) i) = f (v5Of D) := by simp [g5]

/-- Every `F`-pair `({w, y}, f)` with `w ∈ W012, y ∈ Y` lands on `w ∈ W012_hi` and satisfies `used w ∪ used y = univ`. -/
private lemma wy_f_pair_props {w y : V} {f : I} (hw : w ∈ (W012 D)) (hy : y ∈ (Y D)) (hf : f ∈ (F_cols D))
    (hp : (({w, y} : B), f) ∈ (SubA2State.A D)) :
    (V0Rec.isHi ((v0Of D) w)) = true ∧ (∀ col : I, col ∈ used (SubA2State.c D) (SubA2State.A D) w ∨ col ∈ used (SubA2State.c D) (SubA2State.A D) y) := by
  have hxy : ({(SubA2State.x D), y} : B) ∈ remaining (SubA2State.M D) (SubA2State.A D) := mem_nb.mp hy
  have hwx : (SubA2State.x D) ≠ w := by
    rcases (show w = (SubA2Frame.w0 (SubA2State.F D)) ∨ w = (SubA2Frame.w1 (SubA2State.F D)) ∨ w = (SubA2Frame.w2 (SubA2State.F D)) by simpa [W012] using hw) with rfl | rfl | rfl
    · exact (SubA2Frame.hw0x (SubA2State.F D)).symm
    · exact (SubA2Frame.hw1x (SubA2State.F D)).symm
    · exact (SubA2Frame.hw2x (SubA2State.F D)).symm
  have hxy_ne : (SubA2State.x D) ≠ y := mem_pair_ne (mem_sdiff.mp hxy).1
  have hwy : w ≠ y := fun h => by
    have hW : w ∈ (univ : Finset V) \ insert (SubA2State.x D) (nb (remaining (SubA2State.M D) (SubA2State.A D)) (SubA2State.x D)) := by
      rw [(SubA2Frame.hWeq (SubA2State.F D))]
      rcases (show w = (SubA2Frame.w0 (SubA2State.F D)) ∨ w = (SubA2Frame.w1 (SubA2State.F D)) ∨ w = (SubA2Frame.w2 (SubA2State.F D)) by simpa [W012] using hw) with rfl | rfl | rfl <;> simp
    exact (mem_sdiff.mp hW).2 (mem_insert_of_mem (h ▸ hy))
  have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
  have hp_yx : (({y, w} : B), f) ∈ (SubA2State.A D) := by
    have : (({y, w} : B), f) = (({w, y} : B), f) := Prod.ext (Finset.pair_comm y w) rfl
    rw [this]; exact hp
  have hr5 : 5 ≤ rdeg (SubA2State.M D) (SubA2State.A D) w := suba2_f_pair_rdeg_ge5 (SubA2State.hA D) (SubA2State.hmin D) hwx (SubA2State.hrx D) hxy hp_yx hfx
  have hno540 : ¬(rdeg (SubA2State.M D) (SubA2State.A D) w = 5 ∧ ac (SubA2State.A D) w = 4 ∧ td (SubA2State.M D) w = 0) := fun ⟨h1, h2, h3⟩ =>
    suba2_no_r5_td0_wy (SubA2State.hA D) (SubA2State.hmin D) (SubA2State.hnoA0 D) hwx hwy hxy_ne (SubA2State.hrx D) h1 h2 h3 hxy hp hfx
  have hcov : ∀ col : I, col ∈ used (SubA2State.c D) (SubA2State.A D) w ∨ col ∈ used (SubA2State.c D) (SubA2State.A D) y := fun col => by
    by_cases hcy : col ∈ used (SubA2State.c D) (SubA2State.A D) y
    · exact Or.inr hcy
    · exact Or.inl (suba2_f_pair_cov_all (SubA2State.hA D) (SubA2State.hmin D) hxy_ne hwx hwy.symm hxy hp_yx hfx hcy)
  -- Show acFcap ≥ 1, i.e., ac A w ≥ 2 + uc0(w)
  have hex_xp : ∃ o ∈ (O_cols D), (({(SubA2State.x D), w} : B), o) ∈ (SubA2State.A D) := by
    rcases (show w = (SubA2Frame.w0 (SubA2State.F D)) ∨ w = (SubA2Frame.w1 (SubA2State.F D)) ∨ w = (SubA2Frame.w2 (SubA2State.F D)) by simpa [W012] using hw) with rfl | rfl | rfl
    · exact ⟨(SubA2Frame.i0 (SubA2State.F D)), by simp [O_cols], (SubA2Frame.hp0 (SubA2State.F D))⟩
    · exact ⟨(SubA2Frame.i1 (SubA2State.F D)), by simp [O_cols], (SubA2Frame.hp1 (SubA2State.F D))⟩
    · exact ⟨(SubA2Frame.i2 (SubA2State.F D)), by simp [O_cols], (SubA2Frame.hp2 (SubA2State.F D))⟩
  obtain ⟨o_w, ho_w, hxp⟩ := hex_xp
  have hf_ne_o : f ≠ o_w := fun h => (mem_sdiff.mp hf).2 (by simp [O_cols] at ho_w; rcases ho_w with rfl | rfl | rfl <;> simp [h])
  have hf_ne_c0 : f ≠ (SubA2State.c0 D) := fun h => (mem_sdiff.mp hf).2 (by simp [SubA2State.c0, h])
  have ho_ne_c0 : o_w ≠ (SubA2State.c0 D) := by
    rcases (show o_w = (SubA2Frame.i0 (SubA2State.F D)) ∨ o_w = (SubA2Frame.i1 (SubA2State.F D)) ∨ o_w = (SubA2Frame.i2 (SubA2State.F D)) by simpa [O_cols] using ho_w) with rfl | rfl | rfl
    · exact (SubA2Frame.hi03 (SubA2State.F D))
    · exact (SubA2Frame.hi13 (SubA2State.F D))
    · exact (SubA2Frame.hi23 (SubA2State.F D))
  have hac_lb : 2 + (if (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w then 1 else 0) ≤ ac (SubA2State.A D) w := by
    by_cases hc0 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w
    · rw [if_pos hc0]
      have hc0_pair : ∃ p0 ∈ (SubA2State.A D), w ∈ p0.1 ∧ p0.2 = (SubA2State.c0 D) := by
        rcases mem_union.mp hc0 with ht | hpc
        · obtain ⟨T, hwT, hTc⟩ := mem_tc.mp ht
          have hcblk3 : cblk (SubA2State.c D) (SubA2State.c0 D) = {(SubA2Frame.Tx (SubA2State.F D))} := by
            obtain ⟨Z, hZ⟩ := card_eq_one.mp (SubA2State.hcsz1 D)
            dsimp only [SubA2State.c0]
            have hTxm : (SubA2Frame.Tx (SubA2State.F D)) ∈ cblk (SubA2State.c D) (SubA2Frame.i3 (SubA2State.F D)) := mem_filter.mpr ⟨mem_attach _ _, (SubA2Frame.hTxc (SubA2State.F D))⟩
            rw [hZ] at hTxm; rw [hZ, mem_singleton.mp hTxm]
          have hTm : T ∈ cblk (SubA2State.c D) (SubA2State.c0 D) := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
          rw [hcblk3, mem_singleton] at hTm; subst hTm; rw [(SubA2Frame.hTx_eq (SubA2State.F D))] at hwT
          rcases (show w = (SubA2State.x D) ∨ w = (SubA2Frame.w3 (SubA2State.F D)) ∨ w = (SubA2Frame.w4 (SubA2State.F D)) by simpa using hwT) with rfl | rfl | rfl
          · exact (hwx rfl).elim
          · exact (by simp [W012, (SubA2Frame.hw03 (SubA2State.F D)).symm, (SubA2Frame.hw13 (SubA2State.F D)).symm, (SubA2Frame.hw23 (SubA2State.F D)).symm] at hw)
          · exact (by simp [W012, (SubA2Frame.hw04 (SubA2State.F D)).symm, (SubA2Frame.hw14 (SubA2State.F D)).symm, (SubA2Frame.hw24 (SubA2State.F D)).symm] at hw)
        · exact mem_pc.mp hpc
      obtain ⟨p0, hp0A, hwp0, hp0c⟩ := hc0_pair
      have h12 : (({w, y} : B), f) ≠ (({(SubA2State.x D), w} : B), o_w) := fun h => hf_ne_o (congrArg Prod.snd h)
      have h13 : (({w, y} : B), f) ≠ p0 := fun h => hf_ne_c0 ((congrArg Prod.snd h).trans hp0c)
      have h23 : (({(SubA2State.x D), w} : B), o_w) ≠ p0 := fun h => ho_ne_c0 ((congrArg Prod.snd h).trans hp0c)
      have hsub : ({(({w, y} : B), f), (({(SubA2State.x D), w} : B), o_w), p0} : Finset Entry) ⊆ ai (SubA2State.A D) w := by
        intro q hq; rcases (show q = _ ∨ q = _ ∨ q = _ by simpa using hq) with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hp, by simp⟩
        · exact mem_filter.mpr ⟨hxp, by simp⟩
        · exact mem_filter.mpr ⟨hp0A, hwp0⟩
      have h3 : ({(({w, y} : B), f), (({(SubA2State.x D), w} : B), o_w), p0} : Finset Entry).card = 3 := by
        simp [h12, h13, h23]
      have hle := card_le_card hsub; rw [h3] at hle; exact hle
    · rw [if_neg hc0]
      have h12 : (({w, y} : B), f) ≠ (({(SubA2State.x D), w} : B), o_w) := fun h => hf_ne_o (congrArg Prod.snd h)
      have hsub : ({(({w, y} : B), f), (({(SubA2State.x D), w} : B), o_w)} : Finset Entry) ⊆ ai (SubA2State.A D) w :=
        insert_subset (mem_filter.mpr ⟨hp, by simp⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hxp, by simp⟩))
      exact (card_pair h12 ▸ card_le_card hsub)
  refine ⟨?_, hcov⟩
  unfold V0Rec.isHi V0Rec.acFcap v0Of
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq]
  refine ⟨⟨hr5, ?_⟩, by omega⟩
  rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact hno540 ⟨h.1.1, h.1.2, h.2⟩

/-- Membership `hg3_mem`: every `g3 i` lies in the filtered `vFAll` for `(ny, nhw)`. -/
private lemma hg3_mem (i : Fin 3) :
    (g3 D) i ∈ vFAll.filter (fun f => Nat.ble (V3Rec.py1 f) (SubA2State.nhw D) && Nat.ble ((V3Rec.yP f) - (V3Rec.py1 f) - (V3Rec.py3 f)) (SubA2State.ny D)) := by
  let f := (finEnum (F_cols D) (SubA2State.card_F D) i).1
  have hf : f ∈ (F_cols D) := (finEnum (F_cols D) (SubA2State.card_F D) i).2
  obtain ⟨hmem, hsp⟩ := (SubA2State.v3Of_spec D) hf
  change (v3Of D) f ∈ _
  rw [List.mem_filter]
  refine ⟨hmem, ?_⟩
  simp only [Bool.and_eq_true, Nat.ble_eq]
  let Ps := ApNoX (SubA2State.A D) (SubA2State.x D) f
  have hPs_sub : Ps ⊆ (SubA2State.A D) := fun p hp => (mem_filter.mp hp).1
  have hPs_x : ∀ p ∈ Ps, (SubA2State.x D) ∉ p.1 := fun p hp => (mem_filter.mp hp).2.2
  -- py1 ≤ nhw: every W012-Y pair of color f hits a distinct vertex of W012_hi!
  have hpy1_le : (V3Rec.py1 ((v3Of D) f)) ≤ (SubA2State.nhw D) := by
    rw [hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    let Q := Ps.filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1
    have hdisj : Set.PairwiseDisjoint (Q : Set Entry) (fun p => p.1 ∩ (W012_hi D)) := fun p1 h1 p2 h2 hne => by
      change Disjoint _ _; rw [disjoint_left]; intro v hv1 hv2
      have h1f := (mem_filter.mp (mem_filter.mp h1).1).2.1
      have h2f := (mem_filter.mp (mem_filter.mp h2).1).2.1
      exact disjoint_left.mp (((SubA2State.hA D).2 p1 (hPs_sub (mem_filter.mp h1).1) p2 (hPs_sub (mem_filter.mp h2).1) hne).2 (h1f.trans h2f.symm))
        (mem_inter.mp hv1).1 (mem_inter.mp hv2).1
    have hcard1 : ∀ p ∈ Q, (p.1 ∩ (W012_hi D)).card = 1 := fun p hp => by
      obtain ⟨hpP, h1, h2⟩ := mem_filter.mp hp
      obtain ⟨w, hw⟩ := card_eq_one.mp h1
      obtain ⟨y, hy⟩ := card_eq_one.mp h2
      have hwP : w ∈ p.1 := (mem_inter.mp (hw ▸ mem_singleton_self w)).1
      have hwW : w ∈ (W012 D) := (mem_inter.mp (hw ▸ mem_singleton_self w)).2
      have hyP : y ∈ p.1 := (mem_inter.mp (hy ▸ mem_singleton_self y)).1
      have hyY : y ∈ (Y D) := (mem_inter.mp (hy ▸ mem_singleton_self y)).2
      have hwy : w ≠ y := fun h => by
        have hW : w ∈ (univ : Finset V) \ insert (SubA2State.x D) (nb (remaining (SubA2State.M D) (SubA2State.A D)) (SubA2State.x D)) := by
          rw [(SubA2Frame.hWeq (SubA2State.F D))]
          rcases (show w = (SubA2Frame.w0 (SubA2State.F D)) ∨ w = (SubA2Frame.w1 (SubA2State.F D)) ∨ w = (SubA2Frame.w2 (SubA2State.F D)) by simpa [W012] using hwW) with rfl | rfl | rfl <;> simp
        exact (mem_sdiff.mp hW).2 (mem_insert_of_mem (h ▸ hyY))
      have hp_eq : p.1 = {w, y} := (eq_of_subset_of_card_le (insert_subset hwP (singleton_subset_iff.mpr hyP))
        (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p (hPs_sub hpP)).1])).symm
      have hpA' : (({w, y} : B), f) ∈ (SubA2State.A D) := by
        have : (({w, y} : B), f) = p := Prod.ext hp_eq.symm (mem_filter.mp hpP).2.1.symm
        rw [this]; exact hPs_sub hpP
      have hhi := ((SubA2State.wy_f_pair_props D) hwW hyY hf hpA').1
      have hsub_eq : p.1 ∩ (W012_hi D) = {w} := by
        ext v; simp only [mem_inter, mem_singleton, W012_hi, mem_filter]
        constructor
        · rintro ⟨hvP, hvW, _⟩; exact mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hvP, hvW⟩)
        · rintro rfl; exact ⟨hwP, hwW, hhi⟩
      rw [hsub_eq, card_singleton]
    have hsub : Q.biUnion (fun p => p.1 ∩ (W012_hi D)) ⊆ (W012_hi D) := fun v hv => by
      obtain ⟨p, _, hvp⟩ := mem_biUnion.mp hv; exact (mem_inter.mp hvp).2
    have hle := card_le_card hsub
    rw [card_biUnion hdisj, sum_congr rfl hcard1, sum_const, smul_eq_mul, mul_one] at hle
    exact hle
  -- 2 * pyy = yP - py1 - py3 ≤ ny: every Y-Y pair of color f hits 2 distinct vertices of Y_hi!
  have hpyy_le : (V3Rec.yP ((v3Of D) f)) - (V3Rec.py1 ((v3Of D) f)) - (V3Rec.py3 ((v3Of D) f)) ≤ (SubA2State.ny D) := by
    have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) Ps hPs_sub hPs_x
    have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
    have hPs_eq : Ps = (SubA2State.A D).filter (fun p => p.2 = f) := by
      ext p; simp only [Ps, ApNoX, mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, h1, hx, h2⟩))⟩⟩
    have hcovY : (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (Y D)).card) + (∑ p ∈ Ps, (p.1 ∩ (Y D)).card) = 6 := by
      have h1 := suba2_color_used_card (SubA2State.hc D) (SubA2State.hA D) f (Y D); rw [← hPs_eq] at h1
      have hall : (Y D).filter (fun y => f ∈ used (SubA2State.c D) (SubA2State.A D) y) = (Y D) := filter_true_of_mem fun y hy =>
        suba2_full_Y (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hmin D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D) hy (mem_sdiff.mp hf).2
      rw [hall, (SubA2State.card_Y D)] at h1; omega
    have hyT_eq : (V3Rec.yT ((v3Of D) f)) = ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (Y D)).card := by
      unfold V3Rec.yT
      have hTcard : ∑ T ∈ cblk (SubA2State.c D) f, T.1.card = 3 * csz (SubA2State.c D) f + (cblk (SubA2State.c D) f |>.filter fun T => T.1.card = 4).card := by
        have h1 : ∀ T ∈ cblk (SubA2State.c D) f, T.1.card = 3 + if T.1.card = 4 then 1 else 0 := fun T hT => by
          have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
          have h4 : T.1.card ≤ 4 := QuadFrame.maxSize (SubA2State.hL D) T.1 (QuadCore.subset (SubA2State.hM D) (mem_filter.mp T.2).1)
          split_ifs <;> omega
        rw [sum_congr rfl h1, sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← sum_filter, sum_const, smul_eq_mul, mul_one]
        rfl
      have hsp_sum : ∑ T ∈ cblk (SubA2State.c D) f, T.1.card =
          (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012 D)).card) + (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W34 D)).card) +
          (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (Y D)).card) := by
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun T hT => ?_
        have hf3 : f ≠ (SubA2Frame.i3 (SubA2State.F D)) := fun h => (mem_sdiff.mp hf).2 (by simp [h])
        exact suba2_block_card_split (SubA2State.F D) ((SubA2Frame.hx_not (SubA2State.F D)) f hf3 T hT)
      dsimp only [W012, W34] at hsp_sum
      rw [hsp.2.1, hsp.2.2.1, hsp.2.2.2.1]; omega
    have hpy3_0 : (Ps.filter fun p => (p.1 ∩ (W34 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro p hp ⟨h34, hY1⟩
      -- Already proved in extract_v3; here we can just invoke suba2_w34_y_f_false
      obtain ⟨w, hw⟩ := card_eq_one.mp h34; obtain ⟨y, hy⟩ := card_eq_one.mp hY1
      have hwP := (mem_inter.mp (hw ▸ mem_singleton_self w)).1; have hw34 := (mem_inter.mp (hw ▸ mem_singleton_self w)).2
      have hyP := (mem_inter.mp (hy ▸ mem_singleton_self y)).1; have hyY := (mem_inter.mp (hy ▸ mem_singleton_self y)).2
      have hwy : w ≠ y := fun h => by
        have hW : w ∈ (univ : Finset V) \ insert (SubA2State.x D) (nb (remaining (SubA2State.M D) (SubA2State.A D)) (SubA2State.x D)) := by
          rw [(SubA2Frame.hWeq (SubA2State.F D))]
          rcases (show w = (SubA2Frame.w3 (SubA2State.F D)) ∨ w = (SubA2Frame.w4 (SubA2State.F D)) by simpa [W34] using hw34) with rfl | rfl <;> simp
        exact (mem_sdiff.mp hW).2 (mem_insert_of_mem (h ▸ hyY))
      have hp_eq : p.1 = {y, w} := (eq_of_subset_of_card_le (insert_subset hyP (singleton_subset_iff.mpr hwP))
        (by rw [card_pair hwy.symm, pair2 ((SubA2State.hA D).1 p (hPs_sub hp)).1])).symm
      have hpA' : (({y, w} : B), f) ∈ (SubA2State.A D) := by
        have : (({y, w} : B), f) = p := Prod.ext hp_eq.symm (mem_filter.mp hp).2.1.symm
        rw [this]; exact hPs_sub hp
      have hcsz := suba2_c01_csz (SubA2State.hM D) (SubA2State.hno6 D) (SubA2State.hc D) (SubA2State.hbal D) (SubA2Frame.hTx_eq (SubA2State.F D)) (SubA2Frame.hTxc (SubA2State.F D)) (SubA2State.hcsz1 D) (SubA2Frame.hx_not (SubA2State.F D))
      rcases (show w = (SubA2Frame.w3 (SubA2State.F D)) ∨ w = (SubA2Frame.w4 (SubA2State.F D)) by simpa [W34] using hw34) with rfl | rfl
      · exact suba2_w34_y_f_false (SubA2State.hM D) (SubA2State.hA D) (SubA2State.hmin D) (SubA2Frame.hw3x (SubA2State.F D)).symm (SubA2State.hrx D) hcsz.1 (mem_nb.mp hyY) hpA' hfx
      · exact suba2_w34_y_f_false (SubA2State.hM D) (SubA2State.hA D) (SubA2State.hmin D) (SubA2Frame.hw4x (SubA2State.F D)).symm (SubA2State.hrx D) hcsz.2.1 (mem_nb.mp hyY) hpA' hfx
    have h2pyy : (V3Rec.yP ((v3Of D) f)) - (V3Rec.py1 ((v3Of D) f)) - (V3Rec.py3 ((v3Of D) f)) =
        2 * (Ps.filter fun p => (p.1 ∩ (Y D)).card = 2).card := by
      unfold V3Rec.yP; rw [hyT_eq, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have h1 : ∑ p ∈ Ps, (p.1 ∩ (Y D)).card =
          (Ps.filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card +
          (Ps.filter fun p => (p.1 ∩ (W34 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card +
          2 * (Ps.filter fun p => (p.1 ∩ (Y D)).card = 2).card := hps.2.2.1
      rw [hpy3_0, add_zero] at h1
      rw [h1] at hcovY
      change 6 - (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (Y D)).card) -
        (Ps.filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card - 0 = _
      omega
    rw [h2pyy]
    let Q := Ps.filter fun p => (p.1 ∩ (Y D)).card = 2
    have hdisj : Set.PairwiseDisjoint (Q : Set Entry) (fun p => p.1 ∩ (Y_hi D)) := fun p1 h1 p2 h2 hne => by
      change Disjoint _ _; rw [disjoint_left]; intro v hv1 hv2
      have h1f := (mem_filter.mp (mem_filter.mp h1).1).2.1
      have h2f := (mem_filter.mp (mem_filter.mp h2).1).2.1
      exact disjoint_left.mp (((SubA2State.hA D).2 p1 (hPs_sub (mem_filter.mp h1).1) p2 (hPs_sub (mem_filter.mp h2).1) hne).2 (h1f.trans h2f.symm))
        (mem_inter.mp hv1).1 (mem_inter.mp hv2).1
    have hcard2 : ∀ p ∈ Q, (p.1 ∩ (Y_hi D)).card = 2 := fun p hp => by
      obtain ⟨hpP, h2⟩ := mem_filter.mp hp
      obtain ⟨y1, y2, hy12, hy_eq⟩ := card_eq_two.mp h2
      have h1m : y1 ∈ p.1 ∩ (Y D) := by rw [hy_eq]; simp
      have h2m : y2 ∈ p.1 ∩ (Y D) := by rw [hy_eq]; simp
      have hy1P : y1 ∈ p.1 := (mem_inter.mp h1m).1
      have hy1Y : y1 ∈ (Y D) := (mem_inter.mp h1m).2
      have hy2P : y2 ∈ p.1 := (mem_inter.mp h2m).1
      have hy2Y : y2 ∈ (Y D) := (mem_inter.mp h2m).2
      have hp_eq : p.1 = {y1, y2} := (eq_of_subset_of_card_le (insert_subset hy1P (singleton_subset_iff.mpr hy2P))
        (by rw [card_pair hy12, pair2 ((SubA2State.hA D).1 p (hPs_sub hpP)).1])).symm
      have hpA' : (({y1, y2} : B), f) ∈ (SubA2State.A D) := by
        have : (({y1, y2} : B), f) = p := Prod.ext hp_eq.symm (mem_filter.mp hpP).2.1.symm
        rw [this]; exact hPs_sub hpP
      have hpr := suba2_yy_f_pair_props (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hmin D) (SubA2State.hrx D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D) hy1Y hy2Y hy12 (mem_sdiff.mp hf).2 hpA'
      have hsub_eq : p.1 ∩ (Y_hi D) = {y1, y2} := by
        ext v; simp only [mem_inter, Y_hi, mem_filter, V2Rec.isHi, v2Of, Nat.ble_eq, hp_eq, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hv, _⟩; exact hv
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hy1Y, by omega⟩
          · exact ⟨Or.inr rfl, hy2Y, by omega⟩
      rw [hsub_eq, card_pair hy12]
    have hsub : Q.biUnion (fun p => p.1 ∩ (Y_hi D)) ⊆ (Y_hi D) := fun v hv => by
      obtain ⟨p, _, hvp⟩ := mem_biUnion.mp hv; exact (mem_inter.mp hvp).2
    have hle := card_le_card hsub
    rw [card_biUnion hdisj, sum_congr rfl hcard2, sum_const, smul_eq_mul, mul_comm] at hle
    exact hle
  exact ⟨hpy1_le, hpyy_le⟩

private lemma hg4_mem (i : Fin 3) : (g4 D) i ∈ vOAll :=
  ((SubA2State.v4Of_spec D) (finEnum (O_cols D) (SubA2State.card_O D) i).2).1

private lemma hg5_mem (c0Fixed : Bool) (hWA : c0Fixed = true → (V5Rec.wA (v5Of D)) = (SubA2State.wA0 D) ∧ (V5Rec.yA (v5Of D)) = (SubA2State.yA0 D))
    (i : Fin 1) :
    (g5 D) i ∈ (if c0Fixed then vC0All.filter (fun x => (V5Rec.wA x) == (SubA2State.wA0 D) && (V5Rec.yA x) == (SubA2State.yA0 D)) else vC0All) := by
  change (v5Of D) ∈ _
  cases c0Fixed
  · exact (SubA2State.v5Of_spec D).1
  · rw [if_pos rfl, List.mem_filter]
    obtain ⟨h1, h2⟩ := hWA rfl
    exact ⟨(SubA2State.v5Of_spec D).1, by simp [h1, h2]⟩

/-- Helper: `c0` covers `wA0` vertices of `W012` and `yA0` vertices of `Y`, matching `v5Of.wA` and `v5Of.yA`. -/
private lemma v5_wA_yA_eq : (V5Rec.wA (v5Of D)) = (SubA2State.wA0 D) ∧ (V5Rec.yA (v5Of D)) = (SubA2State.yA0 D) := by
  have hsp := (SubA2State.v5Of_spec D).2
  have hcblk3 : cblk (SubA2State.c D) (SubA2State.c0 D) = {(SubA2Frame.Tx (SubA2State.F D))} := by
    obtain ⟨Z, hZ⟩ := card_eq_one.mp (SubA2State.hcsz1 D)
    dsimp only [SubA2State.c0]
    have hTxm : (SubA2Frame.Tx (SubA2State.F D)) ∈ cblk (SubA2State.c D) (SubA2Frame.i3 (SubA2State.F D)) := mem_filter.mpr ⟨mem_attach _ _, (SubA2Frame.hTxc (SubA2State.F D))⟩
    rw [hZ] at hTxm; rw [hZ, mem_singleton.mp hTxm]
  have hPs_eq : ApNoX (SubA2State.A D) (SubA2State.x D) (SubA2State.c0 D) = (SubA2State.A D).filter (fun p => p.2 = (SubA2State.c0 D)) := by
    ext p; simp only [ApNoX, mem_filter]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx =>
      disjoint_left.mp (((SubA2State.hA D).1 p h1).2 (SubA2Frame.Tx (SubA2State.F D)) ((SubA2Frame.hTxc (SubA2State.F D)).trans h2.symm)) (by rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; simp) hx⟩⟩
  have hTx_W0 : ((SubA2Frame.Tx (SubA2State.F D)).1 ∩ (W012 D)).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
    obtain ⟨h1, h2⟩ := mem_inter.mp hv; rw [(SubA2Frame.hTx_eq (SubA2State.F D))] at h1
    rcases (show v = (SubA2State.x D) ∨ v = (SubA2Frame.w3 (SubA2State.F D)) ∨ v = (SubA2Frame.w4 (SubA2State.F D)) by simpa using h1) with rfl | rfl | rfl
    · simp [W012, (SubA2Frame.hw0x (SubA2State.F D)).symm, (SubA2Frame.hw1x (SubA2State.F D)).symm, (SubA2Frame.hw2x (SubA2State.F D)).symm] at h2
    · simp [W012, (SubA2Frame.hw03 (SubA2State.F D)).symm, (SubA2Frame.hw13 (SubA2State.F D)).symm, (SubA2Frame.hw23 (SubA2State.F D)).symm] at h2
    · simp [W012, (SubA2Frame.hw04 (SubA2State.F D)).symm, (SubA2Frame.hw14 (SubA2State.F D)).symm, (SubA2Frame.hw24 (SubA2State.F D)).symm] at h2
  have hTx_Y : ((SubA2Frame.Tx (SubA2State.F D)).1 ∩ (Y D)).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
    obtain ⟨h1, h2⟩ := mem_inter.mp hv; rw [(SubA2Frame.hTx_eq (SubA2State.F D))] at h1
    rcases (show v = (SubA2State.x D) ∨ v = (SubA2Frame.w3 (SubA2State.F D)) ∨ v = (SubA2Frame.w4 (SubA2State.F D)) by simpa using h1) with rfl | rfl | rfl
    · exact mem_pair_ne (mem_sdiff.mp (mem_nb.mp h2)).1 rfl
    · have hW : (SubA2Frame.w3 (SubA2State.F D)) ∈ (univ : Finset V) \ insert (SubA2State.x D) (nb (remaining (SubA2State.M D) (SubA2State.A D)) (SubA2State.x D)) := by rw [(SubA2Frame.hWeq (SubA2State.F D))]; simp
      exact (mem_sdiff.mp hW).2 (mem_insert_of_mem h2)
    · have hW : (SubA2Frame.w4 (SubA2State.F D)) ∈ (univ : Finset V) \ insert (SubA2State.x D) (nb (remaining (SubA2State.M D) (SubA2State.A D)) (SubA2State.x D)) := by rw [(SubA2Frame.hWeq (SubA2State.F D))]; simp
      exact (mem_sdiff.mp hW).2 (mem_insert_of_mem h2)
  have h1 := suba2_color_used_card (SubA2State.hc D) (SubA2State.hA D) (SubA2State.c0 D) (W012 D)
  rw [hcblk3, sum_singleton, hTx_W0, zero_add, ← hPs_eq] at h1
  have h2 := suba2_color_used_card (SubA2State.hc D) (SubA2State.hA D) (SubA2State.c0 D) (Y D)
  rw [hcblk3, sum_singleton, hTx_Y, zero_add, ← hPs_eq] at h2
  exact ⟨hsp.1.trans h1.symm, hsp.2.1.trans h2.symm⟩

end SubA2State

end SubA2Setup

/- === SubA2SoundEq2 === -/

/- Soundness of all 27 base equalities (`EQ_*`) for SubA2 c0=1. -/



namespace SubA2Setup

open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 SubA2Farkas

namespace SubA2State

variable (D : SubA2State)

private lemma sum_fin21_expand (f : Fin 21 → Int) :
    ∑ s : Fin 21, f s =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 +
    (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (f 18 + (f 19 + f 20))))))))))))))))))) = _
  ring

private lemma sum_pn_int {α : Type*} (s : Finset α) (p q : α → Nat) :
    ∑ a ∈ s, pnVal (p a, q a) = ((∑ a ∈ s, p a : Nat) : Int) - ((∑ a ∈ s, q a : Nat) : Int) := by
  simp only [pnVal, sum_sub_distrib, Nat.cast_sum]

/-- `W012_hi` is the disjoint union of `W51`, `W52c0`, `W52c1`, `W6`. -/
private lemma w012_hi_part (w : V) (hw : w ∈ (W012 D)) :
    let v := (v0Of D) w
    (V0Rec.isHi v) = true →
      ((V0Rec.isW51 v) = true ∧ (V0Rec.isW52c0 v) = false ∧ (V0Rec.isW52c1 v) = false ∧ (V0Rec.isW6 v) = false) ∨
      ((V0Rec.isW51 v) = false ∧ (V0Rec.isW52c0 v) = true ∧ (V0Rec.isW52c1 v) = false ∧ (V0Rec.isW6 v) = false) ∨
      ((V0Rec.isW51 v) = false ∧ (V0Rec.isW52c0 v) = false ∧ (V0Rec.isW52c1 v) = true ∧ (V0Rec.isW6 v) = false) ∨
      ((V0Rec.isW51 v) = false ∧ (V0Rec.isW52c0 v) = false ∧ (V0Rec.isW52c1 v) = false ∧ (V0Rec.isW6 v) = true) := by
  intro v hhi
  have hmem := (SubA2State.hg0_mem D) 11 (by
    unfold SubA2State.Nc0 SubA2State.wA0 SubA2State.yA0
    have h1 := (card_filter_le (W012 D) (fun w => (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w)).trans (Nat.le_of_eq (SubA2State.card_W012 D))
    have h2 := (card_filter_le (Y D) (fun y => (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y)).trans (Nat.le_of_eq (SubA2State.card_Y D))
    omega)
  let i := (finEnum (W012 D) (SubA2State.card_W012 D)).symm ⟨w, hw⟩
  have hgi : (g0 D) i = v := by unfold g0 i; simp [v]
  have hv_mem : v ∈ genV0 (SubA2State.qM D) 11 := hgi ▸ hmem i
  -- Directly unpack genV0 bounds on v!
  have hv_mem : v ∈ genV0Raw 4 11 := by rw [v0Full_eq]; exact (List.mem_filter.mp hv_mem).1
  unfold genV0Raw at hv_mem
  rw [List.mem_flatMap] at hv_mem; obtain ⟨r, hr, hv_mem⟩ := hv_mem
  rw [List.mem_flatMap] at hv_mem; obtain ⟨td, htd, hv_mem⟩ := hv_mem
  rw [List.mem_flatMap] at hv_mem; obtain ⟨ac, hac, hv_mem⟩ := hv_mem
  split_ifs at hv_mem with hc1
  · rw [List.mem_flatMap] at hv_mem; obtain ⟨qd, _, hv_mem⟩ := hv_mem
    rw [List.mem_filterMap] at hv_mem; obtain ⟨uc0, huc0, hv_mem⟩ := hv_mem
    split_ifs at hv_mem with hc2
    injection hv_mem with hveq
    have hveq' : v = V0Rec.mk r ac td qd uc0 := hveq.symm
    rw [hveq'] at hhi ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, beq_iff_eq] at hc1 hc2 hhi
    simp only [List.mem_range] at hr htd hac
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at huc0
    unfold V0Rec.isHi V0Rec.acFcap at hhi
    unfold V0Rec.isW51 V0Rec.isW52c0 V0Rec.isW52c1 V0Rec.isW6 V0Rec.isHi V0Rec.uO V0Rec.acFcap
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, beq_iff_eq] at hhi
    have h56 : r = 5 ∨ r = 6 := by omega
    rcases h56 with rfl | rfl
    · have huo : ac + td - 3 = 1 ∨ ac + td - 3 = 2 := by
        by_cases ht0 : td = 0
        · subst ht0
          have hne4 : ac ≠ 4 := fun h4 => by have := hhi.1.2; subst h4; simp at this
          omega
        · omega
      have hne540 : ¬(ac = 4 ∧ td = 0) := fun ⟨h4, h0⟩ => by have := hhi.1.2; subst h4; subst h0; simp at this
      rcases huo with hu1 | hu2
      · left; simp [hu1]; exact ⟨by omega, by omega⟩
      · rcases huc0 with rfl | rfl
        · right; left; simp [hu2]; omega
        · right; right; left; simp [hu2]; omega
    · right; right; right; simp; omega
  · cases hv_mem

/-- Helper: `cblk D.c D.c0 = {D.F.Tx}`. -/
private lemma cblk_c0_eq : cblk (SubA2State.c D) (SubA2State.c0 D) = {(SubA2Frame.Tx (SubA2State.F D))} := by
  obtain ⟨Z, hZ⟩ := card_eq_one.mp (SubA2State.hcsz1 D)
  dsimp only [SubA2State.c0]
  have hTxm : (SubA2Frame.Tx (SubA2State.F D)) ∈ cblk (SubA2State.c D) (SubA2Frame.i3 (SubA2State.F D)) := mem_filter.mpr ⟨mem_attach _ _, (SubA2Frame.hTxc (SubA2State.F D))⟩
  rw [hZ] at hTxm; rw [hZ, mem_singleton.mp hTxm]

/-- Helper: `∑ j : I, csz D.c j = D.Lm`. -/
private lemma sum_csz_eq_Lm : ∑ j : I, csz (SubA2State.c D) j = (SubA2State.Lm D) := by
  have h1 : ∀ j : I, csz (SubA2State.c D) j = ∑ T : ↑(Triples (SubA2State.M D)), if (SubA2State.c D) T = j then 1 else 0 := fun j => by
    unfold csz cblk; rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; rfl
  rw [sum_congr rfl fun j _ => h1 j, sum_comm]
  have h2 : ∀ T : ↑(Triples (SubA2State.M D)), (∑ j : I, if (SubA2State.c D) T = j then 1 else 0) = 1 := fun T => by simp
  rw [sum_congr rfl fun T _ => h2 T, sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_coe]; rfl

/-- Helper: sum over `j : I` of `∑ T ∈ cblk D.c j, f T` equals `∑ T : ↑(Triples D.M), f T`. -/
private lemma sum_cblk_all {β : Type*} [AddCommMonoid β] (f : ↑(Triples (SubA2State.M D)) → β) :
    ∑ j : I, ∑ T ∈ cblk (SubA2State.c D) j, f T = ∑ T : ↑(Triples (SubA2State.M D)), f T := by
  have hdisj : Set.PairwiseDisjoint ((univ : Finset I) : Set I) (fun j => cblk (SubA2State.c D) j) := fun j1 _ j2 _ hne => by
    change Disjoint _ _; rw [disjoint_left]; intro T h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [← sum_biUnion hdisj]
  have heq : (univ : Finset I).biUnion (fun j => cblk (SubA2State.c D) j) = univ := by
    ext T; simp [cblk]
  rw [heq]

/-- Helper: sum over `T ∈ Triples D.M` of `(T ∩ U).card` equals `∑ v ∈ U, td D.M v`. -/
private lemma sum_triples_inter (U : Finset V) :
    ∑ T : ↑(Triples (SubA2State.M D)), (T.1 ∩ U).card = ∑ v ∈ U, td (SubA2State.M D) v := by
  have h1 := dbl_count_mem (Triples (SubA2State.M D)) U id
  dsimp only [id_eq] at h1
  have h2 : ∑ v ∈ U, ((Triples (SubA2State.M D)).filter fun a => v ∈ a).card = ∑ v ∈ U, td (SubA2State.M D) v := rfl
  rw [← h2, h1, ← sum_attach (Triples (SubA2State.M D)) (fun T => (T ∩ U).card)]; rfl

/-- Helper: sum over size-4 blocks of `(T ∩ U).card` equals `∑ v ∈ U, qdM D.M v`. -/
private lemma sum_quads_inter (U : Finset V) :
    ∑ T ∈ (univ : Finset ↑(Triples (SubA2State.M D))).filter (fun T => T.1.card = 4), (T.1 ∩ U).card =
      ∑ v ∈ U, qdM (SubA2State.M D) v := by
  let Q := (Triples (SubA2State.M D)).filter fun T => T.card = 4
  have h1 := dbl_count_mem Q U id
  dsimp only [id_eq] at h1
  have h2 : ∑ v ∈ U, (Q.filter fun a => v ∈ a).card = ∑ v ∈ U, qdM (SubA2State.M D) v := by
    refine sum_congr rfl fun v _ => ?_
    unfold qdM Q; rw [filter_filter]
  rw [← h2, h1]
  have hbi : ∑ T ∈ (univ : Finset ↑(Triples (SubA2State.M D))).filter (fun T => T.1.card = 4), (T.1 ∩ U).card =
      ∑ T ∈ Q, (T ∩ U).card := by
    refine sum_nbij Subtype.val (fun T hT => mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun T hT => ⟨⟨T, (mem_filter.mp hT).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hT).2⟩, rfl⟩)
      (fun _ _ => rfl)
  exact hbi

/-- 1. `EQ_LM`: `∑_F Lf + ∑_O k = Lm - 1`. -/
private lemma eq_lm_sound :
    (∑ f ∈ (F_cols D), (V3Rec.Lf ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.k ((v4Of D) o))) = (SubA2State.Lm D) - 1 := by
  have h1 := (SubA2State.sum_csz_eq_Lm D)
  rw [suba2_sum_I_split (SubA2State.F D), (SubA2State.hcsz1 D)] at h1
  have hF : ∑ f ∈ (F_cols D), (V3Rec.Lf ((v3Of D) f)) = ∑ f ∈ (F_cols D), csz (SubA2State.c D) f :=
    sum_congr rfl fun f hf => ((SubA2State.v3Of_spec D) hf).2.2.1
  have hO : ∑ o ∈ (O_cols D), (V4Rec.k ((v4Of D) o)) = ∑ o ∈ (O_cols D), csz (SubA2State.c D) o :=
    sum_congr rfl fun o ho => ((SubA2State.v4Of_spec D) ho).2.1
  change (∑ f ∈ (F_cols D), csz (SubA2State.c D) f) + (∑ o ∈ (O_cols D), csz (SubA2State.c D) o) + 1 = (SubA2State.Lm D) at h1
  rw [hF, hO]; omega

/-- 2. `EQ_UF34`: `∑_F b = ∑_{W34} uF`. -/
private lemma eq_uf34_sound :
    ∑ f ∈ (F_cols D), (V3Rec.b ((v3Of D) f)) = ∑ w ∈ (W34 D), (V1Rec.uF ((v1Of D) w)) := by
  have hF : ∑ f ∈ (F_cols D), (V3Rec.b ((v3Of D) f)) = ∑ f ∈ (F_cols D), ((W34 D).filter fun w => f ∈ used (SubA2State.c D) (SubA2State.A D) w).card :=
    sum_congr rfl fun f hf => ((SubA2State.v3Of_spec D) hf).2.1
  rw [hF]
  have h1 : ∀ f ∈ (F_cols D), ((W34 D).filter fun w => f ∈ used (SubA2State.c D) (SubA2State.A D) w).card =
      ∑ w ∈ (W34 D), if f ∈ used (SubA2State.c D) (SubA2State.A D) w then 1 else 0 := fun f _ => by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun w _ => ?_
  unfold v1Of uFOf; rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  congr 1; ext f; simp only [mem_filter, mem_inter]; tauto

/-- 3. `EQ_TD34`: `∑_F w34t + ∑_O w34t + 2 = ∑_{W34} td`. -/
private lemma eq_td34_sound :
    (∑ f ∈ (F_cols D), (V3Rec.w34t ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.w34t ((v4Of D) o))) + 2 =
      ∑ w ∈ (W34 D), (V1Rec.td ((v1Of D) w)) := by
  have h1 := (SubA2State.sum_triples_inter D) (W34 D)
  rw [← (SubA2State.sum_cblk_all D), suba2_sum_I_split (SubA2State.F D)] at h1
  have hc0 : ∑ T ∈ cblk (SubA2State.c D) (SubA2Frame.i3 (SubA2State.F D)), (T.1 ∩ (W34 D)).card = 2 := by
    rw [show (SubA2Frame.i3 (SubA2State.F D)) = (SubA2State.c0 D) from rfl, (SubA2State.cblk_c0_eq D), sum_singleton]
    have heq : (SubA2Frame.Tx (SubA2State.F D)).1 ∩ (W34 D) = (W34 D) := by
      rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; ext v; simp [W34]
    rw [heq, (SubA2State.card_W34 D)]
  have hF : ∑ f ∈ (F_cols D), (V3Rec.w34t ((v3Of D) f)) = ∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W34 D)).card :=
    sum_congr rfl fun f hf => ((SubA2State.v3Of_spec D) hf).2.2.2.2.2.1
  have hO : ∑ o ∈ (O_cols D), (V4Rec.w34t ((v4Of D) o)) = ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W34 D)).card :=
    sum_congr rfl fun o ho => ((SubA2State.v4Of_spec D) ho).2.2.2.2.2.2.2.2.2.2.1
  rw [hF, hO, ← hc0]; exact h1

/-- 4. `EQ_TD012`: `∑_F w012t + ∑_O w012t = ∑_{W012} td`. -/
private lemma eq_td012_sound :
    (∑ f ∈ (F_cols D), (V3Rec.w012t ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.w012t ((v4Of D) o))) =
      ∑ w ∈ (W012 D), (V0Rec.td ((v0Of D) w)) := by
  have h1 := (SubA2State.sum_triples_inter D) (W012 D)
  rw [← (SubA2State.sum_cblk_all D), suba2_sum_I_split (SubA2State.F D)] at h1
  have hc0 : ∑ T ∈ cblk (SubA2State.c D) (SubA2Frame.i3 (SubA2State.F D)), (T.1 ∩ (W012 D)).card = 0 := by
    rw [show (SubA2Frame.i3 (SubA2State.F D)) = (SubA2State.c0 D) from rfl, (SubA2State.cblk_c0_eq D), sum_singleton, card_eq_zero, eq_empty_iff_forall_notMem]
    intro v hv; obtain ⟨h1, h2⟩ := mem_inter.mp hv; rw [(SubA2Frame.hTx_eq (SubA2State.F D))] at h1
    rcases (show v = (SubA2State.x D) ∨ v = (SubA2Frame.w3 (SubA2State.F D)) ∨ v = (SubA2Frame.w4 (SubA2State.F D)) by simpa using h1) with rfl | rfl | rfl
    · simp [W012, (SubA2Frame.hw0x (SubA2State.F D)).symm, (SubA2Frame.hw1x (SubA2State.F D)).symm, (SubA2Frame.hw2x (SubA2State.F D)).symm] at h2
    · simp [W012, (SubA2Frame.hw03 (SubA2State.F D)).symm, (SubA2Frame.hw13 (SubA2State.F D)).symm, (SubA2Frame.hw23 (SubA2State.F D)).symm] at h2
    · simp [W012, (SubA2Frame.hw04 (SubA2State.F D)).symm, (SubA2Frame.hw14 (SubA2State.F D)).symm, (SubA2Frame.hw24 (SubA2State.F D)).symm] at h2
  have hF : ∑ f ∈ (F_cols D), (V3Rec.w012t ((v3Of D) f)) = ∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012 D)).card :=
    sum_congr rfl fun f hf => by
      have hs := ((SubA2State.v3Of_spec D) hf).2; unfold V3Rec.w012t; rw [hs.2.2.2.1, hs.2.2.2.2.1]; dsimp only [W012, W34]; omega
  have hO : ∑ o ∈ (O_cols D), (V4Rec.w012t ((v4Of D) o)) = ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012 D)).card :=
    sum_congr rfl fun o ho => by
      have hs := ((SubA2State.v4Of_spec D) ho).2; unfold V4Rec.w012t; rw [hs.2.2.1, hs.2.2.2.2.2.2.2.2.2.1]; dsimp only [W012, W34]; omega
  rw [hF, hO]; change _ + _ + 0 = _ at h1; rw [hc0, add_zero] at h1; exact h1

/-- 5. `EQ_Q012`: `∑_{W012} qd = ∑_F qW012 + ∑_O qW012`. -/
private lemma eq_q012_sound :
    ∑ w ∈ (W012 D), (V0Rec.qd ((v0Of D) w)) =
      (∑ f ∈ (F_cols D), (V3Rec.qW012 ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.qW012 ((v4Of D) o))) := by
  have h1 := (SubA2State.sum_quads_inter D) (W012 D)
  rw [sum_filter, ← (SubA2State.sum_cblk_all D), suba2_sum_I_split (SubA2State.F D)] at h1
  have hTx3 : (SubA2Frame.Tx (SubA2State.F D)).1.card = 3 := by rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; simp [(SubA2Frame.hw3x (SubA2State.F D)).symm, (SubA2Frame.hw4x (SubA2State.F D)).symm, (SubA2Frame.hw34 (SubA2State.F D))]
  have hc0 : ∑ T ∈ cblk (SubA2State.c D) (SubA2Frame.i3 (SubA2State.F D)), (if T.1.card = 4 then (T.1 ∩ (W012 D)).card else 0) = 0 := by
    rw [show (SubA2Frame.i3 (SubA2State.F D)) = (SubA2State.c0 D) from rfl, (SubA2State.cblk_c0_eq D), sum_singleton, if_neg (by omega)]
  have hF : ∑ f ∈ (F_cols D), (V3Rec.qW012 ((v3Of D) f)) =
      ∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, if T.1.card = 4 then (T.1 ∩ (W012 D)).card else 0 :=
    sum_congr rfl fun f hf => by rw [((SubA2State.v3Of_spec D) hf).2.2.2.2.2.2.1, sum_filter]; rfl
  have hO : ∑ o ∈ (O_cols D), (V4Rec.qW012 ((v4Of D) o)) =
      ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, if T.1.card = 4 then (T.1 ∩ (W012 D)).card else 0 :=
    sum_congr rfl fun o ho => by rw [((SubA2State.v4Of_spec D) ho).2.2.2.2.1, sum_filter]; rfl
  change ∑ v ∈ (W012 D), qdM (SubA2State.M D) v = _
  rw [hF, hO, ← h1, hc0, add_zero]; rfl

/-- 6. `EQ_Q34`: `∑_{W34} qd = ∑_F qW34 + ∑_O qW34`. -/
private lemma eq_q34_sound :
    ∑ w ∈ (W34 D), (V1Rec.qd ((v1Of D) w)) =
      (∑ f ∈ (F_cols D), (V3Rec.qW34 ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.qW34 ((v4Of D) o))) := by
  have h1 := (SubA2State.sum_quads_inter D) (W34 D)
  rw [sum_filter, ← (SubA2State.sum_cblk_all D), suba2_sum_I_split (SubA2State.F D)] at h1
  have hTx3 : (SubA2Frame.Tx (SubA2State.F D)).1.card = 3 := by rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; simp [(SubA2Frame.hw3x (SubA2State.F D)).symm, (SubA2Frame.hw4x (SubA2State.F D)).symm, (SubA2Frame.hw34 (SubA2State.F D))]
  have hc0 : ∑ T ∈ cblk (SubA2State.c D) (SubA2Frame.i3 (SubA2State.F D)), (if T.1.card = 4 then (T.1 ∩ (W34 D)).card else 0) = 0 := by
    rw [show (SubA2Frame.i3 (SubA2State.F D)) = (SubA2State.c0 D) from rfl, (SubA2State.cblk_c0_eq D), sum_singleton, if_neg (by omega)]
  have hF : ∑ f ∈ (F_cols D), (V3Rec.qW34 ((v3Of D) f)) =
      ∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, if T.1.card = 4 then (T.1 ∩ (W34 D)).card else 0 :=
    sum_congr rfl fun f hf => by rw [((SubA2State.v3Of_spec D) hf).2.2.2.2.2.2.2.1, sum_filter]; rfl
  have hO : ∑ o ∈ (O_cols D), (V4Rec.qW34 ((v4Of D) o)) =
      ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, if T.1.card = 4 then (T.1 ∩ (W34 D)).card else 0 :=
    sum_congr rfl fun o ho => by rw [((SubA2State.v4Of_spec D) ho).2.2.2.2.2.1, sum_filter]; rfl
  change ∑ v ∈ (W34 D), qdM (SubA2State.M D) v = _
  rw [hF, hO, ← h1, hc0, add_zero]; rfl

/-- 7. `EQ_QSUM`: `∑_{W012} qd + ∑_{W34} qd + ∑_Y qd = 4 * qM`. -/
private lemma eq_qsum_sound :
    (∑ w ∈ (W012 D), (V0Rec.qd ((v0Of D) w))) + (∑ w ∈ (W34 D), (V1Rec.qd ((v1Of D) w))) + (∑ y ∈ (Y D), (V2Rec.qd ((v2Of D) y))) = 4 * (SubA2State.qM D) := by
  have h1 := suba2_sum_qdM (SubA2State.hL D) (SubA2State.hM D)
  rw [suba2_sum_V_split (SubA2State.F D)] at h1
  have hqx0 : qdM (SubA2State.M D) (SubA2State.x D) = 0 := by
    unfold qdM; rw [card_eq_zero, filter_eq_empty_iff]; intro T hTM ⟨h4, hxT⟩
    have hTx : ⟨T, hTM⟩ = (SubA2Frame.Tx (SubA2State.F D)) := by
      have hti1 : (ti (M := (SubA2State.M D)) (SubA2State.x D)).card = 1 := by rw [ti_card, (SubA2State.htdx D)]
      have h1m : (⟨T, hTM⟩ : ↑(Triples (SubA2State.M D))) ∈ ti (M := (SubA2State.M D)) (SubA2State.x D) := mem_filter.mpr ⟨mem_attach _ _, hxT⟩
      have h2m : (SubA2Frame.Tx (SubA2State.F D)) ∈ ti (M := (SubA2State.M D)) (SubA2State.x D) := mem_filter.mpr ⟨mem_attach _ _, by rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; simp⟩
      exact card_le_one.mp (Nat.le_of_eq hti1) _ h1m _ h2m
    have hTx3 : (SubA2Frame.Tx (SubA2State.F D)).1.card = 3 := by rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; simp [(SubA2Frame.hw3x (SubA2State.F D)).symm, (SubA2Frame.hw4x (SubA2State.F D)).symm, (SubA2Frame.hw34 (SubA2State.F D))]
    have : T.card = 3 := by rw [← hTx3]; exact congrArg (fun Z : ↑(Triples (SubA2State.M D)) => Z.1.card) hTx
    omega
  rw [hqx0, zero_add] at h1; exact h1

/-- 8. `EQ_QM`: `∑_F qf + ∑_O q = qM`. -/
private lemma eq_qm_sound :
    (∑ f ∈ (F_cols D), (V3Rec.qf ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.q ((v4Of D) o))) = (SubA2State.qM D) := by
  have h1 : (SubA2State.qM D) = ∑ T : ↑(Triples (SubA2State.M D)), if T.1.card = 4 then 1 else 0 := by
    unfold SubA2State.qM; rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact (card_nbij Subtype.val (fun T hT => mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun T hT => ⟨⟨T, (mem_filter.mp hT).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hT).2⟩, rfl⟩)).symm
  rw [h1, ← (SubA2State.sum_cblk_all D), suba2_sum_I_split (SubA2State.F D)]
  have hTx3 : (SubA2Frame.Tx (SubA2State.F D)).1.card = 3 := by rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; simp [(SubA2Frame.hw3x (SubA2State.F D)).symm, (SubA2Frame.hw4x (SubA2State.F D)).symm, (SubA2Frame.hw34 (SubA2State.F D))]
  have hc0 : ∑ T ∈ cblk (SubA2State.c D) (SubA2Frame.i3 (SubA2State.F D)), (if T.1.card = 4 then 1 else 0) = 0 := by
    rw [show (SubA2Frame.i3 (SubA2State.F D)) = (SubA2State.c0 D) from rfl, (SubA2State.cblk_c0_eq D), sum_singleton, if_neg (by omega)]
  have hF : ∑ f ∈ (F_cols D), (V3Rec.qf ((v3Of D) f)) = ∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, if T.1.card = 4 then 1 else 0 :=
    sum_congr rfl fun f hf => by rw [((SubA2State.v3Of_spec D) hf).2.2.2.1, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hO : ∑ o ∈ (O_cols D), (V4Rec.q ((v4Of D) o)) = ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, if T.1.card = 4 then 1 else 0 :=
    sum_congr rfl fun o ho => by rw [((SubA2State.v4Of_spec D) ho).2.2.1, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [hF, hO, hc0, add_zero]; rfl

/-- Helper: double-count `uO` over any vertex set `U` disjoint from `{x}`. -/
private lemma sum_uO_on (U : Finset V) :
    ∑ v ∈ U, uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v =
      (∑ o ∈ (O_cols D), (U.filter fun v => o ∈ used (SubA2State.c D) (SubA2State.A D) v).card) +
      (U.filter fun v => (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v).card := by
  have h1 : ∀ v ∈ U, uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v =
      (∑ o ∈ (O_cols D), if o ∈ used (SubA2State.c D) (SubA2State.A D) v then 1 else 0) +
      (if (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v then 1 else 0) := fun v _ => by
    have heq : used (SubA2State.c D) (SubA2State.A D) v \ (F_cols D) = (insert (SubA2State.c0 D) (O_cols D)).filter (fun j => j ∈ used (SubA2State.c D) (SubA2State.A D) v) := by
      ext j; simp only [mem_sdiff, F_cols, O_cols, SubA2State.c0, mem_filter, mem_insert, mem_singleton, mem_univ, true_and]
      tauto
    have h3notO : (SubA2State.c0 D) ∉ (O_cols D) := by simp [O_cols, SubA2State.c0, (SubA2Frame.hi03 (SubA2State.F D)).symm, (SubA2Frame.hi13 (SubA2State.F D)).symm, (SubA2Frame.hi23 (SubA2State.F D)).symm]
    unfold uOOf; rw [heq, card_filter, sum_insert h3notO]; omega
  rw [sum_congr rfl h1, sum_add_distrib, sum_comm]
  congr 1
  · refine sum_congr rfl fun o _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  · rw [← sum_filter, sum_const, smul_eq_mul, mul_one]

/-- Helper: for `o ∈ O_cols`, `A.filter (p.2 = o)` is `insert ({x, w_o}, o) (ApNoX A x o)`. -/
private lemma filter_Ao_eq {o : I} (ho : o ∈ (O_cols D)) :
    ∃ w_o ∈ (W012 D), (({(SubA2State.x D), w_o} : B), o) ∉ ApNoX (SubA2State.A D) (SubA2State.x D) o ∧
      (SubA2State.A D).filter (fun p => p.2 = o) = insert (({(SubA2State.x D), w_o} : B), o) (ApNoX (SubA2State.A D) (SubA2State.x D) o) := by
  have hex : ∃ w_o ∈ (W012 D), (({(SubA2State.x D), w_o} : B), o) ∈ (SubA2State.A D) := by
    rcases (show o = (SubA2Frame.i0 (SubA2State.F D)) ∨ o = (SubA2Frame.i1 (SubA2State.F D)) ∨ o = (SubA2Frame.i2 (SubA2State.F D)) by simpa [O_cols] using ho) with rfl | rfl | rfl
    · exact ⟨(SubA2Frame.w0 (SubA2State.F D)), by simp [W012], (SubA2Frame.hp0 (SubA2State.F D))⟩
    · exact ⟨(SubA2Frame.w1 (SubA2State.F D)), by simp [W012], (SubA2Frame.hp1 (SubA2State.F D))⟩
    · exact ⟨(SubA2Frame.w2 (SubA2State.F D)), by simp [W012], (SubA2Frame.hp2 (SubA2State.F D))⟩
  obtain ⟨w_o, hw_o, hxp⟩ := hex
  refine ⟨w_o, hw_o, fun h => (mem_filter.mp h).2.2 (by simp), ?_⟩
  ext p; simp only [ApNoX, mem_filter, mem_insert]
  constructor
  · rintro ⟨hpA, hpo⟩
    by_cases hxp' : (SubA2State.x D) ∈ p.1
    · left; by_contra hne
      exact disjoint_left.mp (((SubA2State.hA D).2 p hpA _ hxp hne).2 hpo) hxp' (by simp)
    · exact Or.inr ⟨hpA, hpo, hxp'⟩
  · rintro (rfl | ⟨hpA, hpo, _⟩)
    · exact ⟨hxp, rfl⟩
    · exact ⟨hpA, hpo⟩

/-- 9. `EQ_UO34`: `∑_O (w34t + wA34) + 2 = ∑_{W34} uO`. -/
private lemma eq_uo34_sound :
    (∑ o ∈ (O_cols D), (V4Rec.w34u ((v4Of D) o))) + 2 = ∑ w ∈ (W34 D), (V1Rec.uO ((v1Of D) w)) := by
  have huO_eq : ∀ w ∈ (W34 D), (V1Rec.uO ((v1Of D) w)) = uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w := fun w _ => by
    unfold V1Rec.uO v1Of; dsimp only; have := uF_add_uO (SubA2State.hA D) (SubA2State.hc D) (F_cols D) w; omega
  rw [sum_congr rfl huO_eq, (SubA2State.sum_uO_on D) (W34 D)]
  have hc0_2 : ((W34 D).filter fun w => (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w).card = 2 := by
    have hall : (W34 D).filter (fun w => (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w) = (W34 D) := filter_true_of_mem fun w hw =>
      mem_union_left _ (mem_tc.mpr ⟨(SubA2Frame.Tx (SubA2State.F D)), by rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; rcases (show w = (SubA2Frame.w3 (SubA2State.F D)) ∨ w = (SubA2Frame.w4 (SubA2State.F D)) by simpa [W34] using hw) with rfl | rfl <;> simp, (SubA2Frame.hTxc (SubA2State.F D))⟩)
    rw [hall, (SubA2State.card_W34 D)]
  rw [hc0_2]; congr 1
  refine sum_congr rfl fun o ho => ?_
  have hsp := ((SubA2State.v4Of_spec D) ho).2
  obtain ⟨w_o, hw_o, hnot, hfilt⟩ := (SubA2State.filter_Ao_eq D) ho
  have hcard := suba2_color_used_card (SubA2State.hc D) (SubA2State.hA D) o (W34 D)
  rw [hfilt, sum_insert hnot] at hcard
  have hxw_disj : (({(SubA2State.x D), w_o} : B) ∩ (W34 D)).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
    obtain ⟨h1, h2⟩ := mem_inter.mp hv
    rcases (show v = (SubA2State.x D) ∨ v = w_o by simpa using h1) with rfl | rfl
    · simp [W34, (SubA2Frame.hw3x (SubA2State.F D)).symm, (SubA2Frame.hw4x (SubA2State.F D)).symm] at h2
    · simp only [W012, W34, mem_insert, mem_singleton] at hw_o h2
      rcases hw_o with rfl | rfl | rfl <;> rcases h2 with h | h
      · exact (SubA2Frame.hw03 (SubA2State.F D)) h
      · exact (SubA2Frame.hw04 (SubA2State.F D)) h
      · exact (SubA2Frame.hw13 (SubA2State.F D)) h
      · exact (SubA2Frame.hw14 (SubA2State.F D)) h
      · exact (SubA2Frame.hw23 (SubA2State.F D)) h
      · exact (SubA2Frame.hw24 (SubA2State.F D)) h
  rw [hxw_disj, zero_add] at hcard
  unfold V4Rec.w34u; rw [hsp.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.1, hcard]; rfl

/-- 10. `EQ_UO012`: `∑_O w012u + wA(c0) + 3 = ∑_{W012} uO`. -/
private lemma eq_uo012_sound :
    (∑ o ∈ (O_cols D), (V4Rec.w012u ((v4Of D) o))) + (V5Rec.wA (v5Of D)) + 3 = ∑ w ∈ (W012 D), (V0Rec.uO ((v0Of D) w)) := by
  have huO_eq : ∀ w ∈ (W012 D), (V0Rec.uO ((v0Of D) w)) = uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w := fun w hw => by
    unfold V0Rec.uO v0Of; dsimp only
    have hFsub : (F_cols D) ⊆ used (SubA2State.c D) (SubA2State.A D) w := fun f hf =>
      suba2_full_W012 (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hmin D) (SubA2State.hb0 D) (SubA2State.hrx D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D) hw (mem_sdiff.mp hf).2
    have huF3 : uFOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w = 3 := by unfold uFOf; rw [inter_eq_right.mpr hFsub, (SubA2State.card_F D)]
    have := uF_add_uO (SubA2State.hA D) (SubA2State.hc D) (F_cols D) w; omega
  rw [sum_congr rfl huO_eq, (SubA2State.sum_uO_on D) (W012 D), (SubA2State.v5_wA_yA_eq D).1]
  have hO_sum : ∑ o ∈ (O_cols D), ((W012 D).filter fun w => o ∈ used (SubA2State.c D) (SubA2State.A D) w).card =
      (∑ o ∈ (O_cols D), (V4Rec.w012u ((v4Of D) o))) + 3 := by
    have h1 : ∀ o ∈ (O_cols D), ((W012 D).filter fun w => o ∈ used (SubA2State.c D) (SubA2State.A D) w).card = (V4Rec.w012u ((v4Of D) o)) + 1 := fun o ho => by
      have hsp := ((SubA2State.v4Of_spec D) ho).2
      obtain ⟨w_o, hw_o, hnot, hfilt⟩ := (SubA2State.filter_Ao_eq D) ho
      have hcard := suba2_color_used_card (SubA2State.hc D) (SubA2State.hA D) o (W012 D)
      rw [hfilt, sum_insert hnot] at hcard
      have hxw1 : (({(SubA2State.x D), w_o} : B) ∩ (W012 D)).card = 1 := by
        have heq : ({(SubA2State.x D), w_o} : B) ∩ (W012 D) = {w_o} := by
          ext v; simp only [mem_inter, mem_insert, mem_singleton]
          refine ⟨fun ⟨h1, h2⟩ => h1.elim (fun hx => by subst hx; simp [W012, (SubA2Frame.hw0x (SubA2State.F D)).symm, (SubA2Frame.hw1x (SubA2State.F D)).symm, (SubA2Frame.hw2x (SubA2State.F D)).symm] at h2) id,
                  fun h => ⟨Or.inr h, h ▸ hw_o⟩⟩
        rw [heq, card_singleton]
      rw [hxw1] at hcard
      have hcard' : ((W012 D).filter fun v => o ∈ used (SubA2State.c D) (SubA2State.A D) v).card =
          (∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012 D)).card) + (1 + ∑ p ∈ ApNoX (SubA2State.A D) (SubA2State.x D) o, (p.1 ∩ (W012 D)).card) := hcard
      unfold V4Rec.w012u; rw [hsp.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.1]
      dsimp only [W012, W34] at hcard' ⊢; omega
    rw [sum_congr rfl h1, sum_add_distrib, sum_const, (SubA2State.card_O D)]; rfl
  rw [hO_sum]; unfold SubA2State.wA0; omega

/-- 11. `EQ_TDY`: `∑_Y td = ∑_F yT + ∑_O yT`. -/
private lemma eq_tdy_sound :
    ∑ y ∈ (Y D), (V2Rec.td ((v2Of D) y)) =
      (∑ f ∈ (F_cols D), (V3Rec.yT ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.yT ((v4Of D) o))) := by
  have h1 := (SubA2State.sum_triples_inter D) (Y D)
  rw [← (SubA2State.sum_cblk_all D), suba2_sum_I_split (SubA2State.F D)] at h1
  have hc0 : ∑ T ∈ cblk (SubA2State.c D) (SubA2Frame.i3 (SubA2State.F D)), (T.1 ∩ (Y D)).card = 0 := by
    rw [show (SubA2Frame.i3 (SubA2State.F D)) = (SubA2State.c0 D) from rfl, (SubA2State.cblk_c0_eq D), sum_singleton, card_eq_zero, eq_empty_iff_forall_notMem]
    intro v hv; obtain ⟨h1, h2⟩ := mem_inter.mp hv; rw [(SubA2Frame.hTx_eq (SubA2State.F D))] at h1
    rcases (show v = (SubA2State.x D) ∨ v = (SubA2Frame.w3 (SubA2State.F D)) ∨ v = (SubA2Frame.w4 (SubA2State.F D)) by simpa using h1) with rfl | rfl | rfl
    · exact mem_pair_ne (mem_sdiff.mp (mem_nb.mp h2)).1 rfl
    · exact (mem_sdiff.mp (show _ ∈ (univ : Finset V) \ insert (SubA2State.x D) (nb (remaining (SubA2State.M D) (SubA2State.A D)) (SubA2State.x D)) by rw [(SubA2Frame.hWeq (SubA2State.F D))]; simp)).2 (mem_insert_of_mem h2)
    · exact (mem_sdiff.mp (show _ ∈ (univ : Finset V) \ insert (SubA2State.x D) (nb (remaining (SubA2State.M D) (SubA2State.A D)) (SubA2State.x D)) by rw [(SubA2Frame.hWeq (SubA2State.F D))]; simp)).2 (mem_insert_of_mem h2)
  have hT_yT : ∀ j : I, j ≠ (SubA2Frame.i3 (SubA2State.F D)) →
      3 * csz (SubA2State.c D) j + ((cblk (SubA2State.c D) j).filter fun T => T.1.card = 4).card -
        ((∑ T ∈ cblk (SubA2State.c D) j, (T.1 ∩ (W012 D)).card) + (∑ T ∈ cblk (SubA2State.c D) j, (T.1 ∩ (W34 D)).card)) =
      ∑ T ∈ cblk (SubA2State.c D) j, (T.1 ∩ (Y D)).card := fun j hj => by
    have hcard : ∑ T ∈ cblk (SubA2State.c D) j, T.1.card = 3 * csz (SubA2State.c D) j + ((cblk (SubA2State.c D) j).filter fun T => T.1.card = 4).card := by
      have h1 : ∀ T ∈ cblk (SubA2State.c D) j, T.1.card = 3 + if T.1.card = 4 then 1 else 0 := fun T _ => by
        have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
        have h4 : T.1.card ≤ 4 := QuadFrame.maxSize (SubA2State.hL D) T.1 (QuadCore.subset (SubA2State.hM D) (mem_filter.mp T.2).1)
        split_ifs <;> omega
      rw [sum_congr rfl h1, sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← sum_filter, sum_const, smul_eq_mul, mul_one]; rfl
    have hsp : ∑ T ∈ cblk (SubA2State.c D) j, T.1.card =
        (∑ T ∈ cblk (SubA2State.c D) j, (T.1 ∩ (W012 D)).card) + (∑ T ∈ cblk (SubA2State.c D) j, (T.1 ∩ (W34 D)).card) +
        (∑ T ∈ cblk (SubA2State.c D) j, (T.1 ∩ (Y D)).card) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun T hT => suba2_block_card_split (SubA2State.F D) ((SubA2Frame.hx_not (SubA2State.F D)) j hj T hT)
    omega
  have hF : ∑ f ∈ (F_cols D), (V3Rec.yT ((v3Of D) f)) = ∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (Y D)).card :=
    sum_congr rfl fun f hf => by
      have hs := ((SubA2State.v3Of_spec D) hf).2; unfold V3Rec.yT; rw [hs.2.1, hs.2.2.1, hs.2.2.2.1]
      exact hT_yT f (fun h => (mem_sdiff.mp hf).2 (by simp [h]))
  have hO : ∑ o ∈ (O_cols D), (V4Rec.yT ((v4Of D) o)) = ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (Y D)).card :=
    sum_congr rfl fun o ho => by
      have hs := ((SubA2State.v4Of_spec D) ho).2; unfold V4Rec.yT; rw [hs.1, hs.2.1, hs.2.2.1]
      have ho3 : o ≠ (SubA2Frame.i3 (SubA2State.F D)) := by
        rcases (show o = (SubA2Frame.i0 (SubA2State.F D)) ∨ o = (SubA2Frame.i1 (SubA2State.F D)) ∨ o = (SubA2Frame.i2 (SubA2State.F D)) by simpa [O_cols] using ho) with rfl | rfl | rfl
        · exact (SubA2Frame.hi03 (SubA2State.F D))
        · exact (SubA2Frame.hi13 (SubA2State.F D))
        · exact (SubA2Frame.hi23 (SubA2State.F D))
      exact hT_yT o ho3
  change ∑ v ∈ (Y D), td (SubA2State.M D) v = _
  rw [hF, hO, ← h1, hc0, add_zero]; rfl

/-- 12. `EQ_UOY`: `∑_Y uO = ∑_O yO + yA(c0)`. -/
private lemma eq_uoy_sound :
    ∑ y ∈ (Y D), (V2Rec.uO ((v2Of D) y)) = (∑ o ∈ (O_cols D), (V4Rec.yO ((v4Of D) o))) + (V5Rec.yA (v5Of D)) := by
  change ∑ y ∈ (Y D), uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y = _
  rw [(SubA2State.sum_uO_on D) (Y D), (SubA2State.v5_wA_yA_eq D).2]
  congr 1
  refine sum_congr rfl fun o ho => ?_
  have hsp := ((SubA2State.v4Of_spec D) ho).2
  obtain ⟨w_o, hw_o, hnot, hfilt⟩ := (SubA2State.filter_Ao_eq D) ho
  have hcard := suba2_color_used_card (SubA2State.hc D) (SubA2State.hA D) o (Y D)
  rw [hfilt, sum_insert hnot] at hcard
  have hxw_disj : (({(SubA2State.x D), w_o} : B) ∩ (Y D)).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
    obtain ⟨h1, h2⟩ := mem_inter.mp hv
    rcases (show v = (SubA2State.x D) ∨ v = w_o by simpa using h1) with rfl | rfl
    · exact mem_pair_ne (mem_sdiff.mp (mem_nb.mp h2)).1 rfl
    · have hW : v ∈ ({(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D)), (SubA2Frame.w3 (SubA2State.F D)), (SubA2Frame.w4 (SubA2State.F D))} : B) := by
        rcases (show v = (SubA2Frame.w0 (SubA2State.F D)) ∨ v = (SubA2Frame.w1 (SubA2State.F D)) ∨ v = (SubA2Frame.w2 (SubA2State.F D)) by simpa [W012] using hw_o) with rfl | rfl | rfl <;> simp
      exact (mem_sdiff.mp (show _ ∈ (univ : Finset V) \ insert (SubA2State.x D) (nb (remaining (SubA2State.M D) (SubA2State.A D)) (SubA2State.x D)) by rw [(SubA2Frame.hWeq (SubA2State.F D))]; exact hW)).2 (mem_insert_of_mem h2)
  rw [hxw_disj, zero_add] at hcard
  have ho3 : o ≠ (SubA2Frame.i3 (SubA2State.F D)) := by
    rcases (show o = (SubA2Frame.i0 (SubA2State.F D)) ∨ o = (SubA2Frame.i1 (SubA2State.F D)) ∨ o = (SubA2Frame.i2 (SubA2State.F D)) by simpa [O_cols] using ho) with rfl | rfl | rfl
    · exact (SubA2Frame.hi03 (SubA2State.F D))
    · exact (SubA2Frame.hi13 (SubA2State.F D))
    · exact (SubA2Frame.hi23 (SubA2State.F D))
  have hyT : (V4Rec.yT ((v4Of D) o)) = ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (Y D)).card := by
    have hcardT : ∑ T ∈ cblk (SubA2State.c D) o, T.1.card = 3 * csz (SubA2State.c D) o + ((cblk (SubA2State.c D) o).filter fun T => T.1.card = 4).card := by
      have h1 : ∀ T ∈ cblk (SubA2State.c D) o, T.1.card = 3 + if T.1.card = 4 then 1 else 0 := fun T _ => by
        have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
        have h4 : T.1.card ≤ 4 := QuadFrame.maxSize (SubA2State.hL D) T.1 (QuadCore.subset (SubA2State.hM D) (mem_filter.mp T.2).1)
        split_ifs <;> omega
      rw [sum_congr rfl h1, sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← sum_filter, sum_const, smul_eq_mul, mul_one]; rfl
    have hspT : ∑ T ∈ cblk (SubA2State.c D) o, T.1.card =
        (∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012 D)).card) + (∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W34 D)).card) +
        (∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (Y D)).card) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun T hT => suba2_block_card_split (SubA2State.F D) ((SubA2Frame.hx_not (SubA2State.F D)) o ho3 T hT)
    unfold V4Rec.yT; rw [hsp.1, hsp.2.1, hsp.2.2.1]; dsimp only [W012, W34] at hspT; omega
  rw [hcard]; unfold V4Rec.yO; change _ = (V4Rec.yT ((v4Of D) o)) + (V4Rec.yA ((v4Of D) o)); rw [hyT, hsp.2.2.2.2.2.2.1]; rfl

/-- 13. `EQ_AC`: `∑_{W012} ac + ∑_{W34} ac + ∑_Y ac = 3 + ∑_F (3 + b - wT + yP) + ∑_O (wA + yA) + (wA0 + yA0)`. -/
private lemma eq_ac_sound :
    (∑ w ∈ (W012 D), (V0Rec.ac ((v0Of D) w))) + (∑ w ∈ (W34 D), (V1Rec.ac ((v1Of D) w))) + (∑ y ∈ (Y D), (V2Rec.ac ((v2Of D) y))) =
      3 + (∑ f ∈ (F_cols D), ((3 + (V3Rec.b ((v3Of D) f)) - (V3Rec.wT ((v3Of D) f))) + (V3Rec.yP ((v3Of D) f)))) +
      (∑ o ∈ (O_cols D), ((V4Rec.wA ((v4Of D) o)) + (V4Rec.yA ((v4Of D) o)))) + ((V5Rec.wA (v5Of D)) + (V5Rec.yA (v5Of D))) := by
  -- Use ∑_{v ≠ x} (ac v + td v) = ∑_{v ≠ x} (uF v + uO v) and subtract EQ_TD012 + EQ_TD34 + EQ_TDY!
  have hY_ac : ∀ y ∈ (Y D), (V2Rec.ac ((v2Of D) y)) = ac (SubA2State.A D) y := fun y hy => by
    have hFsub : (F_cols D) ⊆ used (SubA2State.c D) (SubA2State.A D) y := fun f hf =>
      suba2_full_Y (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hmin D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D) hy (mem_sdiff.mp hf).2
    have huF3 : uFOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y = 3 := by unfold uFOf; rw [inter_eq_right.mpr hFsub, (SubA2State.card_F D)]
    have := uF_add_uO (SubA2State.hA D) (SubA2State.hc D) (F_cols D) y
    unfold V2Rec.ac v2Of; dsimp only; omega
  have hW0_uF : ∑ w ∈ (W012 D), (3 : Nat) = 9 := by rw [sum_const, (SubA2State.card_W012 D)]; rfl
  have hY_uF : ∑ y ∈ (Y D), (3 : Nat) = 18 := by rw [sum_const, (SubA2State.card_Y D)]; rfl
  have hW0_sum : ∑ w ∈ (W012 D), ((V0Rec.ac ((v0Of D) w)) + (V0Rec.td ((v0Of D) w))) = 9 + ∑ w ∈ (W012 D), (V0Rec.uO ((v0Of D) w)) := by
    have h1 : ∀ w ∈ (W012 D), (V0Rec.ac ((v0Of D) w)) + (V0Rec.td ((v0Of D) w)) = 3 + (V0Rec.uO ((v0Of D) w)) := fun w hw => by
      have hFsub : (F_cols D) ⊆ used (SubA2State.c D) (SubA2State.A D) w := fun f hf =>
        suba2_full_W012 (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hmin D) (SubA2State.hb0 D) (SubA2State.hrx D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D) hw (mem_sdiff.mp hf).2
      have huF3 : uFOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w = 3 := by unfold uFOf; rw [inter_eq_right.mpr hFsub, (SubA2State.card_F D)]
      have := uF_add_uO (SubA2State.hA D) (SubA2State.hc D) (F_cols D) w; unfold V0Rec.uO v0Of; dsimp only; omega
    rw [sum_congr rfl h1, sum_add_distrib, hW0_uF]
  have hW3_sum : ∑ w ∈ (W34 D), ((V1Rec.ac ((v1Of D) w)) + (V1Rec.td ((v1Of D) w))) =
      (∑ w ∈ (W34 D), (V1Rec.uF ((v1Of D) w))) + (∑ w ∈ (W34 D), (V1Rec.uO ((v1Of D) w))) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun w _ => ?_
    have := uF_add_uO (SubA2State.hA D) (SubA2State.hc D) (F_cols D) w; unfold V1Rec.uO v1Of; dsimp only; omega
  have hY_sum : ∑ y ∈ (Y D), ((V2Rec.ac ((v2Of D) y)) + (V2Rec.td ((v2Of D) y))) = 18 + ∑ y ∈ (Y D), (V2Rec.uO ((v2Of D) y)) := by
    have h1 : ∀ y ∈ (Y D), (V2Rec.ac ((v2Of D) y)) + (V2Rec.td ((v2Of D) y)) = 3 + (V2Rec.uO ((v2Of D) y)) := fun y hy => by
      rw [hY_ac y hy]
      have hFsub : (F_cols D) ⊆ used (SubA2State.c D) (SubA2State.A D) y := fun f hf =>
        suba2_full_Y (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hmin D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D) hy (mem_sdiff.mp hf).2
      have huF3 : uFOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y = 3 := by unfold uFOf; rw [inter_eq_right.mpr hFsub, (SubA2State.card_F D)]
      have := uF_add_uO (SubA2State.hA D) (SubA2State.hc D) (F_cols D) y; unfold v2Of; dsimp only; omega
    rw [sum_congr rfl h1, sum_add_distrib, hY_uF]
  -- Now combine using EQ_UF34, EQ_TD34, EQ_TD012, EQ_TDY, EQ_UO34, EQ_UO012, EQ_UOY!
  have huf34 := (SubA2State.eq_uf34_sound D)
  have htd34 := (SubA2State.eq_td34_sound D)
  have htd0 := (SubA2State.eq_td012_sound D)
  have htdy := (SubA2State.eq_tdy_sound D)
  have huo34 := (SubA2State.eq_uo34_sound D)
  have huo0 := (SubA2State.eq_uo012_sound D)
  have huoy := (SubA2State.eq_uoy_sound D)
  have hF_id : ∑ f ∈ (F_cols D), ((3 + (V3Rec.b ((v3Of D) f)) - (V3Rec.wT ((v3Of D) f))) + (V3Rec.yP ((v3Of D) f))) +
      (∑ f ∈ (F_cols D), (V3Rec.w012t ((v3Of D) f))) + (∑ f ∈ (F_cols D), (V3Rec.w34t ((v3Of D) f))) + (∑ f ∈ (F_cols D), (V3Rec.yT ((v3Of D) f))) =
      27 + ∑ f ∈ (F_cols D), (V3Rec.b ((v3Of D) f)) := by
    have h1 : ∀ f ∈ (F_cols D), (3 + (V3Rec.b ((v3Of D) f)) - (V3Rec.wT ((v3Of D) f))) + (V3Rec.yP ((v3Of D) f)) +
        (V3Rec.w012t ((v3Of D) f)) + (V3Rec.w34t ((v3Of D) f)) + (V3Rec.yT ((v3Of D) f)) = 9 + (V3Rec.b ((v3Of D) f)) := fun f hf => by
      have hmem := ((SubA2State.v3Of_spec D) hf).1
      -- From v3Spec: wT = w012t + w34t ≤ 3 + b and yT ≤ 6
      have hs := ((SubA2State.v3Of_spec D) hf).2
      have hw012_le3 : ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012 D)).card ≤ 3 := by
        have hc1 := suba2_color_used_card (SubA2State.hc D) (SubA2State.hA D) f (W012 D)
        have hle3 : ((W012 D).filter fun w => f ∈ used (SubA2State.c D) (SubA2State.A D) w).card ≤ 3 :=
          (card_filter_le _ _).trans (Nat.le_of_eq (SubA2State.card_W012 D))
        omega
      have hw34_leb : ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W34 D)).card ≤ (V3Rec.b ((v3Of D) f)) := by
        have hc1 := suba2_color_used_card (SubA2State.hc D) (SubA2State.hA D) f (W34 D); dsimp only [W34] at hc1 ⊢; rw [hs.1]; omega
      have hyT_le6 : (V3Rec.yT ((v3Of D) f)) ≤ 6 := by
        have hsp := ((SubA2State.v3Of_spec D) hf).1
        have hdec : vFAll.all (fun v => Nat.ble (V3Rec.yT v) 6) = true := by decide +kernel
        exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hdec _ hsp)
      unfold V3Rec.w012t V3Rec.yP
      rw [hs.2.2.2.1, hs.2.2.2.2.1] at *
      dsimp only [W012, W34] at hw012_le3 hw34_leb ⊢
      omega
    calc _ = ∑ f ∈ (F_cols D), ((3 + (V3Rec.b ((v3Of D) f)) - (V3Rec.wT ((v3Of D) f))) + (V3Rec.yP ((v3Of D) f)) +
                (V3Rec.w012t ((v3Of D) f)) + (V3Rec.w34t ((v3Of D) f)) + (V3Rec.yT ((v3Of D) f))) := by
            simp only [sum_add_distrib]
      _ = ∑ f ∈ (F_cols D), (9 + (V3Rec.b ((v3Of D) f))) := sum_congr rfl h1
      _ = 27 + ∑ f ∈ (F_cols D), (V3Rec.b ((v3Of D) f)) := by rw [sum_add_distrib, sum_const, (SubA2State.card_F D)]; rfl
  have hO_id : (∑ o ∈ (O_cols D), ((V4Rec.wA ((v4Of D) o)) + (V4Rec.yA ((v4Of D) o)))) +
      (∑ o ∈ (O_cols D), (V4Rec.w012t ((v4Of D) o))) + (∑ o ∈ (O_cols D), (V4Rec.w34t ((v4Of D) o))) + (∑ o ∈ (O_cols D), (V4Rec.yT ((v4Of D) o))) =
      (∑ o ∈ (O_cols D), (V4Rec.w012u ((v4Of D) o))) + (∑ o ∈ (O_cols D), (V4Rec.w34u ((v4Of D) o))) + (∑ o ∈ (O_cols D), (V4Rec.yO ((v4Of D) o))) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun o ho => ?_
    have hs := ((SubA2State.v4Of_spec D) ho).2
    unfold V4Rec.w012t V4Rec.w012u V4Rec.w34u V4Rec.yO V4Rec.yT
    rw [hs.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1]; omega
  rw [sum_add_distrib] at hW0_sum hW3_sum hY_sum
  omega

/-- 14. `EQ_RED`: `∑_Y r - ∑_{W012} r - ∑_{W34} r + 2*e012 + 2*eCr - 2*e55 - 2*eOut = 6`. -/
private lemma eq_red_sound :
    (∑ y ∈ (Y D), (V2Rec.r ((v2Of D) y))) + 2 * (sc D) 0 + 2 * (sc D) 1 =
      6 + (∑ w ∈ (W012 D), (V0Rec.r ((v0Of D) w))) + (∑ w ∈ (W34 D), (V1Rec.r ((v1Of D) w))) + 2 * (sc D) 2 + 2 * (sc D) 3 := by
  have hry := suba2_rY_sum (SubA2State.F D)
  -- Rewrite LHS ∑ y ∈ Y, (rdeg y - 1) = (∑ y ∈ Y, rdeg y) - 6
  have hY_r1 : ∑ y ∈ (Y D), (rdeg (SubA2State.M D) (SubA2State.A D) y - 1) + 6 = ∑ y ∈ (Y D), rdeg (SubA2State.M D) (SubA2State.A D) y := by
    have hpos : ∀ y ∈ (Y D), 1 ≤ rdeg (SubA2State.M D) (SubA2State.A D) y := fun y hy =>
      card_pos.mpr ⟨{(SubA2State.x D), y}, mem_filter.mpr ⟨mem_nb.mp hy, by simp⟩⟩
    have h1 : ∀ y ∈ (Y D), rdeg (SubA2State.M D) (SubA2State.A D) y - 1 + 1 = rdeg (SubA2State.M D) (SubA2State.A D) y := fun y hy => Nat.sub_add_cancel (hpos y hy)
    calc (∑ y ∈ (Y D), (rdeg (SubA2State.M D) (SubA2State.A D) y - 1)) + 6
        = ∑ y ∈ (Y D), (rdeg (SubA2State.M D) (SubA2State.A D) y - 1 + 1) := by rw [sum_add_distrib, sum_const, (SubA2State.card_Y D)]; rfl
      _ = ∑ y ∈ (Y D), rdeg (SubA2State.M D) (SubA2State.A D) y := sum_congr rfl h1
  -- Rewrite rYY = sc 2 + sc 3
  have hrYY : ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => e ⊆ (Y D)).card = (sc D) 2 + (sc D) 3 := by
    have hdisj : Disjoint ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (Y_hi D)).card = 2)
        ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (Y D)).card = 2 ∧ (e ∩ (Y_hi D)).card ≤ 1) := by
      rw [disjoint_left]; intro e h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.2; omega
    have hun : (remaining (SubA2State.M D) (SubA2State.A D)).filter (fun e => e ⊆ (Y D)) =
        ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (Y_hi D)).card = 2) ∪
        ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (Y D)).card = 2 ∧ (e ∩ (Y_hi D)).card ≤ 1) := by
      ext e; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨he, hsub⟩
        have he2 : e.card = 2 := pair2 (mem_sdiff.mp he).1
        have hY2 : (e ∩ (Y D)).card = 2 := by rw [inter_eq_left.mpr hsub, he2]
        have hle2 : (e ∩ (Y_hi D)).card ≤ 2 := (card_le_card inter_subset_left).trans (Nat.le_of_eq he2)
        by_cases h2 : (e ∩ (Y_hi D)).card = 2
        · exact Or.inl ⟨he, h2⟩
        · exact Or.inr ⟨he, hY2, by omega⟩
      · rintro (⟨he, h2⟩ | ⟨he, hY2, _⟩)
        · have he2 : e.card = 2 := pair2 (mem_sdiff.mp he).1
          have heq := eq_of_subset_of_card_le inter_subset_left (by omega : e.card ≤ (e ∩ (Y_hi D)).card)
          exact ⟨he, heq ▸ (inter_subset_right.trans (filter_subset _ _))⟩
        · have he2 : e.card = 2 := pair2 (mem_sdiff.mp he).1
          have heq := eq_of_subset_of_card_le inter_subset_left (by omega : e.card ≤ (e ∩ (Y D)).card)
          exact ⟨he, heq ▸ inter_subset_right⟩
    rw [hun, card_union_of_disjoint hdisj]; rfl
  -- Rewrite ∑_{W} rY(w) + 2*e012 + 2*eCr = ∑_{W012} r + ∑_{W34} r!
  have hW_sum : (∑ w ∈ ({(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D)), (SubA2Frame.w3 (SubA2State.F D)), (SubA2Frame.w4 (SubA2State.F D))} : B),
      ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => w ∈ e ∧ (e ∩ (Y D)).Nonempty).card) + 2 * (sc D) 0 + 2 * (sc D) 1 =
      (∑ w ∈ (W012 D), rdeg (SubA2State.M D) (SubA2State.A D) w) + (∑ w ∈ (W34 D), rdeg (SubA2State.M D) (SubA2State.A D) w) := by
    let E := remaining (SubA2State.M D) (SubA2State.A D)
    have hW_union : ({(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D)), (SubA2Frame.w3 (SubA2State.F D)), (SubA2Frame.w4 (SubA2State.F D))} : B) = (W012 D) ∪ (W34 D) := by
      ext v; simp only [W012, W34, mem_union, mem_insert, mem_singleton]; tauto
    have hdisj : Disjoint (W012 D) (W34 D) := by
      rw [disjoint_left]; intro v h1 h2
      simp only [W012, W34, mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h
      · exact (SubA2Frame.hw03 (SubA2State.F D)) h
      · exact (SubA2Frame.hw04 (SubA2State.F D)) h
      · exact (SubA2Frame.hw13 (SubA2State.F D)) h
      · exact (SubA2Frame.hw14 (SubA2State.F D)) h
      · exact (SubA2Frame.hw23 (SubA2State.F D)) h
      · exact (SubA2Frame.hw24 (SubA2State.F D)) h
    have hdbl : ∑ w ∈ (W012 D) ∪ (W34 D), rdeg (SubA2State.M D) (SubA2State.A D) w = ∑ e ∈ E, (e ∩ ((W012 D) ∪ (W34 D))).card := by
      exact dbl_count_mem E ((W012 D) ∪ (W34 D)) id
    have hdbl_Y : ∑ w ∈ (W012 D) ∪ (W34 D), (E.filter fun e => w ∈ e ∧ (e ∩ (Y D)).Nonempty).card =
        ∑ e ∈ E.filter (fun e => (e ∩ (Y D)).Nonempty), (e ∩ ((W012 D) ∪ (W34 D))).card := by
      have h1 : ∀ w ∈ (W012 D) ∪ (W34 D), (E.filter fun e => w ∈ e ∧ (e ∩ (Y D)).Nonempty).card =
          ((E.filter fun e => (e ∩ (Y D)).Nonempty).filter fun e => w ∈ e).card := fun w _ => by
        rw [filter_filter]; congr 1; ext e; simp only [mem_filter]; tauto
      rw [sum_congr rfl h1]; exact dbl_count_mem _ _ id
    have hno_x : ∀ e ∈ E, (e ∩ ((W012 D) ∪ (W34 D))).card ≠ 0 → (SubA2State.x D) ∉ e := fun e he hpos hx => by
      obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero hpos)
      have hwe : w ∈ e := (mem_inter.mp hw).1; have hwW : w ∈ (W012 D) ∪ (W34 D) := (mem_inter.mp hw).2
      have hwx : w ≠ (SubA2State.x D) := by
        simp only [W012, W34, mem_union, mem_insert, mem_singleton] at hwW
        rcases hwW with (rfl | rfl | rfl) | (rfl | rfl)
        · exact (SubA2Frame.hw0x (SubA2State.F D))
        · exact (SubA2Frame.hw1x (SubA2State.F D))
        · exact (SubA2Frame.hw2x (SubA2State.F D))
        · exact (SubA2Frame.hw3x (SubA2State.F D))
        · exact (SubA2Frame.hw4x (SubA2State.F D))
      have he_eq : e = {(SubA2State.x D), w} := (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hwe))
        (by rw [card_pair hwx.symm, pair2 (mem_sdiff.mp he).1])).symm
      have hwY : w ∈ (Y D) := mem_nb.mpr (he_eq ▸ he)
      have hwW' : w ∈ ({(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D)), (SubA2Frame.w3 (SubA2State.F D)), (SubA2Frame.w4 (SubA2State.F D))} : B) := hW_union ▸ hwW
      exact (mem_sdiff.mp (show _ ∈ (univ : Finset V) \ insert (SubA2State.x D) (nb (remaining (SubA2State.M D) (SubA2State.A D)) (SubA2State.x D)) by rw [(SubA2Frame.hWeq (SubA2State.F D))]; exact hwW')).2 (mem_insert_of_mem hwY)
    have hno_W34_2 : ∀ e ∈ E, (SubA2State.x D) ∉ e → (e ∩ (W34 D)).card ≤ 1 := fun e he hx =>
      suba2_block_le1_W34 (SubA2State.hL D) (SubA2State.hM D) (SubA2State.F D) (mem_filter.mp (mem_sdiff.mp he).1).1 hx
    rw [hW_union, hdbl_Y, ← sum_union hdisj, hdbl]
    have hsum_ite : ∀ (q : B → Prop) [DecidablePred q] (k : Nat),
        k * (E.filter q).card = ∑ e ∈ E, if q e then k else 0 := fun q _ k => by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    rw [sum_filter, show 2 * (sc D) 0 = 2 * (E.filter fun e => (e ∩ (W012 D)).card = 2).card from rfl,
        show 2 * (sc D) 1 = 2 * (E.filter fun e => (e ∩ (W012 D)).card = 1 ∧ (e ∩ (W34 D)).card = 1).card from rfl,
        hsum_ite _ 2, hsum_ite _ 2, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun e he => ?_
    by_cases h0 : (e ∩ ((W012 D) ∪ (W34 D))).card = 0
    · have h012 : (e ∩ (W012 D)).card = 0 := Nat.eq_zero_of_le_zero (h0 ▸ card_le_card (inter_subset_inter_left subset_union_left))
      simp [h0, h012]
    · have hx := hno_x e he h0
      have hsp := suba2_block_card_split (SubA2State.F D) hx
      have he2 : e.card = 2 := pair2 (mem_sdiff.mp he).1
      have h34 := hno_W34_2 e he hx
      have hun : (e ∩ ((W012 D) ∪ (W34 D))).card = (e ∩ (W012 D)).card + (e ∩ (W34 D)).card := by
        rw [inter_union_distrib_left, card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right hdisj)]
      have hneY : (e ∩ (Y D)).Nonempty ↔ 1 ≤ (e ∩ (Y D)).card := card_pos.symm
      rw [hun]; split_ifs <;> simp only [hneY] at * <;> dsimp only [W012, W34, Y] at * <;> omega
  have hry' : ∑ y ∈ (Y D), (rdeg (SubA2State.M D) (SubA2State.A D) y - 1) =
      (∑ w ∈ ({(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D)), (SubA2Frame.w3 (SubA2State.F D)), (SubA2Frame.w4 (SubA2State.F D))} : B),
        ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => w ∈ e ∧ (e ∩ (Y D)).Nonempty).card) +
      2 * ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => e ⊆ (Y D)).card := hry
  rw [hry', hrYY] at hY_r1
  change (∑ y ∈ (Y D), rdeg (SubA2State.M D) (SubA2State.A D) y) + 2 * (sc D) 0 + 2 * (sc D) 1 =
    6 + (∑ w ∈ (W012 D), rdeg (SubA2State.M D) (SubA2State.A D) w) + (∑ w ∈ (W34 D), rdeg (SubA2State.M D) (SubA2State.A D) w) + 2 * (sc D) 2 + 2 * (sc D) 3
  omega

/-- 15. `EQ_FY`: `∑_F (py1 + py3) + 2*(pYY55 + pYY66) = ∑_F yP`. -/
private lemma eq_fy_sound :
    (∑ f ∈ (F_cols D), ((V3Rec.py1 ((v3Of D) f)) + (V3Rec.py3 ((v3Of D) f)))) + 2 * (sc D) 4 + 2 * (sc D) 5 =
      ∑ f ∈ (F_cols D), (V3Rec.yP ((v3Of D) f)) := by
  have h5 : (sc D) 5 = 0 := rfl
  rw [h5, mul_zero, add_zero]
  have hpart4 : (sc D) 4 = ∑ f ∈ (F_cols D), ((ApNoX (SubA2State.A D) (SubA2State.x D) f).filter fun p => (p.1 ∩ (Y D)).card = 2).card := by
    have hdisj : Set.PairwiseDisjoint ((F_cols D) : Set I) (fun f => (ApNoX (SubA2State.A D) (SubA2State.x D) f).filter fun p => (p.1 ∩ (Y D)).card = 2) :=
      fun f1 _ f2 _ hne => by
        change Disjoint _ _; rw [disjoint_left]; intro p h1 h2
        exact hne ((mem_filter.mp (mem_filter.mp h1).1).2.1.symm.trans (mem_filter.mp (mem_filter.mp h2).1).2.1)
    rw [← card_biUnion hdisj]
    change ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (Y D)).card = 2).card = _
    congr 1; ext p
    simp only [mem_filter, mem_biUnion, ApNoX]
    constructor
    · rintro ⟨hpA, hpF, hY2⟩
      have hfx : p.2 ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hpF).2
      exact ⟨p.2, hpF, ⟨hpA, rfl, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, hpA, hx, rfl⟩))⟩, hY2⟩
    · rintro ⟨f, hf, ⟨hpA, rfl, _⟩, hY2⟩; exact ⟨hpA, hf, hY2⟩
  rw [hpart4, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun f hf => ?_
  have hsp := ((SubA2State.v3Of_spec D) hf).2
  have hPsA : ApNoX (SubA2State.A D) (SubA2State.x D) f ⊆ (SubA2State.A D) := fun p hp => (mem_filter.mp hp).1
  have hPsx : ∀ p ∈ ApNoX (SubA2State.A D) (SubA2State.x D) f, (SubA2State.x D) ∉ p.1 := fun p hp => (mem_filter.mp hp).2.2
  have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) f) hPsA hPsx
  have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
  have hPs_eq : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter (fun p => p.2 = f) := by
    ext p; simp only [ApNoX, mem_filter]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, h1, hx, h2⟩))⟩⟩
  have hcovY : (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (Y D)).card) + (∑ p ∈ ApNoX (SubA2State.A D) (SubA2State.x D) f, (p.1 ∩ (Y D)).card) = 6 := by
    have h1 := suba2_color_used_card (SubA2State.hc D) (SubA2State.hA D) f (Y D); rw [← hPs_eq] at h1
    have hall : (Y D).filter (fun y => f ∈ used (SubA2State.c D) (SubA2State.A D) y) = (Y D) := filter_true_of_mem fun y hy =>
      suba2_full_Y (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hmin D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D) hy (mem_sdiff.mp hf).2
    rw [hall, (SubA2State.card_Y D)] at h1; omega
  have hyT : (V3Rec.yT ((v3Of D) f)) = ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (Y D)).card := by
    have hf3 : f ≠ (SubA2Frame.i3 (SubA2State.F D)) := fun h => (mem_sdiff.mp hf).2 (by simp [h])
    have hcard : ∑ T ∈ cblk (SubA2State.c D) f, T.1.card = 3 * csz (SubA2State.c D) f + ((cblk (SubA2State.c D) f).filter fun T => T.1.card = 4).card := by
      have h1 : ∀ T ∈ cblk (SubA2State.c D) f, T.1.card = 3 + if T.1.card = 4 then 1 else 0 := fun T _ => by
        have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
        have h4 : T.1.card ≤ 4 := QuadFrame.maxSize (SubA2State.hL D) T.1 (QuadCore.subset (SubA2State.hM D) (mem_filter.mp T.2).1)
        split_ifs <;> omega
      rw [sum_congr rfl h1, sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← sum_filter, sum_const, smul_eq_mul, mul_one]; rfl
    have hspT : ∑ T ∈ cblk (SubA2State.c D) f, T.1.card =
        (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012 D)).card) + (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W34 D)).card) +
        (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (Y D)).card) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun T hT => suba2_block_card_split (SubA2State.F D) ((SubA2Frame.hx_not (SubA2State.F D)) f hf3 T hT)
    unfold V3Rec.yT; rw [hsp.2.1, hsp.2.2.1, hsp.2.2.2.1]; dsimp only [W012, W34] at hspT; omega
  have hpy3_0 : ((ApNoX (SubA2State.A D) (SubA2State.x D) f).filter fun p => (p.1 ∩ (W34 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]; intro p hp ⟨h34, hY1⟩
    obtain ⟨w, hw⟩ := card_eq_one.mp h34; obtain ⟨y, hy⟩ := card_eq_one.mp hY1
    have hwP := (mem_inter.mp (hw ▸ mem_singleton_self w)).1; have hw34 := (mem_inter.mp (hw ▸ mem_singleton_self w)).2
    have hyP := (mem_inter.mp (hy ▸ mem_singleton_self y)).1; have hyY := (mem_inter.mp (hy ▸ mem_singleton_self y)).2
    have hwy : w ≠ y := fun h => by
      have hW : w ∈ ({(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D)), (SubA2Frame.w3 (SubA2State.F D)), (SubA2Frame.w4 (SubA2State.F D))} : B) := by simp only [W34, mem_insert, mem_singleton] at hw34 ⊢; tauto
      exact (mem_sdiff.mp (show _ ∈ (univ : Finset V) \ insert (SubA2State.x D) (nb (remaining (SubA2State.M D) (SubA2State.A D)) (SubA2State.x D)) by rw [(SubA2Frame.hWeq (SubA2State.F D))]; exact hW)).2 (mem_insert_of_mem (h ▸ hyY))
    have hp_eq : p.1 = {y, w} := (eq_of_subset_of_card_le (insert_subset hyP (singleton_subset_iff.mpr hwP))
      (by rw [card_pair hwy.symm, pair2 ((SubA2State.hA D).1 p (hPsA hp)).1])).symm
    have hpA' : (({y, w} : B), f) ∈ (SubA2State.A D) := by
      have : (({y, w} : B), f) = p := Prod.ext hp_eq.symm (mem_filter.mp hp).2.1.symm; rw [this]; exact hPsA hp
    have hcsz := suba2_c01_csz (SubA2State.hM D) (SubA2State.hno6 D) (SubA2State.hc D) (SubA2State.hbal D) (SubA2Frame.hTx_eq (SubA2State.F D)) (SubA2Frame.hTxc (SubA2State.F D)) (SubA2State.hcsz1 D) (SubA2Frame.hx_not (SubA2State.F D))
    rcases (show w = (SubA2Frame.w3 (SubA2State.F D)) ∨ w = (SubA2Frame.w4 (SubA2State.F D)) by simpa [W34] using hw34) with rfl | rfl
    · exact suba2_w34_y_f_false (SubA2State.hM D) (SubA2State.hA D) (SubA2State.hmin D) (SubA2Frame.hw3x (SubA2State.F D)).symm (SubA2State.hrx D) hcsz.1 (mem_nb.mp hyY) hpA' hfx
    · exact suba2_w34_y_f_false (SubA2State.hM D) (SubA2State.hA D) (SubA2State.hmin D) (SubA2Frame.hw4x (SubA2State.F D)).symm (SubA2State.hrx D) hcsz.2.1 (mem_nb.mp hyY) hpA' hfx
  unfold V3Rec.yP
  rw [hyT, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have h1 : ∑ p ∈ ApNoX (SubA2State.A D) (SubA2State.x D) f, (p.1 ∩ (Y D)).card =
      ((ApNoX (SubA2State.A D) (SubA2State.x D) f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card +
      ((ApNoX (SubA2State.A D) (SubA2State.x D) f).filter fun p => (p.1 ∩ (W34 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card +
      2 * ((ApNoX (SubA2State.A D) (SubA2State.x D) f).filter fun p => (p.1 ∩ (Y D)).card = 2).card := hps.2.2.1
  rw [hpy3_0, add_zero] at h1
  rw [h1] at hcovY
  change ((ApNoX (SubA2State.A D) (SubA2State.x D) f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card + 0 +
      2 * ((ApNoX (SubA2State.A D) (SubA2State.x D) f).filter fun p => (p.1 ∩ (Y D)).card = 2).card =
      6 - (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (Y D)).card)
  omega

/-- 16. `EQ_PY1`: `∑_F py1 = py1_51 + py1_52c0_in + py1_52c0_lo + py1_52c1_in + py1_52c1_lo + py1_6`. -/
private lemma eq_py1_sound :
    ∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f)) =
      (sc D) 8 + (sc D) 9 + (sc D) 10 + (sc D) 11 + (sc D) 12 + (sc D) 13 := by
  let P_all := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1
  have hlhs : ∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f)) = P_all.card := by
    have h1 : ∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f)) =
        ∑ f ∈ (F_cols D), ((ApNoX (SubA2State.A D) (SubA2State.x D) f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card :=
      sum_congr rfl fun f hf => ((SubA2State.v3Of_spec D) hf).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [h1]
    have hdisj : Set.PairwiseDisjoint ((F_cols D) : Set I)
        (fun f => (ApNoX (SubA2State.A D) (SubA2State.x D) f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1) :=
      fun f1 _ f2 _ hne => by
        change Disjoint _ _; rw [disjoint_left]; intro p h1 h2
        exact hne ((mem_filter.mp (mem_filter.mp h1).1).2.1.symm.trans (mem_filter.mp (mem_filter.mp h2).1).2.1)
    rw [← card_biUnion hdisj]; congr 1; ext p; simp only [P_all, mem_biUnion, mem_filter, ApNoX]
    constructor
    · rintro ⟨f, hf, ⟨hpA, rfl, _⟩, h1, h2⟩; exact ⟨hpA, hf, h1, h2⟩
    · rintro ⟨hpA, hpF, h1, h2⟩
      have hfx : p.2 ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hpF).2
      exact ⟨p.2, hpF, ⟨hpA, rfl, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, hpA, hx, rfl⟩))⟩, h1, h2⟩
  rw [hlhs]
  -- Partition P_all into the 6 disjoint subsets sc 8..13 via w012_hi_part and Y = Y52 ∪ (Y \ Y52)
  have hsum_eq : P_all.card = ∑ p ∈ P_all, (
      (if (p.1 ∩ (W51 D)).card = 1 then 1 else 0) +
      (if (p.1 ∩ (W52c0 D)).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1 then 1 else 0) +
      (if (p.1 ∩ (W52c0 D)).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1 then 1 else 0) +
      (if (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1 then 1 else 0) +
      (if (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1 then 1 else 0) +
      (if (p.1 ∩ (W6 D)).card = 1 then 1 else 0)) := by
    have hcard : P_all.card = ∑ _p ∈ P_all, 1 := by simp
    rw [hcard]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hpA, hpF, h1, h2⟩ := mem_filter.mp hp
    obtain ⟨w, hw⟩ := card_eq_one.mp h1; obtain ⟨y, hy⟩ := card_eq_one.mp h2
    have hwP := (mem_inter.mp (hw ▸ mem_singleton_self w)).1; have hwW := (mem_inter.mp (hw ▸ mem_singleton_self w)).2
    have hyP := (mem_inter.mp (hy ▸ mem_singleton_self y)).1; have hyY := (mem_inter.mp (hy ▸ mem_singleton_self y)).2
    have hwy : w ≠ y := fun h => by
      have hW : w ∈ ({(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D)), (SubA2Frame.w3 (SubA2State.F D)), (SubA2Frame.w4 (SubA2State.F D))} : B) := by simp only [W012, mem_insert, mem_singleton] at hwW ⊢; tauto
      exact (mem_sdiff.mp (show _ ∈ (univ : Finset V) \ insert (SubA2State.x D) (nb (remaining (SubA2State.M D) (SubA2State.A D)) (SubA2State.x D)) by rw [(SubA2Frame.hWeq (SubA2State.F D))]; exact hW)).2 (mem_insert_of_mem (h ▸ hyY))
    have hp_eq : p.1 = {w, y} := (eq_of_subset_of_card_le (insert_subset hwP (singleton_subset_iff.mpr hyP))
      (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p hpA).1])).symm
    have hpA' : (({w, y} : B), p.2) ∈ (SubA2State.A D) := by have : (({w, y} : B), p.2) = p := Prod.ext hp_eq.symm rfl; rw [this]; exact hpA
    have hhi := ((SubA2State.wy_f_pair_props D) hwW hyY hpF hpA').1
    have hpt := (SubA2State.w012_hi_part D) w hwW hhi
    have hsubW : ∀ (P : V → Bool), (p.1 ∩ (W012 D).filter (fun u => P u)).card = if P w then 1 else 0 := fun P => by
      have heq : p.1 ∩ (W012 D).filter (fun u => P u) = if P w then {w} else ∅ := by
        split_ifs with hPw
        · ext u; simp only [mem_inter, mem_filter, mem_singleton]
          exact ⟨fun ⟨huP, huW, _⟩ => mem_singleton.mp (hw ▸ mem_inter.mpr ⟨huP, huW⟩), fun h => h ▸ ⟨hwP, hwW, hPw⟩⟩
        · ext u; simp only [mem_inter, mem_filter, notMem_empty, iff_false, not_and]
          intro huP huW hPu; have : u = w := mem_singleton.mp (hw ▸ mem_inter.mpr ⟨huP, huW⟩); exact hPw (this ▸ hPu)
      rw [heq]; split_ifs <;> simp
    have hY_in : (p.1 ∩ (Y52 D)).card = if (V2Rec.isY52 ((v2Of D) y)) then 1 else 0 := by
      have heq : p.1 ∩ (Y52 D) = if (V2Rec.isY52 ((v2Of D) y)) then {y} else ∅ := by
        split_ifs with hY52
        · ext u; simp only [mem_inter, Y52, mem_filter, mem_singleton]
          exact ⟨fun ⟨huP, huY, _⟩ => mem_singleton.mp (hy ▸ mem_inter.mpr ⟨huP, huY⟩), fun h => h ▸ ⟨hyP, hyY, hY52⟩⟩
        · ext u; simp only [mem_inter, Y52, mem_filter, notMem_empty, iff_false, not_and]
          intro huP huY h52; have : u = y := mem_singleton.mp (hy ▸ mem_inter.mpr ⟨huP, huY⟩); exact hY52 (this ▸ h52)
      rw [heq]; split_ifs <;> simp
    have hY_out : (p.1 ∩ ((Y D) \ (Y52 D))).card = if (V2Rec.isY52 ((v2Of D) y)) then 0 else 1 := by
      have heq : p.1 ∩ ((Y D) \ (Y52 D)) = if (V2Rec.isY52 ((v2Of D) y)) then ∅ else {y} := by
        split_ifs with hY52
        · ext u; simp only [mem_inter, mem_sdiff, Y52, mem_filter, notMem_empty, iff_false]
          rintro ⟨huP, huY, hnot⟩; have : u = y := mem_singleton.mp (hy ▸ mem_inter.mpr ⟨huP, huY⟩); exact hnot ⟨huY, this ▸ hY52⟩
        · ext u; simp only [mem_inter, mem_sdiff, Y52, mem_filter, mem_singleton]
          exact ⟨fun ⟨huP, huY, _⟩ => mem_singleton.mp (hy ▸ mem_inter.mpr ⟨huP, huY⟩), fun h => h ▸ ⟨hyP, hyY, fun ⟨_, h52⟩ => hY52 h52⟩⟩
      rw [heq]; split_ifs <;> simp
    simp only [W51, W52c0, W52c1, W6, hsubW, hY_in, hY_out]
    rcases hpt with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
      cases (V2Rec.isY52 ((v2Of D) y)) <;> simp [h1, h2, h3, h4]
  rw [hsum_eq]
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  -- Match each of the 6 filtered subsets with sc 8..13
  have hmatch : ∀ (Q : B) (hQ : Q ⊆ (W012 D)) (R : B) (hR : R ⊆ (Y D)),
      (P_all.filter fun p => (p.1 ∩ Q).card = 1 ∧ (p.1 ∩ R).card = 1) =
      (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ Q).card = 1 ∧ (p.1 ∩ R).card = 1 := fun Q hQ R hR => by
    ext p; simp only [P_all, mem_filter]
    constructor
    · rintro ⟨⟨hpA, hpF, _, _⟩, h1, h2⟩; exact ⟨hpA, hpF, h1, h2⟩
    · rintro ⟨hpA, hpF, h1, h2⟩
      have hW_ge : 1 ≤ (p.1 ∩ (W012 D)).card := h1 ▸ card_le_card (inter_subset_inter_left hQ)
      have hY_ge : 1 ≤ (p.1 ∩ (Y D)).card := h2 ▸ card_le_card (inter_subset_inter_left hR)
      have hfx : p.2 ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hpF).2
      have hxp : (SubA2State.x D) ∉ p.1 := fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, hpA, hx, rfl⟩))
      have hsp := suba2_block_card_split (SubA2State.F D) hxp
      have hp2 : p.1.card = 2 := pair2 ((SubA2State.hA D).1 p hpA).1
      dsimp only [W012, Y] at hW_ge hY_ge ⊢
      exact ⟨⟨hpA, hpF, by omega, by omega⟩, h1, h2⟩
  have hm8 : (P_all.filter fun p => (p.1 ∩ (W51 D)).card = 1) =
      (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W51 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1 := by
    rw [← hmatch (W51 D) (filter_subset _ _) (Y D) subset_rfl]
    ext p; simp only [P_all, mem_filter]; tauto
  have hm13 : (P_all.filter fun p => (p.1 ∩ (W6 D)).card = 1) =
      (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W6 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1 := by
    rw [← hmatch (W6 D) (filter_subset _ _) (Y D) subset_rfl]
    ext p; simp only [P_all, mem_filter]; tauto
  rw [hm8, hm13, hmatch (W52c0 D) (filter_subset _ _) (Y52 D) (filter_subset _ _),
      hmatch (W52c0 D) (filter_subset _ _) ((Y D) \ (Y52 D)) sdiff_subset,
      hmatch (W52c1 D) (filter_subset _ _) (Y52 D) (filter_subset _ _),
      hmatch (W52c1 D) (filter_subset _ _) ((Y D) \ (Y52 D)) sdiff_subset]
  rfl

/-- 17. `EQ_TDHI`: `tdF_hi + tdO_hi = ∑_{w ∈ W012_hi} td(w)`. -/
private lemma eq_tdhi_sound :
    (sc D) 15 + (sc D) 16 = ∑ w ∈ (W012 D), if (V0Rec.isHi ((v0Of D) w)) then (V0Rec.td ((v0Of D) w)) else 0 := by
  rw [← sum_filter]; change (∑ w ∈ (W012_hi D), ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D)).card) +
    (∑ w ∈ (W012_hi D), ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (O_cols D)).card) = ∑ w ∈ (W012_hi D), td (SubA2State.M D) w
  rw [← sum_add_distrib]
  refine sum_congr rfl fun w hw => ?_
  have hwW : w ∈ (W012 D) := (mem_filter.mp hw).1
  have hdisj : Disjoint ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D))
      ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (O_cols D)) := by
    rw [disjoint_left]; intro T h1 h2
    have hF := (mem_filter.mp h1).2; have hO := (mem_filter.mp h2).2
    exact (mem_sdiff.mp hF).2 (by
      rcases (by simpa [O_cols] using hO : (SubA2State.c D) T = (SubA2Frame.i0 (SubA2State.F D)) ∨ (SubA2State.c D) T = (SubA2Frame.i1 (SubA2State.F D)) ∨ (SubA2State.c D) T = (SubA2Frame.i2 (SubA2State.F D))) with h | h | h <;> simp [h])
  rw [← card_union_of_disjoint hdisj, ← ti_card (M := (SubA2State.M D)) w]
  congr 1; ext T; simp only [mem_union, mem_filter]
  constructor
  · rintro (⟨hT, _⟩ | ⟨hT, _⟩) <;> exact hT
  · intro hT
    have hne3 : (SubA2State.c D) T ≠ (SubA2Frame.i3 (SubA2State.F D)) := fun hc3 => by
      have hTm : T ∈ cblk (SubA2State.c D) (SubA2State.c0 D) := mem_filter.mpr ⟨mem_attach _ _, hc3⟩
      rw [(SubA2State.cblk_c0_eq D), mem_singleton] at hTm; subst hTm
      have hwT : w ∈ (SubA2Frame.Tx (SubA2State.F D)).1 := (mem_filter.mp hT).2; rw [(SubA2Frame.hTx_eq (SubA2State.F D))] at hwT
      rcases (show w = (SubA2State.x D) ∨ w = (SubA2Frame.w3 (SubA2State.F D)) ∨ w = (SubA2Frame.w4 (SubA2State.F D)) by simpa using hwT) with rfl | rfl | rfl
      · simp [W012, (SubA2Frame.hw0x (SubA2State.F D)).symm, (SubA2Frame.hw1x (SubA2State.F D)).symm, (SubA2Frame.hw2x (SubA2State.F D)).symm] at hwW
      · simp [W012, (SubA2Frame.hw03 (SubA2State.F D)).symm, (SubA2Frame.hw13 (SubA2State.F D)).symm, (SubA2Frame.hw23 (SubA2State.F D)).symm] at hwW
      · simp [W012, (SubA2Frame.hw04 (SubA2State.F D)).symm, (SubA2Frame.hw14 (SubA2State.F D)).symm, (SubA2Frame.hw24 (SubA2State.F D)).symm] at hwW
    by_cases hO : (SubA2State.c D) T ∈ (O_cols D)
    · exact Or.inr ⟨hT, hO⟩
    · exact Or.inl ⟨hT, mem_sdiff.mpr ⟨mem_univ _, by simp [O_cols] at hO; intro h4; simp [hne3] at h4; tauto⟩⟩

end SubA2State

end SubA2Setup

/- === SubA2SoundUb1 === -/

/- Soundness of base inequalities (part 1: C2QD, LP1..LP6, K6, CY, FO1..FO5,
    W34_TD/UF/PD, TC, MAXPD, MAXRU, NY1..NY2, LO1..LO2, LO012, LO34, HIY, Y35, RU4,
    S2, U0_4, U1_3, C0_1..C0_6) for SubA2 c0=1. -/



namespace SubA2Setup

open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 SubA2Farkas

namespace SubA2State

variable (D : SubA2State)

/-- Helper: `c2 (u ∩ W012)` summed over `M` is `≤ 3`. Gives `UB_LP1`. -/
private lemma ub_lp1_sound :
    (∑ f ∈ (F_cols D), (V3Rec.cw012 ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.cw012 ((v4Of D) o))) + (V5Rec.cw012 (v5Of D)) + (sc D) 0 ≤ 3 := by
  have hlin := lin_pack_within (SubA2State.hL D) (SubA2State.hM D) (W012 D)
  rw [(SubA2State.card_W012 D)] at hlin
  have hsp := suba2_sum_M_split (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (fun b => c2 (b ∩ (W012 D)).card)
  rw [suba2_sum_I_split (SubA2State.F D), suba2_sum_I_split (SubA2State.F D)] at hsp
  have hF : ∑ f ∈ (F_cols D), (V3Rec.cw012 ((v3Of D) f)) =
      (∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, c2 (T.1 ∩ (W012 D)).card) +
      (∑ f ∈ (F_cols D), ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), c2 (p.1 ∩ (W012 D)).card) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun f hf => ?_
    have hs := ((SubA2State.v3Of_spec D) hf).2
    have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
    have hPs_eq : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter (fun p => p.2 = f) := by
      ext p; simp only [ApNoX, mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, h1, hx, h2⟩))⟩⟩
    have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) f) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
    rw [hs.2.2.2.2.2.2.2.2.1, ← hPs_eq]; dsimp only [W012]; rw [hps.2.2.2.1]; rfl
  have hO : ∑ o ∈ (O_cols D), (V4Rec.cw012 ((v4Of D) o)) =
      (∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, c2 (T.1 ∩ (W012 D)).card) +
      (∑ o ∈ (O_cols D), ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = o), c2 (p.1 ∩ (W012 D)).card) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun o ho => ?_
    have hs := ((SubA2State.v4Of_spec D) ho).2
    obtain ⟨w_o, hw_o, hnot, hfilt⟩ := (SubA2State.filter_Ao_eq D) ho
    have hxw1 : (({(SubA2State.x D), w_o} : B) ∩ (W012 D)).card = 1 := by
      have heq : ({(SubA2State.x D), w_o} : B) ∩ (W012 D) = {w_o} := by
        ext v; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun hx => by subst hx; simp [W012, (SubA2Frame.hw0x (SubA2State.F D)).symm, (SubA2Frame.hw1x (SubA2State.F D)).symm, (SubA2Frame.hw2x (SubA2State.F D)).symm] at h2) id,
               fun h => ⟨Or.inr h, h ▸ hw_o⟩⟩
      rw [heq, card_singleton]
    have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) o) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
    rw [hs.2.2.2.2.2.2.2.1, hfilt, sum_insert hnot, hxw1]; dsimp only [W012]; rw [hps.2.2.2.1, show c2 1 = 0 from rfl, zero_add]; rfl
  have hC0 : (V5Rec.cw012 (v5Of D)) = ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = (SubA2Frame.i3 (SubA2State.F D))), c2 (p.1 ∩ (W012 D)).card := by
    have hPs_eq : ApNoX (SubA2State.A D) (SubA2State.x D) (SubA2Frame.i3 (SubA2State.F D)) = (SubA2State.A D).filter (fun p => p.2 = (SubA2Frame.i3 (SubA2State.F D))) := by
      ext p; simp only [ApNoX, mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx =>
        disjoint_left.mp (((SubA2State.hA D).1 p h1).2 (SubA2Frame.Tx (SubA2State.F D)) ((SubA2Frame.hTxc (SubA2State.F D)).trans h2.symm)) (by rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; simp) hx⟩⟩
    have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) (SubA2Frame.i3 (SubA2State.F D))) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
    rw [(SubA2State.v5Of_spec D).2.2.2.1, ← hPs_eq]; dsimp only [W012]; rw [hps.2.2.2.1]
  have hE : (sc D) 0 ≤ ∑ e ∈ remaining (SubA2State.M D) (SubA2State.A D), c2 (e ∩ (W012 D)).card := by
    change ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2).card ≤ _
    rw [card_eq_sum_ones]
    refine (sum_le_sum fun e he => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _)
    rw [(mem_filter.mp he).2]; simp [c2]
  dsimp only [F_cols, O_cols] at hF hO ⊢
  change _ ≤ 3 at hlin; omega

/-- `UB_LP2`: `∑ cwCr + eCr ≤ 6`. -/
private lemma ub_lp2_sound :
    (∑ f ∈ (F_cols D), (V3Rec.cwCr ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.cwCr ((v4Of D) o))) + (V5Rec.cwCr (v5Of D)) + (sc D) 1 ≤ 6 := by
  have hdisj : Disjoint (W012 D) (W34 D) := by
    rw [disjoint_left]; intro v h1 h2; simp only [W012, W34, mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h
    · exact (SubA2Frame.hw03 (SubA2State.F D)) h
    · exact (SubA2Frame.hw04 (SubA2State.F D)) h
    · exact (SubA2Frame.hw13 (SubA2State.F D)) h
    · exact (SubA2Frame.hw14 (SubA2State.F D)) h
    · exact (SubA2Frame.hw23 (SubA2State.F D)) h
    · exact (SubA2Frame.hw24 (SubA2State.F D)) h
  have hlin := lin_pack_cross (SubA2State.hL D) (SubA2State.hM D) hdisj
  rw [(SubA2State.card_W012 D), (SubA2State.card_W34 D)] at hlin
  have hsp := suba2_sum_M_split (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (fun b => (b ∩ (W012 D)).card * (b ∩ (W34 D)).card)
  rw [suba2_sum_I_split (SubA2State.F D), suba2_sum_I_split (SubA2State.F D)] at hsp
  have hF : ∑ f ∈ (F_cols D), (V3Rec.cwCr ((v3Of D) f)) =
      (∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card) +
      (∑ f ∈ (F_cols D), ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), (p.1 ∩ (W012 D)).card * (p.1 ∩ (W34 D)).card) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun f hf => ?_
    have hs := ((SubA2State.v3Of_spec D) hf).2
    have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
    have hPs_eq : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter (fun p => p.2 = f) := by
      ext p; simp only [ApNoX, mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, h1, hx, h2⟩))⟩⟩
    have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) f) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
    rw [hs.2.2.2.2.2.2.2.2.2.1, ← hPs_eq]; dsimp only [W012, W34]; rw [hps.2.2.2.2.1]
  have hO : ∑ o ∈ (O_cols D), (V4Rec.cwCr ((v4Of D) o)) =
      (∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card) +
      (∑ o ∈ (O_cols D), ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = o), (p.1 ∩ (W012 D)).card * (p.1 ∩ (W34 D)).card) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun o ho => ?_
    have hs := ((SubA2State.v4Of_spec D) ho).2
    obtain ⟨w_o, hw_o, hnot, hfilt⟩ := (SubA2State.filter_Ao_eq D) ho
    have hxw0 : (({(SubA2State.x D), w_o} : B) ∩ (W34 D)).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
      obtain ⟨h1, h2⟩ := mem_inter.mp hv
      rcases (show v = (SubA2State.x D) ∨ v = w_o by simpa using h1) with rfl | rfl
      · simp [W34, (SubA2Frame.hw3x (SubA2State.F D)).symm, (SubA2Frame.hw4x (SubA2State.F D)).symm] at h2
      · exact disjoint_left.mp hdisj hw_o h2
    have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) o) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
    rw [hs.2.2.2.2.2.2.2.2.1, hfilt, sum_insert hnot, hxw0, mul_zero, zero_add]; dsimp only [W012, W34]; rw [hps.2.2.2.2.1]
  have hC0 : (V5Rec.cwCr (v5Of D)) = 0 := (SubA2State.v5Of_spec D).2.2.2.2.1
  have hE : (sc D) 1 ≤ ∑ e ∈ remaining (SubA2State.M D) (SubA2State.A D), (e ∩ (W012 D)).card * (e ∩ (W34 D)).card := by
    change ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 1 ∧ (e ∩ (W34 D)).card = 1).card ≤ _
    rw [card_eq_sum_ones]
    refine (sum_le_sum fun e he => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _)
    have h := (mem_filter.mp he).2; rw [h.1, h.2]
  dsimp only [F_cols, O_cols] at hF hO ⊢
  omega

/-- `UB_LP3`: `∑_{W012} r - 2*e012 - eCr + ∑ ewy012 ≤ 18`. -/
private lemma ub_lp3_sound :
    (∑ w ∈ (W012 D), (V0Rec.r ((v0Of D) w))) + (∑ f ∈ (F_cols D), (V3Rec.ewy012 ((v3Of D) f))) +
    (∑ o ∈ (O_cols D), (V4Rec.ewy012 ((v4Of D) o))) + (V5Rec.ewy012 (v5Of D)) ≤ 18 + 2 * (sc D) 0 + (sc D) 1 := by
  have hdisj : Disjoint (W012 D) (Y D) := by
    rw [disjoint_left]; intro v h1 h2
    have hW : v ∈ ({(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D)), (SubA2Frame.w3 (SubA2State.F D)), (SubA2Frame.w4 (SubA2State.F D))} : B) := by simp only [W012, mem_insert, mem_singleton] at h1 ⊢; tauto
    exact (mem_sdiff.mp (show _ ∈ (univ : Finset V) \ insert (SubA2State.x D) (nb (remaining (SubA2State.M D) (SubA2State.A D)) (SubA2State.x D)) by rw [(SubA2Frame.hWeq (SubA2State.F D))]; exact hW)).2 (mem_insert_of_mem h2)
  have hlin := lin_pack_cross (SubA2State.hL D) (SubA2State.hM D) hdisj
  rw [(SubA2State.card_W012 D), (SubA2State.card_Y D)] at hlin
  have hsp := suba2_sum_M_split (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (fun b => (b ∩ (W012 D)).card * (b ∩ (Y D)).card)
  rw [suba2_sum_I_split (SubA2State.F D), suba2_sum_I_split (SubA2State.F D)] at hsp
  have hF : ∑ f ∈ (F_cols D), (V3Rec.ewy012 ((v3Of D) f)) =
      (∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012 D)).card * (T.1 ∩ (Y D)).card) +
      (∑ f ∈ (F_cols D), ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), (p.1 ∩ (W012 D)).card * (p.1 ∩ (Y D)).card) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun f hf => ?_
    have hs := ((SubA2State.v3Of_spec D) hf).2
    have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
    have hPs_eq : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter (fun p => p.2 = f) := by
      ext p; simp only [ApNoX, mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, h1, hx, h2⟩))⟩⟩
    have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) f) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
    rw [hs.2.2.2.2.2.2.2.2.2.2.2.1, ← hPs_eq]; dsimp only [W012, Y]; rw [hps.2.2.2.2.2.2.1]
  have hO : ∑ o ∈ (O_cols D), (V4Rec.ewy012 ((v4Of D) o)) =
      (∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012 D)).card * (T.1 ∩ (Y D)).card) +
      (∑ o ∈ (O_cols D), ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = o), (p.1 ∩ (W012 D)).card * (p.1 ∩ (Y D)).card) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun o ho => ?_
    have hs := ((SubA2State.v4Of_spec D) ho).2
    obtain ⟨w_o, hw_o, hnot, hfilt⟩ := (SubA2State.filter_Ao_eq D) ho
    have hxw0 : (({(SubA2State.x D), w_o} : B) ∩ (Y D)).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
      obtain ⟨h1, h2⟩ := mem_inter.mp hv
      rcases (show v = (SubA2State.x D) ∨ v = w_o by simpa using h1) with rfl | rfl
      · exact mem_pair_ne (mem_sdiff.mp (mem_nb.mp h2)).1 rfl
      · exact disjoint_left.mp hdisj hw_o h2
    have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) o) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
    rw [hs.2.2.2.2.2.2.2.2.2.2.2.1, hfilt, sum_insert hnot, hxw0, mul_zero, zero_add]; dsimp only [W012, Y]; rw [hps.2.2.2.2.2.2.1]
  have hC0 : (V5Rec.ewy012 (v5Of D)) = ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = (SubA2Frame.i3 (SubA2State.F D))), (p.1 ∩ (W012 D)).card * (p.1 ∩ (Y D)).card := by
    have hPs_eq : ApNoX (SubA2State.A D) (SubA2State.x D) (SubA2Frame.i3 (SubA2State.F D)) = (SubA2State.A D).filter (fun p => p.2 = (SubA2Frame.i3 (SubA2State.F D))) := by
      ext p; simp only [ApNoX, mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx =>
        disjoint_left.mp (((SubA2State.hA D).1 p h1).2 (SubA2Frame.Tx (SubA2State.F D)) ((SubA2Frame.hTxc (SubA2State.F D)).trans h2.symm)) (by rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; simp) hx⟩⟩
    have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) (SubA2Frame.i3 (SubA2State.F D))) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
    rw [(SubA2State.v5Of_spec D).2.2.2.2.2.1, ← hPs_eq]; dsimp only [W012, Y]; rw [hps.2.2.2.2.2.2.1]
  have hE : (∑ w ∈ (W012 D), (V0Rec.r ((v0Of D) w))) = 2 * (sc D) 0 + (sc D) 1 + ∑ e ∈ remaining (SubA2State.M D) (SubA2State.A D), (e ∩ (W012 D)).card * (e ∩ (Y D)).card := by
    let E := remaining (SubA2State.M D) (SubA2State.A D)
    have hdbl : ∑ w ∈ (W012 D), rdeg (SubA2State.M D) (SubA2State.A D) w = ∑ e ∈ E, (e ∩ (W012 D)).card := dbl_count_mem E (W012 D) id
    change ∑ w ∈ (W012 D), rdeg (SubA2State.M D) (SubA2State.A D) w = _
    rw [hdbl]
    have hsum_ite : ∀ (q : B → Prop) [DecidablePred q] (k : Nat),
        k * (E.filter q).card = ∑ e ∈ E, if q e then k else 0 := fun q _ k => by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    rw [show 2 * (sc D) 0 = 2 * (E.filter fun e => (e ∩ (W012 D)).card = 2).card from rfl,
        show (sc D) 1 = 1 * (E.filter fun e => (e ∩ (W012 D)).card = 1 ∧ (e ∩ (W34 D)).card = 1).card from (one_mul _).symm,
        hsum_ite _ 2, hsum_ite _ 1, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun e he => ?_
    by_cases h0 : (e ∩ (W012 D)).card = 0
    · simp [h0]
    · have hxe : (SubA2State.x D) ∉ e := fun hx => by
        obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
        have hwe := (mem_inter.mp hw).1; have hwW := (mem_inter.mp hw).2
        have hwx : w ≠ (SubA2State.x D) := by
          rcases (show w = (SubA2Frame.w0 (SubA2State.F D)) ∨ w = (SubA2Frame.w1 (SubA2State.F D)) ∨ w = (SubA2Frame.w2 (SubA2State.F D)) by simpa [W012] using hwW) with rfl | rfl | rfl
          · exact (SubA2Frame.hw0x (SubA2State.F D))
          · exact (SubA2Frame.hw1x (SubA2State.F D))
          · exact (SubA2Frame.hw2x (SubA2State.F D))
        have he_eq : e = {(SubA2State.x D), w} := (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hwe))
          (by rw [card_pair hwx.symm, pair2 (mem_sdiff.mp he).1])).symm
        exact disjoint_left.mp hdisj hwW (mem_nb.mpr (he_eq ▸ he))
      have hsp := suba2_block_card_split (SubA2State.F D) hxe
      have he2 : e.card = 2 := pair2 (mem_sdiff.mp he).1
      dsimp only [W012, W34, Y] at *
      have h12 : (e ∩ {(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D))}).card = 1 ∨ (e ∩ {(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D))}).card = 2 := by omega
      rcases h12 with h1 | h2
      · simp [h1]; split_ifs <;> omega
      · simp [h2]; exact card_eq_zero.mp (by omega)
  dsimp only [F_cols, O_cols] at hF hO ⊢
  omega

/-- `UB_LP4`: `∑_{W34} r - eCr + ∑ ewy34 ≤ 12`. -/
private lemma ub_lp4_sound :
    (∑ w ∈ (W34 D), (V1Rec.r ((v1Of D) w))) + (∑ f ∈ (F_cols D), (V3Rec.ewy34 ((v3Of D) f))) +
    (∑ o ∈ (O_cols D), (V4Rec.ewy34 ((v4Of D) o))) ≤ 12 + (sc D) 1 := by
  have hdisj : Disjoint (W34 D) (Y D) := by
    rw [disjoint_left]; intro v h1 h2
    have hW : v ∈ ({(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D)), (SubA2Frame.w3 (SubA2State.F D)), (SubA2Frame.w4 (SubA2State.F D))} : B) := by simp only [W34, mem_insert, mem_singleton] at h1 ⊢; tauto
    exact (mem_sdiff.mp (show _ ∈ (univ : Finset V) \ insert (SubA2State.x D) (nb (remaining (SubA2State.M D) (SubA2State.A D)) (SubA2State.x D)) by rw [(SubA2Frame.hWeq (SubA2State.F D))]; exact hW)).2 (mem_insert_of_mem h2)
  have hlin := lin_pack_cross (SubA2State.hL D) (SubA2State.hM D) hdisj
  rw [(SubA2State.card_W34 D), (SubA2State.card_Y D)] at hlin
  have hsp := suba2_sum_M_split (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (fun b => (b ∩ (W34 D)).card * (b ∩ (Y D)).card)
  rw [suba2_sum_I_split (SubA2State.F D), suba2_sum_I_split (SubA2State.F D)] at hsp
  have hF : ∑ f ∈ (F_cols D), (V3Rec.ewy34 ((v3Of D) f)) =
      ∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W34 D)).card * (T.1 ∩ (Y D)).card :=
    sum_congr rfl fun f hf => ((SubA2State.v3Of_spec D) hf).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hO : ∑ o ∈ (O_cols D), (V4Rec.ewy34 ((v4Of D) o)) =
      (∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W34 D)).card * (T.1 ∩ (Y D)).card) +
      (∑ o ∈ (O_cols D), ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = o), (p.1 ∩ (W34 D)).card * (p.1 ∩ (Y D)).card) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun o ho => ?_
    have hs := ((SubA2State.v4Of_spec D) ho).2
    obtain ⟨w_o, hw_o, hnot, hfilt⟩ := (SubA2State.filter_Ao_eq D) ho
    have hxw0 : (({(SubA2State.x D), w_o} : B) ∩ (Y D)).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
      obtain ⟨h1, h2⟩ := mem_inter.mp hv
      rcases (show v = (SubA2State.x D) ∨ v = w_o by simpa using h1) with rfl | rfl
      · exact mem_pair_ne (mem_sdiff.mp (mem_nb.mp h2)).1 rfl
      · have hW' : v ∈ ({(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D)), (SubA2Frame.w3 (SubA2State.F D)), (SubA2Frame.w4 (SubA2State.F D))} : B) := by
          rcases (show v = (SubA2Frame.w0 (SubA2State.F D)) ∨ v = (SubA2Frame.w1 (SubA2State.F D)) ∨ v = (SubA2Frame.w2 (SubA2State.F D)) by simpa [W012] using hw_o) with rfl | rfl | rfl <;> simp
        exact (mem_sdiff.mp (show _ ∈ (univ : Finset V) \ insert (SubA2State.x D) (nb (remaining (SubA2State.M D) (SubA2State.A D)) (SubA2State.x D)) by rw [(SubA2Frame.hWeq (SubA2State.F D))]; exact hW')).2 (mem_insert_of_mem h2)
    have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) o) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
    rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hfilt, sum_insert hnot, hxw0, mul_zero, zero_add]; dsimp only [W34, Y]; rw [hps.2.2.2.2.2.2.2]
  have hE : (∑ w ∈ (W34 D), (V1Rec.r ((v1Of D) w))) = (sc D) 1 + ∑ e ∈ remaining (SubA2State.M D) (SubA2State.A D), (e ∩ (W34 D)).card * (e ∩ (Y D)).card := by
    let E := remaining (SubA2State.M D) (SubA2State.A D)
    have hdbl : ∑ w ∈ (W34 D), rdeg (SubA2State.M D) (SubA2State.A D) w = ∑ e ∈ E, (e ∩ (W34 D)).card := dbl_count_mem E (W34 D) id
    change ∑ w ∈ (W34 D), rdeg (SubA2State.M D) (SubA2State.A D) w = _
    rw [hdbl]
    have hsum_ite : (sc D) 1 = ∑ e ∈ E, if (e ∩ (W012 D)).card = 1 ∧ (e ∩ (W34 D)).card = 1 then 1 else 0 := by
      change ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 1 ∧ (e ∩ (W34 D)).card = 1).card = _
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [hsum_ite, ← sum_add_distrib]
    refine sum_congr rfl fun e he => ?_
    by_cases h0 : (e ∩ (W34 D)).card = 0
    · simp [h0]
    · have hxe : (SubA2State.x D) ∉ e := fun hx => by
        obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
        have hwe := (mem_inter.mp hw).1; have hwW := (mem_inter.mp hw).2
        have hwx : w ≠ (SubA2State.x D) := by rcases (show w = (SubA2Frame.w3 (SubA2State.F D)) ∨ w = (SubA2Frame.w4 (SubA2State.F D)) by simpa [W34] using hwW) with rfl | rfl; exact (SubA2Frame.hw3x (SubA2State.F D)); exact (SubA2Frame.hw4x (SubA2State.F D))
        have he_eq : e = {(SubA2State.x D), w} := (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hwe))
          (by rw [card_pair hwx.symm, pair2 (mem_sdiff.mp he).1])).symm
        exact disjoint_left.mp hdisj hwW (mem_nb.mpr (he_eq ▸ he))
      have hsp := suba2_block_card_split (SubA2State.F D) hxe
      have he2 : e.card = 2 := pair2 (mem_sdiff.mp he).1
      have h34 := suba2_block_le1_W34 (SubA2State.hL D) (SubA2State.hM D) (SubA2State.F D) (mem_filter.mp (mem_sdiff.mp he).1).1 hxe
      dsimp only [W012, W34, Y] at *
      have h1 : (e ∩ {(SubA2Frame.w3 (SubA2State.F D)), (SubA2Frame.w4 (SubA2State.F D))}).card = 1 := by omega
      by_cases hw0 : (e ∩ {(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D))}).card = 1
      · simp [h1, hw0]; exact card_eq_zero.mp (by omega)
      · simp [h1, hw0]; omega
  dsimp only [F_cols, O_cols] at hF hO ⊢
  omega

/-- `UB_K6`: `∑_F k6wt + ∑_O k6wt ≤ 4`. -/
private lemma ub_k6_sound :
    (∑ f ∈ (F_cols D), (V3Rec.k6wt ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.k6wt ((v4Of D) o))) ≤ 4 := by
  have hk6 := (suba2_k6_wt_bound (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hc D) (SubA2State.card_Y D)).2
  rw [suba2_sum_I_split (SubA2State.F D)] at hk6
  have hF : ∑ f ∈ (F_cols D), (V3Rec.k6wt ((v3Of D) f)) = ∑ f ∈ (F_cols D),
      let ny4 := ((cblk (SubA2State.c D) f).filter fun T => (T.1 ∩ (Y D)).card = 4).card
      let ny3 := ((cblk (SubA2State.c D) f).filter fun T => (T.1 ∩ (Y D)).card = 3).card
      if ny4 = 1 then 3 else if 2 ≤ ny3 then 4 else ny3 :=
    sum_congr rfl fun f hf => ((SubA2State.v3Of_spec D) hf).2.2.2.2.2.2.2.2.2.2.2.1
  have hO : ∑ o ∈ (O_cols D), (V4Rec.k6wt ((v4Of D) o)) = ∑ o ∈ (O_cols D),
      let ny4 := ((cblk (SubA2State.c D) o).filter fun T => (T.1 ∩ (Y D)).card = 4).card
      let ny3 := ((cblk (SubA2State.c D) o).filter fun T => (T.1 ∩ (Y D)).card = 3).card
      if ny4 = 1 then 3 else if 2 ≤ ny3 then 4 else ny3 :=
    sum_congr rfl fun o ho => ((SubA2State.v4Of_spec D) ho).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [F_cols, O_cols] at hF hO ⊢
  dsimp only at hk6
  rw [hF, hO]; omega

/-- `UB_CY`: `∑_F cyt + ∑_O cy + cy(c0) + pYY55 + pYY66 + e55 + eOut ≤ 15`. -/
private lemma ub_cy_sound :
    (∑ f ∈ (F_cols D), (V3Rec.cyt ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.cy ((v4Of D) o))) + (V5Rec.cy (v5Of D)) +
    (sc D) 4 + (sc D) 5 + (sc D) 2 + (sc D) 3 ≤ 15 := by
  have hlin := lin_pack_within (SubA2State.hL D) (SubA2State.hM D) (Y D)
  rw [(SubA2State.card_Y D)] at hlin
  have hsp := suba2_sum_M_split (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (fun b => c2 (b ∩ (Y D)).card)
  rw [suba2_sum_I_split (SubA2State.F D), suba2_sum_I_split (SubA2State.F D)] at hsp
  have hF_t : ∑ f ∈ (F_cols D), (V3Rec.cyt ((v3Of D) f)) ≤ ∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, c2 (T.1 ∩ (Y D)).card :=
    sum_le_sum fun f hf => ((SubA2State.v3Of_spec D) hf).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hF_p : (sc D) 4 = ∑ f ∈ (F_cols D), ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), c2 (p.1 ∩ (Y D)).card := by
    have hdisj : Set.PairwiseDisjoint ((F_cols D) : Set I) (fun f => (ApNoX (SubA2State.A D) (SubA2State.x D) f).filter fun p => (p.1 ∩ (Y D)).card = 2) :=
      fun f1 _ f2 _ hne => by
        change Disjoint _ _; rw [disjoint_left]; intro p h1 h2
        exact hne ((mem_filter.mp (mem_filter.mp h1).1).2.1.symm.trans (mem_filter.mp (mem_filter.mp h2).1).2.1)
    have h1 : (sc D) 4 = ∑ f ∈ (F_cols D), ((ApNoX (SubA2State.A D) (SubA2State.x D) f).filter fun p => (p.1 ∩ (Y D)).card = 2).card := by
      rw [← card_biUnion hdisj]
      change ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (Y D)).card = 2).card = _
      congr 1; ext p; simp only [mem_filter, mem_biUnion, ApNoX]
      constructor
      · rintro ⟨hpA, hpF, hY2⟩
        have hfx : p.2 ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hpF).2
        exact ⟨p.2, hpF, ⟨hpA, rfl, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, hpA, hx, rfl⟩))⟩, hY2⟩
      · rintro ⟨f, hf, ⟨hpA, rfl, _⟩, hY2⟩; exact ⟨hpA, hf, hY2⟩
    rw [h1]; refine sum_congr rfl fun f hf => ?_
    have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
    have hPs_eq : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter (fun p => p.2 = f) := by
      ext p; simp only [ApNoX, mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, h1, hx, h2⟩))⟩⟩
    have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) f) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
    rw [← hPs_eq]; exact hps.2.2.2.2.2.1.symm
  have hO : ∑ o ∈ (O_cols D), (V4Rec.cy ((v4Of D) o)) ≤
      (∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, c2 (T.1 ∩ (Y D)).card) +
      (∑ o ∈ (O_cols D), ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = o), c2 (p.1 ∩ (Y D)).card) := by
    rw [← sum_add_distrib]; refine sum_le_sum fun o ho => ?_
    have hs := ((SubA2State.v4Of_spec D) ho).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨w_o, hw_o, hnot, hfilt⟩ := (SubA2State.filter_Ao_eq D) ho
    have hxw0 : (({(SubA2State.x D), w_o} : B) ∩ (Y D)).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
      obtain ⟨h1, h2⟩ := mem_inter.mp hv
      rcases (show v = (SubA2State.x D) ∨ v = w_o by simpa using h1) with rfl | rfl
      · exact mem_pair_ne (mem_sdiff.mp (mem_nb.mp h2)).1 rfl
      · have hW : v ∈ ({(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D)), (SubA2Frame.w3 (SubA2State.F D)), (SubA2Frame.w4 (SubA2State.F D))} : B) := by
          rcases (show v = (SubA2Frame.w0 (SubA2State.F D)) ∨ v = (SubA2Frame.w1 (SubA2State.F D)) ∨ v = (SubA2Frame.w2 (SubA2State.F D)) by simpa [W012] using hw_o) with rfl | rfl | rfl <;> simp
        exact (mem_sdiff.mp (show _ ∈ (univ : Finset V) \ insert (SubA2State.x D) (nb (remaining (SubA2State.M D) (SubA2State.A D)) (SubA2State.x D)) by rw [(SubA2Frame.hWeq (SubA2State.F D))]; exact hW)).2 (mem_insert_of_mem h2)
    have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) o) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
    rw [hfilt, sum_insert hnot, hxw0, show c2 0 = 0 from rfl, zero_add]; dsimp only [Y]; rw [hps.2.2.2.2.2.1]; exact hs
  have hC0 : (V5Rec.cy (v5Of D)) ≤ ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = (SubA2Frame.i3 (SubA2State.F D))), c2 (p.1 ∩ (Y D)).card := by
    have hPs_eq : ApNoX (SubA2State.A D) (SubA2State.x D) (SubA2Frame.i3 (SubA2State.F D)) = (SubA2State.A D).filter (fun p => p.2 = (SubA2Frame.i3 (SubA2State.F D))) := by
      ext p; simp only [ApNoX, mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx =>
        disjoint_left.mp (((SubA2State.hA D).1 p h1).2 (SubA2Frame.Tx (SubA2State.F D)) ((SubA2Frame.hTxc (SubA2State.F D)).trans h2.symm)) (by rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; simp) hx⟩⟩
    have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) (SubA2Frame.i3 (SubA2State.F D))) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
    rw [← hPs_eq]; dsimp only [Y]; rw [hps.2.2.2.2.2.1]; exact (SubA2State.v5Of_spec D).2.2.2.2.2.2
  have hE : (sc D) 2 + (sc D) 3 ≤ ∑ e ∈ remaining (SubA2State.M D) (SubA2State.A D), c2 (e ∩ (Y D)).card := by
    let E := remaining (SubA2State.M D) (SubA2State.A D)
    have hdisj : Disjoint (E.filter fun e => (e ∩ (Y_hi D)).card = 2)
        (E.filter fun e => (e ∩ (Y D)).card = 2 ∧ (e ∩ (Y_hi D)).card ≤ 1) := by
      rw [disjoint_left]; intro e h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.2; omega
    have h1 : (sc D) 2 + (sc D) 3 = ((E.filter fun e => (e ∩ (Y_hi D)).card = 2) ∪
        (E.filter fun e => (e ∩ (Y D)).card = 2 ∧ (e ∩ (Y_hi D)).card ≤ 1)).card :=
      (card_union_of_disjoint hdisj).symm
    rw [h1, card_eq_sum_ones]
    refine (sum_le_sum fun e he => ?_).trans (sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) (filter_subset _ _)) fun _ _ _ => Nat.zero_le _)
    rcases mem_union.mp he with h | h
    · have h2 := (mem_filter.mp h).2
      have hle : (e ∩ (Y D)).card ≤ 2 := (card_le_card inter_subset_left).trans (Nat.le_of_eq (pair2 (mem_sdiff.mp (mem_filter.mp h).1).1))
      have hge : 2 ≤ (e ∩ (Y D)).card := h2 ▸ card_le_card (inter_subset_inter_left (filter_subset _ _))
      have : (e ∩ (Y D)).card = 2 := by omega
      rw [this]; simp [c2]
    · rw [(mem_filter.mp h).2.1]; simp [c2]
  have h5 : (sc D) 5 = 0 := rfl
  dsimp only [F_cols, O_cols] at hF_t hF_p hO ⊢
  change _ ≤ 15 at hlin; omega

/-- `UB_C2QD`: `∑ c2(qd) ≤ c2(qM)`. -/
private lemma ub_c2qd_sound :
    (∑ w ∈ (W012 D), c2n (V0Rec.qd ((v0Of D) w))) + (∑ w ∈ (W34 D), c2n (V1Rec.qd ((v1Of D) w))) +
    (∑ y ∈ (Y D), c2n (V2Rec.qd ((v2Of D) y))) ≤ c2n (SubA2State.qM D) := by
  have h1 := suba2_sum_c2_qdM (SubA2State.hL D) (SubA2State.hM D)
  rw [suba2_sum_V_split (SubA2State.F D)] at h1
  dsimp only [W012, W34, Y, v0Of, v1Of, v2Of, SubA2State.qM]
  omega

/-- `UB_TC`: `15*(Lm - 1) + qM ≤ ∑ tc`. -/
private lemma ub_tc_sound :
    15 * ((SubA2State.Lm D) - 1) + (SubA2State.qM D) ≤
      (∑ w ∈ (W012 D), (V0Rec.tc ((v0Of D) w))) + (∑ w ∈ (W34 D), (V1Rec.tc ((v1Of D) w))) + (∑ y ∈ (Y D), (V2Rec.tc ((v2Of D) y))) := by
  have htc := suba2_tc_sum_ge (SubA2State.hL D) (SubA2State.hM D) (SubA2State.x D)
  -- Rewrite LHS: ∑ T ∈ (Triples M).filter (x ∉ T), (12 + T.card) = 15*(Lm - 1) + qM
  have hlhs : ∑ T ∈ (Triples (SubA2State.M D)).filter (fun T => (SubA2State.x D) ∉ T), (12 + T.card) = 15 * ((SubA2State.Lm D) - 1) + (SubA2State.qM D) := by
    have hTx_in : (SubA2Frame.Tx (SubA2State.F D)).1 ∈ Triples (SubA2State.M D) := (SubA2Frame.Tx (SubA2State.F D)).2
    have hfilt : (Triples (SubA2State.M D)).filter (fun T => (SubA2State.x D) ∉ T) = (Triples (SubA2State.M D)).erase (SubA2Frame.Tx (SubA2State.F D)).1 := by
      ext T; simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hT, hx⟩; exact ⟨fun h => hx (h ▸ by rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; simp), hT⟩
      · rintro ⟨hne, hT⟩
        refine ⟨hT, fun hx => hne ?_⟩
        have hti1 : (ti (M := (SubA2State.M D)) (SubA2State.x D)).card = 1 := by rw [ti_card, (SubA2State.htdx D)]
        have h1m : (⟨T, mem_filter.mpr hT⟩ : ↑(Triples (SubA2State.M D))) ∈ ti (M := (SubA2State.M D)) (SubA2State.x D) := mem_filter.mpr ⟨mem_attach _ _, hx⟩
        have h2m : (SubA2Frame.Tx (SubA2State.F D)) ∈ ti (M := (SubA2State.M D)) (SubA2State.x D) := mem_filter.mpr ⟨mem_attach _ _, by rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; simp⟩
        exact congrArg Subtype.val (card_le_one.mp (Nat.le_of_eq hti1) _ h1m _ h2m)
    rw [hfilt]
    have hTx3 : (SubA2Frame.Tx (SubA2State.F D)).1.card = 3 := by rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; simp [(SubA2Frame.hw3x (SubA2State.F D)).symm, (SubA2Frame.hw4x (SubA2State.F D)).symm, (SubA2Frame.hw34 (SubA2State.F D))]
    have h1 : ∀ T ∈ (Triples (SubA2State.M D)).erase (SubA2Frame.Tx (SubA2State.F D)).1, 12 + T.card = 15 + if T.card = 4 then 1 else 0 := fun T hT => by
      have hTM := (mem_erase.mp hT).2
      have h3 : 3 ≤ T.card := (mem_filter.mp hTM).2
      have h4 : T.card ≤ 4 := QuadFrame.maxSize (SubA2State.hL D) T (QuadCore.subset (SubA2State.hM D) (mem_filter.mp hTM).1)
      split_ifs <;> omega
    rw [sum_congr rfl h1, sum_add_distrib, sum_const, card_erase_of_mem hTx_in, smul_eq_mul, mul_comm]
    have hq_eq : ∑ T ∈ (Triples (SubA2State.M D)).erase (SubA2Frame.Tx (SubA2State.F D)).1, (if T.card = 4 then 1 else 0) = (SubA2State.qM D) := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; unfold SubA2State.qM; congr 1
      ext T; simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨⟨_, hT⟩, h4⟩ => ⟨hT, h4⟩, fun ⟨hT, h4⟩ => ⟨⟨fun h => by rw [h, hTx3] at h4; omega, hT⟩, h4⟩⟩
    rw [hq_eq]; rfl
  -- Rewrite RHS using suba2_sum_V_split + suba2_pdp_tdp_W012_Y + suba2_pdp_tdp_W34
  have hrhs : ∑ v ∈ (univ : Finset V).erase (SubA2State.x D), tdpM (SubA2State.M D) (SubA2State.x D) v * (pd (SubA2State.M D) v + td (SubA2State.M D) v) =
      (∑ w ∈ (W012 D), (V0Rec.tc ((v0Of D) w))) + (∑ w ∈ (W34 D), (V1Rec.tc ((v1Of D) w))) + (∑ y ∈ (Y D), (V2Rec.tc ((v2Of D) y))) := by
    have hsum_u := suba2_sum_V_split (SubA2State.F D) (fun v => if v = (SubA2State.x D) then 0 else tdpM (SubA2State.M D) (SubA2State.x D) v * (pd (SubA2State.M D) v + td (SubA2State.M D) v))
    have her : ∑ v ∈ (univ : Finset V).erase (SubA2State.x D), tdpM (SubA2State.M D) (SubA2State.x D) v * (pd (SubA2State.M D) v + td (SubA2State.M D) v) =
        ∑ v : V, if v = (SubA2State.x D) then 0 else tdpM (SubA2State.M D) (SubA2State.x D) v * (pd (SubA2State.M D) v + td (SubA2State.M D) v) := by
      rw [← add_zero (∑ v ∈ (univ : Finset V).erase (SubA2State.x D), _)]
      have hsp := add_sum_erase (univ : Finset V) (fun v => if v = (SubA2State.x D) then 0 else tdpM (SubA2State.M D) (SubA2State.x D) v * (pd (SubA2State.M D) v + td (SubA2State.M D) v)) (mem_univ (SubA2State.x D))
      rw [if_pos rfl, zero_add] at hsp
      rw [← hsp, add_zero]; refine sum_congr rfl fun v hv => by rw [if_neg (mem_erase.mp hv).1]
    rw [her, hsum_u, if_pos rfl, zero_add]
    have h0 : ∑ w ∈ (W012 D), (if w = (SubA2State.x D) then 0 else tdpM (SubA2State.M D) (SubA2State.x D) w * (pd (SubA2State.M D) w + td (SubA2State.M D) w)) = ∑ w ∈ (W012 D), (V0Rec.tc ((v0Of D) w)) := by
      refine sum_congr rfl fun w hw => ?_
      have hwx : w ≠ (SubA2State.x D) := by rcases (show w = (SubA2Frame.w0 (SubA2State.F D)) ∨ w = (SubA2Frame.w1 (SubA2State.F D)) ∨ w = (SubA2Frame.w2 (SubA2State.F D)) by simpa [W012] using hw) with rfl | rfl | rfl; exact (SubA2Frame.hw0x (SubA2State.F D)); exact (SubA2Frame.hw1x (SubA2State.F D)); exact (SubA2Frame.hw2x (SubA2State.F D))
      rw [if_neg hwx, (suba2_pdp_tdp_W012_Y (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.htdx D) (SubA2State.F D) (mem_union_left _ hw)).2, ← residual_split (SubA2State.hA D) w]; rfl
    have h1 : ∑ w ∈ (W34 D), (if w = (SubA2State.x D) then 0 else tdpM (SubA2State.M D) (SubA2State.x D) w * (pd (SubA2State.M D) w + td (SubA2State.M D) w)) = ∑ w ∈ (W34 D), (V1Rec.tc ((v1Of D) w)) := by
      refine sum_congr rfl fun w hw => ?_
      have hwx : w ≠ (SubA2State.x D) := by rcases (show w = (SubA2Frame.w3 (SubA2State.F D)) ∨ w = (SubA2Frame.w4 (SubA2State.F D)) by simpa [W34] using hw) with rfl | rfl; exact (SubA2Frame.hw3x (SubA2State.F D)); exact (SubA2Frame.hw4x (SubA2State.F D))
      rw [if_neg hwx, (suba2_pdp_tdp_W34 (SubA2State.hL D) (SubA2State.hM D) (SubA2State.htdx D) (SubA2State.F D) hw).2, ← residual_split (SubA2State.hA D) w]; rfl
    have h2 : ∑ y ∈ (Y D), (if y = (SubA2State.x D) then 0 else tdpM (SubA2State.M D) (SubA2State.x D) y * (pd (SubA2State.M D) y + td (SubA2State.M D) y)) = ∑ y ∈ (Y D), (V2Rec.tc ((v2Of D) y)) := by
      refine sum_congr rfl fun y hy => ?_
      have hyx : y ≠ (SubA2State.x D) := fun h => mem_pair_ne (mem_sdiff.mp (mem_nb.mp hy)).1 h.symm
      rw [if_neg hyx, (suba2_pdp_tdp_W012_Y (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.htdx D) (SubA2State.F D) (mem_union_right _ hy)).2, ← residual_split (SubA2State.hA D) y]
      have hFsub : (F_cols D) ⊆ used (SubA2State.c D) (SubA2State.A D) y := fun f hf =>
        suba2_full_Y (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hmin D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D) hy (mem_sdiff.mp hf).2
      have huF3 : uFOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y = 3 := by unfold uFOf; rw [inter_eq_right.mpr hFsub, (SubA2State.card_F D)]
      have hu := uF_add_uO (SubA2State.hA D) (SubA2State.hc D) (F_cols D) y
      unfold V2Rec.tc V2Rec.ac v2Of; dsimp only; congr 1; omega
    dsimp only [W012, W34, Y] at h0 h1 h2 ⊢
    rw [h0, h1, h2]
  rw [hlhs, hrhs] at htc; exact htc

/-- `UB_MAXPD` and `UB_MAXRU`: total pair degree and `pd + td` budget from `L` and `M`. -/
private lemma ub_maxpd_maxru_sound :
    let qL := max 1 (SubA2State.qM D)
    let LL := max 9 ((SubA2State.Lm D) + qL - (SubA2State.qM D))
    let maxPd := 132 - 6 * LL - 6 * qL
    let maxRu := 132 - 3 * LL - 5 * qL
    (∑ w ∈ (W012 D), ((V0Rec.r ((v0Of D) w)) + (V0Rec.ac ((v0Of D) w)))) +
    (∑ w ∈ (W34 D), ((V1Rec.r ((v1Of D) w)) + (V1Rec.ac ((v1Of D) w)))) +
    (∑ y ∈ (Y D), ((V2Rec.r ((v2Of D) y)) + (V2Rec.uO ((v2Of D) y)))) + 27 ≤
      maxPd + ∑ y ∈ (Y D), (V2Rec.td ((v2Of D) y)) ∧
    (∑ w ∈ (W012 D), ((V0Rec.r ((v0Of D) w)) + (V0Rec.ac ((v0Of D) w)) + (V0Rec.td ((v0Of D) w)))) +
    (∑ w ∈ (W34 D), ((V1Rec.r ((v1Of D) w)) + (V1Rec.ac ((v1Of D) w)) + (V1Rec.td ((v1Of D) w)))) +
    (∑ y ∈ (Y D), ((V2Rec.r ((v2Of D) y)) + (V2Rec.uO ((v2Of D) y)))) + 28 ≤ maxRu := by
  intro qL LL maxPd maxRu
  -- Double-count pairs in M: ∑ v, pd M v = 2 * (Pairs M).card
  -- From QuadFrame.budget: 2 * |Pairs L| + 6 * |Triples L| + 6 * |Quads L| = 132 (each edge of K12 covered once: 66 pairs -> 2*66 = 132)!
  have hQ_L : qL ≤ ((SubA2State.L D).filter fun b => b.card = 4).card := by
    obtain ⟨q, hqL, hq4⟩ := QuadFrame.hasQuad (SubA2State.hL D)
    have hge1 : 1 ≤ ((SubA2State.L D).filter fun b => b.card = 4).card := card_pos.mpr ⟨q, mem_filter.mpr ⟨hqL, hq4⟩⟩
    have hge_qM : (SubA2State.qM D) ≤ ((SubA2State.L D).filter fun b => b.card = 4).card :=
      card_le_card fun b hb => mem_filter.mpr ⟨QuadCore.subset (SubA2State.hM D) (mem_filter.mp (mem_filter.mp hb).1).1, (mem_filter.mp hb).2⟩
    exact max_le hge1 hge_qM
  have hT_L : LL ≤ ((SubA2State.L D).filter fun b => 3 ≤ b.card).card := by
    have hge9 : 9 ≤ ((SubA2State.L D).filter fun b => 3 ≤ b.card).card := QuadFrame.enoughLarge (SubA2State.hL D)
    have hsub3 : (Triples (SubA2State.M D)).filter (fun b => b.card = 3) ⊆ ((SubA2State.L D).filter fun b => b.card = 3) := fun b hb =>
      mem_filter.mpr ⟨QuadCore.subset (SubA2State.hM D) (mem_filter.mp (mem_filter.mp hb).1).1, (mem_filter.mp hb).2⟩
    have hM3 : (SubA2State.Lm D) - (SubA2State.qM D) = ((Triples (SubA2State.M D)).filter fun b => b.card = 3).card := by
      have hpart : Triples (SubA2State.M D) = ((Triples (SubA2State.M D)).filter fun b => b.card = 3) ∪ ((Triples (SubA2State.M D)).filter fun b => b.card = 4) := by
        ext b; simp only [mem_union, mem_filter]
        constructor
        · intro hb; have h3 := hb.2
          have h4 := QuadFrame.maxSize (SubA2State.hL D) b (QuadCore.subset (SubA2State.hM D) hb.1)
          by_cases h : b.card = 3; exact Or.inl ⟨hb, h⟩; exact Or.inr ⟨hb, by omega⟩
        · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
      have hd : Disjoint ((Triples (SubA2State.M D)).filter fun b => b.card = 3) ((Triples (SubA2State.M D)).filter fun b => b.card = 4) := by
        rw [disjoint_left]; intro b h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hc := congrArg Finset.card hpart; rw [card_union_of_disjoint hd] at hc; change (SubA2State.Lm D) = _ + (SubA2State.qM D) at hc; omega
    have hL_part : ((SubA2State.L D).filter fun b => 3 ≤ b.card).card =
        ((SubA2State.L D).filter fun b => b.card = 3).card + ((SubA2State.L D).filter fun b => b.card = 4).card := by
      have hdisj : Disjoint ((SubA2State.L D).filter fun b => b.card = 3) ((SubA2State.L D).filter fun b => b.card = 4) := by
        rw [disjoint_left]; intro b h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      rw [← card_union_of_disjoint hdisj]; congr 1; ext b; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hbL, h3⟩; have h4 := QuadFrame.maxSize (SubA2State.hL D) b hbL
        by_cases h : b.card = 3; exact Or.inl ⟨hbL, h⟩; exact Or.inr ⟨hbL, by omega⟩
      · rintro (⟨hbL, h3⟩ | ⟨hbL, h4⟩) <;> exact ⟨hbL, by omega⟩
    have hle3 := card_le_card hsub3
    exact max_le hge9 (by omega)
  -- Now double-count pairs of Fin 12 covered by L: ∑ b ∈ L, b.card.choose 2 = 66!
  have hsum_L : ∑ b ∈ (SubA2State.L D), b.card * (b.card - 1) = 132 := by
    have h1 : ∀ b ∈ (SubA2State.L D), b.card * (b.card - 1) = 2 * b.card.choose 2 := fun b _ => by
      rw [Nat.choose_two_right]; have hev : Even (b.card * (b.card - 1)) := Nat.even_mul_pred_self b.card
      obtain ⟨k, hk⟩ := hev; omega
    have h2 : ∑ b ∈ (SubA2State.L D), b.card.choose 2 = 66 := by
      have hdisj : Set.PairwiseDisjoint ((SubA2State.L D) : Set B) (fun b => b.powersetCard 2) := fun b1 h1 b2 h2 hne => by
        change Disjoint _ _; rw [disjoint_left]; intro e he1 he2
        have hsub : e ⊆ b1 ∩ b2 := subset_inter (mem_powersetCard.mp he1).1 (mem_powersetCard.mp he2).1
        have hle := (card_le_card hsub).trans (QuadFrame.linear (SubA2State.hL D) b1 h1 b2 h2 hne)
        rw [(mem_powersetCard.mp he1).2] at hle; omega
      have hun : (SubA2State.L D).biUnion (fun b => b.powersetCard 2) = (univ : Finset V).powersetCard 2 := by
        ext e; simp only [mem_biUnion, mem_powersetCard, subset_univ, true_and]
        constructor
        · rintro ⟨_, _, _, h2⟩; exact h2
        · intro h2; obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp h2
          obtain ⟨b, hbL, hu, hv⟩ := QuadFrame.cover (SubA2State.hL D) u v huv
          exact ⟨b, hbL, insert_subset hu (singleton_subset_iff.mpr hv), card_pair huv⟩
      have hc := congrArg Finset.card hun
      rw [card_biUnion hdisj, card_powersetCard, card_univ, Fintype.card_fin] at hc
      simp only [card_powersetCard] at hc; exact hc
    rw [sum_congr rfl h1, ← mul_sum, h2]; rfl
  have hL_split : 2 * ((SubA2State.L D).filter fun b => b.card = 2).card + 6 * ((SubA2State.L D).filter fun b => 3 ≤ b.card).card +
      6 * ((SubA2State.L D).filter fun b => b.card = 4).card = 132 := by
    have h1 : ∀ b ∈ (SubA2State.L D), b.card * (b.card - 1) =
        (if b.card = 2 then 2 else 0) + (if 3 ≤ b.card then 6 else 0) + (if b.card = 4 then 6 else 0) := fun b hb => by
      have h2 := QuadFrame.minSize (SubA2State.hL D) b hb; have h4 := QuadFrame.maxSize (SubA2State.hL D) b hb
      interval_cases b.card <;> simp
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib] at hsum_L
    have hs : ∀ (q : B → Prop) [DecidablePred q] (k : Nat), (∑ b ∈ (SubA2State.L D), if q b then k else 0) = k * ((SubA2State.L D).filter q).card :=
      fun q _ k => by rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    rw [hs _ 2, hs _ 6, hs _ 6] at hsum_L; exact hsum_L
  have hM_pairs_le : 2 * (Pairs (SubA2State.M D)).card ≤ maxPd := by
    have hsub : Pairs (SubA2State.M D) ⊆ (SubA2State.L D).filter fun b => b.card = 2 := fun b hb =>
      mem_filter.mpr ⟨QuadCore.subset (SubA2State.hM D) (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
    have := card_le_card hsub; omega
  have hsum_pd : ∑ v : V, pd (SubA2State.M D) v = 2 * (Pairs (SubA2State.M D)).card := by
    have h1 := dbl_count_mem (Pairs (SubA2State.M D)) univ id
    have h2 : ∑ v : V, pd (SubA2State.M D) v = ∑ b ∈ Pairs (SubA2State.M D), (b ∩ univ).card := h1
    rw [h2]; have h3 : ∀ b ∈ Pairs (SubA2State.M D), (b ∩ univ).card = 2 := fun b hb => by rw [inter_univ]; exact pair2 hb
    rw [sum_congr rfl h3, sum_const, smul_eq_mul, mul_comm]
  have hsum_td : ∑ v : V, td (SubA2State.M D) v = 3 * (SubA2State.Lm D) + (SubA2State.qM D) := by
    have h1 := (SubA2State.sum_triples_inter D) univ
    have h2 : ∑ T : ↑(Triples (SubA2State.M D)), (T.1 ∩ univ).card = ∑ T : ↑(Triples (SubA2State.M D)), (3 + if T.1.card = 4 then 1 else 0) :=
      sum_congr rfl fun T _ => by
        rw [inter_univ]; have h3 := (mem_filter.mp T.2).2
        have h4 := QuadFrame.maxSize (SubA2State.hL D) T.1 (QuadCore.subset (SubA2State.hM D) (mem_filter.mp T.2).1)
        split_ifs <;> omega
    rw [h2, sum_add_distrib, sum_const, smul_eq_mul, mul_comm, card_univ, Fintype.card_coe] at h1
    have hq : ∑ T : ↑(Triples (SubA2State.M D)), (if T.1.card = 4 then 1 else 0) = (SubA2State.qM D) := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; unfold SubA2State.qM
      exact card_nbij Subtype.val (fun T hT => mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun T hT => ⟨⟨T, (mem_filter.mp hT).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hT).2⟩, rfl⟩)
    rw [hq] at h1; exact h1.symm
  -- Rewrite ∑ pd and ∑ (pd + td) via suba2_sum_V_split!
  have hpd_x : pd (SubA2State.M D) (SubA2State.x D) = 9 := by have := residual_split (SubA2State.hA D) (SubA2State.x D); have := (SubA2State.hrx D); have := (SubA2State.hacx D); omega
  have hY_ac : ∀ y ∈ (Y D), (V2Rec.ac ((v2Of D) y)) = ac (SubA2State.A D) y := fun y hy => by
    have hFsub : (F_cols D) ⊆ used (SubA2State.c D) (SubA2State.A D) y := fun f hf =>
      suba2_full_Y (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hmin D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D) hy (mem_sdiff.mp hf).2
    have huF3 : uFOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y = 3 := by unfold uFOf; rw [inter_eq_right.mpr hFsub, (SubA2State.card_F D)]
    have := uF_add_uO (SubA2State.hA D) (SubA2State.hc D) (F_cols D) y; unfold V2Rec.ac v2Of; dsimp only; omega
  have hY_pd_eq : (∑ y ∈ (Y D), pd (SubA2State.M D) y) + (∑ y ∈ (Y D), (V2Rec.td ((v2Of D) y))) =
      18 + ∑ y ∈ (Y D), ((V2Rec.r ((v2Of D) y)) + (V2Rec.uO ((v2Of D) y))) := by
    have h1 : ∀ y ∈ (Y D), pd (SubA2State.M D) y + (V2Rec.td ((v2Of D) y)) = 3 + ((V2Rec.r ((v2Of D) y)) + (V2Rec.uO ((v2Of D) y))) := fun y hy => by
      have hsp := residual_split (SubA2State.hA D) y
      have hFsub : (F_cols D) ⊆ used (SubA2State.c D) (SubA2State.A D) y := fun f hf =>
        suba2_full_Y (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hmin D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D) hy (mem_sdiff.mp hf).2
      have huF3 : uFOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y = 3 := by unfold uFOf; rw [inter_eq_right.mpr hFsub, (SubA2State.card_F D)]
      have hu := uF_add_uO (SubA2State.hA D) (SubA2State.hc D) (F_cols D) y
      unfold v2Of; dsimp only; omega
    calc (∑ y ∈ (Y D), pd (SubA2State.M D) y) + (∑ y ∈ (Y D), (V2Rec.td ((v2Of D) y)))
        = ∑ y ∈ (Y D), (pd (SubA2State.M D) y + (V2Rec.td ((v2Of D) y))) := (sum_add_distrib).symm
      _ = ∑ y ∈ (Y D), (3 + ((V2Rec.r ((v2Of D) y)) + (V2Rec.uO ((v2Of D) y)))) := sum_congr rfl h1
      _ = 18 + ∑ y ∈ (Y D), ((V2Rec.r ((v2Of D) y)) + (V2Rec.uO ((v2Of D) y))) := by rw [sum_add_distrib, sum_const, (SubA2State.card_Y D)]; rfl
  have hsp_pd := suba2_sum_V_split (SubA2State.F D) (fun v => pd (SubA2State.M D) v)
  have hsp_td := suba2_sum_V_split (SubA2State.F D) (fun v => td (SubA2State.M D) v)
  have hW0_pd : ∑ w ∈ (W012 D), pd (SubA2State.M D) w = ∑ w ∈ (W012 D), ((V0Rec.r ((v0Of D) w)) + (V0Rec.ac ((v0Of D) w))) :=
    sum_congr rfl fun w _ => (residual_split (SubA2State.hA D) w).symm
  have hW3_pd : ∑ w ∈ (W34 D), pd (SubA2State.M D) w = ∑ w ∈ (W34 D), ((V1Rec.r ((v1Of D) w)) + (V1Rec.ac ((v1Of D) w))) :=
    sum_congr rfl fun w _ => (residual_split (SubA2State.hA D) w).symm
  have hM_ru_le : 2 * (Pairs (SubA2State.M D)).card + 3 * (SubA2State.Lm D) + (SubA2State.qM D) ≤ maxRu := by
    dsimp only [maxRu, maxPd, LL, qL] at hM_pairs_le ⊢
    omega
  refine ⟨?_, ?_⟩
  · dsimp only [W012, W34, Y, v0Of, v1Of, v2Of] at hW0_pd hW3_pd hY_pd_eq ⊢
    omega
  · have hW0_ru : ∑ w ∈ (W012 D), ((V0Rec.r ((v0Of D) w)) + (V0Rec.ac ((v0Of D) w)) + (V0Rec.td ((v0Of D) w))) =
        (∑ w ∈ (W012 D), ((V0Rec.r ((v0Of D) w)) + (V0Rec.ac ((v0Of D) w)))) + ∑ w ∈ (W012 D), td (SubA2State.M D) w := sum_add_distrib
    have hW3_ru : ∑ w ∈ (W34 D), ((V1Rec.r ((v1Of D) w)) + (V1Rec.ac ((v1Of D) w)) + (V1Rec.td ((v1Of D) w))) =
        (∑ w ∈ (W34 D), ((V1Rec.r ((v1Of D) w)) + (V1Rec.ac ((v1Of D) w)))) + ∑ w ∈ (W34 D), td (SubA2State.M D) w := sum_add_distrib
    rw [hW0_ru, hW3_ru]
    have htdx := (SubA2State.htdx D)
    dsimp only [W012, W34, Y, v0Of, v1Of, v2Of] at hW0_pd hW3_pd hY_pd_eq ⊢
    omega

/-- `UB_Y35`: `∑_Y (3*r - 5*uO) ≤ ∑_{W012} 6*cap012`. -/
private lemma ub_y35_sound :
    ∑ y ∈ (Y D), 3 * (V2Rec.r ((v2Of D) y)) ≤ (∑ y ∈ (Y D), 5 * (V2Rec.uO ((v2Of D) y))) + ∑ w ∈ (W012 D), 6 * (V0Rec.cap012 ((v0Of D) w)) := by
  -- For each o ∈ O_cols (w_o ∈ W012) and each y ∈ Y: either o ∈ used y (contributes 5 ≤ 5*uO), or o ∉ used y => rdeg y ≤ cap012(w_o)!
  -- Summing over all 3 pairs (w0, i0), (w1, i1), (w2, i2) and all y ∈ Y:
  -- 3 * rdeg y ≤ ∑_{k=0,1,2} (if i_k ∈ used y then 5 else cap012 w_k) ≤ 5 * uO(y) + ∑_{w ∈ W012} cap012(w)!
  have hstep : ∀ (w : V) (iw : I), (({(SubA2State.x D), w} : B), iw) ∈ (SubA2State.A D) → w ∈ (W012 D) →
      ∀ y ∈ (Y D), rdeg (SubA2State.M D) (SubA2State.A D) y ≤ (if iw ∈ used (SubA2State.c D) (SubA2State.A D) y then 5 else 0) + (V0Rec.cap012 ((v0Of D) w)) := fun w iw hpw hw y hy => by
    have hxy := mem_nb.mp hy
    have hxw : (SubA2State.x D) ≠ w := by rcases (show w = (SubA2Frame.w0 (SubA2State.F D)) ∨ w = (SubA2Frame.w1 (SubA2State.F D)) ∨ w = (SubA2Frame.w2 (SubA2State.F D)) by simpa [W012] using hw) with rfl | rfl | rfl; exact (SubA2Frame.hw0x (SubA2State.F D)).symm; exact (SubA2Frame.hw1x (SubA2State.F D)).symm; exact (SubA2Frame.hw2x (SubA2State.F D)).symm
    have hxy_ne : (SubA2State.x D) ≠ y := mem_pair_ne (mem_sdiff.mp hxy).1
    have hwy : w ≠ y := fun h => by
      have hW : w ∈ ({(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D)), (SubA2Frame.w3 (SubA2State.F D)), (SubA2Frame.w4 (SubA2State.F D))} : B) := by simp only [W012, mem_insert, mem_singleton] at hw ⊢; tauto
      exact (mem_sdiff.mp (show _ ∈ (univ : Finset V) \ insert (SubA2State.x D) (nb (remaining (SubA2State.M D) (SubA2State.A D)) (SubA2State.x D)) by rw [(SubA2Frame.hWeq (SubA2State.F D))]; exact hW)).2 (mem_insert_of_mem (h ▸ hy))
    by_cases hiu : iw ∈ used (SubA2State.c D) (SubA2State.A D) y
    · rw [if_pos hiu]
      have hr6 : rdeg (SubA2State.M D) (SubA2State.A D) y ≤ 6 := (SubA2State.hr6 D) (SubA2State.A D) (SubA2State.hA D) (SubA2State.hmin D) y
      have hcap1 : 1 ≤ (V0Rec.cap012 ((v0Of D) w)) := by unfold V0Rec.cap012 v0Of; omega
      omega
    · rw [if_neg hiu, zero_add]
      exact suba2_y_swap_rdeg (SubA2State.hA D) (SubA2State.hmin D) ((SubA2State.hr6 D) (SubA2State.A D) (SubA2State.hA D) (SubA2State.hmin D)) hxw hxy_ne hwy hpw hxy hiu
  have hper_y : ∀ y ∈ (Y D), 3 * (V2Rec.r ((v2Of D) y)) ≤ 5 * (V2Rec.uO ((v2Of D) y)) + ∑ w ∈ (W012 D), (V0Rec.cap012 ((v0Of D) w)) := fun y hy => by
    have h0 := hstep (SubA2Frame.w0 (SubA2State.F D)) (SubA2Frame.i0 (SubA2State.F D)) (SubA2Frame.hp0 (SubA2State.F D)) (by simp [W012]) y hy
    have h1 := hstep (SubA2Frame.w1 (SubA2State.F D)) (SubA2Frame.i1 (SubA2State.F D)) (SubA2Frame.hp1 (SubA2State.F D)) (by simp [W012]) y hy
    have h2 := hstep (SubA2Frame.w2 (SubA2State.F D)) (SubA2Frame.i2 (SubA2State.F D)) (SubA2Frame.hp2 (SubA2State.F D)) (by simp [W012]) y hy
    have hWsum : ∑ w ∈ (W012 D), (V0Rec.cap012 ((v0Of D) w)) =
        (V0Rec.cap012 ((v0Of D) (SubA2Frame.w0 (SubA2State.F D)))) + (V0Rec.cap012 ((v0Of D) (SubA2Frame.w1 (SubA2State.F D)))) + (V0Rec.cap012 ((v0Of D) (SubA2Frame.w2 (SubA2State.F D)))) := by
      unfold W012; rw [sum_insert (by simp [(SubA2Frame.hw01 (SubA2State.F D)), (SubA2Frame.hw02 (SubA2State.F D))]), sum_pair (SubA2Frame.hw12 (SubA2State.F D))]; ring
    have huO_ge : (if (SubA2Frame.i0 (SubA2State.F D)) ∈ used (SubA2State.c D) (SubA2State.A D) y then 1 else 0) + (if (SubA2Frame.i1 (SubA2State.F D)) ∈ used (SubA2State.c D) (SubA2State.A D) y then 1 else 0) +
        (if (SubA2Frame.i2 (SubA2State.F D)) ∈ used (SubA2State.c D) (SubA2State.A D) y then 1 else 0) ≤ (V2Rec.uO ((v2Of D) y)) := by
      have hsub : (O_cols D).filter (fun o => o ∈ used (SubA2State.c D) (SubA2State.A D) y) ⊆ used (SubA2State.c D) (SubA2State.A D) y \ (F_cols D) := fun o ho =>
        mem_sdiff.mpr ⟨(mem_filter.mp ho).2, fun hF => (mem_sdiff.mp hF).2 (by
          rcases (by simpa [O_cols] using (mem_filter.mp ho).1 : o = (SubA2Frame.i0 (SubA2State.F D)) ∨ o = (SubA2Frame.i1 (SubA2State.F D)) ∨ o = (SubA2Frame.i2 (SubA2State.F D))) with rfl | rfl | rfl <;> simp)⟩
      have hle := card_le_card hsub
      rw [card_filter] at hle
      unfold O_cols at hle; rw [sum_insert (by simp [(SubA2Frame.hi01 (SubA2State.F D)), (SubA2Frame.hi02 (SubA2State.F D))]), sum_pair (SubA2Frame.hi12 (SubA2State.F D))] at hle
      change _ ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y at hle
      change _ ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y; omega
    rw [hWsum]; change 3 * rdeg (SubA2State.M D) (SubA2State.A D) y ≤ _; split_ifs at h0 h1 h2 huO_ge <;> omega
  calc ∑ y ∈ (Y D), 3 * (V2Rec.r ((v2Of D) y))
      ≤ ∑ y ∈ (Y D), (5 * (V2Rec.uO ((v2Of D) y)) + ∑ w ∈ (W012 D), (V0Rec.cap012 ((v0Of D) w))) := sum_le_sum hper_y
    _ = (∑ y ∈ (Y D), 5 * (V2Rec.uO ((v2Of D) y))) + 6 * ∑ w ∈ (W012 D), (V0Rec.cap012 ((v0Of D) w)) := by
        rw [sum_add_distrib, sum_const, (SubA2State.card_Y D)]; rfl
    _ = (∑ y ∈ (Y D), 5 * (V2Rec.uO ((v2Of D) y))) + ∑ w ∈ (W012 D), 6 * (V0Rec.cap012 ((v0Of D) w)) := by rw [mul_sum]

/-- `UB_W34_TD`, `UB_W34_UF`, `UB_W34_PD`. -/
private lemma ub_w34_basic_sound :
    8 ≤ (∑ w ∈ (W34 D), (V1Rec.td ((v1Of D) w))) ∧
    3 ≤ (∑ w ∈ (W34 D), (V1Rec.uF ((v1Of D) w))) ∧
    (∑ w ∈ (W34 D), ((V1Rec.r ((v1Of D) w)) + (V1Rec.ac ((v1Of D) w)))) ≤ 6 := by
  have hcsz := suba2_c01_csz (SubA2State.hM D) (SubA2State.hno6 D) (SubA2State.hc D) (SubA2State.hbal D) (SubA2Frame.hTx_eq (SubA2State.F D)) (SubA2Frame.hTxc (SubA2State.F D)) (SubA2State.hcsz1 D) (SubA2Frame.hx_not (SubA2State.F D))
  have htd : ∑ w ∈ (W34 D), (V1Rec.td ((v1Of D) w)) = td (SubA2State.M D) (SubA2Frame.w3 (SubA2State.F D)) + td (SubA2State.M D) (SubA2Frame.w4 (SubA2State.F D)) := by
    unfold W34; rw [sum_pair (SubA2Frame.hw34 (SubA2State.F D))]; rfl
  have hpd : ∑ w ∈ (W34 D), ((V1Rec.r ((v1Of D) w)) + (V1Rec.ac ((v1Of D) w))) = pd (SubA2State.M D) (SubA2Frame.w3 (SubA2State.F D)) + pd (SubA2State.M D) (SubA2Frame.w4 (SubA2State.F D)) := by
    unfold W34; rw [sum_pair (SubA2Frame.hw34 (SubA2State.F D)), ← residual_split (SubA2State.hA D) (SubA2Frame.w3 (SubA2State.F D)), ← residual_split (SubA2State.hA D) (SubA2Frame.w4 (SubA2State.F D))]; rfl
  have huf : 3 ≤ ∑ w ∈ (W34 D), (V1Rec.uF ((v1Of D) w)) := by
    rw [← (SubA2State.eq_uf34_sound D)]
    have hge1 : ∀ f ∈ (F_cols D), 1 ≤ (V3Rec.b ((v3Of D) f)) := fun f hf => by
      have hs := ((SubA2State.v3Of_spec D) hf).2
      have hhit := suba2_c01_hit_W34 (SubA2State.hM D) (SubA2State.hno6 D) (SubA2State.hc D) (SubA2State.F D) (SubA2State.hcsz1 D) (j := f) (fun h => (mem_sdiff.mp hf).2 (by simp [h]))
      have hcov := suba2_color_used_card (SubA2State.hc D) (SubA2State.hA D) f (W34 D)
      dsimp only [W34] at hcov; rw [hs.1]; omega
    calc 3 = ∑ _f ∈ (F_cols D), 1 := by rw [sum_const, (SubA2State.card_F D)]; rfl
      _ ≤ ∑ f ∈ (F_cols D), (V3Rec.b ((v3Of D) f)) := sum_le_sum hge1
  exact ⟨by omega, huf, by omega⟩

end SubA2State

end SubA2Setup

/- === SubA2SoundUb2 === -/

/- Soundness of block, cross-edge, and W012/W34 base UBs for SubA2 c0=1:
    FO1/3/4/5, TDF1..4, TDO1..3, CWF1..2, CWO2..3, TDF_CAP/Q, TDO_Q, W34_TDO,
    CWF_CAP, TDFNC_CAP, CR_LO, E012_NHW1, RW34_1..5, RW012_1..5, WHI_Y1/2,
    LP6, FP012, E012_POS, NHW1_CR, CR1..5, E012_2, F_LO_CR. -/



namespace SubA2Setup

open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 SubA2Farkas

namespace SubA2State

variable (D : SubA2State)

/- ### 1. Disjointness & incidence helpers -/

private lemma disj_W012_W34 : Disjoint (W012 D) (W34 D) := by
  rw [disjoint_left]; intro v h1 h2; simp only [W012, W34, mem_insert, mem_singleton] at h1 h2
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h
  · exact (SubA2Frame.hw03 (SubA2State.F D)) h
  · exact (SubA2Frame.hw04 (SubA2State.F D)) h
  · exact (SubA2Frame.hw13 (SubA2State.F D)) h
  · exact (SubA2Frame.hw14 (SubA2State.F D)) h
  · exact (SubA2Frame.hw23 (SubA2State.F D)) h
  · exact (SubA2Frame.hw24 (SubA2State.F D)) h

private lemma disj_W012_Y : Disjoint (W012 D) (Y D) := by
  rw [disjoint_left]; intro v h1 h2
  have hW : v ∈ ({(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D)), (SubA2Frame.w3 (SubA2State.F D)), (SubA2Frame.w4 (SubA2State.F D))} : B) := by
    simp only [W012, mem_insert, mem_singleton] at h1 ⊢; tauto
  exact (mem_sdiff.mp (show _ ∈ (univ : Finset V) \ insert (SubA2State.x D) (nb (remaining (SubA2State.M D) (SubA2State.A D)) (SubA2State.x D)) by rw [(SubA2Frame.hWeq (SubA2State.F D))]; exact hW)).2 (mem_insert_of_mem h2)

private lemma disj_W34_Y : Disjoint (W34 D) (Y D) := by
  rw [disjoint_left]; intro v h1 h2
  have hW : v ∈ ({(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D)), (SubA2Frame.w3 (SubA2State.F D)), (SubA2Frame.w4 (SubA2State.F D))} : B) := by
    simp only [W34, mem_insert, mem_singleton] at h1 ⊢; tauto
  exact (mem_sdiff.mp (show _ ∈ (univ : Finset V) \ insert (SubA2State.x D) (nb (remaining (SubA2State.M D) (SubA2State.A D)) (SubA2State.x D)) by rw [(SubA2Frame.hWeq (SubA2State.F D))]; exact hW)).2 (mem_insert_of_mem h2)

private lemma x_not_W012 : (SubA2State.x D) ∉ (W012 D) := by simp [W012, (SubA2Frame.hw0x (SubA2State.F D)).symm, (SubA2Frame.hw1x (SubA2State.F D)).symm, (SubA2Frame.hw2x (SubA2State.F D)).symm]
private lemma x_not_W34 : (SubA2State.x D) ∉ (W34 D) := by simp [W34, (SubA2Frame.hw3x (SubA2State.F D)).symm, (SubA2Frame.hw4x (SubA2State.F D)).symm]
private lemma x_not_Y : (SubA2State.x D) ∉ (Y D) := fun hx => mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
private lemma c0_not_F : (SubA2State.c0 D) ∉ (F_cols D) := by simp [F_cols, SubA2State.c0]
private lemma c0_not_O : (SubA2State.c0 D) ∉ (O_cols D) := by simp [O_cols, SubA2State.c0, (SubA2Frame.hi03 (SubA2State.F D)).symm, (SubA2Frame.hi13 (SubA2State.F D)).symm, (SubA2Frame.hi23 (SubA2State.F D)).symm]

private lemma cblk_disj {T1 T2 : ↑(Triples (SubA2State.M D))} (hne : T1 ≠ T2) (heq : (SubA2State.c D) T1 = (SubA2State.c D) T2) : Disjoint T1.1 T2.1 := by
  rw [disjoint_left]; intro v h1 h2; exact (SubA2State.hc D) T1 T2 hne ⟨v, mem_inter.mpr ⟨h1, h2⟩⟩ heq

private lemma triple_x_not_of_ne_c0 {T : ↑(Triples (SubA2State.M D))} (h : (SubA2State.c D) T ≠ (SubA2State.c0 D)) : (SubA2State.x D) ∉ T.1 :=
  (SubA2Frame.hx_not (SubA2State.F D)) ((SubA2State.c D) T) h T (mem_filter.mpr ⟨mem_univ _, rfl⟩)

private lemma triple_le1_W34 {T : ↑(Triples (SubA2State.M D))} (h : (SubA2State.c D) T ≠ (SubA2State.c0 D)) : (T.1 ∩ (W34 D)).card ≤ 1 :=
  suba2_block_le1_W34 (SubA2State.hL D) (SubA2State.hM D) (SubA2State.F D) (mem_filter.mp T.2).1 ((SubA2State.triple_x_not_of_ne_c0 D) h)

private lemma card_W_split (b : B) :
    (b ∩ ({(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D)), (SubA2Frame.w3 (SubA2State.F D)), (SubA2Frame.w4 (SubA2State.F D))} : B)).card = (b ∩ (W012 D)).card + (b ∩ (W34 D)).card := by
  rw [← card_union_of_disjoint ((SubA2State.disj_W012_W34 D).mono inter_subset_right inter_subset_right)]
  congr 1; ext v; simp only [mem_union, mem_inter, W012, W34, mem_insert, mem_singleton]; tauto

private lemma W012_hi_sub : (W012_hi D) ⊆ (W012 D) := filter_subset _ _
private def W012_lo : B := (W012 D).filter fun w => !(V0Rec.isHi ((v0Of D) w))

private lemma W012_split {β : Type*} [AddCommMonoid β] (f : V → β) :
    ∑ w ∈ (W012 D), f w = (∑ w ∈ (W012_hi D), f w) + ∑ w ∈ (W012_lo D), f w := by
  have hdisj : Disjoint (W012_hi D) (W012_lo D) := by
    rw [disjoint_left]; intro w h1 h2
    have a := (mem_filter.mp h1).2; have b := (mem_filter.mp h2).2; simp [a] at b
  rw [← sum_union hdisj]; congr 1; ext w; simp only [mem_union, W012_hi, W012_lo, mem_filter]; cases (V0Rec.isHi ((v0Of D) w)) <;> simp

private lemma card_W012_lo : (W012_lo D).card = 3 - (SubA2State.nhw D) := by
  have h := (SubA2State.W012_split D) (fun _ => (1 : Nat))
  simp only [sum_const, smul_eq_mul, mul_one, (SubA2State.card_W012 D)] at h
  change 3 = (SubA2State.nhw D) + (W012_lo D).card at h; omega

private lemma pc_card_eq_ac (v : V) : (pc (SubA2State.A D) v).card = ac (SubA2State.A D) v := by
  unfold ac
  symm
  refine card_nbij Prod.snd (fun p hp => ?_) (fun p1 h1 p2 h2 heq => ?_) (fun j hj => ?_)
  · exact mem_pc.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2, rfl⟩
  · by_contra hne
    exact disjoint_left.mp (((SubA2State.hA D).2 p1 (mem_filter.mp h1).1 p2 (mem_filter.mp h2).1 hne).2 heq)
      (mem_filter.mp h1).2 (mem_filter.mp h2).2
  · obtain ⟨p, hpA, hvp, rfl⟩ := mem_pc.mp hj
    exact ⟨p, mem_filter.mpr ⟨hpA, hvp⟩, rfl⟩

/-- Generic double-count: `∑ j ∈ C, ∑ T ∈ cblk c j, (T ∩ U).card = ∑ v ∈ U, ((ti v).filter (c · ∈ C)).card`. -/
private lemma sum_cblk_inter_eq_sum_ti (C : Finset I) (U : B) :
    (∑ j ∈ C, ∑ T ∈ cblk (SubA2State.c D) j, (T.1 ∩ U).card) =
    ∑ v ∈ U, ((ti (M := (SubA2State.M D)) v).filter fun T => (SubA2State.c D) T ∈ C).card := by
  have hL : (∑ j ∈ C, ∑ T ∈ cblk (SubA2State.c D) j, (T.1 ∩ U).card) =
      ∑ T ∈ (univ : Finset ↑(Triples (SubA2State.M D))).filter (fun T => (SubA2State.c D) T ∈ C), (T.1 ∩ U).card := by
    have hdisj : Set.PairwiseDisjoint (C : Set I) (fun j => cblk (SubA2State.c D) j) := fun j1 _ j2 _ hne => by
      change Disjoint _ _; rw [disjoint_left]; intro T h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← sum_biUnion hdisj]; congr 1; ext T; simp [cblk]
  rw [hL]
  have h1 : ∀ T : ↑(Triples (SubA2State.M D)), (T.1 ∩ U).card = ∑ v ∈ U, if v ∈ T.1 then 1 else 0 := fun T => by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp [mem_inter]; tauto
  rw [sum_congr rfl fun T _ => h1 T, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  congr 1; ext T; simp [mem_filter, ti, and_comm]

private lemma ti_filter_le_tc_inter (C : Finset I) (v : V) :
    ((ti (M := (SubA2State.M D)) v).filter fun T => (SubA2State.c D) T ∈ C).card ≤ (tc (SubA2State.c D) v ∩ C).card := by
  refine card_le_card_of_injOn (SubA2State.c D) (fun T hT => ?_) (fun T1 h1 T2 h2 heq => ?_)
  · exact mem_inter.mpr ⟨mem_tc.mpr ⟨T, (mem_filter.mp (mem_filter.mp hT).1).2, rfl⟩, (mem_filter.mp hT).2⟩
  · by_contra hne
    exact disjoint_left.mp ((SubA2State.cblk_disj D) hne heq) (mem_filter.mp (mem_filter.mp h1).1).2 (mem_filter.mp (mem_filter.mp h2).1).2

private lemma w012_tc_O_le (w : V) (hw : w ∈ (W012 D)) :
    (tc (SubA2State.c D) w ∩ (O_cols D)).card ≤ (V0Rec.uO ((v0Of D) w)) - 1 - (V0Rec.uc0 ((v0Of D) w)) := by
  have hxw : ∃ o ∈ (O_cols D), (({(SubA2State.x D), w} : B), o) ∈ (SubA2State.A D) := by
    simp only [W012, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨(SubA2Frame.i0 (SubA2State.F D)), by simp [O_cols], (SubA2Frame.hp0 (SubA2State.F D))⟩
    · exact ⟨(SubA2Frame.i1 (SubA2State.F D)), by simp [O_cols], (SubA2Frame.hp1 (SubA2State.F D))⟩
    · exact ⟨(SubA2Frame.i2 (SubA2State.F D)), by simp [O_cols], (SubA2Frame.hp2 (SubA2State.F D))⟩
  obtain ⟨ow, howO, hpow⟩ := hxw
  have how_not_tc : ow ∉ tc (SubA2State.c D) w := fun htc => by
    obtain ⟨T, hwT, hTc⟩ := mem_tc.mp htc
    exact disjoint_left.mp (((SubA2State.hA D).1 _ hpow).2 T hTc) hwT (by simp)
  have how_used : ow ∈ used (SubA2State.c D) (SubA2State.A D) w := mem_union_right _ (mem_pc.mpr ⟨_, hpow, by simp, rfl⟩)
  have hsub : tc (SubA2State.c D) w ∩ (O_cols D) ⊆ (used (SubA2State.c D) (SubA2State.A D) w \ (F_cols D)) \ (if (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w then {ow, (SubA2State.c0 D)} else {ow}) := by
    intro j hj; obtain ⟨htc, hjO⟩ := mem_inter.mp hj
    have hjnotF : j ∉ (F_cols D) := fun hF => (mem_sdiff.mp hF).2 (by simp only [O_cols, mem_insert, mem_singleton] at hjO ⊢; tauto)
    have hne_ow : j ≠ ow := fun h => how_not_tc (h ▸ htc)
    have hne_c0 : j ≠ (SubA2State.c0 D) := fun h => (SubA2State.c0_not_O D) (h ▸ hjO)
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ htc, hjnotF⟩, ?_⟩
    split_ifs <;> simp [hne_ow, hne_c0]
  have hle := card_le_card hsub
  have huO_eq : (V0Rec.uO ((v0Of D) w)) = (used (SubA2State.c D) (SubA2State.A D) w \ (F_cols D)).card := by
    have hFsub : (F_cols D) ⊆ used (SubA2State.c D) (SubA2State.A D) w := fun f hf =>
      suba2_full_W012 (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hmin D) (SubA2State.hb0 D) (SubA2State.hrx D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D) hw (mem_sdiff.mp hf).2
    have huF3 : uFOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w = 3 := by unfold uFOf; rw [inter_eq_right.mpr hFsub, (SubA2State.card_F D)]
    have hadd := uF_add_uO (SubA2State.hA D) (SubA2State.hc D) (F_cols D) w
    unfold V0Rec.uO v0Of; dsimp only; unfold uOOf at hadd; omega
  have how_in : ow ∈ used (SubA2State.c D) (SubA2State.A D) w \ (F_cols D) :=
    mem_sdiff.mpr ⟨how_used, fun hF => (mem_sdiff.mp hF).2 (by simp only [O_cols, mem_insert, mem_singleton] at howO ⊢; tauto)⟩
  have how_ne_c0 : ow ≠ (SubA2State.c0 D) := fun h => (SubA2State.c0_not_O D) (h ▸ howO)
  by_cases hc0 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w
  · rw [if_pos hc0] at hle
    have hsub2 : ({ow, (SubA2State.c0 D)} : Finset I) ⊆ used (SubA2State.c D) (SubA2State.A D) w \ (F_cols D) := by
      intro j hj; rcases (show j = ow ∨ j = (SubA2State.c0 D) by simpa using hj) with rfl | rfl
      · exact how_in
      · exact mem_sdiff.mpr ⟨hc0, (SubA2State.c0_not_F D)⟩
    rw [card_sdiff_of_subset hsub2, card_pair how_ne_c0] at hle
    have huc : (V0Rec.uc0 ((v0Of D) w)) = 1 := by simp [v0Of, hc0]
    omega
  · rw [if_neg hc0] at hle
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr how_in), card_singleton] at hle
    have huc : (V0Rec.uc0 ((v0Of D) w)) = 0 := by simp [v0Of, hc0]
    omega

/-- For `f ∈ F_cols`, `v3Of f` has `w012t = ∑ T ∈ cblk f, (T ∩ W012).card` and `cwCrt = ∑ T ∈ cblk f, (T ∩ W012).card * (T ∩ W34).card`. -/
private lemma v3_w012t_eq {f : I} (hf : f ∈ (F_cols D)) :
    (V3Rec.w012t ((v3Of D) f)) = ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012 D)).card := by
  have hs := ((SubA2State.v3Of_spec D) hf).2; unfold V3Rec.w012t
  rw [hs.2.2.2.1, hs.2.2.2.2.1]; dsimp only [W012, W34]; omega

private lemma v4_w012t_eq {o : I} (ho : o ∈ (O_cols D)) :
    (V4Rec.w012t ((v4Of D) o)) = ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012 D)).card := by
  have hs := ((SubA2State.v4Of_spec D) ho).2; unfold V4Rec.w012t
  rw [hs.2.2.1, hs.2.2.2.2.2.2.2.2.2.1]; dsimp only [W012, W34]; omega

/-- For `f ∈ F_cols`, vertices in `W012_hi` hit by `cblk f` are disjoint from vertices hit by `f`-pairs to `Y`. -/
private lemma f_cblk_hi_le_nhw_sub_py1 {f : I} (hf : f ∈ (F_cols D)) (U : B) (hU : U ⊆ (W012_hi D))
    (P : ↑(Triples (SubA2State.M D)) → Prop) [DecidablePred P] :
    (∑ T ∈ (cblk (SubA2State.c D) f).filter P, (T.1 ∩ U).card) ≤ (SubA2State.nhw D) - (V3Rec.py1 ((v3Of D) f)) := by
  let S_blk := U.filter fun w => ∃ T ∈ (cblk (SubA2State.c D) f).filter P, w ∈ T.1
  let S_py := (W012_hi D).filter fun w => ∃ p ∈ (SubA2State.A D), p.2 = f ∧ w ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1
  have hdisj : Disjoint S_blk S_py := by
    rw [disjoint_left]; intro w h1 h2
    obtain ⟨T, hT, hwT⟩ := (mem_filter.mp h1).2
    obtain ⟨p, hpA, hpf, hwp, _⟩ := (mem_filter.mp h2).2
    exact disjoint_left.mp (((SubA2State.hA D).1 p hpA).2 T ((mem_filter.mp (mem_filter.mp hT).1).2.trans hpf.symm)) hwT hwp
  have hsub : S_blk ∪ S_py ⊆ (W012_hi D) := union_subset ((filter_subset _ _).trans hU) (filter_subset _ _)
  have hcard_le := card_le_card hsub
  rw [card_union_of_disjoint hdisj] at hcard_le
  -- Bound ∑ T, (T ∩ U).card ≤ S_blk.card (since cblk f are pairwise disjoint!)
  have hsum_blk : (∑ T ∈ (cblk (SubA2State.c D) f).filter P, (T.1 ∩ U).card) ≤ S_blk.card := by
    have hpd : Set.PairwiseDisjoint (((cblk (SubA2State.c D) f).filter P : Finset ↑(Triples (SubA2State.M D))) : Set ↑(Triples (SubA2State.M D))) (fun T => T.1 ∩ U) := by
      intro T1 h1 T2 h2 hne
      exact ((SubA2State.cblk_disj D) hne ((mem_filter.mp (mem_filter.mp h1).1).2.trans (mem_filter.mp (mem_filter.mp h2).1).2.symm)).mono
        inter_subset_left inter_subset_left
    rw [← card_biUnion hpd]
    refine card_le_card fun w hw => ?_
    obtain ⟨T, hT, hwTU⟩ := mem_biUnion.mp hw
    exact mem_filter.mpr ⟨(mem_inter.mp hwTU).2, T, hT, (mem_inter.mp hwTU).1⟩
  -- Show (v3Of f).py1 ≤ S_py.card!
  have hpy_le : (V3Rec.py1 ((v3Of D) f)) ≤ S_py.card := by
    have hs := ((SubA2State.v3Of_spec D) hf).2
    have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
    have hPs : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter fun p => p.2 = f := by
      ext p; simp only [ApNoX, mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, h1, hx, h2⟩))⟩⟩
    have hpy1_eq : (V3Rec.py1 ((v3Of D) f)) = (((SubA2State.A D).filter fun p => p.2 = f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card := by
      rw [← hPs]; exact hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hpy1_eq]
    refine card_le_card_of_injOn (fun p => if h : (p.1 ∩ (W012 D)).Nonempty then Classical.choose h else (SubA2State.x D)) ?_ ?_
    · intro p hp
      obtain ⟨hp1, hw1, hy1⟩ := mem_filter.mp hp
      obtain ⟨hpA, hpf⟩ := mem_filter.mp hp1
      have hne : (p.1 ∩ (W012 D)).Nonempty := card_pos.mp (by omega)
      dsimp only; rw [dif_pos hne]
      have hw := Classical.choose_spec hne
      have hwW : Classical.choose hne ∈ (W012 D) := (mem_inter.mp hw).2
      have hwp : Classical.choose hne ∈ p.1 := (mem_inter.mp hw).1
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (p.1 ∩ (Y D)).card by omega)
      have hwy_ne : Classical.choose hne ≠ y := fun heq => disjoint_left.mp (SubA2State.disj_W012_Y D) hwW (heq ▸ (mem_inter.mp hy).2)
      have hpeq : p.1 = {Classical.choose hne, y} := by
        have hsubp : ({Classical.choose hne, y} : B) ⊆ p.1 := by
          intro v hv; rcases (show v = Classical.choose hne ∨ v = y by simpa using hv) with rfl | rfl; exact hwp; exact (mem_inter.mp hy).1
        exact (eq_of_subset_of_card_le hsubp (by rw [card_pair hwy_ne, pair2 ((SubA2State.hA D).1 p hpA).1])).symm
      have hpA' : (({Classical.choose hne, y} : B), f) ∈ (SubA2State.A D) := by rwa [← hpeq, ← hpf]
      have hwy_props := (SubA2State.wy_f_pair_props D) hwW (mem_inter.mp hy).2 hf hpA'
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hwW, hwy_props.1⟩, p, hpA, hpf, hwp, hy1⟩
    · intro p1 h1 p2 h2 heq
      have hne1 : (p1.1 ∩ (W012 D)).Nonempty := card_pos.mp (by have := (mem_filter.mp h1).2.1; omega)
      have hne2 : (p2.1 ∩ (W012 D)).Nonempty := card_pos.mp (by have := (mem_filter.mp h2).2.1; omega)
      dsimp only at heq; rw [dif_pos hne1, dif_pos hne2] at heq
      by_contra hpne
      have hp1A := (mem_filter.mp (mem_filter.mp h1).1).1; have hp1f := (mem_filter.mp (mem_filter.mp h1).1).2
      have hp2A := (mem_filter.mp (mem_filter.mp h2).1).1; have hp2f := (mem_filter.mp (mem_filter.mp h2).1).2
      exact disjoint_left.mp (((SubA2State.hA D).2 p1 hp1A p2 hp2A hpne).2 (hp1f.trans hp2f.symm))
        (mem_inter.mp (Classical.choose_spec hne1)).1 (heq ▸ (mem_inter.mp (Classical.choose_spec hne2)).1)
  change S_blk.card + S_py.card ≤ (SubA2State.nhw D) at hcard_le; omega

/- ### 2. FO1, FO3, FO4, FO5 -/

private lemma ub_fo_sound :
    (∑ o ∈ (O_cols D), (V4Rec.w34t ((v4Of D) o)) ≤ ∑ w ∈ (W34 D), min ((V1Rec.td ((v1Of D) w)) - 1) ((V1Rec.uO ((v1Of D) w)) - 1)) ∧
    (∑ o ∈ (O_cols D), (V4Rec.yT ((v4Of D) o)) ≤ ∑ y ∈ (Y D), min (V2Rec.td ((v2Of D) y)) ((V2Rec.uO ((v2Of D) y)) - (V2Rec.uc0 ((v2Of D) y)))) ∧
    (∑ f ∈ (F_cols D), (V3Rec.yT ((v3Of D) f)) ≤ ∑ y ∈ (Y D), min 3 (V2Rec.td ((v2Of D) y))) ∧
    (∑ o ∈ (O_cols D), (V4Rec.yA ((v4Of D) o)) ≤ ∑ y ∈ (Y D), min ((V2Rec.ac ((v2Of D) y)) - (V2Rec.uc0 ((v2Of D) y))) ((V2Rec.uO ((v2Of D) y)) - (V2Rec.uc0 ((v2Of D) y)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsum : ∑ o ∈ (O_cols D), (V4Rec.w34t ((v4Of D) o)) = ∑ w ∈ (W34 D), ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (O_cols D)).card := by
      rw [← (SubA2State.sum_cblk_inter_eq_sum_ti D) (O_cols D) (W34 D)]
      exact sum_congr rfl fun o ho => ((SubA2State.v4Of_spec D) ho).2.2.2.2.2.2.2.2.2.2.1
    rw [hsum]; refine sum_le_sum fun w hw => le_min ?_ ?_
    · have hTx : (SubA2Frame.Tx (SubA2State.F D)) ∈ ti (M := (SubA2State.M D)) w := mem_filter.mpr ⟨mem_univ _, by
        rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; simp only [W34, mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> simp⟩
      have hle := card_le_card (show (ti (M := (SubA2State.M D)) w).filter (fun T => (SubA2State.c D) T ∈ (O_cols D)) ⊆ (ti (M := (SubA2State.M D)) w).erase (SubA2Frame.Tx (SubA2State.F D)) from
        fun T hT => mem_erase.mpr ⟨fun h => (SubA2State.c0_not_O D) (by have h2 := (mem_filter.mp hT).2; rwa [h, (SubA2Frame.hTxc (SubA2State.F D))] at h2), (mem_filter.mp hT).1⟩)
      rw [card_erase_of_mem hTx, ti_card] at hle; exact hle
    · have hle1 := (SubA2State.ti_filter_le_tc_inter D) (O_cols D) w
      have hc0w : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w \ (F_cols D) := mem_sdiff.mpr ⟨mem_union_left _ (mem_tc.mpr ⟨(SubA2Frame.Tx (SubA2State.F D)), by
        rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; simp only [W34, mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> simp, (SubA2Frame.hTxc (SubA2State.F D))⟩), (SubA2State.c0_not_F D)⟩
      have hle2 := card_le_card (show tc (SubA2State.c D) w ∩ (O_cols D) ⊆ (used (SubA2State.c D) (SubA2State.A D) w \ (F_cols D)).erase (SubA2State.c0 D) from fun j hj => by
        obtain ⟨h1, h2⟩ := mem_inter.mp hj
        exact mem_erase.mpr ⟨fun h => (SubA2State.c0_not_O D) (h ▸ h2), mem_sdiff.mpr ⟨mem_union_left _ h1, fun hF => (mem_sdiff.mp hF).2 (by simp only [O_cols, mem_insert, mem_singleton] at h2 ⊢; tauto)⟩⟩)
      rw [card_erase_of_mem hc0w] at hle2
      have huO : (V1Rec.uO ((v1Of D) w)) = (used (SubA2State.c D) (SubA2State.A D) w \ (F_cols D)).card := by
        have := uF_add_uO (SubA2State.hA D) (SubA2State.hc D) (F_cols D) w; unfold V1Rec.uO v1Of; dsimp only; unfold uOOf at this; omega
      omega
  · have hsum : ∑ o ∈ (O_cols D), (V4Rec.yT ((v4Of D) o)) = ∑ y ∈ (Y D), ((ti (M := (SubA2State.M D)) y).filter fun T => (SubA2State.c D) T ∈ (O_cols D)).card := by
      rw [← (SubA2State.sum_cblk_inter_eq_sum_ti D) (O_cols D) (Y D)]
      refine sum_congr rfl fun o ho => ?_
      have hs := ((SubA2State.v4Of_spec D) ho).2
      have h1 : ∀ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (Y D)).card + ((T.1 ∩ (W012 D)).card + (T.1 ∩ (W34 D)).card) = 3 + if T.1.card = 4 then 1 else 0 := fun T hT => by
        have hxT : (SubA2State.x D) ∉ T.1 := (SubA2State.triple_x_not_of_ne_c0 D) (fun h => (SubA2State.c0_not_O D) (by rwa [← (mem_filter.mp hT).2, h] at ho))
        have hsp := suba2_block_card_split (SubA2State.F D) hxT
        have h3 := (mem_filter.mp T.2).2; have h4 := QuadFrame.maxSize (SubA2State.hL D) T.1 (QuadCore.subset (SubA2State.hM D) (mem_filter.mp T.2).1)
        dsimp only [W012, W34, Y] at *; split_ifs <;> omega
      have htot := sum_congr rfl h1
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm] at htot
      have hq : ∑ T ∈ cblk (SubA2State.c D) o, (if T.1.card = 4 then 1 else 0) = (V4Rec.q ((v4Of D) o)) := by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; exact hs.2.1.symm
      have hwT : (∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012 D)).card) + (∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W34 D)).card) = (V4Rec.wT ((v4Of D) o)) :=
        hs.2.2.1.symm
      rw [hq, show (cblk (SubA2State.c D) o).card = (V4Rec.k ((v4Of D) o)) from hs.1.symm, hwT] at htot; unfold V4Rec.yT; omega
    rw [hsum]; refine sum_le_sum fun y _ => le_min ((card_filter_le _ _).trans (Nat.le_of_eq (ti_card _))) ?_
    have hle1 := (SubA2State.ti_filter_le_tc_inter D) (O_cols D) y
    have hle2 := card_le_card (show tc (SubA2State.c D) y ∩ (O_cols D) ⊆ (used (SubA2State.c D) (SubA2State.A D) y \ (F_cols D)) \ (if (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y then {(SubA2State.c0 D)} else ∅) from fun j hj => by
      obtain ⟨h1, h2⟩ := mem_inter.mp hj
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ h1, fun hF => (mem_sdiff.mp hF).2 (by simp only [O_cols, mem_insert, mem_singleton] at h2 ⊢; tauto)⟩, ?_⟩
      split_ifs; simp only [mem_singleton]; exact fun h => (SubA2State.c0_not_O D) (h ▸ h2); exact notMem_empty _)
    by_cases hc0 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y
    · rw [if_pos hc0, card_sdiff_of_subset (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hc0, (SubA2State.c0_not_F D)⟩)), card_singleton] at hle2
      have : (V2Rec.uc0 ((v2Of D) y)) = 1 := by simp [v2Of, hc0]
      change _ ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y - _; unfold uOOf; omega
    · rw [if_neg hc0, sdiff_empty] at hle2
      have : (V2Rec.uc0 ((v2Of D) y)) = 0 := by simp [v2Of, hc0]
      change _ ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y - _; unfold uOOf; omega
  · have hsum : ∑ f ∈ (F_cols D), (V3Rec.yT ((v3Of D) f)) = ∑ y ∈ (Y D), ((ti (M := (SubA2State.M D)) y).filter fun T => (SubA2State.c D) T ∈ (F_cols D)).card := by
      rw [← (SubA2State.sum_cblk_inter_eq_sum_ti D) (F_cols D) (Y D)]
      refine sum_congr rfl fun f hf => ?_
      have hs := ((SubA2State.v3Of_spec D) hf).2
      have h1 : ∀ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (Y D)).card + ((T.1 ∩ (W012 D)).card + (T.1 ∩ (W34 D)).card) = 3 + if T.1.card = 4 then 1 else 0 := fun T hT => by
        have hxT : (SubA2State.x D) ∉ T.1 := (SubA2State.triple_x_not_of_ne_c0 D) (fun h => (SubA2State.c0_not_F D) (by rwa [← (mem_filter.mp hT).2, h] at hf))
        have hsp := suba2_block_card_split (SubA2State.F D) hxT
        have h3 := (mem_filter.mp T.2).2; have h4 := QuadFrame.maxSize (SubA2State.hL D) T.1 (QuadCore.subset (SubA2State.hM D) (mem_filter.mp T.2).1)
        dsimp only [W012, W34, Y] at *; split_ifs <;> omega
      have htot := sum_congr rfl h1
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm] at htot
      have hq : ∑ T ∈ cblk (SubA2State.c D) f, (if T.1.card = 4 then 1 else 0) = (V3Rec.qf ((v3Of D) f)) := by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; exact hs.2.2.1.symm
      have hwT : (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012 D)).card) + (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W34 D)).card) = (V3Rec.wT ((v3Of D) f)) :=
        hs.2.2.2.1.symm
      rw [hq, show (cblk (SubA2State.c D) f).card = (V3Rec.Lf ((v3Of D) f)) from hs.2.1.symm, hwT] at htot; unfold V3Rec.yT; omega
    rw [hsum]; refine sum_le_sum fun y _ => le_min ?_ ((card_filter_le _ _).trans (Nat.le_of_eq (ti_card _)))
    exact ((SubA2State.ti_filter_le_tc_inter D) (F_cols D) y).trans ((card_le_card inter_subset_right).trans (Nat.le_of_eq (SubA2State.card_F D)))
  · have hsum : ∑ o ∈ (O_cols D), (V4Rec.yA ((v4Of D) o)) = ∑ y ∈ (Y D), (pc (SubA2State.A D) y ∩ (O_cols D)).card := by
      have hL : ∑ o ∈ (O_cols D), (V4Rec.yA ((v4Of D) o)) = ∑ o ∈ (O_cols D), ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = o), (p.1 ∩ (Y D)).card := by
        refine sum_congr rfl fun o ho => ?_
        have hs := ((SubA2State.v4Of_spec D) ho).2
        obtain ⟨w_o, hw_o, hnot, hfilt⟩ := (SubA2State.filter_Ao_eq D) ho
        have hxw0 : (({(SubA2State.x D), w_o} : B) ∩ (Y D)).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv; obtain ⟨h1, h2⟩ := mem_inter.mp hv
          rcases (show v = (SubA2State.x D) ∨ v = w_o by simpa using h1) with rfl | rfl
          · exact (SubA2State.x_not_Y D) h2
          · exact disjoint_left.mp (SubA2State.disj_W012_Y D) hw_o h2
        rw [hfilt, sum_insert hnot, hxw0, zero_add]
        exact hs.2.2.2.2.2.2.1
      rw [hL]
      have hdisj : Set.PairwiseDisjoint ((O_cols D) : Set I) (fun o => (SubA2State.A D).filter fun p => p.2 = o) := fun o1 _ o2 _ hne => by
        change Disjoint _ _; rw [disjoint_left]; intro p h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [← sum_biUnion hdisj]
      have hbi : (O_cols D).biUnion (fun o => (SubA2State.A D).filter fun p => p.2 = o) = (SubA2State.A D).filter fun p => p.2 ∈ (O_cols D) := by
        ext p; simp [mem_biUnion, mem_filter]; exact and_comm
      rw [hbi, ← dbl_count_mem _ (Y D) Prod.fst]
      refine sum_congr rfl fun y _ => card_nbij Prod.snd (fun p hp => ?_) (fun p1 h1 p2 h2 heq => ?_) (fun o ho => ?_)
      · obtain ⟨hpA, hpO⟩ := mem_filter.mp (mem_filter.mp hp).1
        exact mem_inter.mpr ⟨mem_pc.mpr ⟨p, hpA, (mem_filter.mp hp).2, rfl⟩, hpO⟩
      · by_contra hne
        have hp1 := mem_filter.mp h1; have hp2 := mem_filter.mp h2
        exact disjoint_left.mp (((SubA2State.hA D).2 p1 (mem_filter.mp hp1.1).1 p2 (mem_filter.mp hp2.1).1 hne).2 heq) hp1.2 hp2.2
      · obtain ⟨hpc, hoO⟩ := mem_inter.mp ho; obtain ⟨p, hpA, hyp, hpo⟩ := mem_pc.mp hpc
        exact ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨hpA, hpo ▸ hoO⟩, hyp⟩, hpo⟩
    rw [hsum]; refine sum_le_sum fun y hy => ?_
    have hc0_not_tc : (SubA2State.c0 D) ∉ tc (SubA2State.c D) y := fun htc => by
      obtain ⟨T, hyT, hTc⟩ := mem_tc.mp htc
      have hTx : T = (SubA2Frame.Tx (SubA2State.F D)) := by
        have hmem : T ∈ cblk (SubA2State.c D) (SubA2State.c0 D) := mem_filter.mpr ⟨mem_univ _, hTc⟩
        rw [(SubA2State.cblk_c0_eq D)] at hmem; exact mem_singleton.mp hmem
      rw [hTx, (SubA2Frame.hTx_eq (SubA2State.F D))] at hyT
      rcases (show y = (SubA2State.x D) ∨ y = (SubA2Frame.w3 (SubA2State.F D)) ∨ y = (SubA2Frame.w4 (SubA2State.F D)) by simpa using hyT) with rfl | rfl | rfl
      · exact (SubA2State.x_not_Y D) hy
      · exact disjoint_left.mp (SubA2State.disj_W34_Y D) (by simp [W34]) hy
      · exact disjoint_left.mp (SubA2State.disj_W34_Y D) (by simp [W34]) hy
    have hac_eq : (V2Rec.ac ((v2Of D) y)) = (pc (SubA2State.A D) y).card := by
      have hFsub : (F_cols D) ⊆ used (SubA2State.c D) (SubA2State.A D) y := fun f hf =>
        suba2_full_Y (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hmin D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D) hy (mem_sdiff.mp hf).2
      have huF3 : uFOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y = 3 := by unfold uFOf; rw [inter_eq_right.mpr hFsub, (SubA2State.card_F D)]
      have hadd := uF_add_uO (SubA2State.hA D) (SubA2State.hc D) (F_cols D) y
      rw [(SubA2State.pc_card_eq_ac D) y]; unfold V2Rec.ac v2Of; dsimp only; omega
    refine le_min ?_ ?_
    · have hsub : pc (SubA2State.A D) y ∩ (O_cols D) ⊆ pc (SubA2State.A D) y \ (if (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y then {(SubA2State.c0 D)} else ∅) := fun j hj => by
        obtain ⟨h1, h2⟩ := mem_inter.mp hj
        refine mem_sdiff.mpr ⟨h1, ?_⟩; split_ifs; simp only [mem_singleton]; exact fun h => (SubA2State.c0_not_O D) (h ▸ h2); exact notMem_empty _
      have hle := card_le_card hsub
      by_cases hc0 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y
      · have hc0pc : (SubA2State.c0 D) ∈ pc (SubA2State.A D) y := (mem_union.mp hc0).resolve_left hc0_not_tc
        rw [if_pos hc0, card_sdiff_of_subset (singleton_subset_iff.mpr hc0pc), card_singleton] at hle
        have : (V2Rec.uc0 ((v2Of D) y)) = 1 := by simp [v2Of, hc0]
        omega
      · rw [if_neg hc0, sdiff_empty] at hle
        have : (V2Rec.uc0 ((v2Of D) y)) = 0 := by simp [v2Of, hc0]
        omega
    · have hsub : pc (SubA2State.A D) y ∩ (O_cols D) ⊆ (used (SubA2State.c D) (SubA2State.A D) y \ (F_cols D)) \ (if (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y then {(SubA2State.c0 D)} else ∅) := fun j hj => by
        obtain ⟨h1, h2⟩ := mem_inter.mp hj
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_union_right _ h1, fun hF => (mem_sdiff.mp hF).2 (by simp only [O_cols, mem_insert, mem_singleton] at h2 ⊢; tauto)⟩, ?_⟩
        split_ifs; simp only [mem_singleton]; exact fun h => (SubA2State.c0_not_O D) (h ▸ h2); exact notMem_empty _
      have hle := card_le_card hsub
      by_cases hc0 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y
      · rw [if_pos hc0, card_sdiff_of_subset (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hc0, (SubA2State.c0_not_F D)⟩)), card_singleton] at hle
        have : (V2Rec.uc0 ((v2Of D) y)) = 1 := by simp [v2Of, hc0]
        change _ ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y - _; unfold uOOf; omega
      · rw [if_neg hc0, sdiff_empty] at hle
        have : (V2Rec.uc0 ((v2Of D) y)) = 0 := by simp [v2Of, hc0]
        change _ ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y - _; unfold uOOf; omega

/- ### 3. TDF1..4, TDO1..3, CWF1..2, CWO2..3, TDF_CAP/Q, TDO_Q, CWF_CAP, TDFNC_CAP -/

private lemma ub_td_hi_sound :
    ((sc D) 15 ≤ ∑ w ∈ (W012_hi D), min 3 (V0Rec.td ((v0Of D) w))) ∧
    ((sc D) 15 ≤ ∑ f ∈ (F_cols D), (V3Rec.w012t ((v3Of D) f))) ∧
    ((sc D) 15 + ∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f)) ≤ 3 * (SubA2State.nhw D)) ∧
    (∑ f ∈ (F_cols D), (V3Rec.w012t ((v3Of D) f)) ≤ (sc D) 15 + ∑ w ∈ (W012_lo D), min 3 (V0Rec.td ((v0Of D) w))) ∧
    ((sc D) 16 ≤ ∑ w ∈ (W012_hi D), min (V0Rec.td ((v0Of D) w)) ((V0Rec.uO ((v0Of D) w)) - 1 - (V0Rec.uc0 ((v0Of D) w)))) ∧
    ((sc D) 16 ≤ ∑ o ∈ (O_cols D), (V4Rec.w012t ((v4Of D) o))) ∧
    (∑ o ∈ (O_cols D), (V4Rec.w012t ((v4Of D) o)) ≤ (sc D) 16 + ∑ w ∈ (W012_lo D), min (V0Rec.td ((v0Of D) w)) ((V0Rec.uO ((v0Of D) w)) - 1 - (V0Rec.uc0 ((v0Of D) w)))) := by
  have hF_all : ∑ f ∈ (F_cols D), (V3Rec.w012t ((v3Of D) f)) = ∑ w ∈ (W012 D), ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D)).card := by
    rw [← (SubA2State.sum_cblk_inter_eq_sum_ti D) (F_cols D) (W012 D)]; exact sum_congr rfl fun f hf => (SubA2State.v3_w012t_eq D) hf
  have hO_all : ∑ o ∈ (O_cols D), (V4Rec.w012t ((v4Of D) o)) = ∑ w ∈ (W012 D), ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (O_cols D)).card := by
    rw [← (SubA2State.sum_cblk_inter_eq_sum_ti D) (O_cols D) (W012 D)]; exact sum_congr rfl fun o ho => (SubA2State.v4_w012t_eq D) ho
  have hF_bd : ∀ w ∈ (W012 D), ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D)).card ≤ min 3 (V0Rec.td ((v0Of D) w)) := fun w _ =>
    le_min (((SubA2State.ti_filter_le_tc_inter D) (F_cols D) w).trans ((card_le_card inter_subset_right).trans (Nat.le_of_eq (SubA2State.card_F D)))) ((card_filter_le _ _).trans (Nat.le_of_eq (ti_card _)))
  have hO_bd : ∀ w ∈ (W012 D), ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (O_cols D)).card ≤ min (V0Rec.td ((v0Of D) w)) ((V0Rec.uO ((v0Of D) w)) - 1 - (V0Rec.uc0 ((v0Of D) w))) :=
    fun w hw => le_min ((card_filter_le _ _).trans (Nat.le_of_eq (ti_card _))) (((SubA2State.ti_filter_le_tc_inter D) (O_cols D) w).trans ((SubA2State.w012_tc_O_le D) w hw))
  have h15_eq : (sc D) 15 = ∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_hi D)).card :=
    ((SubA2State.sum_cblk_inter_eq_sum_ti D) (F_cols D) (W012_hi D)).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact sum_le_sum fun w hw => hF_bd w ((SubA2State.W012_hi_sub D) hw)
  · rw [hF_all, (SubA2State.W012_split D)]; exact Nat.le_add_right _ _
  · rw [h15_eq, ← sum_add_distrib]
    calc ∑ f ∈ (F_cols D), ((∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_hi D)).card) + (V3Rec.py1 ((v3Of D) f)))
        ≤ ∑ _f ∈ (F_cols D), (SubA2State.nhw D) := sum_le_sum fun f hf => by
          have h := (SubA2State.f_cblk_hi_le_nhw_sub_py1 D) hf (W012_hi D) Subset.rfl (fun _ => True)
          simp only [filter_true] at h
          have hpy : (V3Rec.py1 ((v3Of D) f)) ≤ (SubA2State.nhw D) := by
            have := (SubA2State.f_cblk_hi_le_nhw_sub_py1 D) hf ∅ (empty_subset _) (fun _ => True)
            -- Even simpler: py1 ≤ S_py.card ≤ nhw, or just notice from above:
            have hmem := ((SubA2State.v3Of_spec D) hf).1
            have hle := (SubA2State.hg3_mem D) ((finEnum (F_cols D) (SubA2State.card_F D)).symm ⟨f, hf⟩)
            have : (g3 D) ((finEnum (F_cols D) (SubA2State.card_F D)).symm ⟨f, hf⟩) = (v3Of D) f := by unfold g3; simp
            rw [this] at hle; exact Nat.ble_eq.mp (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hle).2).1
          omega
      _ = 3 * (SubA2State.nhw D) := by rw [sum_const, (SubA2State.card_F D)]; rfl
  · rw [hF_all, (SubA2State.W012_split D)]; exact Nat.add_le_add_left (sum_le_sum fun w hw => hF_bd w (filter_subset _ _ hw)) _
  · exact sum_le_sum fun w hw => hO_bd w ((SubA2State.W012_hi_sub D) hw)
  · rw [hO_all, (SubA2State.W012_split D)]; exact Nat.le_add_right _ _
  · rw [hO_all, (SubA2State.W012_split D)]; exact Nat.add_le_add_left (sum_le_sum fun w hw => hO_bd w (filter_subset _ _ hw)) _

private lemma ub_cw_cap_sound :
    ((sc D) 17 ≤ ∑ f ∈ (F_cols D), (V3Rec.cwCrt ((v3Of D) f))) ∧
    ((sc D) 17 ≤ (sc D) 15) ∧
    ((sc D) 18 ≤ (sc D) 16) ∧
    ((sc D) 16 ≤ (sc D) 18 + ∑ o ∈ (O_cols D), (V4Rec.w012tnc ((v4Of D) o))) ∧
    ((sc D) 15 ≤ ∑ f ∈ (F_cols D), min ((SubA2State.nhw D) - (V3Rec.py1 ((v3Of D) f))) (V3Rec.w012t ((v3Of D) f))) ∧
    ((sc D) 15 ≤ (∑ f ∈ (F_cols D), min ((SubA2State.nhw D) - (V3Rec.py1 ((v3Of D) f))) ((V3Rec.w012t ((v3Of D) f)) - (V3Rec.qW012 ((v3Of D) f)))) + ∑ w ∈ (W012_hi D), (V0Rec.qd ((v0Of D) w))) ∧
    ((sc D) 16 ≤ (∑ o ∈ (O_cols D), ((V4Rec.w012t ((v4Of D) o)) - (V4Rec.qW012 ((v4Of D) o)))) + ∑ w ∈ (W012_hi D), (V0Rec.qd ((v0Of D) w))) ∧
    ((sc D) 17 ≤ ∑ f ∈ (F_cols D), min ((SubA2State.nhw D) - (V3Rec.py1 ((v3Of D) f))) (V3Rec.cwCrt ((v3Of D) f))) ∧
    ((sc D) 15 ≤ (sc D) 17 + ∑ f ∈ (F_cols D), min ((SubA2State.nhw D) - (V3Rec.py1 ((v3Of D) f))) ((V3Rec.w012t ((v3Of D) f)) - (V3Rec.cwCrt ((v3Of D) f)))) := by
  have hle1 : ∀ T : ↑(Triples (SubA2State.M D)), (SubA2State.c D) T ≠ (SubA2State.c0 D) → (T.1 ∩ (W34 D)).card ≤ 1 := fun T hc =>
    (SubA2State.triple_le1_W34 D) hc
  have h15_eq : (sc D) 15 = ∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_hi D)).card :=
    ((SubA2State.sum_cblk_inter_eq_sum_ti D) (F_cols D) (W012_hi D)).symm
  have h16_eq : (sc D) 16 = ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_hi D)).card :=
    ((SubA2State.sum_cblk_inter_eq_sum_ti D) (O_cols D) (W012_hi D)).symm
  have hquad_hi : ∀ C : Finset I,
      (∑ j ∈ C, ∑ T ∈ (cblk (SubA2State.c D) j).filter (fun T => T.1.card = 4), (T.1 ∩ (W012_hi D)).card) ≤
      ∑ w ∈ (W012_hi D), (V0Rec.qd ((v0Of D) w)) := fun C => by
    have hdisj : Set.PairwiseDisjoint (C : Set I) (fun j => (cblk (SubA2State.c D) j).filter fun T => T.1.card = 4) := fun j1 _ j2 _ hne => by
      change Disjoint _ _; rw [disjoint_left]; intro T h1 h2; exact hne ((mem_filter.mp (mem_filter.mp h1).1).2.symm.trans (mem_filter.mp (mem_filter.mp h2).1).2)
    rw [← sum_biUnion hdisj]
    have hsub : C.biUnion (fun j => (cblk (SubA2State.c D) j).filter fun T => T.1.card = 4) ⊆
        (univ : Finset ↑(Triples (SubA2State.M D))).filter fun T => T.1.card = 4 := by
      intro T hT; obtain ⟨_, _, h2⟩ := mem_biUnion.mp hT; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h2).2⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _).trans (Nat.le_of_eq ((SubA2State.sum_quads_inter D) (W012_hi D)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- CWF1
    refine sum_le_sum fun f hf => ?_
    rw [((SubA2State.v3Of_spec D) hf).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact sum_le_sum fun T _ => Nat.mul_le_mul_right _ (card_le_card (inter_subset_inter_left (SubA2State.W012_hi_sub D)))
  · -- CWF2
    rw [h15_eq]; refine sum_le_sum fun f hf => sum_le_sum fun T hT => ?_
    have h1 := hle1 T (fun h => (SubA2State.c0_not_F D) (h ▸ (mem_filter.mp hT).2 ▸ hf))
    exact (Nat.mul_le_mul_left _ h1).trans (by omega)
  · -- CWO2
    rw [h16_eq]; refine sum_le_sum fun o ho => sum_le_sum fun T hT => ?_
    have h1 := hle1 T (fun h => (SubA2State.c0_not_O D) (h ▸ (mem_filter.mp hT).2 ▸ ho))
    exact (Nat.mul_le_mul_left _ h1).trans (by omega)
  · -- CWO3
    rw [h16_eq, show (sc D) 18 = ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card from rfl, ← sum_add_distrib]
    refine sum_le_sum fun o ho => ?_
    have hwo := (SubA2State.v4_w012t_eq D) ho
    have hcwo : (V4Rec.cwCrt ((v4Of D) o)) = ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card := ((SubA2State.v4Of_spec D) ho).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hle : ∀ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_hi D)).card ≤
        (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card + ((T.1 ∩ (W012 D)).card - (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card) := fun T hT => by
      have h1 := hle1 T (fun h => (SubA2State.c0_not_O D) (h ▸ (mem_filter.mp hT).2 ▸ ho))
      have h2 : (T.1 ∩ (W012_hi D)).card ≤ (T.1 ∩ (W012 D)).card := card_le_card (inter_subset_inter_left (SubA2State.W012_hi_sub D))
      interval_cases (T.1 ∩ (W34 D)).card <;> omega
    have hsub_le : ∑ T ∈ cblk (SubA2State.c D) o, ((T.1 ∩ (W012 D)).card - (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card) =
        (V4Rec.w012t ((v4Of D) o)) - (V4Rec.cwCrt ((v4Of D) o)) := by
      rw [hwo, hcwo]
      have hge : ∀ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card ≤ (T.1 ∩ (W012 D)).card := fun T hT => by
        have h1 := hle1 T (fun h => (SubA2State.c0_not_O D) (h ▸ (mem_filter.mp hT).2 ▸ ho)); interval_cases (T.1 ∩ (W34 D)).card <;> omega
      have hadd : (∑ T ∈ cblk (SubA2State.c D) o, ((T.1 ∩ (W012 D)).card - (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card)) +
          ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card = ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012 D)).card := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun T hT => Nat.sub_add_cancel (hge T hT)
      omega
    have htot := (sum_le_sum hle).trans_eq (by rw [sum_add_distrib, hsub_le])
    unfold V4Rec.w012tnc; exact htot
  · -- TDF_CAP
    rw [h15_eq]; refine sum_le_sum fun f hf => le_min ?_ ?_
    · have h := (SubA2State.f_cblk_hi_le_nhw_sub_py1 D) hf (W012_hi D) Subset.rfl (fun _ => True); simpa using h
    · rw [(SubA2State.v3_w012t_eq D) hf]; exact sum_le_sum fun T _ => card_le_card (inter_subset_inter_left (SubA2State.W012_hi_sub D))
  · -- TDF_Q
    rw [h15_eq]
    have hsplit : ∀ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_hi D)).card =
        (∑ T ∈ (cblk (SubA2State.c D) f).filter (fun T => T.1.card ≠ 4), (T.1 ∩ (W012_hi D)).card) +
        (∑ T ∈ (cblk (SubA2State.c D) f).filter (fun T => T.1.card = 4), (T.1 ∩ (W012_hi D)).card) := fun f _ => by
      rw [add_comm, sum_filter_add_sum_filter_not]
    rw [sum_congr rfl hsplit, sum_add_distrib]
    refine Nat.add_le_add (sum_le_sum fun f hf => le_min ((SubA2State.f_cblk_hi_le_nhw_sub_py1 D) hf (W012_hi D) Subset.rfl _) ?_) (hquad_hi (F_cols D))
    have hqeq : (V3Rec.qW012 ((v3Of D) f)) = ∑ T ∈ (cblk (SubA2State.c D) f).filter (fun T => T.1.card = 4), (T.1 ∩ (W012 D)).card :=
      ((SubA2State.v3Of_spec D) hf).2.2.2.2.2.2.1
    have htot : (V3Rec.w012t ((v3Of D) f)) = (∑ T ∈ (cblk (SubA2State.c D) f).filter (fun T => T.1.card ≠ 4), (T.1 ∩ (W012 D)).card) + (V3Rec.qW012 ((v3Of D) f)) := by
      rw [(SubA2State.v3_w012t_eq D) hf, hqeq, add_comm, sum_filter_add_sum_filter_not]
    have hle := sum_le_sum fun T (_ : T ∈ (cblk (SubA2State.c D) f).filter (fun T => T.1.card ≠ 4)) => card_le_card (inter_subset_inter_left (s := T.1) (SubA2State.W012_hi_sub D))
    omega
  · -- TDO_Q
    rw [h16_eq]
    have hsplit : ∀ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_hi D)).card =
        (∑ T ∈ (cblk (SubA2State.c D) o).filter (fun T => T.1.card ≠ 4), (T.1 ∩ (W012_hi D)).card) +
        (∑ T ∈ (cblk (SubA2State.c D) o).filter (fun T => T.1.card = 4), (T.1 ∩ (W012_hi D)).card) := fun o _ => by
      rw [add_comm, sum_filter_add_sum_filter_not]
    rw [sum_congr rfl hsplit, sum_add_distrib]
    refine Nat.add_le_add (sum_le_sum fun o ho => ?_) (hquad_hi (O_cols D))
    have hqeq : (V4Rec.qW012 ((v4Of D) o)) = ∑ T ∈ (cblk (SubA2State.c D) o).filter (fun T => T.1.card = 4), (T.1 ∩ (W012 D)).card :=
      ((SubA2State.v4Of_spec D) ho).2.2.2.2.1
    have htot : (V4Rec.w012t ((v4Of D) o)) = (∑ T ∈ (cblk (SubA2State.c D) o).filter (fun T => T.1.card ≠ 4), (T.1 ∩ (W012 D)).card) + (V4Rec.qW012 ((v4Of D) o)) := by
      rw [(SubA2State.v4_w012t_eq D) ho, hqeq, add_comm, sum_filter_add_sum_filter_not]
    have hle := sum_le_sum fun T (_ : T ∈ (cblk (SubA2State.c D) o).filter (fun T => T.1.card ≠ 4)) => card_le_card (inter_subset_inter_left (s := T.1) (SubA2State.W012_hi_sub D))
    omega
  · -- CWF_CAP
    refine sum_le_sum fun f hf => le_min ?_ ?_
    · have hEq : ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card =
          ∑ T ∈ (cblk (SubA2State.c D) f).filter (fun T => (T.1 ∩ (W34 D)).card = 1), (T.1 ∩ (W012_hi D)).card := by
        rw [sum_filter]; refine sum_congr rfl fun T hT => ?_
        have h1 := hle1 T (fun h => (SubA2State.c0_not_F D) (h ▸ (mem_filter.mp hT).2 ▸ hf))
        interval_cases (T.1 ∩ (W34 D)).card <;> simp
      rw [hEq]; exact (SubA2State.f_cblk_hi_le_nhw_sub_py1 D) hf (W012_hi D) Subset.rfl _
    · rw [((SubA2State.v3Of_spec D) hf).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact sum_le_sum fun T _ => Nat.mul_le_mul_right _ (card_le_card (inter_subset_inter_left (SubA2State.W012_hi_sub D)))
  · -- TDFNC_CAP
    rw [h15_eq, show (sc D) 17 = ∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card from rfl, ← sum_add_distrib]
    refine sum_le_sum fun f hf => ?_
    have hsplit : ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_hi D)).card =
        (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card) +
        (∑ T ∈ (cblk (SubA2State.c D) f).filter (fun T => (T.1 ∩ (W34 D)).card = 0), (T.1 ∩ (W012_hi D)).card) := by
      rw [sum_filter, ← sum_add_distrib]; refine sum_congr rfl fun T hT => ?_
      have h1 := hle1 T (fun h => (SubA2State.c0_not_F D) (h ▸ (mem_filter.mp hT).2 ▸ hf))
      interval_cases h34 : (T.1 ∩ (W34 D)).card <;> simp [h34]
    rw [hsplit]; refine Nat.add_le_add_left (le_min ((SubA2State.f_cblk_hi_le_nhw_sub_py1 D) hf (W012_hi D) Subset.rfl _) ?_) _
    have hsplitAll : (V3Rec.w012t ((v3Of D) f)) = (V3Rec.cwCrt ((v3Of D) f)) +
        ∑ T ∈ (cblk (SubA2State.c D) f).filter (fun T => (T.1 ∩ (W34 D)).card = 0), (T.1 ∩ (W012 D)).card := by
      have hcf : (V3Rec.cwCrt ((v3Of D) f)) = ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card := ((SubA2State.v3Of_spec D) hf).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [(SubA2State.v3_w012t_eq D) hf, hcf, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun T hT => ?_
      have h1 := hle1 T (fun h => (SubA2State.c0_not_F D) (h ▸ (mem_filter.mp hT).2 ▸ hf))
      interval_cases h34 : (T.1 ∩ (W34 D)).card <;> simp [h34]
    have hle := sum_le_sum fun T (_ : T ∈ (cblk (SubA2State.c D) f).filter (fun T => (T.1 ∩ (W34 D)).card = 0)) =>
      card_le_card (inter_subset_inter_left (s := T.1) (SubA2State.W012_hi_sub D))
    omega

/- ### 4. Cross-edge & W012/W34 packing UBs: W34_TDO, CR_LO, E012_NHW1, RW34_1..5, RW012_1..5, WHI_Y1/2 -/

/-- Helper: double-count remaining edges between disjoint sets `U` and `W`. -/
private lemma rem_cross_eq (U W : B) (hdisj : Disjoint U W) :
    ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ U).card = 1 ∧ (e ∩ W).card = 1).card =
    ∑ u ∈ U, (nb (remaining (SubA2State.M D) (SubA2State.A D)) u ∩ W).card := by
  have h1 : ∀ u ∈ U, (nb (remaining (SubA2State.M D) (SubA2State.A D)) u ∩ W).card =
      ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => u ∈ e ∧ (e ∩ W).card = 1).card := fun u hu => by
    refine card_nbij (fun v => ({u, v} : B)) ?_ ?_ ?_
    · intro v hv
      obtain ⟨hnb, hvW⟩ := mem_inter.mp hv
      have huv : {u, v} ∈ remaining (SubA2State.M D) (SubA2State.A D) := mem_nb.mp hnb
      have hne : u ≠ v := fun h => disjoint_left.mp hdisj hu (h ▸ hvW)
      refine mem_filter.mpr ⟨huv, by simp, ?_⟩
      have heq : ({u, v} : B) ∩ W = {v} := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h => (disjoint_left.mp hdisj (h ▸ hu) h2).elim) id, fun h => ⟨Or.inr h, h ▸ hvW⟩⟩
      rw [heq, card_singleton]
    · intro v1 hv1 v2 hv2 heq
      have hne1 : u ≠ v1 := fun h => disjoint_left.mp hdisj hu (h ▸ (mem_inter.mp hv1).2)
      dsimp only at heq; have hv1m : v1 ∈ ({u, v2} : B) := by rw [← heq]; simp
      exact (show v1 = u ∨ v1 = v2 by simpa using hv1m).resolve_left hne1.symm
    · intro e he
      obtain ⟨heR, hue, heW⟩ := mem_filter.mp he
      obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (e ∩ W).card by omega)
      have hvW := (mem_inter.mp hv).2; have hve := (mem_inter.mp hv).1
      have huv_ne : u ≠ v := fun h => disjoint_left.mp hdisj hu (h ▸ hvW)
      have he_eq : e = {u, v} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = u ∨ z = v by simpa using hz) with rfl | rfl; exact hue; exact hve)
        (by rw [card_pair huv_ne, pair2 (mem_sdiff.mp heR).1])).symm
      exact ⟨v, mem_inter.mpr ⟨mem_nb.mpr (he_eq ▸ heR), hvW⟩, he_eq.symm⟩
  rw [sum_congr rfl h1]
  have h2 := dbl_count_mem ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ W).card = 1) U id; dsimp only [id_eq] at h2
  have h3 : ∑ u ∈ U, ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => u ∈ e ∧ (e ∩ W).card = 1).card =
      ∑ u ∈ U, (((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ W).card = 1).filter fun e => u ∈ e).card :=
    sum_congr rfl fun u _ => by rw [filter_filter]; congr 1; ext e; simp [mem_filter]; tauto
  rw [h3, h2]
  have h4 : ∀ e ∈ (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ W).card = 1, (e ∩ U).card ≤ 1 := fun e he => by
    have h2e := pair2 (mem_sdiff.mp (mem_filter.mp he).1).1
    have hW1 := (mem_filter.mp he).2
    have hdisj' : Disjoint (e ∩ U) (e ∩ W) := hdisj.mono inter_subset_right inter_subset_right
    have hu := card_le_card (union_subset (inter_subset_left : e ∩ U ⊆ e) (inter_subset_left : e ∩ W ⊆ e))
    rw [card_union_of_disjoint hdisj'] at hu; omega
  rw [card_eq_sum_ones]
  have h5 : ∑ e ∈ (remaining (SubA2State.M D) (SubA2State.A D)).filter (fun e => (e ∩ W).card = 1), (e ∩ U).card =
      ∑ e ∈ ((remaining (SubA2State.M D) (SubA2State.A D)).filter (fun e => (e ∩ W).card = 1)).filter (fun e => (e ∩ U).card = 1), 1 := by
    symm; rw [sum_filter]; refine sum_congr rfl fun e he => ?_
    have hle := h4 e he; interval_cases (e ∩ U).card <;> simp
  rw [h5, filter_filter]; congr 1; ext e; simp [mem_filter]; tauto

private lemma sc1_eq_sum_W012 : (sc D) 1 = ∑ w ∈ (W012 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card :=
  (SubA2State.rem_cross_eq D) (W012 D) (W34 D) (SubA2State.disj_W012_W34 D)

private lemma sc1_eq_sum_W34 : (sc D) 1 = ∑ w ∈ (W34 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card := by
  have h := (SubA2State.rem_cross_eq D) (W34 D) (W012 D) (SubA2State.disj_W012_W34 D).symm
  change ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 1 ∧ (e ∩ (W34 D)).card = 1).card = _
  rw [← h]; congr 1; ext e; simp [mem_filter]; tauto

private lemma sc20_eq_sum_W34 : (sc D) 20 = ∑ w ∈ (W34 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012_hi D)).card := by
  have h1 := (SubA2State.rem_cross_eq D) (W012_hi D) (W34 D) ((SubA2State.disj_W012_W34 D).mono_left (SubA2State.W012_hi_sub D))
  have h2 := (SubA2State.rem_cross_eq D) (W34 D) (W012_hi D) ((SubA2State.disj_W012_W34 D).mono_left (SubA2State.W012_hi_sub D)).symm
  have h3 : ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012_hi D)).card = 1 ∧ (e ∩ (W34 D)).card = 1).card =
      ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W34 D)).card = 1 ∧ (e ∩ (W012_hi D)).card = 1).card := by
    congr 1; ext e; simp [mem_filter]; tauto
  change ∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card = _
  omega

/-- `UB_W34_TDO`. -/
private lemma ub_w34_tdo_sound :
    (((sc D) 20 + (sc D) 18 : Nat) : Int) ≤
    ((∑ o ∈ (O_cols D), ((V4Rec.w34t ((v4Of D) o)) + ((V4Rec.cwCrt ((v4Of D) o)) - 1)) : Nat) : Int) +
    ∑ w ∈ (W34 D),
      let tdo := (V1Rec.td ((v1Of D) w)) - 1 - (V1Rec.uF ((v1Of D) w))
      if tdo ≤ (SubA2State.nhw D) then ((min (min (SubA2State.nhw D) (V1Rec.r ((v1Of D) w))) ((SubA2State.nhw D) - tdo) : Nat) : Int)
      else -((tdo - (SubA2State.nhw D) : Nat) : Int) := by
  have hle1 : ∀ T : ↑(Triples (SubA2State.M D)), (SubA2State.c D) T ≠ (SubA2State.c0 D) → (T.1 ∩ (W34 D)).card ≤ 1 := fun T hc =>
    (SubA2State.triple_le1_W34 D) hc
  -- Split sc 18 by w ∈ W34:
  have h18_W34 : (sc D) 18 = ∑ w ∈ (W34 D), ∑ T ∈ (ti (M := (SubA2State.M D)) w).filter (fun T => (SubA2State.c D) T ∈ (O_cols D)), (T.1 ∩ (W012_hi D)).card := by
    change (∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card) = _
    have hdisj : Set.PairwiseDisjoint ((O_cols D) : Set I) (fun o => cblk (SubA2State.c D) o) := fun o1 _ o2 _ hne => by
      change Disjoint _ _; rw [disjoint_left]; intro T h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← sum_biUnion hdisj]
    have hbi : (O_cols D).biUnion (fun o => cblk (SubA2State.c D) o) = (univ : Finset ↑(Triples (SubA2State.M D))).filter fun T => (SubA2State.c D) T ∈ (O_cols D) := by
      ext T; simp [cblk]
    rw [hbi]
    have hstep : ∀ T : ↑(Triples (SubA2State.M D)), (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card =
        ∑ w ∈ (W34 D), if w ∈ T.1 then (T.1 ∩ (W012_hi D)).card else 0 := fun T => by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]; congr 2; ext w; simp [mem_inter]; tauto
    rw [sum_congr rfl fun T _ => hstep T, sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [← sum_filter]; congr 1; ext T; simp [ti, mem_filter]; tauto
  -- Also split ∑_O w34t and ∑_O (cwCrt - 1) over W34!
  have hw34t_sum : ∑ o ∈ (O_cols D), (V4Rec.w34t ((v4Of D) o)) = ∑ w ∈ (W34 D), ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (O_cols D)).card := by
    rw [← (SubA2State.sum_cblk_inter_eq_sum_ti D) (O_cols D) (W34 D)]
    exact sum_congr rfl fun o ho => ((SubA2State.v4Of_spec D) ho).2.2.2.2.2.2.2.2.2.2.1
  have hextra_le : ∑ w ∈ (W34 D), ∑ T ∈ (ti (M := (SubA2State.M D)) w).filter (fun T => (SubA2State.c D) T ∈ (O_cols D)), ((T.1 ∩ (W012 D)).card - 1) ≤
      ∑ o ∈ (O_cols D), ((V4Rec.cwCrt ((v4Of D) o)) - 1) := by
    have hL : ∑ w ∈ (W34 D), ∑ T ∈ (ti (M := (SubA2State.M D)) w).filter (fun T => (SubA2State.c D) T ∈ (O_cols D)), ((T.1 ∩ (W012 D)).card - 1) =
        ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, ((T.1 ∩ (W012 D)).card - 1) * (T.1 ∩ (W34 D)).card := by
      have hdisj : Set.PairwiseDisjoint ((O_cols D) : Set I) (fun o => cblk (SubA2State.c D) o) := fun o1 _ o2 _ hne => by
        change Disjoint _ _; rw [disjoint_left]; intro T h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [← sum_biUnion hdisj]
      have hbi : (O_cols D).biUnion (fun o => cblk (SubA2State.c D) o) = (univ : Finset ↑(Triples (SubA2State.M D))).filter fun T => (SubA2State.c D) T ∈ (O_cols D) := by
        ext T; simp [cblk]
      rw [hbi]
      have hstep : ∀ T : ↑(Triples (SubA2State.M D)), ((T.1 ∩ (W012 D)).card - 1) * (T.1 ∩ (W34 D)).card =
          ∑ w ∈ (W34 D), if w ∈ T.1 then (T.1 ∩ (W012 D)).card - 1 else 0 := fun T => by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]; congr 2; ext w; simp [mem_inter]; tauto
      rw [sum_congr rfl fun T _ => hstep T, sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [← sum_filter]; congr 1; ext T; simp [ti, mem_filter]; tauto
    rw [hL]; refine sum_le_sum fun o ho => ?_
    rw [((SubA2State.v4Of_spec D) ho).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hsub : ∀ s : Finset ↑(Triples (SubA2State.M D)), (∀ T ∈ s, (T.1 ∩ (W34 D)).card ≤ 1) →
        (∑ T ∈ s, ((T.1 ∩ (W012 D)).card - 1) * (T.1 ∩ (W34 D)).card) ≤ (∑ T ∈ s, (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card) - 1 := by
      intro s hs; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [sum_insert ha, sum_insert ha]
        have h1 := hs a (mem_insert_self _ _)
        have h2 := ih (fun T hT => hs T (mem_insert_of_mem hT))
        interval_cases (a.1 ∩ (W34 D)).card <;> omega
    exact hsub (cblk (SubA2State.c D) o) (fun T hT => hle1 T (fun h => (SubA2State.c0_not_O D) (h ▸ (mem_filter.mp hT).2 ▸ ho)))
  -- Per w ∈ W34 bound!
  have hper_w : ∀ w ∈ (W34 D),
      let E_w := (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012_hi D)).card
      let TO := (ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (O_cols D)
      let N_w := ∑ T ∈ TO, (T.1 ∩ (W012_hi D)).card
      let Ex_w := ∑ T ∈ TO, ((T.1 ∩ (W012 D)).card - 1)
      let tdo := (V1Rec.td ((v1Of D) w)) - 1 - (V1Rec.uF ((v1Of D) w))
      ((E_w + N_w : Nat) : Int) ≤ ((TO.card + Ex_w : Nat) : Int) +
        if tdo ≤ (SubA2State.nhw D) then ((min (min (SubA2State.nhw D) (V1Rec.r ((v1Of D) w))) ((SubA2State.nhw D) - tdo) : Nat) : Int)
        else -((tdo - (SubA2State.nhw D) : Nat) : Int) := fun w hw => by
    intro E_w TO N_w Ex_w tdo
    -- Bound 1: E_w + N_w ≤ nhw (linear space packing between {w} and W012_hi)
    have hpack : E_w + N_w ≤ (SubA2State.nhw D) := by
      have hlin := lin_pack_cross (SubA2State.hL D) (SubA2State.hM D) (show Disjoint ({w} : B) (W012_hi D) from by
        rw [disjoint_singleton_left]; exact fun h => disjoint_left.mp (SubA2State.disj_W012_W34 D) ((SubA2State.W012_hi_sub D) h) hw)
      rw [card_singleton, one_mul] at hlin
      have hsp := suba2_sum_M_split (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (fun b => (b ∩ {w}).card * (b ∩ (W012_hi D)).card)
      have hR : E_w ≤ ∑ e ∈ remaining (SubA2State.M D) (SubA2State.A D), (e ∩ {w}).card * (e ∩ (W012_hi D)).card := by
        have h1 := (SubA2State.rem_cross_eq D) {w} (W012_hi D) (by rw [disjoint_singleton_left]; exact fun h => disjoint_left.mp (SubA2State.disj_W012_W34 D) ((SubA2State.W012_hi_sub D) h) hw)
        rw [sum_singleton] at h1
        dsimp only [E_w]; rw [← h1, card_eq_sum_ones]
        refine (sum_le_sum fun e he => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _)
        have h := (mem_filter.mp he).2; rw [h.1, h.2]
      have hT : N_w ≤ ∑ T : ↑(Triples (SubA2State.M D)), (T.1 ∩ {w}).card * (T.1 ∩ (W012_hi D)).card := by
        have hsub : TO ⊆ univ := subset_univ _
        refine (sum_le_sum fun T hT => ?_).trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _)
        have hwT : w ∈ T.1 := (mem_filter.mp (mem_filter.mp hT).1).2
        have h1 : (T.1 ∩ {w}).card = 1 := by rw [show T.1 ∩ {w} = {w} from by ext z; simp only [mem_inter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hwT, h⟩⟩, card_singleton]
        rw [h1, one_mul]
      rw [← sum_cblk_all] at hT
      have hsp' : ∑ j : I, ∑ T ∈ cblk (SubA2State.c D) j, (T.1 ∩ {w}).card * (T.1 ∩ (W012_hi D)).card ≤
          ∑ b ∈ (SubA2State.M D), (b ∩ {w}).card * (b ∩ (W012_hi D)).card - ∑ e ∈ remaining (SubA2State.M D) (SubA2State.A D), (e ∩ {w}).card * (e ∩ (W012_hi D)).card := by omega
      change E_w + N_w ≤ (W012_hi D).card; omega
    -- Bound 2: tdo ≤ TO.card (since td = 1 + |T_F| + |T_O| and |T_F| ≤ uF)
    have htdo : tdo ≤ TO.card := by
      have hTx : (SubA2Frame.Tx (SubA2State.F D)) ∈ ti (M := (SubA2State.M D)) w := mem_filter.mpr ⟨mem_univ _, by
        rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; simp only [W34, mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> simp⟩
      have hpart : (ti (M := (SubA2State.M D)) w).card = 1 + ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D)).card + TO.card := by
        have h1 : ∀ T ∈ ti (M := (SubA2State.M D)) w, (1 : Nat) = (if (SubA2State.c D) T = (SubA2State.c0 D) then 1 else 0) +
            (if (SubA2State.c D) T ∈ (F_cols D) then 1 else 0) + (if (SubA2State.c D) T ∈ (O_cols D) then 1 else 0) := fun T _ => by
          have hc : (SubA2State.c D) T = (SubA2State.c0 D) ∨ (SubA2State.c D) T ∈ (F_cols D) ∨ (SubA2State.c D) T ∈ (O_cols D) := by
            by_cases h1 : (SubA2State.c D) T ∈ ({(SubA2Frame.i0 (SubA2State.F D)), (SubA2Frame.i1 (SubA2State.F D)), (SubA2Frame.i2 (SubA2State.F D)), (SubA2Frame.i3 (SubA2State.F D))} : Finset I)
            · simp only [mem_insert, mem_singleton] at h1; simp [O_cols, SubA2State.c0]; tauto
            · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨mem_univ _, h1⟩))
          rcases hc with h | h | h
          · simp [h, (SubA2State.c0_not_F D), (SubA2State.c0_not_O D)]
          · have hne : (SubA2State.c D) T ≠ (SubA2State.c0 D) := fun e => (SubA2State.c0_not_F D) (e ▸ h)
            have hnotO : (SubA2State.c D) T ∉ (O_cols D) := fun hO => (mem_sdiff.mp h).2 (by simp only [O_cols, mem_insert, mem_singleton] at hO ⊢; tauto)
            simp [h, hne, hnotO]
          · have hne : (SubA2State.c D) T ≠ (SubA2State.c0 D) := fun e => (SubA2State.c0_not_O D) (e ▸ h)
            have hnotF : (SubA2State.c D) T ∉ (F_cols D) := fun hF => (mem_sdiff.mp hF).2 (by simp only [O_cols, mem_insert, mem_singleton] at h ⊢; tauto)
            simp [h, hne, hnotF]
        have hsum := sum_congr rfl h1
        rw [sum_const, smul_eq_mul, mul_one, sum_add_distrib, sum_add_distrib] at hsum
        have hc0 : ∑ T ∈ ti (M := (SubA2State.M D)) w, (if (SubA2State.c D) T = (SubA2State.c0 D) then 1 else 0) = 1 := by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          have heq : (ti (M := (SubA2State.M D)) w).filter (fun T => (SubA2State.c D) T = (SubA2State.c0 D)) = {(SubA2Frame.Tx (SubA2State.F D))} := by
            ext T; simp only [mem_filter, mem_singleton]
            refine ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨h ▸ hTx, h ▸ (SubA2Frame.hTxc (SubA2State.F D))⟩⟩
            have hm : T ∈ cblk (SubA2State.c D) (SubA2State.c0 D) := mem_filter.mpr ⟨mem_univ _, h⟩
            rw [(SubA2State.cblk_c0_eq D)] at hm; exact mem_singleton.mp hm
          rw [heq, card_singleton]
        have hF : ∑ T ∈ ti (M := (SubA2State.M D)) w, (if (SubA2State.c D) T ∈ (F_cols D) then 1 else 0) = ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D)).card := by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        have hO : ∑ T ∈ ti (M := (SubA2State.M D)) w, (if (SubA2State.c D) T ∈ (O_cols D) then 1 else 0) = TO.card := by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        rw [hc0, hF, hO] at hsum; exact hsum
      have hF_le : ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D)).card ≤ (V1Rec.uF ((v1Of D) w)) :=
        ((SubA2State.ti_filter_le_tc_inter D) (F_cols D) w).trans (card_le_card (inter_subset_inter_right subset_union_left))
      have htd_eq : (ti (M := (SubA2State.M D)) w).card = (V1Rec.td ((v1Of D) w)) := ti_card w
      omega
    -- Bound 3: N_w ≤ TO.card + Ex_w and E_w ≤ min nhw (v1Of w).r
    have hN_le : N_w ≤ TO.card + Ex_w := by
      have : TO.card + Ex_w = ∑ T ∈ TO, (1 + ((T.1 ∩ (W012 D)).card - 1)) := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      rw [this]; refine sum_le_sum fun T _ => ?_
      have hle := card_le_card (inter_subset_inter_left (s := T.1) (SubA2State.W012_hi_sub D)); omega
    have hE_le : E_w ≤ min (SubA2State.nhw D) (V1Rec.r ((v1Of D) w)) := le_min (card_le_card inter_subset_right)
      ((card_le_card inter_subset_left).trans (Nat.le_of_eq (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) w)))
    split_ifs with hle
    · have : min (min (SubA2State.nhw D) (V1Rec.r ((v1Of D) w))) ((SubA2State.nhw D) - tdo) = min (SubA2State.nhw D) (V1Rec.r ((v1Of D) w)) ∨
          min (min (SubA2State.nhw D) (V1Rec.r ((v1Of D) w))) ((SubA2State.nhw D) - tdo) = (SubA2State.nhw D) - tdo := min_choice _ _
      rcases this with h | h <;> rw [h] <;> omega
    · omega
  have hsum_w := sum_le_sum hper_w
  rw [sum_add_distrib] at hsum_w
  have hL : ∑ w ∈ (W34 D), (((nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012_hi D)).card +
      ∑ T ∈ (ti (M := (SubA2State.M D)) w).filter (fun T => (SubA2State.c D) T ∈ (O_cols D)), (T.1 ∩ (W012_hi D)).card : Nat) : Int) =
      (((sc D) 20 + (sc D) 18 : Nat) : Int) := by
    rw [← Nat.cast_sum, sum_add_distrib, ← (SubA2State.sc20_eq_sum_W34 D), ← h18_W34]
  have hR1 : ∑ w ∈ (W34 D), ((((ti (M := (SubA2State.M D)) w).filter (fun T => (SubA2State.c D) T ∈ (O_cols D))).card +
      ∑ T ∈ (ti (M := (SubA2State.M D)) w).filter (fun T => (SubA2State.c D) T ∈ (O_cols D)), ((T.1 ∩ (W012 D)).card - 1) : Nat) : Int) ≤
      ((∑ o ∈ (O_cols D), ((V4Rec.w34t ((v4Of D) o)) + ((V4Rec.cwCrt ((v4Of D) o)) - 1)) : Nat) : Int) := by
    rw [← Nat.cast_sum, sum_add_distrib, ← hw34t_sum, sum_add_distrib]
    exact_mod_cast Nat.add_le_add_left hextra_le _
  linarith

/-- `UB_CR_LO`, `UB_RW34_1..5`, `UB_RW012_1..5`, `UB_LP6`, `UB_CR1..5`, `UB_E012_2`, `UB_F_LO_CR`. -/
private lemma ub_rw_cr_sound :
    ((sc D) 1 + (∑ f ∈ (F_cols D), ((V3Rec.cwCr ((v3Of D) f)) - ((SubA2State.nhw D) - (V3Rec.py1 ((v3Of D) f))))) + (∑ o ∈ (O_cols D), (V4Rec.cwCrt ((v4Of D) o))) ≤
      2 * (3 - (SubA2State.nhw D)) + (sc D) 20 + (sc D) 18) ∧
    ((sc D) 20 ≤ (sc D) 1) ∧
    ((sc D) 20 + (sc D) 17 + (sc D) 18 ≤ 2 * (SubA2State.nhw D)) ∧
    ((sc D) 20 ≤ ∑ w ∈ (W34 D), min (SubA2State.nhw D) (V1Rec.r ((v1Of D) w))) ∧
    ((sc D) 1 ≤ (sc D) 20 + ∑ w ∈ (W012_lo D), min 2 (V0Rec.r ((v0Of D) w))) ∧
    ((sc D) 1 + (∑ f ∈ (F_cols D), (V3Rec.cwCrt ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.cwCrt ((v4Of D) o))) ≤
      (sc D) 20 + (sc D) 17 + (sc D) 18 + ∑ w ∈ (W012_lo D), min 2 ((V0Rec.r ((v0Of D) w)) + (V0Rec.td ((v0Of D) w)))) ∧
    ((sc D) 19 ≤ (if (SubA2State.nhw D) = 0 then 0 else if (SubA2State.nhw D) = 1 then 1 else 2) * (sc D) 0) ∧
    ((sc D) 19 ≤ 2 * (SubA2State.nhw D)) ∧
    ((sc D) 19 + (sc D) 20 ≤ ∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w))) ∧
    (2 * (sc D) 0 ≤ (sc D) 19 + ∑ w ∈ (W012_lo D), min 2 (V0Rec.r ((v0Of D) w))) ∧
    ((sc D) 1 ≤ ∑ w ∈ (W34 D), (V1Rec.r ((v1Of D) w))) ∧
    ((sc D) 1 ≤ ∑ w ∈ (W012 D), min 2 (V0Rec.r ((v0Of D) w))) ∧
    ((∑ f ∈ (F_cols D), (V3Rec.cwCrt ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.cwCrt ((v4Of D) o))) ≤ ∑ w ∈ (W012 D), min 2 (V0Rec.td ((v0Of D) w))) ∧
    ((sc D) 1 + (∑ f ∈ (F_cols D), (V3Rec.cwCrt ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.cwCrt ((v4Of D) o))) ≤
      ∑ w ∈ (W012 D), min 2 ((V0Rec.r ((v0Of D) w)) + (V0Rec.td ((v0Of D) w)))) ∧
    ((sc D) 1 + (∑ f ∈ (F_cols D), (V3Rec.cwCr ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.cwCr ((v4Of D) o))) + (V5Rec.cwCr (v5Of D)) ≤
      ∑ w ∈ (W012 D), min 2 ((V0Rec.r ((v0Of D) w)) + (V0Rec.ac ((v0Of D) w)) - 1 + (V0Rec.td ((v0Of D) w)))) ∧
    ((sc D) 1 ≤ ∑ w ∈ (W34 D), min 3 (V1Rec.r ((v1Of D) w))) ∧
    (2 * (sc D) 0 ≤ ∑ w ∈ (W012 D), min 2 (V0Rec.r ((v0Of D) w))) ∧
    ((sc D) 1 + (∑ f ∈ (F_cols D), ((V3Rec.cwCrt ((v3Of D) f)) + if (V3Rec.cwCrt ((v3Of D) f)) = 0 then ((V3Rec.w012t ((v3Of D) f)) + (V3Rec.py1 ((v3Of D) f)) - (SubA2State.nhw D)) else 0)) +
      (∑ o ∈ (O_cols D), (V4Rec.cwCrt ((v4Of D) o))) ≤ 2 * (SubA2State.nhw D) + ∑ w ∈ (W012_lo D), ((V0Rec.r ((v0Of D) w)) + (V0Rec.td ((v0Of D) w)))) := by
  have hnb_le_r : ∀ v : V, (nb (remaining (SubA2State.M D) (SubA2State.A D)) v).card = rdeg (SubA2State.M D) (SubA2State.A D) v :=
    fun v => nb_card (fun e he => pair2 (mem_sdiff.mp he).1) v
  -- Helper: lin_pack_cross on any subset U ⊆ W012 against W34!
  have hpack_UW34 : ∀ U : B, U ⊆ (W012 D) →
      (∑ u ∈ U, (nb (remaining (SubA2State.M D) (SubA2State.A D)) u ∩ (W34 D)).card) +
      (∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ U).card * (T.1 ∩ (W34 D)).card) +
      (∑ f ∈ (F_cols D), ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), (p.1 ∩ U).card * (p.1 ∩ (W34 D)).card) +
      (∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ U).card * (T.1 ∩ (W34 D)).card) ≤ 2 * U.card := fun U hU => by
    have hlin := lin_pack_cross (SubA2State.hL D) (SubA2State.hM D) ((SubA2State.disj_W012_W34 D).mono_left hU)
    rw [(SubA2State.card_W34 D), mul_comm] at hlin
    have hsp := suba2_sum_M_split (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (fun b => (b ∩ U).card * (b ∩ (W34 D)).card)
    rw [suba2_sum_I_split (SubA2State.F D), suba2_sum_I_split (SubA2State.F D)] at hsp
    have hR : (∑ u ∈ U, (nb (remaining (SubA2State.M D) (SubA2State.A D)) u ∩ (W34 D)).card) ≤
        ∑ e ∈ remaining (SubA2State.M D) (SubA2State.A D), (e ∩ U).card * (e ∩ (W34 D)).card := by
      rw [← (SubA2State.rem_cross_eq D) U (W34 D) ((SubA2State.disj_W012_W34 D).mono_left hU), card_eq_sum_ones]
      refine (sum_le_sum fun e he => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _)
      have h := (mem_filter.mp he).2; rw [h.1, h.2]
    dsimp only [F_cols, O_cols] at *; omega
  -- Helper: split (T ∩ W012).card = (T ∩ W012_hi).card + (T ∩ W012_lo).card
  have hW012_card_split : ∀ b : B, (b ∩ (W012 D)).card = (b ∩ (W012_hi D)).card + (b ∩ (W012_lo D)).card := fun b => by
    have hdisj : Disjoint (b ∩ (W012_hi D)) (b ∩ (W012_lo D)) := by
      rw [disjoint_left]; intro w h1 h2
      have a := (mem_filter.mp (mem_inter.mp h1).2).2; have c := (mem_filter.mp (mem_inter.mp h2).2).2; simp [a] at c
    rw [← card_union_of_disjoint hdisj]; congr 1; ext w; simp only [mem_union, mem_inter, W012_hi, W012_lo, mem_filter]; cases (V0Rec.isHi ((v0Of D) w)) <;> simp
  -- Helper: ∑_{w ∈ W012} (nb E w ∩ W012).card = 2 * sc 0
  have h2sc0 : ∑ w ∈ (W012 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card = 2 * (sc D) 0 := by
    have h1 : ∀ w ∈ (W012 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card =
        ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => w ∈ e ∧ (e ∩ (W012 D)).card = 2).card := fun w hw => by
      refine card_nbij (fun v => ({w, v} : B)) ?_ ?_ ?_
      · intro v hv; obtain ⟨hnb, hvW⟩ := mem_inter.mp hv
        have he := mem_nb.mp hnb; have hne := mem_pair_ne (mem_sdiff.mp he).1
        refine mem_filter.mpr ⟨he, by simp, ?_⟩
        rw [inter_eq_left.mpr (by intro z hz; rcases (show z = w ∨ z = v by simpa using hz) with rfl | rfl; exact hw; exact hvW), card_pair hne]
      · intro v1 hv1 v2 hv2 heq
        have hne1 := mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv1).1)).1
        dsimp only at heq; have hm : v1 ∈ ({w, v2} : B) := by rw [← heq]; simp
        exact (show v1 = w ∨ v1 = v2 by simpa using hm).resolve_left hne1.symm
      · intro e he; obtain ⟨heR, hwe, he2⟩ := mem_filter.mp he
        have hsub : e ⊆ (W012 D) := eq_of_subset_of_card_le (inter_subset_left : e ∩ (W012 D) ⊆ e) (by rw [he2, pair2 (mem_sdiff.mp heR).1]) ▸ inter_subset_right
        obtain ⟨v, hve, hne⟩ : ∃ v ∈ e, v ≠ w := by
          have : 0 < (e.erase w).card := by rw [card_erase_of_mem hwe, pair2 (mem_sdiff.mp heR).1]; omega
          obtain ⟨v, hv⟩ := card_pos.mp this; exact ⟨v, (mem_erase.mp hv).2, (mem_erase.mp hv).1⟩
        have heq : e = {w, v} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = v by simpa using hz) with rfl | rfl; exact hwe; exact hve)
          (by rw [card_pair hne.symm, pair2 (mem_sdiff.mp heR).1])).symm
        exact ⟨v, mem_inter.mpr ⟨mem_nb.mpr (heq ▸ heR), hsub hve⟩, heq.symm⟩
    rw [sum_congr rfl h1]
    have h2 := dbl_count_mem ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2) (W012 D) id; dsimp only [id_eq] at h2
    have h3 : ∑ w ∈ (W012 D), ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => w ∈ e ∧ (e ∩ (W012 D)).card = 2).card =
        ∑ w ∈ (W012 D), (((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2).filter fun e => w ∈ e).card :=
      sum_congr rfl fun w _ => by rw [filter_filter]; congr 1; ext e; simp [mem_filter]; tauto
    rw [h3, h2]
    calc ∑ e ∈ (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2, (e ∩ (W012 D)).card
        = ∑ _e ∈ (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2, 2 := sum_congr rfl fun e he => (mem_filter.mp he).2
      _ = 2 * (sc D) 0 := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
  -- Helper: per-w ∈ W012 cross-edge & cross-triple count ≤ min 2 ...
  have hcr_per_w : ∀ w ∈ (W012 D),
      (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card +
      ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D) ∪ (O_cols D) ∧ (T.1 ∩ (W34 D)).card = 1).card ≤ 2 := fun w hw => by
    have h := hpack_UW34 {w} (singleton_subset_iff.mpr hw)
    rw [sum_singleton, card_singleton, mul_one] at h
    have hT : ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D) ∪ (O_cols D) ∧ (T.1 ∩ (W34 D)).card = 1).card ≤
        (∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ {w}).card * (T.1 ∩ (W34 D)).card) +
        (∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ {w}).card * (T.1 ∩ (W34 D)).card) := by
      have hdisj : Disjoint (F_cols D) (O_cols D) := by
        rw [disjoint_left]; intro j h1 h2; exact (mem_sdiff.mp h1).2 (by simp only [O_cols, mem_insert, mem_singleton] at h2 ⊢; tauto)
      rw [← sum_union hdisj]
      have hpd : Set.PairwiseDisjoint (((F_cols D) ∪ (O_cols D) : Finset I) : Set I) (fun j => cblk (SubA2State.c D) j) := fun j1 _ j2 _ hne => by
        change Disjoint _ _; rw [disjoint_left]; intro T h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [← sum_biUnion hpd]
      have hsub : (ti (M := (SubA2State.M D)) w).filter (fun T => (SubA2State.c D) T ∈ (F_cols D) ∪ (O_cols D) ∧ (T.1 ∩ (W34 D)).card = 1) ⊆
          ((F_cols D) ∪ (O_cols D)).biUnion (fun j => cblk (SubA2State.c D) j) := fun T hT =>
        mem_biUnion.mpr ⟨(SubA2State.c D) T, (mem_filter.mp hT).2.1, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      rw [card_eq_sum_ones]
      refine (sum_le_sum fun T hT => ?_).trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _)
      have hwT : w ∈ T.1 := (mem_filter.mp (mem_filter.mp hT).1).2
      have h1 : (T.1 ∩ {w}).card = 1 := by rw [show T.1 ∩ {w} = {w} from by ext z; simp only [mem_inter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hwT, h⟩⟩, card_singleton]
      rw [h1, (mem_filter.mp hT).2.2]
    omega
  have hcwCrt_sum : ∀ U : B, U ⊆ (W012 D) →
      (∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ U).card * (T.1 ∩ (W34 D)).card) +
      (∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ U).card * (T.1 ∩ (W34 D)).card) =
      ∑ w ∈ U, ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D) ∪ (O_cols D) ∧ (T.1 ∩ (W34 D)).card = 1).card := fun U _ => by
    have hdisj : Disjoint (F_cols D) (O_cols D) := by
      rw [disjoint_left]; intro j h1 h2; exact (mem_sdiff.mp h1).2 (by simp only [O_cols, mem_insert, mem_singleton] at h2 ⊢; tauto)
    rw [← sum_union hdisj]
    have hpd : Set.PairwiseDisjoint (((F_cols D) ∪ (O_cols D) : Finset I) : Set I) (fun j => cblk (SubA2State.c D) j) := fun j1 _ j2 _ hne => by
      change Disjoint _ _; rw [disjoint_left]; intro T h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← sum_biUnion hpd]
    have hbi : ((F_cols D) ∪ (O_cols D)).biUnion (fun j => cblk (SubA2State.c D) j) =
        (univ : Finset ↑(Triples (SubA2State.M D))).filter fun T => (SubA2State.c D) T ∈ (F_cols D) ∪ (O_cols D) := by ext T; simp [cblk]
    rw [hbi]
    have hstep : ∀ T ∈ (univ : Finset ↑(Triples (SubA2State.M D))).filter fun T => (SubA2State.c D) T ∈ (F_cols D) ∪ (O_cols D),
        (T.1 ∩ U).card * (T.1 ∩ (W34 D)).card = ∑ w ∈ U, if w ∈ T.1 ∧ (T.1 ∩ (W34 D)).card = 1 then 1 else 0 := fun T hT => by
      have hne0 : (SubA2State.c D) T ≠ (SubA2State.c0 D) := fun h => by
        rcases mem_union.mp (mem_filter.mp hT).2 with hF | hO
        · exact (SubA2State.c0_not_F D) (h ▸ hF)
        · exact (SubA2State.c0_not_O D) (h ▸ hO)
      have hle1 := (SubA2State.triple_le1_W34 D) hne0
      interval_cases h34 : (T.1 ∩ (W34 D)).card
      · simp
      · simp only [mul_one, and_true]; rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext w; simp [mem_inter]; tauto
    rw [sum_congr rfl hstep, sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext T; simp [ti, mem_filter]; tauto
  have hcwCrt_all : (∑ f ∈ (F_cols D), (V3Rec.cwCrt ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.cwCrt ((v4Of D) o))) =
      (∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card) +
      (∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card) := by
    congr 1
    · exact sum_congr rfl fun f hf => ((SubA2State.v3Of_spec D) hf).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact sum_congr rfl fun o ho => ((SubA2State.v4Of_spec D) ho).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsc1_split : (sc D) 1 = (sc D) 20 + ∑ w ∈ (W012_lo D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card := by
    rw [(SubA2State.sc1_eq_sum_W012 D), (SubA2State.W012_split D)]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- UB_CR_LO
    have hlo := hpack_UW34 (W012_lo D) (filter_subset _ _)
    rw [(SubA2State.card_W012_lo D)] at hlo
    have hF_lo : ∀ f ∈ (F_cols D), (V3Rec.cwCr ((v3Of D) f)) - ((SubA2State.nhw D) - (V3Rec.py1 ((v3Of D) f))) ≤
        (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_lo D)).card * (T.1 ∩ (W34 D)).card) +
        (∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), (p.1 ∩ (W012_lo D)).card * (p.1 ∩ (W34 D)).card) := fun f hf => by
      have hs := ((SubA2State.v3Of_spec D) hf).2
      have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
      have hPs : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter fun p => p.2 = f := by
        ext p; simp only [ApNoX, mem_filter]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, h1, hx, h2⟩))⟩⟩
      have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) f) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
      have hcw_eq : (V3Rec.cwCr ((v3Of D) f)) =
          (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card +
           ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), (p.1 ∩ (W012_hi D)).card * (p.1 ∩ (W34 D)).card) +
          (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_lo D)).card * (T.1 ∩ (W34 D)).card +
           ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), (p.1 ∩ (W012_lo D)).card * (p.1 ∩ (W34 D)).card) := by
        dsimp only at hps; rw [hs.2.2.2.2.2.2.2.2.2.1, ← hps.2.2.2.2.1, hPs]
        change (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card) + (∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), (p.1 ∩ (W012 D)).card * (p.1 ∩ (W34 D)).card) = _
        have hT : ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card =
            ∑ T ∈ cblk (SubA2State.c D) f, ((T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card + (T.1 ∩ (W012_lo D)).card * (T.1 ∩ (W34 D)).card) :=
          sum_congr rfl fun T _ => by rw [hW012_card_split T.1, add_mul]
        have hP : ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), (p.1 ∩ (W012 D)).card * (p.1 ∩ (W34 D)).card =
            ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), ((p.1 ∩ (W012_hi D)).card * (p.1 ∩ (W34 D)).card + (p.1 ∩ (W012_lo D)).card * (p.1 ∩ (W34 D)).card) :=
          sum_congr rfl fun p _ => by rw [hW012_card_split p.1, add_mul]
        rw [hT, hP, sum_add_distrib, sum_add_distrib]; ring
      -- Bound hi part + py1 ≤ nhw (disjoint vertices in W012_hi all using color f!)
      have hhi_le : (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card) +
          (∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), (p.1 ∩ (W012_hi D)).card * (p.1 ∩ (W34 D)).card) ≤ (SubA2State.nhw D) - (V3Rec.py1 ((v3Of D) f)) := by
        -- Each vertex w ∈ W012_hi appears in at most one block/pair of color f!
        let S_blk := (W012_hi D).filter fun w => ∃ T ∈ cblk (SubA2State.c D) f, w ∈ T.1 ∧ (T.1 ∩ (W34 D)).card = 1
        let S_pcr := (W012_hi D).filter fun w => ∃ p ∈ (SubA2State.A D), p.2 = f ∧ w ∈ p.1 ∧ (p.1 ∩ (W34 D)).card = 1
        let S_py  := (W012_hi D).filter fun w => ∃ p ∈ (SubA2State.A D), p.2 = f ∧ w ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1
        have hd12 : Disjoint S_blk S_pcr := by
          rw [disjoint_left]; intro w h1 h2
          obtain ⟨T, hT, hwT, _⟩ := (mem_filter.mp h1).2; obtain ⟨p, hpA, hpf, hwp, _⟩ := (mem_filter.mp h2).2
          exact disjoint_left.mp (((SubA2State.hA D).1 p hpA).2 T ((mem_filter.mp hT).2.trans hpf.symm)) hwT hwp
        have hd13 : Disjoint S_blk S_py := by
          rw [disjoint_left]; intro w h1 h2
          obtain ⟨T, hT, hwT, _⟩ := (mem_filter.mp h1).2; obtain ⟨p, hpA, hpf, hwp, _⟩ := (mem_filter.mp h2).2
          exact disjoint_left.mp (((SubA2State.hA D).1 p hpA).2 T ((mem_filter.mp hT).2.trans hpf.symm)) hwT hwp
        have hd23 : Disjoint S_pcr S_py := by
          rw [disjoint_left]; intro w h1 h2
          obtain ⟨p1, hp1A, hp1f, hwp1, h34⟩ := (mem_filter.mp h1).2; obtain ⟨p2, hp2A, hp2f, hwp2, hY⟩ := (mem_filter.mp h2).2
          by_cases heq : p1 = p2
          · subst heq
            have h2 := pair2 ((SubA2State.hA D).1 p1 hp1A).1
            have hW1 : 1 ≤ (p1.1 ∩ (W012 D)).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨hwp1, (SubA2State.W012_hi_sub D) (mem_filter.mp h1).1⟩⟩
            have hdWY : Disjoint (p1.1 ∩ (W34 D)) (p1.1 ∩ (Y D)) := (SubA2State.disj_W34_Y D).mono inter_subset_right inter_subset_right
            have hdW0 : Disjoint (p1.1 ∩ (W012 D)) ((p1.1 ∩ (W34 D)) ∪ (p1.1 ∩ (Y D))) :=
              disjoint_union_right.mpr ⟨(SubA2State.disj_W012_W34 D).mono inter_subset_right inter_subset_right, (SubA2State.disj_W012_Y D).mono inter_subset_right inter_subset_right⟩
            have hu := card_le_card (union_subset (inter_subset_left : p1.1 ∩ (W012 D) ⊆ p1.1) (union_subset (inter_subset_left : p1.1 ∩ (W34 D) ⊆ p1.1) (inter_subset_left : p1.1 ∩ (Y D) ⊆ p1.1)))
            rw [card_union_of_disjoint hdW0, card_union_of_disjoint hdWY] at hu; omega
          · exact disjoint_left.mp (((SubA2State.hA D).2 p1 hp1A p2 hp2A heq).2 (hp1f.trans hp2f.symm)) hwp1 hwp2
        have htot := card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _) :
            (S_blk ∪ S_pcr) ∪ S_py ⊆ (W012_hi D))
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩), card_union_of_disjoint hd12] at htot
        have hblk : ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card ≤ S_blk.card := by
          have hEq : ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card =
              ∑ T ∈ (cblk (SubA2State.c D) f).filter (fun T => (T.1 ∩ (W34 D)).card = 1), (T.1 ∩ (W012_hi D)).card := by
            rw [sum_filter]; refine sum_congr rfl fun T hT => ?_
            have h1 := (SubA2State.triple_le1_W34 D) (fun h => (SubA2State.c0_not_F D) (by rwa [← (mem_filter.mp hT).2, h] at hf))
            interval_cases (T.1 ∩ (W34 D)).card <;> simp
          rw [hEq]
          have hpd : Set.PairwiseDisjoint ((((cblk (SubA2State.c D) f).filter fun T => (T.1 ∩ (W34 D)).card = 1) : Finset ↑(Triples (SubA2State.M D))) : Set ↑(Triples (SubA2State.M D))) (fun T => T.1 ∩ (W012_hi D)) :=
            fun T1 h1 T2 h2 hne => ((SubA2State.cblk_disj D) hne ((mem_filter.mp (mem_filter.mp h1).1).2.trans (mem_filter.mp (mem_filter.mp h2).1).2.symm)).mono inter_subset_left inter_subset_left
          rw [← card_biUnion hpd]
          exact card_le_card fun w hw => by
            obtain ⟨T, hT, hwT⟩ := mem_biUnion.mp hw
            exact mem_filter.mpr ⟨(mem_inter.mp hwT).2, T, (mem_filter.mp hT).1, (mem_inter.mp hwT).1, (mem_filter.mp hT).2⟩
        have hpcr : ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), (p.1 ∩ (W012_hi D)).card * (p.1 ∩ (W34 D)).card ≤ S_pcr.card := by
          have hEq : ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), (p.1 ∩ (W012_hi D)).card * (p.1 ∩ (W34 D)).card =
              ∑ p ∈ ((SubA2State.A D).filter fun p => p.2 = f).filter (fun p => (p.1 ∩ (W34 D)).card = 1), (p.1 ∩ (W012_hi D)).card := by
            symm; rw [sum_filter]; refine sum_congr rfl fun p hp => ?_
            have h2 := pair2 ((SubA2State.hA D).1 p (mem_filter.mp hp).1).1
            have hd : Disjoint (p.1 ∩ (W012_hi D)) (p.1 ∩ (W34 D)) := (SubA2State.disj_W012_W34 D).mono (inter_subset_right.trans (SubA2State.W012_hi_sub D)) inter_subset_right
            have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W012_hi D) ⊆ p.1) (inter_subset_left : p.1 ∩ (W34 D) ⊆ p.1))
            rw [card_union_of_disjoint hd] at hu
            by_cases h0 : (p.1 ∩ (W012_hi D)).card = 0
            · simp [h0]
            · have : (p.1 ∩ (W34 D)).card ≤ 1 := by omega
              interval_cases (p.1 ∩ (W34 D)).card <;> simp
          rw [hEq]
          have hpd : Set.PairwiseDisjoint (((((SubA2State.A D).filter fun p => p.2 = f).filter fun p => (p.1 ∩ (W34 D)).card = 1) : Finset Entry) : Set Entry) (fun p => p.1 ∩ (W012_hi D)) :=
            fun p1 h1 p2 h2 hne => (((SubA2State.hA D).2 p1 (mem_filter.mp (mem_filter.mp h1).1).1 p2 (mem_filter.mp (mem_filter.mp h2).1).1 hne).2
              ((mem_filter.mp (mem_filter.mp h1).1).2.trans (mem_filter.mp (mem_filter.mp h2).1).2.symm)).mono inter_subset_left inter_subset_left
          rw [← card_biUnion hpd]
          exact card_le_card fun w hw => by
            obtain ⟨p, hp, hwp⟩ := mem_biUnion.mp hw
            exact mem_filter.mpr ⟨(mem_inter.mp hwp).2, p, (mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp (mem_filter.mp hp).1).2, (mem_inter.mp hwp).1, (mem_filter.mp hp).2⟩
        have hpy : (V3Rec.py1 ((v3Of D) f)) ≤ S_py.card := by
          have hpy1_eq : (V3Rec.py1 ((v3Of D) f)) = (((SubA2State.A D).filter fun p => p.2 = f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card := by
            rw [← hPs]; exact hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          rw [hpy1_eq]
          refine card_le_card_of_injOn (fun p => if h : (p.1 ∩ (W012 D)).Nonempty then Classical.choose h else (SubA2State.x D)) ?_ ?_
          · intro p hp
            obtain ⟨hp1, hw1, hy1⟩ := mem_filter.mp hp; obtain ⟨hpA, hpf⟩ := mem_filter.mp hp1
            have hne : (p.1 ∩ (W012 D)).Nonempty := card_pos.mp (by omega)
            dsimp only; rw [dif_pos hne]; have hw := Classical.choose_spec hne
            obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (p.1 ∩ (Y D)).card by omega)
            have hwy_ne : Classical.choose hne ≠ y := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) (mem_inter.mp hw).2 (e ▸ (mem_inter.mp hy).2)
            have hpeq : p.1 = {Classical.choose hne, y} := (eq_of_subset_of_card_le (by intro v hv; rcases (show v = _ ∨ v = _ by simpa using hv) with rfl | rfl; exact (mem_inter.mp hw).1; exact (mem_inter.mp hy).1)
              (by rw [card_pair hwy_ne, pair2 ((SubA2State.hA D).1 p hpA).1])).symm
            have hpA' : (({Classical.choose hne, y} : B), f) ∈ (SubA2State.A D) := by rwa [← hpeq, ← hpf]
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp hw).2, ((SubA2State.wy_f_pair_props D) (mem_inter.mp hw).2 (mem_inter.mp hy).2 hf hpA').1⟩, p, hpA, hpf, (mem_inter.mp hw).1, hy1⟩
          · intro p1 h1 p2 h2 heq
            have hne1 : (p1.1 ∩ (W012 D)).Nonempty := card_pos.mp (by have := (mem_filter.mp h1).2.1; omega)
            have hne2 : (p2.1 ∩ (W012 D)).Nonempty := card_pos.mp (by have := (mem_filter.mp h2).2.1; omega)
            dsimp only at heq; rw [dif_pos hne1, dif_pos hne2] at heq; by_contra hpne
            exact disjoint_left.mp (((SubA2State.hA D).2 p1 (mem_filter.mp (mem_filter.mp h1).1).1 p2 (mem_filter.mp (mem_filter.mp h2).1).1 hpne).2
              ((mem_filter.mp (mem_filter.mp h1).1).2.trans (mem_filter.mp (mem_filter.mp h2).1).2.symm))
              (mem_inter.mp (Classical.choose_spec hne1)).1 (heq ▸ (mem_inter.mp (Classical.choose_spec hne2)).1)
        change S_blk.card + S_pcr.card + S_py.card ≤ (SubA2State.nhw D) at htot; omega
      omega
    have hO_split : ∑ o ∈ (O_cols D), (V4Rec.cwCrt ((v4Of D) o)) = (sc D) 18 +
        ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_lo D)).card * (T.1 ∩ (W34 D)).card := by
      have h1 : ∀ o ∈ (O_cols D), (V4Rec.cwCrt ((v4Of D) o)) =
          (∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card) +
          (∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_lo D)).card * (T.1 ∩ (W34 D)).card) := fun o ho => by
        have hco : (V4Rec.cwCrt ((v4Of D) o)) = ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card := ((SubA2State.v4Of_spec D) ho).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [hco, ← sum_add_distrib]
        exact sum_congr rfl fun T _ => by rw [hW012_card_split T.1, add_mul]
      rw [sum_congr rfl h1, sum_add_distrib]; rfl
    have hF_sum := sum_le_sum hF_lo
    rw [sum_add_distrib] at hF_sum; omega
  · -- UB_RW34_1
    omega
  · -- UB_RW34_2
    have h := hpack_UW34 (W012_hi D) (SubA2State.W012_hi_sub D); change (sc D) 20 + (sc D) 17 + _ + (sc D) 18 ≤ 2 * (SubA2State.nhw D) at h; omega
  · -- UB_RW34_3
    rw [(SubA2State.sc20_eq_sum_W34 D)]
    exact sum_le_sum fun w _ => le_min (card_le_card inter_subset_right) ((card_le_card inter_subset_left).trans (Nat.le_of_eq (hnb_le_r w)))
  · -- UB_RW34_4
    rw [hsc1_split]; refine Nat.add_le_add_left (sum_le_sum fun w _ => le_min ?_ ?_) _
    · exact (card_le_card inter_subset_right).trans (Nat.le_of_eq (SubA2State.card_W34 D))
    · exact (card_le_card inter_subset_left).trans (Nat.le_of_eq (hnb_le_r w))
  · -- UB_RW34_5
    have hcw_split : (∑ f ∈ (F_cols D), (V3Rec.cwCrt ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.cwCrt ((v4Of D) o))) =
        (sc D) 17 + (sc D) 18 + ((∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_lo D)).card * (T.1 ∩ (W34 D)).card) +
          (∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_lo D)).card * (T.1 ∩ (W34 D)).card)) := by
      rw [hcwCrt_all]
      have hF : ∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card =
          (sc D) 17 + ∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_lo D)).card * (T.1 ∩ (W34 D)).card := by
        have h17 : (sc D) 17 = ∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card := rfl
        rw [h17, ← sum_add_distrib]
        exact sum_congr rfl fun f _ => by rw [← sum_add_distrib]; exact sum_congr rfl fun T _ => by rw [hW012_card_split T.1, add_mul]
      have hO : ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card =
          (sc D) 18 + ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_lo D)).card * (T.1 ∩ (W34 D)).card := by
        have h18 : (sc D) 18 = ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card := rfl
        rw [h18, ← sum_add_distrib]
        exact sum_congr rfl fun o _ => by rw [← sum_add_distrib]; exact sum_congr rfl fun T _ => by rw [hW012_card_split T.1, add_mul]
      omega
    rw [add_assoc ((sc D) 1), hcw_split, hsc1_split, hcwCrt_sum (W012_lo D) (filter_subset _ _)]
    have hsum : (∑ w ∈ (W012_lo D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card) +
        (∑ w ∈ (W012_lo D), ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D) ∪ (O_cols D) ∧ (T.1 ∩ (W34 D)).card = 1).card) ≤
        ∑ w ∈ (W012_lo D), min 2 ((V0Rec.r ((v0Of D) w)) + (V0Rec.td ((v0Of D) w))) := by
      rw [← sum_add_distrib]; refine sum_le_sum fun w hw => le_min (hcr_per_w w (filter_subset _ _ hw)) ?_
      exact Nat.add_le_add ((card_le_card inter_subset_left).trans (Nat.le_of_eq (hnb_le_r w))) ((card_filter_le _ _).trans (Nat.le_of_eq (ti_card _)))
    omega
  · -- UB_RW012_1
    have h2 : (sc D) 19 ≤ 2 * (sc D) 0 := by
      have := (SubA2State.W012_split D) (fun w => (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card)
      rw [h2sc0] at this; change 2 * (sc D) 0 = (sc D) 19 + _ at this; omega
    have h1 : (SubA2State.nhw D) = 1 → (sc D) 19 ≤ (sc D) 0 := fun hnhw => by
      obtain ⟨w0, hw0⟩ := card_eq_one.mp hnhw
      change ∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card ≤ (sc D) 0
      rw [hw0, sum_singleton]
      have hw0W : w0 ∈ (W012 D) := (SubA2State.W012_hi_sub D) (by rw [hw0]; simp)
      refine card_le_card_of_injOn (fun v => ({w0, v} : B)) ?_ ?_
      · intro v hv; obtain ⟨hnb, hvW⟩ := mem_inter.mp hv
        have he := mem_nb.mp hnb; have hne := mem_pair_ne (mem_sdiff.mp he).1
        refine mem_filter.mpr ⟨he, ?_⟩
        rw [inter_eq_left.mpr (by intro z hz; rcases (show z = w0 ∨ z = v by simpa using hz) with rfl | rfl; exact hw0W; exact hvW), card_pair hne]
      · intro v1 hv1 v2 hv2 heq
        have hne1 := mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv1).1)).1
        dsimp only at heq; have hm : v1 ∈ ({w0, v2} : B) := by rw [← heq]; simp
        exact (show v1 = w0 ∨ v1 = v2 by simpa using hm).resolve_left hne1.symm
    split_ifs with h0 h1'
    · rw [zero_mul]; have hemp := card_eq_zero.mp h0; change ∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card ≤ 0; rw [hemp, sum_empty]
    · rw [one_mul]; exact h1 h1'
    · exact h2
  · -- UB_RW012_2
    calc (sc D) 19 = ∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card := rfl
      _ ≤ ∑ _w ∈ (W012_hi D), 2 := sum_le_sum fun w hw => by
          have hsub : nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D) ⊆ (W012 D).erase w := fun v hv =>
            mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv).1)).1).symm, (mem_inter.mp hv).2⟩
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem ((SubA2State.W012_hi_sub D) hw), (SubA2State.card_W012 D)])
      _ = 2 * (SubA2State.nhw D) := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
  · -- UB_RW012_3
    change (∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card) +
      (∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card) ≤ _
    rw [← sum_add_distrib]; refine sum_le_sum fun w _ => ?_
    rw [← card_union_of_disjoint ((SubA2State.disj_W012_W34 D).mono inter_subset_right inter_subset_right)]
    exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans (Nat.le_of_eq (hnb_le_r w))
  · -- UB_RW012_4
    rw [← h2sc0, (SubA2State.W012_split D)]; refine Nat.add_le_add_left (sum_le_sum fun w hw => le_min ?_ ?_) _
    · have hsub : nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D) ⊆ (W012 D).erase w := fun v hv =>
        mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv).1)).1).symm, (mem_inter.mp hv).2⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem (filter_subset _ _ hw), (SubA2State.card_W012 D)])
    · exact (card_le_card inter_subset_left).trans (Nat.le_of_eq (hnb_le_r w))
  · -- UB_LP6
    rw [(SubA2State.sc1_eq_sum_W34 D)]; exact sum_le_sum fun w _ => (card_le_card inter_subset_left).trans (Nat.le_of_eq (hnb_le_r w))
  · -- UB_CR1
    rw [(SubA2State.sc1_eq_sum_W012 D)]; refine sum_le_sum fun w _ => le_min ?_ ?_
    · exact (card_le_card inter_subset_right).trans (Nat.le_of_eq (SubA2State.card_W34 D))
    · exact (card_le_card inter_subset_left).trans (Nat.le_of_eq (hnb_le_r w))
  · -- UB_CR2
    rw [hcwCrt_all, hcwCrt_sum (W012 D) Subset.rfl]
    exact sum_le_sum fun w hw => le_min (by have := hcr_per_w w hw; omega) ((card_filter_le _ _).trans (Nat.le_of_eq (ti_card _)))
  · -- UB_CR3
    rw [add_assoc ((sc D) 1), hcwCrt_all, hcwCrt_sum (W012 D) Subset.rfl, (SubA2State.sc1_eq_sum_W012 D), ← sum_add_distrib]
    exact sum_le_sum fun w hw => le_min (hcr_per_w w hw)
      (Nat.add_le_add ((card_le_card inter_subset_left).trans (Nat.le_of_eq (hnb_le_r w))) ((card_filter_le _ _).trans (Nat.le_of_eq (ti_card _))))
  · -- UB_CR4
    have hL : (sc D) 1 + (∑ f ∈ (F_cols D), (V3Rec.cwCr ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.cwCr ((v4Of D) o))) + (V5Rec.cwCr (v5Of D)) ≤
        ∑ w ∈ (W012 D), ((nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card +
          ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D) ∪ (O_cols D) ∧ (T.1 ∩ (W34 D)).card = 1).card +
          (((SubA2State.A D).filter fun p => w ∈ p.1 ∧ (p.1 ∩ (W34 D)).card = 1).card)) := by
      have hP : (∑ f ∈ (F_cols D), (V3Rec.cwCr ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.cwCr ((v4Of D) o))) + (V5Rec.cwCr (v5Of D)) =
          ((∑ f ∈ (F_cols D), (V3Rec.cwCrt ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.cwCrt ((v4Of D) o)))) +
          ∑ p ∈ (SubA2State.A D), (p.1 ∩ (W012 D)).card * (p.1 ∩ (W34 D)).card := by
        -- Use ub_lp2_sound style split!
        have hF : ∑ f ∈ (F_cols D), (V3Rec.cwCr ((v3Of D) f)) = (∑ f ∈ (F_cols D), (V3Rec.cwCrt ((v3Of D) f))) +
            ∑ f ∈ (F_cols D), ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), (p.1 ∩ (W012 D)).card * (p.1 ∩ (W34 D)).card := by
          rw [← sum_add_distrib]; refine sum_congr rfl fun f hf => ?_
          have hs := ((SubA2State.v3Of_spec D) hf).2
          have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
          have hPs : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter fun p => p.2 = f := by
            ext p; simp only [ApNoX, mem_filter]
            exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, h1, hx, h2⟩))⟩⟩
          have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) f) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
          dsimp only at hps; rw [hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hps.2.2.2.2.1, hPs]; rfl
        have hO : ∑ o ∈ (O_cols D), (V4Rec.cwCr ((v4Of D) o)) = (∑ o ∈ (O_cols D), (V4Rec.cwCrt ((v4Of D) o))) +
            ∑ o ∈ (O_cols D), ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = o), (p.1 ∩ (W012 D)).card * (p.1 ∩ (W34 D)).card := by
          rw [← sum_add_distrib]; refine sum_congr rfl fun o ho => ?_
          have hs := ((SubA2State.v4Of_spec D) ho).2
          obtain ⟨w_o, hw_o, hnot, hfilt⟩ := (SubA2State.filter_Ao_eq D) ho
          have hxw0 : (({(SubA2State.x D), w_o} : B) ∩ (W34 D)).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv; obtain ⟨h1, h2⟩ := mem_inter.mp hv
            rcases (show v = (SubA2State.x D) ∨ v = w_o by simpa using h1) with rfl | rfl; exact (SubA2State.x_not_W34 D) h2; exact disjoint_left.mp (SubA2State.disj_W012_W34 D) hw_o h2
          have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) o) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
          dsimp only at hps; rw [hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfilt, sum_insert hnot, hxw0, mul_zero, zero_add, ← hps.2.2.2.2.1]; rfl
        have hC0 : (V5Rec.cwCr (v5Of D)) = ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = (SubA2State.c0 D)), (p.1 ∩ (W012 D)).card * (p.1 ∩ (W34 D)).card := by
          rw [(SubA2State.v5Of_spec D).2.2.2.2.1]; symm; refine sum_eq_zero fun p hp => ?_
          have hdisj := ((SubA2State.hA D).1 p (mem_filter.mp hp).1).2 (SubA2Frame.Tx (SubA2State.F D)) ((SubA2Frame.hTxc (SubA2State.F D)).trans (mem_filter.mp hp).2.symm)
          have : (p.1 ∩ (W34 D)).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
            have hT : v ∈ (SubA2Frame.Tx (SubA2State.F D)).1 := by rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; have hv2 := (mem_inter.mp hv).2; simp only [W34, mem_insert, mem_singleton] at hv2; rcases hv2 with rfl | rfl <;> simp
            exact disjoint_left.mp hdisj hT (mem_inter.mp hv).1
          simp [this]
        have hAall : ∑ p ∈ (SubA2State.A D), (p.1 ∩ (W012 D)).card * (p.1 ∩ (W34 D)).card =
            (∑ f ∈ (F_cols D), ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), (p.1 ∩ (W012 D)).card * (p.1 ∩ (W34 D)).card) +
            (∑ o ∈ (O_cols D), ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = o), (p.1 ∩ (W012 D)).card * (p.1 ∩ (W34 D)).card) +
            ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = (SubA2State.c0 D)), (p.1 ∩ (W012 D)).card * (p.1 ∩ (W34 D)).card := by
          have hpd : Set.PairwiseDisjoint ((univ : Finset I) : Set I) (fun j => (SubA2State.A D).filter fun p => p.2 = j) := fun j1 _ j2 _ hne => by
            change Disjoint _ _; rw [disjoint_left]; intro p h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
          have hall : ∑ p ∈ (SubA2State.A D), (p.1 ∩ (W012 D)).card * (p.1 ∩ (W34 D)).card =
              ∑ j : I, ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = j), (p.1 ∩ (W012 D)).card * (p.1 ∩ (W34 D)).card := by
            rw [← sum_biUnion hpd]; congr 1; ext p; simp
          rw [hall]; exact suba2_sum_I_split (SubA2State.F D) _
        omega
      rw [show (sc D) 1 + (∑ f ∈ (F_cols D), (V3Rec.cwCr ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.cwCr ((v4Of D) o))) + (V5Rec.cwCr (v5Of D)) =
            (sc D) 1 + ((∑ f ∈ (F_cols D), (V3Rec.cwCr ((v3Of D) f))) + (∑ o ∈ (O_cols D), (V4Rec.cwCr ((v4Of D) o))) + (V5Rec.cwCr (v5Of D))) by omega,
          hP, hcwCrt_all, hcwCrt_sum (W012 D) Subset.rfl, (SubA2State.sc1_eq_sum_W012 D)]
      have hA_eq : ∑ p ∈ (SubA2State.A D), (p.1 ∩ (W012 D)).card * (p.1 ∩ (W34 D)).card =
          ∑ w ∈ (W012 D), ((SubA2State.A D).filter fun p => w ∈ p.1 ∧ (p.1 ∩ (W34 D)).card = 1).card := by
        have h1 : ∀ p ∈ (SubA2State.A D), (p.1 ∩ (W012 D)).card * (p.1 ∩ (W34 D)).card = ∑ w ∈ (W012 D), if w ∈ p.1 ∧ (p.1 ∩ (W34 D)).card = 1 then 1 else 0 := fun p hp => by
          have h2 := pair2 ((SubA2State.hA D).1 p hp).1
          have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W012 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (W34 D) ⊆ p.1))
          rw [card_union_of_disjoint ((SubA2State.disj_W012_W34 D).mono inter_subset_right inter_subset_right)] at hu
          by_cases h0 : (p.1 ∩ (W012 D)).card = 0
          · simp only [h0, zero_mul]; symm; refine sum_eq_zero fun w hw => ?_
            have : w ∉ p.1 := fun h => by have := card_pos.mpr ⟨w, mem_inter.mpr ⟨h, hw⟩⟩; omega
            simp [this]
          · have : (p.1 ∩ (W34 D)).card ≤ 1 := by omega
            interval_cases h34 : (p.1 ∩ (W34 D)).card
            · simp
            · simp only [mul_one, and_true]; rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext w; simp [mem_inter]; tauto
        rw [sum_congr rfl h1, sum_comm]
        exact sum_congr rfl fun w _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      rw [hA_eq, ← add_assoc, ← sum_add_distrib, ← sum_add_distrib]
    refine hL.trans (sum_le_sum fun w hw => le_min ?_ ?_)
    · have hlin := lin_pack_cross (SubA2State.hL D) (SubA2State.hM D) ((SubA2State.disj_W012_W34 D).mono_left (singleton_subset_iff.mpr hw))
      rw [card_singleton, one_mul, (SubA2State.card_W34 D)] at hlin
      have hsp := suba2_sum_M_split (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (fun b => (b ∩ {w}).card * (b ∩ (W34 D)).card)
      have hR : (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card ≤ ∑ e ∈ remaining (SubA2State.M D) (SubA2State.A D), (e ∩ {w}).card * (e ∩ (W34 D)).card := by
        have h := (SubA2State.rem_cross_eq D) {w} (W34 D) ((SubA2State.disj_W012_W34 D).mono_left (singleton_subset_iff.mpr hw))
        rw [sum_singleton] at h; rw [← h, card_eq_sum_ones]
        refine (sum_le_sum fun e he => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _)
        have h := (mem_filter.mp he).2; rw [h.1, h.2]
      have hT : ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D) ∪ (O_cols D) ∧ (T.1 ∩ (W34 D)).card = 1).card ≤
          ∑ j : I, ∑ T ∈ cblk (SubA2State.c D) j, (T.1 ∩ {w}).card * (T.1 ∩ (W34 D)).card := by
        rw [(SubA2State.sum_cblk_all D), card_eq_sum_ones]
        refine (sum_le_sum fun T hT => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _)
        have hwT : w ∈ T.1 := (mem_filter.mp (mem_filter.mp hT).1).2
        rw [show T.1 ∩ {w} = {w} from by ext z; simp only [mem_inter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hwT, h⟩⟩, card_singleton, (mem_filter.mp hT).2.2]
      have hA : ((SubA2State.A D).filter fun p => w ∈ p.1 ∧ (p.1 ∩ (W34 D)).card = 1).card ≤
          ∑ j : I, ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = j), (p.1 ∩ {w}).card * (p.1 ∩ (W34 D)).card := by
        have hpd : Set.PairwiseDisjoint ((univ : Finset I) : Set I) (fun j => (SubA2State.A D).filter fun p => p.2 = j) := fun j1 _ j2 _ hne => by
          change Disjoint _ _; rw [disjoint_left]; intro p h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        rw [← sum_biUnion hpd]
        have hbi : (univ : Finset I).biUnion (fun j => (SubA2State.A D).filter fun p => p.2 = j) = (SubA2State.A D) := by ext p; simp
        rw [hbi, card_eq_sum_ones]
        refine (sum_le_sum fun p hp => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _)
        rw [show p.1 ∩ {w} = {w} from by ext z; simp only [mem_inter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ (mem_filter.mp hp).2.1, h⟩⟩, card_singleton, (mem_filter.mp hp).2.2]
      omega
    · have h1 : (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card ≤ (V0Rec.r ((v0Of D) w)) := (card_le_card inter_subset_left).trans (Nat.le_of_eq (hnb_le_r w))
      have h2 : ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D) ∪ (O_cols D) ∧ (T.1 ∩ (W34 D)).card = 1).card ≤ (V0Rec.td ((v0Of D) w)) := (card_filter_le _ _).trans (Nat.le_of_eq (ti_card _))
      have h3 : ((SubA2State.A D).filter fun p => w ∈ p.1 ∧ (p.1 ∩ (W34 D)).card = 1).card ≤ (V0Rec.ac ((v0Of D) w)) - 1 := by
        have hxw : ∃ o, (({(SubA2State.x D), w} : B), o) ∈ (SubA2State.A D) := by
          simp only [W012, mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl; exact ⟨(SubA2Frame.i0 (SubA2State.F D)), (SubA2Frame.hp0 (SubA2State.F D))⟩; exact ⟨(SubA2Frame.i1 (SubA2State.F D)), (SubA2Frame.hp1 (SubA2State.F D))⟩; exact ⟨(SubA2Frame.i2 (SubA2State.F D)), (SubA2Frame.hp2 (SubA2State.F D))⟩
        obtain ⟨ow, hpow⟩ := hxw
        have hmem : (({(SubA2State.x D), w} : B), ow) ∈ (SubA2State.A D).filter fun p => w ∈ p.1 := mem_filter.mpr ⟨hpow, by simp⟩
        have hsub : (SubA2State.A D).filter (fun p => w ∈ p.1 ∧ (p.1 ∩ (W34 D)).card = 1) ⊆ ((SubA2State.A D).filter fun p => w ∈ p.1).erase (({(SubA2State.x D), w} : B), ow) := fun p hp => by
          refine mem_erase.mpr ⟨fun heq => ?_, mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩⟩
          have h34 := (mem_filter.mp hp).2.2; rw [heq] at h34; dsimp only at h34
          have h0 : (({(SubA2State.x D), w} : B) ∩ (W34 D)).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv; obtain ⟨a, b⟩ := mem_inter.mp hv
            rcases (show v = (SubA2State.x D) ∨ v = w by simpa using a) with rfl | rfl; exact (SubA2State.x_not_W34 D) b; exact disjoint_left.mp (SubA2State.disj_W012_W34 D) hw b
          omega
        have hle := card_le_card hsub; rw [card_erase_of_mem hmem] at hle; change _ ≤ ((SubA2State.A D).filter fun p => w ∈ p.1).card - 1; exact hle
      have hac1 : 1 ≤ (V0Rec.ac ((v0Of D) w)) := by
        have hxw : ∃ o, (({(SubA2State.x D), w} : B), o) ∈ (SubA2State.A D) := by
          simp only [W012, mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl; exact ⟨(SubA2Frame.i0 (SubA2State.F D)), (SubA2Frame.hp0 (SubA2State.F D))⟩; exact ⟨(SubA2Frame.i1 (SubA2State.F D)), (SubA2Frame.hp1 (SubA2State.F D))⟩; exact ⟨(SubA2Frame.i2 (SubA2State.F D)), (SubA2Frame.hp2 (SubA2State.F D))⟩
        obtain ⟨ow, hpow⟩ := hxw
        exact card_pos.mpr ⟨_, mem_filter.mpr ⟨hpow, by simp⟩⟩
      omega
  · -- UB_CR5
    rw [(SubA2State.sc1_eq_sum_W34 D)]; refine sum_le_sum fun w _ => le_min ?_ ?_
    · exact (card_le_card inter_subset_right).trans (Nat.le_of_eq (SubA2State.card_W012 D))
    · exact (card_le_card inter_subset_left).trans (Nat.le_of_eq (hnb_le_r w))
  · -- UB_E012_2
    rw [← h2sc0]; refine sum_le_sum fun w hw => le_min ?_ ?_
    · have hsub : nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D) ⊆ (W012 D).erase w := fun v hv =>
        mem_erase.mpr ⟨(mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv).1)).1).symm, (mem_inter.mp hv).2⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hw, (SubA2State.card_W012 D)])
    · exact (card_le_card inter_subset_left).trans (Nat.le_of_eq (hnb_le_r w))
  · -- UB_F_LO_CR
    have hhi := hpack_UW34 (W012_hi D) (SubA2State.W012_hi_sub D)
    change (sc D) 20 + (sc D) 17 + _ + (sc D) 18 ≤ 2 * (SubA2State.nhw D) at hhi
    have hlo_F : ∀ f ∈ (F_cols D),
        (if (V3Rec.cwCrt ((v3Of D) f)) = 0 then (V3Rec.w012t ((v3Of D) f)) + (V3Rec.py1 ((v3Of D) f)) - (SubA2State.nhw D) else 0) +
        (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_lo D)).card * (T.1 ∩ (W34 D)).card) ≤
        ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_lo D)).card := fun f hf => by
      by_cases h0 : (V3Rec.cwCrt ((v3Of D) f)) = 0
      · rw [if_pos h0]
        have hlo0 : ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_lo D)).card * (T.1 ∩ (W34 D)).card = 0 := by
          have hall : (V3Rec.cwCrt ((v3Of D) f)) = ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card := ((SubA2State.v3Of_spec D) hf).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [h0] at hall
          have hle : ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_lo D)).card * (T.1 ∩ (W34 D)).card ≤
              ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card :=
            sum_le_sum fun T _ => Nat.mul_le_mul_right _ (card_le_card (inter_subset_inter_left (filter_subset _ _)))
          omega
        rw [hlo0, add_zero]
        have hhi_f := (SubA2State.f_cblk_hi_le_nhw_sub_py1 D) hf (W012_hi D) Subset.rfl (fun _ => True)
        simp only [filter_true] at hhi_f
        have hpy : (V3Rec.py1 ((v3Of D) f)) ≤ (SubA2State.nhw D) := by
          have hle := (SubA2State.hg3_mem D) ((finEnum (F_cols D) (SubA2State.card_F D)).symm ⟨f, hf⟩)
          have : (g3 D) ((finEnum (F_cols D) (SubA2State.card_F D)).symm ⟨f, hf⟩) = (v3Of D) f := by unfold g3; simp
          rw [this] at hle; exact Nat.ble_eq.mp (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hle).2).1
        have hsp : (V3Rec.w012t ((v3Of D) f)) = (∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_hi D)).card) + ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_lo D)).card := by
          rw [(SubA2State.v3_w012t_eq D) hf, ← sum_add_distrib]; exact sum_congr rfl fun T _ => hW012_card_split T.1
        omega
      · rw [if_neg h0, zero_add]
        refine sum_le_sum fun T hT => ?_
        have h1 := (SubA2State.triple_le1_W34 D) (fun h => (SubA2State.c0_not_F D) (by rwa [← (mem_filter.mp hT).2, h] at hf))
        exact (Nat.mul_le_mul_left _ h1).trans (by omega)
    have hlo_O : ∀ o ∈ (O_cols D),
        ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_lo D)).card * (T.1 ∩ (W34 D)).card ≤
        ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_lo D)).card := fun o ho => sum_le_sum fun T hT => by
      have h1 := (SubA2State.triple_le1_W34 D) (fun h => (SubA2State.c0_not_O D) (by rwa [← (mem_filter.mp hT).2, h] at ho))
      exact (Nat.mul_le_mul_left _ h1).trans (by omega)
    have hlo_td : (∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_lo D)).card) +
        (∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_lo D)).card) ≤ ∑ w ∈ (W012_lo D), (V0Rec.td ((v0Of D) w)) := by
      rw [(SubA2State.sum_cblk_inter_eq_sum_ti D) (F_cols D) (W012_lo D), (SubA2State.sum_cblk_inter_eq_sum_ti D) (O_cols D) (W012_lo D), ← sum_add_distrib]
      refine sum_le_sum fun w _ => ?_
      have hd : Disjoint ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (F_cols D)) ((ti (M := (SubA2State.M D)) w).filter fun T => (SubA2State.c D) T ∈ (O_cols D)) := by
        rw [disjoint_left]; intro T h1 h2; have h2' := (mem_filter.mp h2).2; exact (mem_sdiff.mp (mem_filter.mp h1).2).2 (by simp only [O_cols, mem_insert, mem_singleton] at h2' ⊢; tauto)
      rw [← card_union_of_disjoint hd]; exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (Nat.le_of_eq (ti_card w))
    have hlo_r : ∑ w ∈ (W012_lo D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card ≤ ∑ w ∈ (W012_lo D), (V0Rec.r ((v0Of D) w)) :=
      sum_le_sum fun w _ => (card_le_card inter_subset_left).trans (Nat.le_of_eq (hnb_le_r w))
    have hF_split : ∑ f ∈ (F_cols D), (V3Rec.cwCrt ((v3Of D) f)) = (sc D) 17 + ∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_lo D)).card * (T.1 ∩ (W34 D)).card := by
      have h17 : (sc D) 17 = ∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card := rfl
      rw [h17, ← sum_add_distrib]
      exact sum_congr rfl fun f hf => by
        have hcf : (V3Rec.cwCrt ((v3Of D) f)) = ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card := ((SubA2State.v3Of_spec D) hf).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [hcf, ← sum_add_distrib]
        exact sum_congr rfl fun T _ => by rw [hW012_card_split T.1, add_mul]
    have hO_split : ∑ o ∈ (O_cols D), (V4Rec.cwCrt ((v4Of D) o)) = (sc D) 18 + ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_lo D)).card * (T.1 ∩ (W34 D)).card := by
      have h18 : (sc D) 18 = ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card := rfl
      rw [h18, ← sum_add_distrib]
      exact sum_congr rfl fun o ho => by
        have hco : (V4Rec.cwCrt ((v4Of D) o)) = ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012 D)).card * (T.1 ∩ (W34 D)).card := ((SubA2State.v4Of_spec D) ho).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [hco, ← sum_add_distrib]
        exact sum_congr rfl fun T _ => by rw [hW012_card_split T.1, add_mul]
    have hFsum := sum_le_sum hlo_F; rw [sum_add_distrib] at hFsum
    have hOsum := sum_le_sum hlo_O
    rw [sum_add_distrib, sum_add_distrib] at *
    omega

/-- `UB_WHI_Y1` and `UB_WHI_Y2`. -/
private lemma ub_whi_y_sound :
    ((∑ w ∈ (W012_hi D), ((V0Rec.r ((v0Of D) w)) + (V0Rec.td ((v0Of D) w)) + (V0Rec.qd ((v0Of D) w)))) + (∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f))) ≤
      6 * (SubA2State.nhw D) + (sc D) 19 + (sc D) 20 + 2 * (∑ f ∈ (F_cols D), (V3Rec.cw012t ((v3Of D) f))) + 2 * (∑ o ∈ (O_cols D), (V4Rec.cw012t ((v4Of D) o)))) ∧
    ((∑ w ∈ (W012_hi D), ((V0Rec.r ((v0Of D) w)) + 2 * (V0Rec.td ((v0Of D) w)) + (V0Rec.qd ((v0Of D) w)))) + (∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f))) ≤
      6 * (SubA2State.nhw D) + (sc D) 19 + (sc D) 20 + (sc D) 17 + (sc D) 18 + 2 * (∑ f ∈ (F_cols D), (V3Rec.cw012t ((v3Of D) f))) + 2 * (∑ o ∈ (O_cols D), (V4Rec.cw012t ((v4Of D) o)))) := by
  have hlin := lin_pack_cross (SubA2State.hL D) (SubA2State.hM D) ((SubA2State.disj_W012_Y D).mono_left (SubA2State.W012_hi_sub D))
  rw [(SubA2State.card_Y D)] at hlin
  have hsp := suba2_sum_M_split (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (fun b => (b ∩ (W012_hi D)).card * (b ∩ (Y D)).card)
  rw [suba2_sum_I_split (SubA2State.F D), suba2_sum_I_split (SubA2State.F D)] at hsp
  -- 1. Remaining edges between W012_hi and Y:
  have hE_hi : ∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w)) ≤ (sc D) 19 + (sc D) 20 + ∑ e ∈ remaining (SubA2State.M D) (SubA2State.A D), (e ∩ (W012_hi D)).card * (e ∩ (Y D)).card := by
    have hrem := (SubA2State.rem_cross_eq D) (W012_hi D) (Y D) ((SubA2State.disj_W012_Y D).mono_left (SubA2State.W012_hi_sub D))
    have hR : ∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (Y D)).card ≤ ∑ e ∈ remaining (SubA2State.M D) (SubA2State.A D), (e ∩ (W012_hi D)).card * (e ∩ (Y D)).card := by
      rw [← hrem, card_eq_sum_ones]
      refine (sum_le_sum fun e he => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _)
      have h := (mem_filter.mp he).2; rw [h.1, h.2]
    have hper : ∀ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w)) = (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card +
        (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card + (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (Y D)).card := fun w hw => by
      have hxw : (SubA2State.x D) ∉ nb (remaining (SubA2State.M D) (SubA2State.A D)) w := fun hx => by
        have he := mem_nb.mp hx; have hxw' : ({w, (SubA2State.x D)} : B) = {(SubA2State.x D), w} := Finset.pair_comm w (SubA2State.x D)
        have hmemA : ∃ o, (({(SubA2State.x D), w} : B), o) ∈ (SubA2State.A D) := by
          have hw' := (SubA2State.W012_hi_sub D) hw; simp only [W012, mem_insert, mem_singleton] at hw'
          rcases hw' with rfl | rfl | rfl
          · exact ⟨(SubA2Frame.i0 (SubA2State.F D)), (SubA2Frame.hp0 (SubA2State.F D))⟩
          · exact ⟨(SubA2Frame.i1 (SubA2State.F D)), (SubA2Frame.hp1 (SubA2State.F D))⟩
          · exact ⟨(SubA2Frame.i2 (SubA2State.F D)), (SubA2Frame.hp2 (SubA2State.F D))⟩
        obtain ⟨o, ho⟩ := hmemA
        exact (mem_sdiff.mp he).2 (mem_image.mpr ⟨_, ho, hxw'.symm⟩)
      have huniv : nb (remaining (SubA2State.M D) (SubA2State.A D)) w =
          (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)) ∪ (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)) ∪ (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (Y D)) := by
        ext v; simp only [mem_union, mem_inter]
        refine ⟨fun hv => ?_, fun h => by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h⟩
        have hvx : v ≠ (SubA2State.x D) := fun e => hxw (e ▸ hv)
        by_cases hvY : v ∈ (Y D)
        · exact Or.inr ⟨hv, hvY⟩
        · have hvW : v ∈ ({(SubA2Frame.w0 (SubA2State.F D)), (SubA2Frame.w1 (SubA2State.F D)), (SubA2Frame.w2 (SubA2State.F D)), (SubA2Frame.w3 (SubA2State.F D)), (SubA2Frame.w4 (SubA2State.F D))} : B) := by
            rw [← (SubA2Frame.hWeq (SubA2State.F D))]; exact mem_sdiff.mpr ⟨mem_univ v, fun h => (mem_insert.mp h).elim hvx hvY⟩
          simp only [mem_insert, mem_singleton] at hvW; rcases hvW with rfl | rfl | rfl | rfl | rfl; exact Or.inl (Or.inl ⟨hv, by simp [W012]⟩); exact Or.inl (Or.inl ⟨hv, by simp [W012]⟩); exact Or.inl (Or.inl ⟨hv, by simp [W012]⟩); exact Or.inl (Or.inr ⟨hv, by simp [W34]⟩); exact Or.inl (Or.inr ⟨hv, by simp [W34]⟩)
      have hr : (V0Rec.r ((v0Of D) w)) = (nb (remaining (SubA2State.M D) (SubA2State.A D)) w).card := (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) w).symm
      rw [hr]; conv_lhs => rw [huniv]
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨(SubA2State.disj_W012_Y D).mono inter_subset_right inter_subset_right,
          (SubA2State.disj_W34_Y D).mono inter_subset_right inter_subset_right⟩),
          card_union_of_disjoint ((SubA2State.disj_W012_W34 D).mono inter_subset_right inter_subset_right)]
    have hsum := sum_congr rfl hper
    rw [sum_add_distrib, sum_add_distrib] at hsum; change _ = (sc D) 19 + (sc D) 20 + _ at hsum; omega
  -- 2. F-pairs between W012_hi and Y equal ∑_F py1:
  have hF_py : ∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f)) ≤ ∑ f ∈ (F_cols D), ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), (p.1 ∩ (W012_hi D)).card * (p.1 ∩ (Y D)).card := by
    refine sum_le_sum fun f hf => ?_
    have hs := ((SubA2State.v3Of_spec D) hf).2
    have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
    have hPs : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter fun p => p.2 = f := by
      ext p; simp only [ApNoX, mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, h1, hx, h2⟩))⟩⟩
    have hpy1_eq : (V3Rec.py1 ((v3Of D) f)) = (((SubA2State.A D).filter fun p => p.2 = f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card := by
      rw [← hPs]; exact hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hpy1_eq, card_eq_sum_ones]
    refine (sum_le_sum fun p hp => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _)
    obtain ⟨hp1, hw1, hy1⟩ := mem_filter.mp hp; obtain ⟨hpA, hpf⟩ := mem_filter.mp hp1
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (p.1 ∩ (W012 D)).card by omega)
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (p.1 ∩ (Y D)).card by omega)
    have hne : w ≠ y := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) (mem_inter.mp hw).2 (e ▸ (mem_inter.mp hy).2)
    have hpeq : p.1 = {w, y} := (eq_of_subset_of_card_le (by intro v hv; rcases (show v = w ∨ v = y by simpa using hv) with rfl | rfl; exact (mem_inter.mp hw).1; exact (mem_inter.mp hy).1)
      (by rw [card_pair hne, pair2 ((SubA2State.hA D).1 p hpA).1])).symm
    have hpA' : (({w, y} : B), f) ∈ (SubA2State.A D) := by rwa [← hpeq, ← hpf]
    have hwhi : w ∈ (W012_hi D) := mem_filter.mpr ⟨(mem_inter.mp hw).2, ((SubA2State.wy_f_pair_props D) (mem_inter.mp hw).2 (mem_inter.mp hy).2 hf hpA').1⟩
    have h1 : 1 ≤ (p.1 ∩ (W012_hi D)).card := card_pos.mpr ⟨w, mem_inter.mpr ⟨(mem_inter.mp hw).1, hwhi⟩⟩
    rw [hy1, mul_one]; exact h1
  -- 3. Triples hitting W012_hi and Y:
  have hT_hi : (∑ w ∈ (W012_hi D), (2 * (V0Rec.td ((v0Of D) w)) + (V0Rec.qd ((v0Of D) w)))) ≤
      (∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (Y D)).card) +
      (∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (Y D)).card) +
      (sc D) 17 + (sc D) 18 + 2 * (∑ f ∈ (F_cols D), (V3Rec.cw012t ((v3Of D) f))) + 2 * (∑ o ∈ (O_cols D), (V4Rec.cw012t ((v4Of D) o))) := by
    have hT_step : ∀ j ∈ (F_cols D) ∪ (O_cols D), ∀ T ∈ cblk (SubA2State.c D) j,
        (T.1 ∩ (W012_hi D)).card * (2 + if T.1.card = 4 then 1 else 0) ≤
        (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (Y D)).card + (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card + 2 * c2 (T.1 ∩ (W012 D)).card := fun j hj T hT => by
      have hne0 : (SubA2State.c D) T ≠ (SubA2State.c0 D) := fun h => by
        rw [(mem_filter.mp hT).2] at h; rcases mem_union.mp hj with hF | hO
        · exact (SubA2State.c0_not_F D) (h ▸ hF)
        · exact (SubA2State.c0_not_O D) (h ▸ hO)
      have hxT : (SubA2State.x D) ∉ T.1 := (SubA2State.triple_x_not_of_ne_c0 D) hne0
      have hcard := suba2_block_card_split (SubA2State.F D) hxT
      have h3 := (mem_filter.mp T.2).2; have h4 := QuadFrame.maxSize (SubA2State.hL D) T.1 (QuadCore.subset (SubA2State.hM D) (mem_filter.mp T.2).1)
      have hhi_le : (T.1 ∩ (W012_hi D)).card ≤ (T.1 ∩ (W012 D)).card := card_le_card (inter_subset_inter_left (SubA2State.W012_hi_sub D))
      have hW3 : (T.1 ∩ (W012 D)).card ≤ 3 := (card_le_card inter_subset_right).trans (Nat.le_of_eq (SubA2State.card_W012 D))
      have hc2 : 2 * c2 (T.1 ∩ (W012 D)).card = (T.1 ∩ (W012 D)).card * ((T.1 ∩ (W012 D)).card - 1) := by
        unfold c2; interval_cases (T.1 ∩ (W012 D)).card <;> decide
      rw [hc2]
      have hprod : (T.1 ∩ (W012_hi D)).card * ((T.1 ∩ (W012 D)).card - 1) ≤ (T.1 ∩ (W012 D)).card * ((T.1 ∩ (W012 D)).card - 1) :=
        Nat.mul_le_mul_right _ hhi_le
      by_cases h0 : (T.1 ∩ (W012 D)).card = 0
      · have hhi0 : (T.1 ∩ (W012_hi D)).card = 0 := by omega
        simp [hhi0]
      · have hlin : 2 + (if T.1.card = 4 then 1 else 0) ≤ (T.1 ∩ (Y D)).card + (T.1 ∩ (W34 D)).card + ((T.1 ∩ (W012 D)).card - 1) := by
          dsimp only [W012, W34, Y] at *; split_ifs <;> omega
        have hmul := Nat.mul_le_mul_left (T.1 ∩ (W012_hi D)).card hlin
        rw [mul_add, mul_add] at hmul; linarith
    have hdisj : Disjoint (F_cols D) (O_cols D) := by
      rw [disjoint_left]; intro j h1 h2; exact (mem_sdiff.mp h1).2 (by simp only [O_cols, mem_insert, mem_singleton] at h2 ⊢; tauto)
    have hsum := sum_le_sum fun j (hj : j ∈ (F_cols D) ∪ (O_cols D)) => sum_le_sum fun T (hT : T ∈ cblk (SubA2State.c D) j) => hT_step j hj T hT
    -- LHS equals ∑_{w ∈ W012_hi} (2 * td + qd):
    have hL : ∑ j ∈ (F_cols D) ∪ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) j, (T.1 ∩ (W012_hi D)).card * (2 + if T.1.card = 4 then 1 else 0) =
        ∑ w ∈ (W012_hi D), (2 * (V0Rec.td ((v0Of D) w)) + (V0Rec.qd ((v0Of D) w))) := by
      have hpd : Set.PairwiseDisjoint (((F_cols D) ∪ (O_cols D) : Finset I) : Set I) (fun j => cblk (SubA2State.c D) j) := fun j1 _ j2 _ hne => by
        change Disjoint _ _; rw [disjoint_left]; intro T h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [← sum_biUnion hpd]
      have hbi : ((F_cols D) ∪ (O_cols D)).biUnion (fun j => cblk (SubA2State.c D) j) = (univ : Finset ↑(Triples (SubA2State.M D))).erase (SubA2Frame.Tx (SubA2State.F D)) := by
        ext T; simp only [mem_biUnion, cblk, mem_filter, mem_attach, true_and, mem_erase]
        constructor
        · rintro ⟨j, hj, hcj⟩; refine ⟨fun h => ?_, mem_univ T⟩
          rw [← hcj, h, (SubA2Frame.hTxc (SubA2State.F D))] at hj; rcases mem_union.mp hj with hF | hO; exact (SubA2State.c0_not_F D) hF; exact (SubA2State.c0_not_O D) hO
        · rintro ⟨hne, _⟩
          have hc : (SubA2State.c D) T ≠ (SubA2State.c0 D) := fun h => hne (by
            have hm : T ∈ cblk (SubA2State.c D) (SubA2State.c0 D) := mem_filter.mpr ⟨mem_univ _, h⟩
            rw [(SubA2State.cblk_c0_eq D)] at hm; exact mem_singleton.mp hm)
          refine ⟨(SubA2State.c D) T, ?_, rfl⟩
          by_cases hO : (SubA2State.c D) T ∈ (O_cols D)
          · exact mem_union_right _ hO
          · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _, fun h4 => by simp only [O_cols, SubA2State.c0, mem_insert, mem_singleton] at hO hc h4; tauto⟩)
      rw [hbi]
      have hTx0 : ((SubA2Frame.Tx (SubA2State.F D)).1 ∩ (W012_hi D)).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
        rw [(SubA2Frame.hTx_eq (SubA2State.F D))] at hv; rcases (show v = (SubA2State.x D) ∨ v = (SubA2Frame.w3 (SubA2State.F D)) ∨ v = (SubA2Frame.w4 (SubA2State.F D)) by simpa using (mem_inter.mp hv).1) with rfl | rfl | rfl
        · exact (SubA2State.x_not_W012 D) ((SubA2State.W012_hi_sub D) (mem_inter.mp hv).2)
        · exact disjoint_left.mp (SubA2State.disj_W012_W34 D) ((SubA2State.W012_hi_sub D) (mem_inter.mp hv).2) (by simp [W34])
        · exact disjoint_left.mp (SubA2State.disj_W012_W34 D) ((SubA2State.W012_hi_sub D) (mem_inter.mp hv).2) (by simp [W34])
      have htx := sum_erase_add (s := (univ : Finset ↑(Triples (SubA2State.M D)))) (a := (SubA2Frame.Tx (SubA2State.F D))) (f := fun T => (T.1 ∩ (W012_hi D)).card * (2 + if T.1.card = 4 then 1 else 0)) (mem_univ _)
      rw [hTx0, zero_mul, add_zero] at htx; rw [htx]
      simp only [mul_add, sum_add_distrib, mul_comm _ 2, ← mul_sum, (SubA2State.sum_triples_inter D) (W012_hi D)]
      have hq : ∑ T : ↑(Triples (SubA2State.M D)), (T.1 ∩ (W012_hi D)).card * (if T.1.card = 4 then 1 else 0) = ∑ w ∈ (W012_hi D), (V0Rec.qd ((v0Of D) w)) := by
        change _ = ∑ w ∈ (W012_hi D), qdM (SubA2State.M D) w
        rw [← (SubA2State.sum_quads_inter D) (W012_hi D), sum_filter]; refine sum_congr rfl fun T _ => by split_ifs <;> simp
      rw [hq]; rfl
    rw [hL] at hsum
    have hR : ∑ j ∈ (F_cols D) ∪ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) j,
        ((T.1 ∩ (W012_hi D)).card * (T.1 ∩ (Y D)).card + (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card + 2 * c2 (T.1 ∩ (W012 D)).card) =
        (∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (Y D)).card) +
        (∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (Y D)).card) +
        (sc D) 17 + (sc D) 18 + 2 * (∑ f ∈ (F_cols D), (V3Rec.cw012t ((v3Of D) f))) + 2 * (∑ o ∈ (O_cols D), (V4Rec.cw012t ((v4Of D) o))) := by
      simp only [sum_add_distrib, ← mul_sum, sum_union hdisj]
      have hcf : ∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, c2 (T.1 ∩ (W012 D)).card = ∑ f ∈ (F_cols D), (V3Rec.cw012t ((v3Of D) f)) :=
        sum_congr rfl fun f hf => ((SubA2State.v3Of_spec D) hf).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
      have hco : ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, c2 (T.1 ∩ (W012 D)).card = ∑ o ∈ (O_cols D), (V4Rec.cw012t ((v4Of D) o)) :=
        sum_congr rfl fun o ho => ((SubA2State.v4Of_spec D) ho).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
      have h17 : (sc D) 17 = ∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card := rfl
      have h18 : (sc D) 18 = ∑ o ∈ (O_cols D), ∑ T ∈ cblk (SubA2State.c D) o, (T.1 ∩ (W012_hi D)).card * (T.1 ∩ (W34 D)).card := rfl
      rw [hcf, hco, h17, h18]; ring
    rw [hR] at hsum; exact hsum
  have htd_hi_eq : (sc D) 15 + (sc D) 16 = ∑ w ∈ (W012_hi D), (V0Rec.td ((v0Of D) w)) := by have h := (SubA2State.eq_tdhi_sound D); rw [← sum_filter] at h; exact h
  have h17_18 : (sc D) 17 + (sc D) 18 ≤ ∑ w ∈ (W012_hi D), (V0Rec.td ((v0Of D) w)) := by
    have h1 := (SubA2State.ub_cw_cap_sound D).2.1; have h2 := (SubA2State.ub_cw_cap_sound D).2.2.1; omega
  have hsum2 : ∑ w ∈ (W012_hi D), ((V0Rec.r ((v0Of D) w)) + 2 * (V0Rec.td ((v0Of D) w)) + (V0Rec.qd ((v0Of D) w))) =
      (∑ w ∈ (W012_hi D), (V0Rec.r ((v0Of D) w))) + ∑ w ∈ (W012_hi D), (2 * (V0Rec.td ((v0Of D) w)) + (V0Rec.qd ((v0Of D) w))) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun w _ => by omega
  have hsum1 : ∑ w ∈ (W012_hi D), ((V0Rec.r ((v0Of D) w)) + (V0Rec.td ((v0Of D) w)) + (V0Rec.qd ((v0Of D) w))) + ∑ w ∈ (W012_hi D), (V0Rec.td ((v0Of D) w)) =
      ∑ w ∈ (W012_hi D), ((V0Rec.r ((v0Of D) w)) + 2 * (V0Rec.td ((v0Of D) w)) + (V0Rec.qd ((v0Of D) w))) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun w _ => by omega
  change _ ≤ (SubA2State.nhw D) * 6 at hlin; dsimp only [F_cols, O_cols] at *; exact ⟨by omega, by omega⟩

/- ### 5. nhw-guarded base UBs: E012_NHW1, RW012_5, FP012, E012_POS, NHW1_CR -/

private lemma ub_nhw_guarded_sound :
    ((SubA2State.nhw D) = 1 → (sc D) 0 + (∑ f ∈ (F_cols D), if (V3Rec.py1 ((v3Of D) f)) = 1 then (V3Rec.cw012 ((v3Of D) f)) else 0) ≤ 1 + (sc D) 19) ∧
    ((SubA2State.nhw D) = 1 → (sc D) 19 ≤ ∑ w ∈ (W012_lo D), min 1 (V0Rec.r ((v0Of D) w))) ∧
    (((SubA2State.nhw D) = 1 ∨ (SubA2State.nhw D) = 2) → ((F_cols D).filter fun f => (V3Rec.py1 ((v3Of D) f)) = 1 ∧ 1 ≤ (V3Rec.cw012 ((v3Of D) f))).card ≤ (SubA2State.nhw D)) ∧
    (1 ≤ (SubA2State.nhw D) → 2 * (sc D) 0 + 3 ≤ ∑ w ∈ (W012 D), if 1 ≤ (V0Rec.r ((v0Of D) w)) then 3 else 0) ∧
    ((SubA2State.nhw D) = 1 → (sc D) 1 + (sc D) 0 ≤ (∑ w ∈ (W34 D), if 1 ≤ (V1Rec.r ((v1Of D) w)) then 1 else 0) + ∑ w ∈ (W012_lo D), (V0Rec.r ((v0Of D) w))) := by
  have hnb_le_r : ∀ v : V, (nb (remaining (SubA2State.M D) (SubA2State.A D)) v).card = rdeg (SubA2State.M D) (SubA2State.A D) v :=
    fun v => nb_card (fun e he => pair2 (mem_sdiff.mp he).1) v
  -- Helper: if f ∈ F_cols has py1 = 1, there is a unique w ∈ W012_hi with an f-pair to Y, and every cw012 block/pair of f must lie in W012 \ {w}!
  have hf_py1_pair : ∀ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f)) = 1 → ∃ w ∈ (W012_hi D),
      (∀ T ∈ cblk (SubA2State.c D) f, w ∉ T.1) ∧ (∀ p ∈ (SubA2State.A D), p.2 = f → (p.1 ∩ (W012 D)).card = 2 → w ∉ p.1) := fun f hf hpy1 => by
    have hs := ((SubA2State.v3Of_spec D) hf).2
    have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
    have hPs : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter fun p => p.2 = f := by
      ext p; simp only [ApNoX, mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, h1, hx, h2⟩))⟩⟩
    have hcard : (((SubA2State.A D).filter fun p => p.2 = f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card = 1 := by
      have h1 : (V3Rec.py1 ((v3Of D) f)) = (((SubA2State.A D).filter fun p => p.2 = f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card := by
        rw [← hPs]; exact hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [← h1]; exact hpy1
    obtain ⟨p0, hp0⟩ := card_pos.mp (by rw [hcard]; decide : 0 < (((SubA2State.A D).filter fun p => p.2 = f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card)
    obtain ⟨hp01, hw1, hy1⟩ := mem_filter.mp hp0; obtain ⟨hp0A, hp0f⟩ := mem_filter.mp hp01
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (p0.1 ∩ (W012 D)).card by omega)
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (p0.1 ∩ (Y D)).card by omega)
    have hne : w ≠ y := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) (mem_inter.mp hw).2 (e ▸ (mem_inter.mp hy).2)
    have hp0eq : p0.1 = {w, y} := (eq_of_subset_of_card_le (by intro v hv; rcases (show v = w ∨ v = y by simpa using hv) with rfl | rfl; exact (mem_inter.mp hw).1; exact (mem_inter.mp hy).1)
      (by rw [card_pair hne, pair2 ((SubA2State.hA D).1 p0 hp0A).1])).symm
    have hp0A' : (({w, y} : B), f) ∈ (SubA2State.A D) := by rwa [← hp0eq, ← hp0f]
    refine ⟨w, mem_filter.mpr ⟨(mem_inter.mp hw).2, ((SubA2State.wy_f_pair_props D) (mem_inter.mp hw).2 (mem_inter.mp hy).2 hf hp0A').1⟩, ?_, ?_⟩
    · intro T hT hwT; exact disjoint_left.mp (((SubA2State.hA D).1 p0 hp0A).2 T ((mem_filter.mp hT).2.trans hp0f.symm)) hwT (mem_inter.mp hw).1
    · intro p hpA hpf hp2 hwp
      have hpne : p ≠ p0 := fun e => by subst e; omega
      exact disjoint_left.mp (((SubA2State.hA D).2 p hpA p0 hp0A hpne).2 (hpf.trans hp0f.symm)) hwp (mem_inter.mp hw).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- UB_E012_NHW1
    intro hnhw
    obtain ⟨w0, hw0⟩ := card_eq_one.mp hnhw
    have hw0W : w0 ∈ (W012 D) := (SubA2State.W012_hi_sub D) (by rw [hw0]; simp)
    have hlo_card : (W012_lo D).card = 2 := by rw [(SubA2State.card_W012_lo D), hnhw]
    have hlin := lin_pack_within (SubA2State.hL D) (SubA2State.hM D) (W012_lo D)
    rw [hlo_card] at hlin
    have hsp := suba2_sum_M_split (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (fun b => c2 (b ∩ (W012_lo D)).card)
    rw [suba2_sum_I_split (SubA2State.F D), suba2_sum_I_split (SubA2State.F D)] at hsp
    have hE_lo : (sc D) 0 - (sc D) 19 ≤ ∑ e ∈ remaining (SubA2State.M D) (SubA2State.A D), c2 (e ∩ (W012_lo D)).card := by
      have hsc19 : (sc D) 19 = ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2 ∧ w0 ∈ e).card := by
        change ∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card = _
        rw [hw0, sum_singleton]
        refine card_nbij (fun v => ({w0, v} : B)) ?_ ?_ ?_
        · intro v hv; obtain ⟨hnb, hvW⟩ := mem_inter.mp hv
          have he := mem_nb.mp hnb; have hne := mem_pair_ne (mem_sdiff.mp he).1
          refine mem_filter.mpr ⟨he, ?_, by simp⟩
          rw [inter_eq_left.mpr (by intro z hz; rcases (show z = w0 ∨ z = v by simpa using hz) with rfl | rfl; exact hw0W; exact hvW), card_pair hne]
        · intro v1 hv1 v2 hv2 heq
          have hne1 := mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv1).1)).1
          dsimp only at heq; have hm : v1 ∈ ({w0, v2} : B) := by rw [← heq]; simp
          exact (show v1 = w0 ∨ v1 = v2 by simpa using hm).resolve_left hne1.symm
        · intro e he; obtain ⟨heR, he2, hw0e⟩ := mem_filter.mp he
          have hsub : e ⊆ (W012 D) := eq_of_subset_of_card_le (inter_subset_left : e ∩ (W012 D) ⊆ e) (by rw [he2, pair2 (mem_sdiff.mp heR).1]) ▸ inter_subset_right
          obtain ⟨v, hve, hne⟩ : ∃ v ∈ e, v ≠ w0 := by
            have : 0 < (e.erase w0).card := by rw [card_erase_of_mem hw0e, pair2 (mem_sdiff.mp heR).1]; omega
            obtain ⟨v, hv⟩ := card_pos.mp this; exact ⟨v, (mem_erase.mp hv).2, (mem_erase.mp hv).1⟩
          have heq : e = {w0, v} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w0 ∨ z = v by simpa using hz) with rfl | rfl; exact hw0e; exact hve)
            (by rw [card_pair hne.symm, pair2 (mem_sdiff.mp heR).1])).symm
          exact ⟨v, mem_inter.mpr ⟨mem_nb.mpr (heq ▸ heR), hsub hve⟩, heq.symm⟩
      have hdiff : (sc D) 0 - (sc D) 19 = ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2 ∧ w0 ∉ e).card := by
        have hpart : (sc D) 0 = (sc D) 19 + ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2 ∧ w0 ∉ e).card := by
          change ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2).card = _
          rw [hsc19, ← card_union_of_disjoint (by rw [disjoint_left]; intro e h1 h2; exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2)]
          congr 1; ext e; simp only [mem_union, mem_filter]; tauto
        omega
      rw [hdiff, card_eq_sum_ones]
      refine (sum_le_sum fun e he => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _)
      have he2 := (mem_filter.mp he).2.1; have hnot := (mem_filter.mp he).2.2
      have hlo : (e ∩ (W012_lo D)).card = 2 := by
        have hsp' : (e ∩ (W012 D)).card = (e ∩ (W012_hi D)).card + (e ∩ (W012_lo D)).card := by
          have hd : Disjoint (e ∩ (W012_hi D)) (e ∩ (W012_lo D)) := by
            rw [disjoint_left]; intro z h1 h2; have a := (mem_filter.mp (mem_inter.mp h1).2).2; have b := (mem_filter.mp (mem_inter.mp h2).2).2; simp [a] at b
          rw [← card_union_of_disjoint hd]; congr 1; ext z; simp only [mem_union, mem_inter, W012_hi, W012_lo, mem_filter]; cases (V0Rec.isHi ((v0Of D) z)) <;> simp
        have h0 : (e ∩ (W012_hi D)).card = 0 := by rw [hw0, card_eq_zero, eq_empty_iff_forall_notMem]; intro z hz; exact hnot ((mem_singleton.mp (mem_inter.mp hz).2) ▸ (mem_inter.mp hz).1)
        omega
      rw [hlo]; decide
    have hF_lo : (∑ f ∈ (F_cols D), if (V3Rec.py1 ((v3Of D) f)) = 1 then (V3Rec.cw012 ((v3Of D) f)) else 0) ≤
        (∑ f ∈ (F_cols D), ∑ T ∈ cblk (SubA2State.c D) f, c2 (T.1 ∩ (W012_lo D)).card) +
        (∑ f ∈ (F_cols D), ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), c2 (p.1 ∩ (W012_lo D)).card) := by
      rw [← sum_add_distrib]; refine sum_le_sum fun f hf => ?_
      split_ifs with hpy1
      · obtain ⟨w, hwhi, hTnot, hpnot⟩ := hf_py1_pair f hf hpy1
        have hww0 : w = w0 := mem_singleton.mp (hw0 ▸ hwhi)
        subst hww0
        have hs := ((SubA2State.v3Of_spec D) hf).2
        have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
        have hPs : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter fun p => p.2 = f := by
          ext p; simp only [ApNoX, mem_filter]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, h1, hx, h2⟩))⟩⟩
        have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) f) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
        dsimp only at hps; rw [hs.2.2.2.2.2.2.2.2.1, ← hps.2.2.2.1, hPs]; change (∑ T ∈ cblk (SubA2State.c D) f, c2 (T.1 ∩ (W012 D)).card) + (∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), c2 (p.1 ∩ (W012 D)).card) ≤ _
        refine Nat.add_le_add (sum_le_sum fun T hT => ?_) (sum_le_sum fun p hp => ?_)
        · have hnot := hTnot T hT
          have heq : T.1 ∩ (W012 D) = T.1 ∩ (W012_lo D) := by
            ext z; simp only [mem_inter, W012_lo, mem_filter]
            refine ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, ?_⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
            by_contra hhi; simp only [Bool.not_eq_true'] at hhi
            have hz : z ∈ (W012_hi D) := mem_filter.mpr ⟨h2, by cases h : (V0Rec.isHi ((v0Of D) z)) <;> simp_all⟩
            rw [hw0, mem_singleton] at hz; exact hnot (hz ▸ h1)
          rw [heq]
        · by_cases h2 : (p.1 ∩ (W012 D)).card = 2
          · have hnot := hpnot p (mem_filter.mp hp).1 (mem_filter.mp hp).2 h2
            have heq : p.1 ∩ (W012 D) = p.1 ∩ (W012_lo D) := by
              ext z; simp only [mem_inter, W012_lo, mem_filter]
              refine ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, ?_⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
              by_contra hhi; have hz : z ∈ (W012_hi D) := mem_filter.mpr ⟨h2, by cases h : (V0Rec.isHi ((v0Of D) z)) <;> simp_all⟩
              rw [hw0, mem_singleton] at hz; exact hnot (hz ▸ h1)
            rw [heq]
          · have hle1 : (p.1 ∩ (W012 D)).card ≤ 1 := by
              have := (card_le_card (inter_subset_left : p.1 ∩ (W012 D) ⊆ p.1)).trans (Nat.le_of_eq (pair2 ((SubA2State.hA D).1 p (mem_filter.mp hp).1).1)); omega
            interval_cases (p.1 ∩ (W012 D)).card <;> simp [c2]
      · exact Nat.zero_le _
    change _ ≤ 1 at hlin; dsimp only [F_cols, O_cols] at *; omega
  · -- UB_RW012_5
    intro hnhw
    obtain ⟨w0, hw0⟩ := card_eq_one.mp hnhw
    change ∑ w ∈ (W012_hi D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card ≤ _
    rw [hw0, sum_singleton]
    have hsub : nb (remaining (SubA2State.M D) (SubA2State.A D)) w0 ∩ (W012 D) ⊆ (W012_lo D).filter fun w => 1 ≤ (V0Rec.r ((v0Of D) w)) := fun v hv => by
      obtain ⟨hnb, hvW⟩ := mem_inter.mp hv
      have hne : v ≠ w0 := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp hnb)).1).symm
      have hvlo : v ∈ (W012_lo D) := by
        refine mem_filter.mpr ⟨hvW, ?_⟩; by_contra h
        have hhi : v ∈ (W012_hi D) := mem_filter.mpr ⟨hvW, by cases hh : (V0Rec.isHi ((v0Of D) v)) <;> simp_all⟩
        rw [hw0, mem_singleton] at hhi; exact hne hhi
      have hrv : 1 ≤ (V0Rec.r ((v0Of D) v)) := by
        change 1 ≤ rdeg (SubA2State.M D) (SubA2State.A D) v; rw [← hnb_le_r v]; exact card_pos.mpr ⟨w0, mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp hnb)⟩
      exact mem_filter.mpr ⟨hvlo, hrv⟩
    calc (nb (remaining (SubA2State.M D) (SubA2State.A D)) w0 ∩ (W012 D)).card
        ≤ ((W012_lo D).filter fun w => 1 ≤ (V0Rec.r ((v0Of D) w))).card := card_le_card hsub
      _ = ∑ w ∈ (W012_lo D), min 1 (V0Rec.r ((v0Of D) w)) := by
          rw [card_eq_sum_ones, sum_filter]
          exact sum_congr rfl fun w _ => by split_ifs <;> omega
  · -- UB_FP012
    intro _
    -- Map each f with py1 = 1 ∧ 1 ≤ cw012 to its unique w ∈ W012_hi; show injective via linear packing!
    have hex : ∀ f ∈ (F_cols D).filter (fun f => (V3Rec.py1 ((v3Of D) f)) = 1 ∧ 1 ≤ (V3Rec.cw012 ((v3Of D) f))),
        ∃ w ∈ (W012_hi D), ∃ b ∈ (SubA2State.M D), ((W012 D).erase w) ⊆ b ∧
          ((∃ T : ↑(Triples (SubA2State.M D)), T.1 = b ∧ (SubA2State.c D) T = f) ∨ (b, f) ∈ (SubA2State.A D)) := fun f hf => by
      obtain ⟨hfF, hpy1, hcw⟩ := mem_filter.mp hf
      obtain ⟨w, hwhi, hTnot, hpnot⟩ := hf_py1_pair f hfF hpy1
      have hs := ((SubA2State.v3Of_spec D) hfF).2
      have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hfF).2
      have hPs : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter fun p => p.2 = f := by
        ext p; simp only [ApNoX, mem_filter]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, h1, hx, h2⟩))⟩⟩
      have hps := suba2_pairs_summary (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hA D) (SubA2State.F D) (ApNoX (SubA2State.A D) (SubA2State.x D) f) (fun p hp => (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2.2)
      dsimp only at hps; rw [hs.2.2.2.2.2.2.2.2.1, ← hps.2.2.2.1, hPs] at hcw; have hcw' : 1 ≤ (∑ T ∈ cblk (SubA2State.c D) f, c2 (T.1 ∩ (W012 D)).card) + (∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), c2 (p.1 ∩ (W012 D)).card) := hcw; clear hcw
      have hsub_pair : ∀ b : B, w ∉ b → 1 ≤ c2 (b ∩ (W012 D)).card → (W012 D).erase w ⊆ b := fun b hnot hc2 => by
        have hge2 : 2 ≤ (b ∩ (W012 D)).card := by unfold c2 at hc2; by_contra h; interval_cases (b ∩ (W012 D)).card <;> omega
        have hsub : b ∩ (W012 D) ⊆ (W012 D).erase w := fun z hz => mem_erase.mpr ⟨fun e => hnot (e ▸ (mem_inter.mp hz).1), (mem_inter.mp hz).2⟩
        have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem ((SubA2State.W012_hi_sub D) hwhi), (SubA2State.card_W012 D)]; omega)
        exact heq ▸ inter_subset_left
      by_cases hT : 0 < ∑ T ∈ cblk (SubA2State.c D) f, c2 (T.1 ∩ (W012 D)).card
      · obtain ⟨T, hTm, hTc⟩ := exists_ne_zero_of_sum_ne_zero (by omega : (∑ T ∈ cblk (SubA2State.c D) f, c2 (T.1 ∩ (W012 D)).card) ≠ 0)
        exact ⟨w, hwhi, T.1, (mem_filter.mp T.2).1, hsub_pair T.1 (hTnot T hTm) (by omega), Or.inl ⟨T, rfl, (mem_filter.mp hTm).2⟩⟩
      · have hP : 0 < ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), c2 (p.1 ∩ (W012 D)).card := by omega
        obtain ⟨p, hpm, hpc⟩ := exists_ne_zero_of_sum_ne_zero (by omega : (∑ p ∈ (SubA2State.A D).filter (fun p => p.2 = f), c2 (p.1 ∩ (W012 D)).card) ≠ 0)
        have hp2 : (p.1 ∩ (W012 D)).card = 2 := by
          have hle := (card_le_card (inter_subset_left : p.1 ∩ (W012 D) ⊆ p.1)).trans (Nat.le_of_eq (pair2 ((SubA2State.hA D).1 p (mem_filter.mp hpm).1).1))
          unfold c2 at hpc; interval_cases (p.1 ∩ (W012 D)).card <;> simp_all
        have hpm' := mem_filter.mp hpm
        have hpeq : (p.1, f) = p := Prod.ext rfl hpm'.2.symm
        exact ⟨w, hwhi, p.1, (mem_filter.mp ((SubA2State.hA D).1 p (mem_filter.mp hpm).1).1).1,
          hsub_pair p.1 (hpnot p (mem_filter.mp hpm).1 (mem_filter.mp hpm).2 hp2) (by omega), Or.inr (hpeq ▸ (mem_filter.mp hpm).1)⟩
    refine card_le_card_of_injOn (fun f => if h : f ∈ (F_cols D).filter (fun f => (V3Rec.py1 ((v3Of D) f)) = 1 ∧ 1 ≤ (V3Rec.cw012 ((v3Of D) f)))
        then Classical.choose (hex f h) else (SubA2State.x D)) ?_ ?_
    · intro f hf; have hf' : f ∈ (F_cols D).filter (fun f => (V3Rec.py1 ((v3Of D) f)) = 1 ∧ 1 ≤ (V3Rec.cw012 ((v3Of D) f))) := hf
      dsimp only; rw [dif_pos hf']; exact (Classical.choose_spec (hex f hf')).1
    · intro f1 h1 f2 h2 heq
      have h1' : f1 ∈ (F_cols D).filter (fun f => (V3Rec.py1 ((v3Of D) f)) = 1 ∧ 1 ≤ (V3Rec.cw012 ((v3Of D) f))) := h1
      have h2' : f2 ∈ (F_cols D).filter (fun f => (V3Rec.py1 ((v3Of D) f)) = 1 ∧ 1 ≤ (V3Rec.cw012 ((v3Of D) f))) := h2
      dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
      obtain ⟨hwhi1, b1, hb1M, hsub1, hcol1⟩ := Classical.choose_spec (hex f1 h1)
      obtain ⟨_, b2, hb2M, hsub2, hcol2⟩ := Classical.choose_spec (hex f2 h2)
      rw [← heq] at hsub2
      have hcard_er : ((W012 D).erase (Classical.choose (hex f1 h1))).card = 2 := by
        rw [card_erase_of_mem ((SubA2State.W012_hi_sub D) hwhi1), (SubA2State.card_W012 D)]
      have hb_eq : b1 = b2 := by
        by_contra hne
        have hle := QuadFrame.linear (SubA2State.hL D) b1 (QuadCore.subset (SubA2State.hM D) hb1M) b2 (QuadCore.subset (SubA2State.hM D) hb2M) hne
        have h2 := card_le_card (subset_inter hsub1 hsub2)
        omega
      subst hb_eq
      rcases hcol1 with ⟨T1, rfl, hc1⟩ | hA1 <;> rcases hcol2 with ⟨T2, hT2, hc2⟩ | hA2
      · have : T1 = T2 := Subtype.ext hT2.symm; rw [← hc1, ← hc2, this]
      · have h3 := (mem_filter.mp T1.2).2; have h2 := pair2 ((SubA2State.hA D).1 _ hA2).1; dsimp only at h2; omega
      · have h3 := (mem_filter.mp T2.2).2; rw [hT2] at h3; have h2 := pair2 ((SubA2State.hA D).1 _ hA1).1; dsimp only at h2; omega
      · by_contra hne
        have hne_p : (b1, f1) ≠ (b1, f2) := fun e => hne (by injection e)
        exact ((SubA2State.hA D).2 _ hA1 _ hA2 hne_p).1 rfl
  · -- UB_E012_POS
    intro hnhw
    have h1 : 1 ≤ ((W012 D).filter fun w => 1 ≤ (V0Rec.r ((v0Of D) w))).card := by
      obtain ⟨w, hw⟩ := card_pos.mp (by change 1 ≤ (W012_hi D).card at hnhw; omega : 0 < (W012_hi D).card)
      have hr5 : 5 ≤ (V0Rec.r ((v0Of D) w)) := by
        have hh := (mem_filter.mp hw).2; unfold V0Rec.isHi at hh
        exact Nat.ble_eq.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hh).1).1
      exact card_pos.mpr ⟨w, mem_filter.mpr ⟨(SubA2State.W012_hi_sub D) hw, by omega⟩⟩
    have hsum : ∑ w ∈ (W012 D), (if 1 ≤ (V0Rec.r ((v0Of D) w)) then 3 else 0) = 3 * ((W012 D).filter fun w => 1 ≤ (V0Rec.r ((v0Of D) w))).card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    rw [hsum]
    have hsc0_le : (sc D) 0 ≤ 3 := by have := (SubA2State.ub_lp1_sound D); omega
    by_cases h0 : (sc D) 0 = 0
    · omega
    · have hsc0_def : (sc D) 0 = ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2).card := rfl
      obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2).card)
      obtain ⟨heR, he2⟩ := mem_filter.mp he
      have hsub : e ⊆ (W012 D).filter fun w => 1 ≤ (V0Rec.r ((v0Of D) w)) := fun w hw => by
        have hwW : w ∈ (W012 D) := by
          have := eq_of_subset_of_card_le (inter_subset_left : e ∩ (W012 D) ⊆ e) (by rw [he2, pair2 (mem_sdiff.mp heR).1])
          exact (mem_inter.mp (this ▸ hw)).2
        obtain ⟨v, hve, hne⟩ : ∃ v ∈ e, v ≠ w := by
          have : 0 < (e.erase w).card := by rw [card_erase_of_mem hw, pair2 (mem_sdiff.mp heR).1]; omega
          obtain ⟨v, hv⟩ := card_pos.mp this; exact ⟨v, (mem_erase.mp hv).2, (mem_erase.mp hv).1⟩
        have heq : e = {w, v} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = v by simpa using hz) with rfl | rfl; exact hw; exact hve)
          (by rw [card_pair hne.symm, pair2 (mem_sdiff.mp heR).1])).symm
        have hrv : 1 ≤ (V0Rec.r ((v0Of D) w)) := by change 1 ≤ rdeg (SubA2State.M D) (SubA2State.A D) w; rw [← hnb_le_r w]; exact card_pos.mpr ⟨v, mem_nb.mpr (heq ▸ heR)⟩
        exact mem_filter.mpr ⟨hwW, hrv⟩
      have h2 := (card_le_card hsub).trans_eq rfl; rw [pair2 (mem_sdiff.mp heR).1] at h2
      by_cases h1e : (sc D) 0 = 1
      · omega
      · -- sc 0 ≥ 2: two distinct 2-subsets of 3-set W012 cover all 3 vertices!
        obtain ⟨e1, he1, e2, he2', hne⟩ := one_lt_card.mp (by omega : 1 < ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2).card)
        have hsub1 : e1 ⊆ (W012 D).filter fun w => 1 ≤ (V0Rec.r ((v0Of D) w)) := fun w hw => by
          obtain ⟨heR1, h12⟩ := mem_filter.mp he1
          have hwW : w ∈ (W012 D) := (mem_inter.mp ((eq_of_subset_of_card_le (inter_subset_left : e1 ∩ (W012 D) ⊆ e1) (by rw [h12, pair2 (mem_sdiff.mp heR1).1])) ▸ hw)).2
          obtain ⟨v, hve, hnev⟩ : ∃ v ∈ e1, v ≠ w := by
            have : 0 < (e1.erase w).card := by rw [card_erase_of_mem hw, pair2 (mem_sdiff.mp heR1).1]; omega
            obtain ⟨v, hv⟩ := card_pos.mp this; exact ⟨v, (mem_erase.mp hv).2, (mem_erase.mp hv).1⟩
          have heq : e1 = {w, v} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = v by simpa using hz) with rfl | rfl; exact hw; exact hve)
            (by rw [card_pair hnev.symm, pair2 (mem_sdiff.mp heR1).1])).symm
          exact mem_filter.mpr ⟨hwW, by change 1 ≤ rdeg (SubA2State.M D) (SubA2State.A D) w; rw [← hnb_le_r w]; exact card_pos.mpr ⟨v, mem_nb.mpr (heq ▸ heR1)⟩⟩
        have hsub2 : e2 ⊆ (W012 D).filter fun w => 1 ≤ (V0Rec.r ((v0Of D) w)) := fun w hw => by
          obtain ⟨heR2, h22⟩ := mem_filter.mp he2'
          have hwW : w ∈ (W012 D) := (mem_inter.mp ((eq_of_subset_of_card_le (inter_subset_left : e2 ∩ (W012 D) ⊆ e2) (by rw [h22, pair2 (mem_sdiff.mp heR2).1])) ▸ hw)).2
          obtain ⟨v, hve, hnev⟩ : ∃ v ∈ e2, v ≠ w := by
            have : 0 < (e2.erase w).card := by rw [card_erase_of_mem hw, pair2 (mem_sdiff.mp heR2).1]; omega
            obtain ⟨v, hv⟩ := card_pos.mp this; exact ⟨v, (mem_erase.mp hv).2, (mem_erase.mp hv).1⟩
          have heq : e2 = {w, v} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = v by simpa using hz) with rfl | rfl; exact hw; exact hve)
            (by rw [card_pair hnev.symm, pair2 (mem_sdiff.mp heR2).1])).symm
          exact mem_filter.mpr ⟨hwW, by change 1 ≤ rdeg (SubA2State.M D) (SubA2State.A D) w; rw [← hnb_le_r w]; exact card_pos.mpr ⟨v, mem_nb.mpr (heq ▸ heR2)⟩⟩
        have hu := card_le_card (union_subset hsub1 hsub2)
        have h3 : 3 ≤ (e1 ∪ e2).card := by
          have h1c := pair2 (mem_sdiff.mp (mem_filter.mp he1).1).1
          have h2c := pair2 (mem_sdiff.mp (mem_filter.mp he2').1).1
          by_contra hlt; have heq' : e1 = e2 := (eq_of_subset_of_card_le subset_union_left (by omega)).trans
            (eq_of_subset_of_card_le subset_union_right (by omega)).symm
          exact hne heq'
        omega
  · -- UB_NHW1_CR
    intro hnhw
    obtain ⟨w0, hw0⟩ := card_eq_one.mp hnhw
    have h1 := (SubA2State.sc1_eq_sum_W012 D); rw [(SubA2State.W012_split D)] at h1
    have h20 : (nb (remaining (SubA2State.M D) (SubA2State.A D)) w0 ∩ (W34 D)).card ≤ ∑ w ∈ (W34 D), if 1 ≤ (V1Rec.r ((v1Of D) w)) then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      refine card_le_card fun v hv => ?_
      obtain ⟨hnb, hvW⟩ := mem_inter.mp hv
      exact mem_filter.mpr ⟨hvW, by change 1 ≤ rdeg (SubA2State.M D) (SubA2State.A D) v; rw [← hnb_le_r v]; exact card_pos.mpr ⟨w0, mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp hnb)⟩⟩
    have hsc0 : (sc D) 0 ≤ ∑ w ∈ (W012_lo D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card := by
      have hlo_sub : ∀ e ∈ (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2, 1 ≤ (e ∩ (W012_lo D)).card := fun e he => by
        have he2 := (mem_filter.mp he).2
        have hhi_le : (e ∩ (W012_hi D)).card ≤ 1 := (card_le_card inter_subset_right).trans (Nat.le_of_eq hnhw)
        have hd : Disjoint (e ∩ (W012_hi D)) (e ∩ (W012_lo D)) := by
          rw [disjoint_left]; intro z h1 h2; have a := (mem_filter.mp (mem_inter.mp h1).2).2; have b := (mem_filter.mp (mem_inter.mp h2).2).2; simp [a] at b
        have hsp : (e ∩ (W012 D)).card = (e ∩ (W012_hi D)).card + (e ∩ (W012_lo D)).card := by
          rw [← card_union_of_disjoint hd]; congr 1; ext z; simp only [mem_union, mem_inter, W012_hi, W012_lo, mem_filter]; cases (V0Rec.isHi ((v0Of D) z)) <;> simp
        omega
      have h1 : ∀ w ∈ (W012_lo D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card =
          (((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2).filter fun e => w ∈ e).card := fun w hw => by
        have hwW := filter_subset _ _ hw
        refine card_nbij (fun v => ({w, v} : B)) ?_ ?_ ?_
        · intro v hv; obtain ⟨hnb, hvW⟩ := mem_inter.mp hv
          have he := mem_nb.mp hnb; have hne := mem_pair_ne (mem_sdiff.mp he).1
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨he, ?_⟩, by simp⟩
          rw [inter_eq_left.mpr (by intro z hz; rcases (show z = w ∨ z = v by simpa using hz) with rfl | rfl; exact hwW; exact hvW), card_pair hne]
        · intro v1 hv1 v2 hv2 heq
          have hne1 := mem_pair_ne (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hv1).1)).1
          dsimp only at heq; have hm : v1 ∈ ({w, v2} : B) := by rw [← heq]; simp
          exact (show v1 = w ∨ v1 = v2 by simpa using hm).resolve_left hne1.symm
        · intro e he; obtain ⟨heF, hwe⟩ := mem_filter.mp he; obtain ⟨heR, he2⟩ := mem_filter.mp heF
          have hsub : e ⊆ (W012 D) := eq_of_subset_of_card_le (inter_subset_left : e ∩ (W012 D) ⊆ e) (by rw [he2, pair2 (mem_sdiff.mp heR).1]) ▸ inter_subset_right
          obtain ⟨v, hve, hne⟩ : ∃ v ∈ e, v ≠ w := by
            have : 0 < (e.erase w).card := by rw [card_erase_of_mem hwe, pair2 (mem_sdiff.mp heR).1]; omega
            obtain ⟨v, hv⟩ := card_pos.mp this; exact ⟨v, (mem_erase.mp hv).2, (mem_erase.mp hv).1⟩
          have heq : e = {w, v} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = v by simpa using hz) with rfl | rfl; exact hwe; exact hve)
            (by rw [card_pair hne.symm, pair2 (mem_sdiff.mp heR).1])).symm
          exact ⟨v, mem_inter.mpr ⟨mem_nb.mpr (heq ▸ heR), hsub hve⟩, heq.symm⟩
      have hdc := dbl_count_mem ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2) (W012_lo D) id; dsimp only [id_eq] at hdc; rw [sum_congr rfl h1, hdc]
      calc (sc D) 0 = ∑ _e ∈ (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2, 1 := by rw [sum_const, smul_eq_mul, mul_one]; rfl
        _ ≤ ∑ e ∈ (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2, (e ∩ (W012_lo D)).card := sum_le_sum hlo_sub
    have hdisj_lo : ∀ w ∈ (W012_lo D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W34 D)).card + (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (W012 D)).card ≤ (V0Rec.r ((v0Of D) w)) := fun w _ => by
      rw [← card_union_of_disjoint ((SubA2State.disj_W012_W34 D).symm.mono inter_subset_right inter_subset_right)]
      exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans (Nat.le_of_eq (hnb_le_r w))
    have hsum := sum_le_sum hdisj_lo; rw [sum_add_distrib] at hsum
    rw [hw0, sum_singleton] at h1; omega

end SubA2State

end SubA2Setup

/- === SubA2SoundUb3 === -/

/- Soundness of color-coverage, F-pair, and Y-degree base UBs + c0-level UBs for SubA2 c0=1:
    C0_1..6, PYW1..4, PYY1..10/55/66, S2, U0_4, U1_3, RU4, LO1/2, NY1/2, LO012, LO34, HIY. -/



namespace SubA2Setup

open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 SubA2Farkas

namespace SubA2State

variable (D : SubA2State)

/- ### 1. Remaining edges avoiding `x` & bipartite degree-sum helper -/

private def EnoX : S := (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (SubA2State.x D) ∉ e
private def degNoX (v : V) : Nat := (nb (EnoX D) v).card

private lemma subset_of_card_inter_eq {a b : B} (h : (a ∩ b).card = a.card) : a ⊆ b :=
  eq_of_subset_of_card_le (inter_subset_left : a ∩ b ⊆ a) h.ge ▸ inter_subset_right

private lemma f_pair_wy_cov {p : Entry} (hpA : p ∈ (SubA2State.A D)) (hpF : p.2 ∈ (F_cols D)) {w y : V}
    (hpeq : p.1 = {w, y}) (hw : w ∈ (W012 D)) (hy : y ∈ (Y D)) :
    used (SubA2State.c D) (SubA2State.A D) w ∪ used (SubA2State.c D) (SubA2State.A D) y = univ := by
  have hxy : ({(SubA2State.x D), y} : B) ∈ remaining (SubA2State.M D) (SubA2State.A D) := mem_nb.mp hy
  have hxy_ne : (SubA2State.x D) ≠ y := fun h => (SubA2State.x_not_Y D) (h ▸ hy)
  have hxw_ne : (SubA2State.x D) ≠ w := fun h => (SubA2State.x_not_W012 D) (h ▸ hw)
  have hyw_ne : y ≠ w := fun h => disjoint_left.mp (SubA2State.disj_W012_Y D) hw (h ▸ hy)
  have hp' : (({y, w} : B), p.2) ∈ (SubA2State.A D) := by
    have : p = ({y, w}, p.2) := Prod.ext (hpeq.trans (Finset.pair_comm w y)) rfl
    exact this ▸ hpA
  have hfx : p.2 ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hpF).2
  ext col; simp only [mem_union, mem_univ, iff_true]
  by_cases hcy : col ∈ used (SubA2State.c D) (SubA2State.A D) y
  · exact Or.inr hcy
  · exact Or.inl (suba2_f_pair_cov_all (SubA2State.hA D) (SubA2State.hmin D) hxy_ne hxw_ne hyw_ne hxy hp' hfx hcy)

private lemma yy_f_pair_props {p : Entry} (hpA : p ∈ (SubA2State.A D)) (hpF : p.2 ∈ (F_cols D)) {y1 y2 : V}
    (hpeq : p.1 = {y1, y2}) (hy1 : y1 ∈ (Y D)) (hy2 : y2 ∈ (Y D)) :
    rdeg (SubA2State.M D) (SubA2State.A D) y1 = 5 ∧ rdeg (SubA2State.M D) (SubA2State.A D) y2 = 5 ∧
    uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y1 = 2 ∧ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y2 = 2 ∧
    1 ≤ td (SubA2State.M D) y1 ∧ 1 ≤ td (SubA2State.M D) y2 ∧
    (((SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) y1 ∧ (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y2) ∨ ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y1 ∧ (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) y2)) := by
  have hne : y1 ≠ y2 := by
    have h2 := pair2 ((SubA2State.hA D).1 p hpA).1; rw [hpeq] at h2; intro h; subst h; simp at h2
  have hp' : (({y1, y2} : B), p.2) ∈ (SubA2State.A D) := by
    have : p = ({y1, y2}, p.2) := Prod.ext hpeq rfl; exact this ▸ hpA
  have h := suba2_yy_f_pair_props (SubA2State.hL D) (SubA2State.hM D) (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hmin D) (SubA2State.hrx D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D) hy1 hy2 hne (mem_sdiff.mp hpF).2 hp'
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, ?_⟩
  by_cases hc1 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y1
  · exact Or.inr ⟨hc1, h.2.2.2.2.2.2.1.mp hc1⟩
  · exact Or.inl ⟨hc1, by by_contra hc2; exact hc1 (h.2.2.2.2.2.2.1.mpr hc2)⟩

private lemma degNoX_W012 {w : V} (hw : w ∈ (W012 D)) : (degNoX D) w = (V0Rec.r ((v0Of D) w)) := by
  have hxw : ∀ e ∈ remaining (SubA2State.M D) (SubA2State.A D), w ∈ e → (SubA2State.x D) ∉ e := fun e he hwe hxe => by
    have hxw_ne : (SubA2State.x D) ≠ w := fun h => (SubA2State.x_not_W012 D) (h ▸ hw)
    have heq : e = {(SubA2State.x D), w} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = (SubA2State.x D) ∨ z = w by simpa using hz) with rfl | rfl; exact hxe; exact hwe)
      (by rw [card_pair hxw_ne, pair2 (mem_sdiff.mp he).1])).symm
    have hA : ∃ o, (({(SubA2State.x D), w} : B), o) ∈ (SubA2State.A D) := by
      simp only [W012, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl; exact ⟨(SubA2Frame.i0 (SubA2State.F D)), (SubA2Frame.hp0 (SubA2State.F D))⟩; exact ⟨(SubA2Frame.i1 (SubA2State.F D)), (SubA2Frame.hp1 (SubA2State.F D))⟩; exact ⟨(SubA2Frame.i2 (SubA2State.F D)), (SubA2Frame.hp2 (SubA2State.F D))⟩
    obtain ⟨o, ho⟩ := hA; exact (mem_sdiff.mp he).2 (mem_image.mpr ⟨_, ho, heq.symm⟩)
  unfold degNoX
  have heq : nb (EnoX D) w = nb (remaining (SubA2State.M D) (SubA2State.A D)) w := by
    ext v; simp only [mem_nb, EnoX, mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, hxw _ h (by simp)⟩⟩
  rw [heq]; exact nb_card (fun e he => pair2 (mem_sdiff.mp he).1) w

private lemma degNoX_W34 {w : V} (hw : w ∈ (W34 D)) : (degNoX D) w = (V1Rec.r ((v1Of D) w)) := by
  have hxw : ∀ e ∈ remaining (SubA2State.M D) (SubA2State.A D), w ∈ e → (SubA2State.x D) ∉ e := fun e he hwe hxe => by
    have hxw_ne : (SubA2State.x D) ≠ w := fun h => (SubA2State.x_not_W34 D) (h ▸ hw)
    have hTx : w ∈ (SubA2Frame.Tx (SubA2State.F D)).1 := by rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; simp only [W34, mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
    have hxTx : (SubA2State.x D) ∈ (SubA2Frame.Tx (SubA2State.F D)).1 := by rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; simp
    have hne : e ≠ (SubA2Frame.Tx (SubA2State.F D)).1 := fun h => by have h2 := pair2 (mem_sdiff.mp he).1; rw [h] at h2; have h3 := (mem_filter.mp (SubA2Frame.Tx (SubA2State.F D)).2).2; omega
    have hle := QuadFrame.linear (SubA2State.hL D) e (QuadCore.subset (SubA2State.hM D) (mem_filter.mp (mem_sdiff.mp he).1).1)
      (SubA2Frame.Tx (SubA2State.F D)).1 (QuadCore.subset (SubA2State.hM D) (mem_filter.mp (SubA2Frame.Tx (SubA2State.F D)).2).1) hne
    have h2 : 2 ≤ (e ∩ (SubA2Frame.Tx (SubA2State.F D)).1).card := by
      rw [← card_pair hxw_ne]; exact card_le_card fun z hz => by
        rcases (show z = (SubA2State.x D) ∨ z = w by simpa using hz) with rfl | rfl; exact mem_inter.mpr ⟨hxe, hxTx⟩; exact mem_inter.mpr ⟨hwe, hTx⟩
    omega
  unfold degNoX
  have heq : nb (EnoX D) w = nb (remaining (SubA2State.M D) (SubA2State.A D)) w := by
    ext v; simp only [mem_nb, EnoX, mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, hxw _ h (by simp)⟩⟩
  rw [heq]; exact nb_card (fun e he => pair2 (mem_sdiff.mp he).1) w

private lemma degNoX_Y {y : V} (hy : y ∈ (Y D)) : (degNoX D) y = (V2Rec.r ((v2Of D) y)) - 1 := by
  have hxy : ({y, (SubA2State.x D)} : B) ∈ remaining (SubA2State.M D) (SubA2State.A D) := by rw [Finset.pair_comm]; exact mem_nb.mp hy
  have hmem : (SubA2State.x D) ∈ nb (remaining (SubA2State.M D) (SubA2State.A D)) y := mem_nb.mpr hxy
  unfold degNoX
  have heq : nb (EnoX D) y = (nb (remaining (SubA2State.M D) (SubA2State.A D)) y).erase (SubA2State.x D) := by
    ext v; simp only [mem_nb, EnoX, mem_filter, mem_erase]
    refine ⟨fun ⟨h1, h2⟩ => ⟨fun h => h2 (h ▸ by simp), h1⟩, fun ⟨hne, h1⟩ => ⟨h1, fun hx => ?_⟩⟩
    rcases (show (SubA2State.x D) = y ∨ (SubA2State.x D) = v by simpa using hx) with h | h
    · exact (SubA2State.x_not_Y D) (h ▸ hy)
    · exact hne h.symm
  have hnb := nb_card (E := remaining (SubA2State.M D) (SubA2State.A D)) (fun e he => pair2 (mem_sdiff.mp he).1) y; rw [heq, card_erase_of_mem hmem, hnb]; rfl

private lemma sum_degNoX_eq_sum_inter (P : B) :
    ∑ v ∈ P, (degNoX D) v = ∑ e ∈ (EnoX D), (e ∩ P).card := by
  have h1 : ∀ v ∈ P, (degNoX D) v = ((EnoX D).filter fun e => v ∈ e).card := fun v _ => by
    unfold degNoX
    refine card_nbij (fun u => ({v, u} : B)) ?_ ?_ ?_
    · intro u hu; exact mem_filter.mpr ⟨mem_nb.mp hu, by simp⟩
    · intro u1 h1 u2 h2 heq
      have hne := mem_pair_ne (mem_sdiff.mp (mem_filter.mp (mem_nb.mp h1)).1).1
      dsimp only at heq; have hm : u1 ∈ ({v, u2} : B) := by rw [← heq]; simp
      exact (show u1 = v ∨ u1 = u2 by simpa using hm).resolve_left hne.symm
    · intro e he; obtain ⟨heE, hve⟩ := mem_filter.mp he
      have h2 := pair2 (mem_sdiff.mp (mem_filter.mp heE).1).1
      obtain ⟨u, hue, hne⟩ : ∃ u ∈ e, u ≠ v := by
        have : 0 < (e.erase v).card := by rw [card_erase_of_mem hve, h2]; omega
        obtain ⟨u, hu⟩ := card_pos.mp this; exact ⟨u, (mem_erase.mp hu).2, (mem_erase.mp hu).1⟩
      have heq : e = {v, u} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = v ∨ z = u by simpa using hz) with rfl | rfl; exact hve; exact hue)
        (by rw [card_pair hne.symm, h2])).symm
      exact ⟨u, mem_nb.mpr (heq ▸ heE), heq.symm⟩
  have hdc := dbl_count_mem (EnoX D) P id; dsimp only [id_eq] at hdc; rw [sum_congr rfl h1, hdc]

private lemma rem_noX_bipartite (P Q : B)
    (hstep : ∀ u v : V, ({u, v} : B) ∈ (EnoX D) → u ∈ P → v ∈ P ∨ v ∈ Q) :
    ∑ v ∈ P, (degNoX D) v ≤ 2 * ((EnoX D).filter fun e => (e ∩ P).card = 2).card + ∑ v ∈ Q, (degNoX D) v := by
  rw [(SubA2State.sum_degNoX_eq_sum_inter D) P, (SubA2State.sum_degNoX_eq_sum_inter D) Q]
  have h2 : 2 * ((EnoX D).filter fun e => (e ∩ P).card = 2).card = ∑ e ∈ (EnoX D), if (e ∩ P).card = 2 then 2 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  rw [h2, ← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  have h2e := pair2 (mem_sdiff.mp (mem_filter.mp he).1).1
  have hle : (e ∩ P).card ≤ 2 := (card_le_card inter_subset_left).trans (Nat.le_of_eq h2e)
  interval_cases hP : (e ∩ P).card
  · omega
  · rw [if_neg (by omega), zero_add]
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (e ∩ P).card)
    have hue := (mem_inter.mp hu).1; have huP := (mem_inter.mp hu).2
    obtain ⟨v, hve, hne⟩ : ∃ v ∈ e, v ≠ u := by
      have : 0 < (e.erase u).card := by rw [card_erase_of_mem hue, h2e]; omega
      obtain ⟨v, hv⟩ := card_pos.mp this; exact ⟨v, (mem_erase.mp hv).2, (mem_erase.mp hv).1⟩
    have heq : e = {u, v} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = u ∨ z = v by simpa using hz) with rfl | rfl; exact hue; exact hve)
      (by rw [card_pair hne.symm, h2e])).symm
    rcases hstep u v (heq ▸ he) huP with hvP | hvQ
    · exfalso
      have hge2 : 2 ≤ (e ∩ P).card := by
        rw [← card_pair hne.symm]; exact card_le_card fun z hz => by
          rcases (show z = u ∨ z = v by simpa using hz) with rfl | rfl; exact mem_inter.mpr ⟨hue, huP⟩; exact mem_inter.mpr ⟨hve, hvP⟩
      omega
    · exact card_pos.mpr ⟨v, mem_inter.mpr ⟨hve, hvQ⟩⟩
  · rw [if_pos rfl]; omega

private lemma enox_uO_sum {u v : V} (he : ({u, v} : B) ∈ (EnoX D)) :
    4 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) u + uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v ∧
    ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) u ∨ (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v) ∧
    ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) u → (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v → 5 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) u + uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v) := by
  have hcov := suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) (mem_filter.mp he).1
  have hc0 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) u ∨ (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v := hcov (SubA2State.c0 D)
  have hOcov : (univ : Finset I) \ (F_cols D) = (used (SubA2State.c D) (SubA2State.A D) u \ (F_cols D)) ∪ (used (SubA2State.c D) (SubA2State.A D) v \ (F_cols D)) := by
    ext j; simp only [mem_sdiff, mem_union, mem_univ, true_and]
    have hj : j ∈ used (SubA2State.c D) (SubA2State.A D) u ∨ j ∈ used (SubA2State.c D) (SubA2State.A D) v := hcov j
    tauto
  have hcard4 : ((univ : Finset I) \ (F_cols D)).card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, (SubA2State.card_F D)]
  have hcu := card_union_add_card_inter (used (SubA2State.c D) (SubA2State.A D) u \ (F_cols D)) (used (SubA2State.c D) (SubA2State.A D) v \ (F_cols D))
  rw [← hOcov, hcard4] at hcu
  refine ⟨by unfold uOOf; omega, hc0, fun hu hv => ?_⟩
  have h1 : 1 ≤ ((used (SubA2State.c D) (SubA2State.A D) u \ (F_cols D)) ∩ (used (SubA2State.c D) (SubA2State.A D) v \ (F_cols D))).card :=
    card_pos.mpr ⟨(SubA2State.c0 D), mem_inter.mpr ⟨mem_sdiff.mpr ⟨hu, (SubA2State.c0_not_F D)⟩, mem_sdiff.mpr ⟨hv, (SubA2State.c0_not_F D)⟩⟩⟩
  unfold uOOf; omega

private lemma uO_W012 {w : V} (hw : w ∈ (W012 D)) : uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w = (V0Rec.uO ((v0Of D) w)) := by
  have hFsub : (F_cols D) ⊆ used (SubA2State.c D) (SubA2State.A D) w := fun f hf =>
    suba2_full_W012 (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hmin D) (SubA2State.hb0 D) (SubA2State.hrx D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D) hw (mem_sdiff.mp hf).2
  have huF3 : uFOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w = 3 := by unfold uFOf; rw [inter_eq_right.mpr hFsub, (SubA2State.card_F D)]
  have := uF_add_uO (SubA2State.hA D) (SubA2State.hc D) (F_cols D) w; unfold V0Rec.uO v0Of; dsimp only; omega

private lemma uO_W34 {w : V} (_hw : w ∈ (W34 D)) : uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w = (V1Rec.uO ((v1Of D) w)) := by
  have := uF_add_uO (SubA2State.hA D) (SubA2State.hc D) (F_cols D) w; unfold V1Rec.uO v1Of; dsimp only; omega

private lemma uO_Y {y : V} (_hy : y ∈ (Y D)) : uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y = (V2Rec.uO ((v2Of D) y)) := rfl

private lemma sum_noX_split (P : B) (hxP : (SubA2State.x D) ∉ P) (f : V → Nat) :
    ∑ v ∈ P, f v = (∑ w ∈ (W012 D).filter (· ∈ P), f w) + (∑ w ∈ (W34 D).filter (· ∈ P), f w) +
      ∑ y ∈ (Y D).filter (· ∈ P), f y := by
  have h := suba2_sum_V_split (SubA2State.F D) (fun v => if v ∈ P then f v else 0)
  dsimp only at h; rw [if_neg hxP, zero_add] at h
  simp only [← sum_filter] at h
  have hL : (univ : Finset V).filter (· ∈ P) = P := by ext v; simp
  rw [hL] at h; exact h

private lemma no_rem_W34 : ∀ e ∈ remaining (SubA2State.M D) (SubA2State.A D), (e ∩ (W34 D)).card ≤ 1 := fun e he => by
  by_contra h
  have h2 := pair2 (mem_sdiff.mp he).1
  have hsub : (W34 D) ⊆ e := eq_of_subset_of_card_le (inter_subset_right : e ∩ (W34 D) ⊆ (W34 D)) (by rw [(SubA2State.card_W34 D)]; omega) ▸ inter_subset_left
  have hsubTx : (W34 D) ⊆ (SubA2Frame.Tx (SubA2State.F D)).1 := fun v hv => by rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; simp only [W34, mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> simp
  have hne : e ≠ (SubA2Frame.Tx (SubA2State.F D)).1 := fun h => by rw [h] at h2; have h3 := (mem_filter.mp (SubA2Frame.Tx (SubA2State.F D)).2).2; omega
  have hlin := QuadFrame.linear (SubA2State.hL D) e (QuadCore.subset (SubA2State.hM D) (mem_filter.mp (mem_sdiff.mp he).1).1)
    (SubA2Frame.Tx (SubA2State.F D)).1 (QuadCore.subset (SubA2State.hM D) (mem_filter.mp (SubA2Frame.Tx (SubA2State.F D)).2).1) hne
  have := card_le_card (subset_inter hsub hsubTx); rw [(SubA2State.card_W34 D)] at this; omega

/- ### 2. C0_1..6, S2, U0_4, U1_3, RU4 -/

private lemma ub_c0_s2_u_ru4_sound :
    -- UB_C0_1
    ((∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 0 then (V0Rec.r ((v0Of D) w)) else 0) +
      (∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 0 then (V2Rec.r ((v2Of D) y)) - 1 else 0) ≤
      (∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 then (V0Rec.r ((v0Of D) w)) else 0) +
      (∑ w ∈ (W34 D), (V1Rec.r ((v1Of D) w))) + (∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 1 then (V2Rec.r ((v2Of D) y)) - 1 else 0)) ∧
    -- UB_C0_2
    ((∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ (V0Rec.uO ((v0Of D) w)) ≤ 2 then (V0Rec.r ((v0Of D) w)) else 0) +
      (∑ w ∈ (W34 D), if (V1Rec.uO ((v1Of D) w)) ≤ 2 then (V1Rec.r ((v1Of D) w)) else 0) +
      (∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ (V2Rec.uO ((v2Of D) y)) ≤ 2 then (V2Rec.r ((v2Of D) y)) - 1 else 0) ≤
      (∑ w ∈ (W012 D), if !((V0Rec.uc0 ((v0Of D) w)) = 1 ∧ (V0Rec.uO ((v0Of D) w)) ≤ 2) then (V0Rec.r ((v0Of D) w)) else 0) +
      (∑ w ∈ (W34 D), if 3 ≤ (V1Rec.uO ((v1Of D) w)) then (V1Rec.r ((v1Of D) w)) else 0) +
      (∑ y ∈ (Y D), if !((V2Rec.uc0 ((v2Of D) y)) = 1 ∧ (V2Rec.uO ((v2Of D) y)) ≤ 2) then (V2Rec.r ((v2Of D) y)) - 1 else 0)) ∧
    -- UB_C0_3
    ((sc D) 0 ≤ 3 - c2n (3 - (SubA2State.wA0 D))) ∧
    -- UB_C0_4
    ((sc D) 0 ≤ (3 - (SubA2State.wA0 D)) * (SubA2State.wA0 D) + ∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w)) then (SubA2State.wA0 D) else 0) ∧
    -- UB_C0_5
    ((sc D) 2 + (sc D) 3 ≤ 15 - c2n (6 - (SubA2State.yA0 D))) ∧
    -- UB_C0_6
    ((sc D) 0 ≤ ∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 then (V0Rec.r ((v0Of D) w)) else 0) ∧
    -- UB_S2
    ((∑ w ∈ (W012 D), if (V0Rec.isW52 ((v0Of D) w)) then (V0Rec.r ((v0Of D) w)) else 0) +
      (∑ y ∈ (Y D), if (V2Rec.isY52 ((v2Of D) y)) then (V2Rec.r ((v2Of D) y)) - 1 else 0) ≤
      2 * (sc D) 14 +
      (∑ w ∈ (W012 D), if !(V0Rec.isW52 ((v0Of D) w)) ∧ 2 ≤ (V0Rec.uO ((v0Of D) w)) then (V0Rec.r ((v0Of D) w)) else 0) +
      (∑ w ∈ (W34 D), if 2 ≤ (V1Rec.uO ((v1Of D) w)) then (V1Rec.r ((v1Of D) w)) else 0) +
      (∑ y ∈ (Y D), if !(V2Rec.isY52 ((v2Of D) y)) ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) then (V2Rec.r ((v2Of D) y)) - 1 else 0)) ∧
    -- UB_U0_4
    ((∑ y ∈ (Y D), if (V2Rec.uO ((v2Of D) y)) = 0 then (V2Rec.r ((v2Of D) y)) - 1 else 0) ≤
      (∑ w ∈ (W012 D), if (V0Rec.uO ((v0Of D) w)) = 4 then (V0Rec.r ((v0Of D) w)) else 0) +
      (∑ w ∈ (W34 D), if (V1Rec.uO ((v1Of D) w)) = 4 then (V1Rec.r ((v1Of D) w)) else 0) +
      (∑ y ∈ (Y D), if (V2Rec.uO ((v2Of D) y)) = 4 then (V2Rec.r ((v2Of D) y)) - 1 else 0)) ∧
    -- UB_U1_3
    ((∑ w ∈ (W012 D), if (V0Rec.uO ((v0Of D) w)) ≤ 1 then (V0Rec.r ((v0Of D) w)) else 0) +
      (∑ w ∈ (W34 D), if (V1Rec.uO ((v1Of D) w)) ≤ 1 then (V1Rec.r ((v1Of D) w)) else 0) +
      (∑ y ∈ (Y D), if (V2Rec.uO ((v2Of D) y)) ≤ 1 then (V2Rec.r ((v2Of D) y)) - 1 else 0) ≤
      (∑ w ∈ (W012 D), if 3 ≤ (V0Rec.uO ((v0Of D) w)) then (V0Rec.r ((v0Of D) w)) else 0) +
      (∑ w ∈ (W34 D), if 3 ≤ (V1Rec.uO ((v1Of D) w)) then (V1Rec.r ((v1Of D) w)) else 0) +
      (∑ y ∈ (Y D), if 3 ≤ (V2Rec.uO ((v2Of D) y)) then (V2Rec.r ((v2Of D) y)) - 1 else 0)) ∧
    -- UB_RU4
    ((∑ w ∈ (W012 D), 4 * (V0Rec.r ((v0Of D) w))) + (∑ w ∈ (W34 D), 4 * (V1Rec.r ((v1Of D) w))) + 4 * (sc D) 2 + 4 * (sc D) 3 ≤
      4 * (sc D) 0 + 4 * (sc D) 1 +
      (∑ w ∈ (W012 D), (V0Rec.r ((v0Of D) w)) * (V0Rec.uO ((v0Of D) w))) + (∑ w ∈ (W34 D), (V1Rec.r ((v1Of D) w)) * (V1Rec.uO ((v1Of D) w))) +
      (∑ y ∈ (Y D), (V2Rec.ru ((v2Of D) y)))) := by
  have hc0_W34 : ∀ w ∈ (W34 D), (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w := fun w hw =>
    mem_union_left _ (mem_tc.mpr ⟨(SubA2Frame.Tx (SubA2State.F D)), by rw [(SubA2Frame.hTx_eq (SubA2State.F D))]; simp only [W34, mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> simp, (SubA2Frame.hTxc (SubA2State.F D))⟩)
  have hno_inside : ∀ P : B, (∀ u v, ({u, v} : B) ∈ (EnoX D) → u ∈ P → v ∉ P) → ((EnoX D).filter fun e => (e ∩ P).card = 2).card = 0 := fun P h => by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro e he; obtain ⟨heE, he2⟩ := mem_filter.mp he
    have h2 := pair2 (mem_sdiff.mp (mem_filter.mp heE).1).1
    have hsub : e ⊆ P := subset_of_card_inter_eq (by rw [he2, h2])
    obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp h2; exact h u v heE (hsub (by simp)) (hsub (by simp))
  have hc2n : ∀ n, n.choose 2 = c2n n := fun n => by rw [Nat.choose_two_right]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- UB_C0_1
    let P := (univ : Finset V).filter fun v => v ≠ (SubA2State.x D) ∧ (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) v
    let Q := (univ : Finset V).filter fun v => v ≠ (SubA2State.x D) ∧ (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v
    have hbp := (SubA2State.rem_noX_bipartite D) P Q (fun u v he hu => Or.inr (mem_filter.mpr ⟨mem_univ _, fun hx => (mem_filter.mp he).2 (hx ▸ by simp),
      ((SubA2State.enox_uO_sum D) he).2.1.resolve_left (mem_filter.mp hu).2.2⟩))
    rw [hno_inside P (fun u v he hu hv => ((SubA2State.enox_uO_sum D) he).2.1.elim (mem_filter.mp hu).2.2 (mem_filter.mp hv).2.2),
        mul_zero, zero_add, (SubA2State.sum_noX_split D) P (by simp [P]), (SubA2State.sum_noX_split D) Q (by simp [Q])] at hbp
    have hPW34 : ∑ w ∈ (W34 D).filter (· ∈ P), (degNoX D) w = 0 := sum_eq_zero fun w hw => ((mem_filter.mp (mem_filter.mp hw).2).2.2 (hc0_W34 w (mem_filter.mp hw).1)).elim
    have hQW34 : ∑ w ∈ (W34 D).filter (· ∈ Q), (degNoX D) w = ∑ w ∈ (W34 D), (V1Rec.r ((v1Of D) w)) := by
      have : (W34 D).filter (· ∈ Q) = (W34 D) := by ext w; simp only [mem_filter, Q, mem_univ, true_and, and_iff_left_iff_imp]; intro hw; exact ⟨fun h => (SubA2State.x_not_W34 D) (h ▸ hw), hc0_W34 w hw⟩
      rw [this]; exact sum_congr rfl fun w hw => (SubA2State.degNoX_W34 D) hw
    have hPW0 : ∑ w ∈ (W012 D).filter (· ∈ P), (degNoX D) w = ∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 0 then (V0Rec.r ((v0Of D) w)) else 0 := by
      rw [sum_filter]; exact sum_congr rfl fun w hw => by have hne : w ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_W012 D) (h ▸ hw); by_cases hc : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w <;> simp [P, v0Of, hne, hc, (SubA2State.degNoX_W012 D) hw]
    have hQW0 : ∑ w ∈ (W012 D).filter (· ∈ Q), (degNoX D) w = ∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 then (V0Rec.r ((v0Of D) w)) else 0 := by
      rw [sum_filter]; exact sum_congr rfl fun w hw => by have hne : w ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_W012 D) (h ▸ hw); by_cases hc : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w <;> simp [Q, v0Of, hne, hc, (SubA2State.degNoX_W012 D) hw]
    have hPY : ∑ y ∈ (Y D).filter (· ∈ P), (degNoX D) y = ∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 0 then (V2Rec.r ((v2Of D) y)) - 1 else 0 := by
      rw [sum_filter]; exact sum_congr rfl fun y hy => by have hne : y ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_Y D) (h ▸ hy); by_cases hc : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y <;> simp [P, v2Of, hne, hc, (SubA2State.degNoX_Y D) hy]
    have hQY : ∑ y ∈ (Y D).filter (· ∈ Q), (degNoX D) y = ∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 1 then (V2Rec.r ((v2Of D) y)) - 1 else 0 := by
      rw [sum_filter]; exact sum_congr rfl fun y hy => by have hne : y ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_Y D) (h ▸ hy); by_cases hc : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y <;> simp [Q, v2Of, hne, hc, (SubA2State.degNoX_Y D) hy]
    omega
  · -- UB_C0_2
    let P := (univ : Finset V).filter fun v => v ≠ (SubA2State.x D) ∧ (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v ∧ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v ≤ 2
    let Q := (univ : Finset V).filter fun v => v ≠ (SubA2State.x D) ∧ ¬ ((SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v ∧ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v ≤ 2)
    have hbp := (SubA2State.rem_noX_bipartite D) P Q (fun u v he hu => Or.inr (mem_filter.mpr ⟨mem_univ _, fun hx => (mem_filter.mp he).2 (hx ▸ by simp),
      fun ⟨hv1, hv2⟩ => by have := ((SubA2State.enox_uO_sum D) he).2.2 (mem_filter.mp hu).2.2.1 hv1; have := (mem_filter.mp hu).2.2.2; omega⟩))
    rw [hno_inside P (fun u v he hu hv => by have := ((SubA2State.enox_uO_sum D) he).2.2 (mem_filter.mp hu).2.2.1 (mem_filter.mp hv).2.2.1; have := (mem_filter.mp hu).2.2.2; have := (mem_filter.mp hv).2.2.2; omega),
        mul_zero, zero_add, (SubA2State.sum_noX_split D) P (by simp [P]), (SubA2State.sum_noX_split D) Q (by simp [Q])] at hbp
    have hPW0 : ∑ w ∈ (W012 D).filter (· ∈ P), (degNoX D) w = ∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ (V0Rec.uO ((v0Of D) w)) ≤ 2 then (V0Rec.r ((v0Of D) w)) else 0 := by
      rw [sum_filter]; exact sum_congr rfl fun w hw => by have hne : w ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_W012 D) (h ▸ hw); by_cases hc : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w <;> simp [P, v0Of, hne, hc, (SubA2State.uO_W012 D) hw, (SubA2State.degNoX_W012 D) hw]
    have hQW0 : ∑ w ∈ (W012 D).filter (· ∈ Q), (degNoX D) w = ∑ w ∈ (W012 D), if !((V0Rec.uc0 ((v0Of D) w)) = 1 ∧ (V0Rec.uO ((v0Of D) w)) ≤ 2) then (V0Rec.r ((v0Of D) w)) else 0 := by
      rw [sum_filter]; exact sum_congr rfl fun w hw => by have hne : w ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_W012 D) (h ▸ hw); by_cases hc : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w <;> simp [Q, v0Of, hne, hc, (SubA2State.uO_W012 D) hw, (SubA2State.degNoX_W012 D) hw]
    have hPW3 : ∑ w ∈ (W34 D).filter (· ∈ P), (degNoX D) w = ∑ w ∈ (W34 D), if (V1Rec.uO ((v1Of D) w)) ≤ 2 then (V1Rec.r ((v1Of D) w)) else 0 := by
      rw [sum_filter]; exact sum_congr rfl fun w hw => by have hne : w ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_W34 D) (h ▸ hw); simp [P, hne, hc0_W34 w hw, (SubA2State.uO_W34 D) hw, (SubA2State.degNoX_W34 D) hw]
    have hQW3 : ∑ w ∈ (W34 D).filter (· ∈ Q), (degNoX D) w = ∑ w ∈ (W34 D), if 3 ≤ (V1Rec.uO ((v1Of D) w)) then (V1Rec.r ((v1Of D) w)) else 0 := by
      rw [sum_filter]; refine sum_congr rfl fun w hw => ?_
      have hne : w ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_W34 D) (h ▸ hw)
      have hc0w : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w := hc0_W34 w hw
      have huOw : uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w = (V1Rec.uO ((v1Of D) w)) := (SubA2State.uO_W34 D) hw
      rw [(SubA2State.degNoX_W34 D) hw]
      by_cases h2 : (V1Rec.uO ((v1Of D) w)) ≤ 2
      · rw [if_neg (by simp only [Q, mem_filter, mem_univ, true_and]; intro h; exact h.2 ⟨hc0w, huOw ▸ h2⟩), if_neg (by omega)]
      · rw [if_pos (by simp only [Q, mem_filter, mem_univ, true_and]; exact ⟨hne, fun h => h2 (huOw ▸ h.2)⟩), if_pos (by omega)]
    have hPY : ∑ y ∈ (Y D).filter (· ∈ P), (degNoX D) y = ∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ (V2Rec.uO ((v2Of D) y)) ≤ 2 then (V2Rec.r ((v2Of D) y)) - 1 else 0 := by
      rw [sum_filter]; exact sum_congr rfl fun y hy => by have hne : y ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_Y D) (h ▸ hy); rw [(SubA2State.degNoX_Y D) hy]; by_cases hc : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y <;> simp [P, hne, hc, (SubA2State.uO_Y D) hy, show (V2Rec.uc0 ((v2Of D) y)) = if (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y then 1 else 0 from rfl]
    have hQY : ∑ y ∈ (Y D).filter (· ∈ Q), (degNoX D) y = ∑ y ∈ (Y D), if !((V2Rec.uc0 ((v2Of D) y)) = 1 ∧ (V2Rec.uO ((v2Of D) y)) ≤ 2) then (V2Rec.r ((v2Of D) y)) - 1 else 0 := by
      rw [sum_filter]; exact sum_congr rfl fun y hy => by have hne : y ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_Y D) (h ▸ hy); rw [(SubA2State.degNoX_Y D) hy]; by_cases hc : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y <;> simp [Q, hne, hc, (SubA2State.uO_Y D) hy, show (V2Rec.uc0 ((v2Of D) y)) = if (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y then 1 else 0 from rfl]
    omega
  · -- UB_C0_3
    let W0 := (W012 D).filter fun w => (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w
    have hW0c : W0.card = 3 - (SubA2State.wA0 D) := by
      have := card_filter_add_card_filter_not (s := (W012 D)) (p := fun w => (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w)
      rw [(SubA2State.card_W012 D)] at this; change (SubA2State.wA0 D) + W0.card = 3 at this; omega
    have hsub : (remaining (SubA2State.M D) (SubA2State.A D)).filter (fun e => (e ∩ (W012 D)).card = 2) ⊆ (W012 D).powersetCard 2 \ W0.powersetCard 2 := fun e he => by
      obtain ⟨heR, he2⟩ := mem_filter.mp he; have h2 := pair2 (mem_sdiff.mp heR).1
      have heW : e ⊆ (W012 D) := subset_of_card_inter_eq (by rw [he2, h2])
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨heW, h2⟩, fun hW0 => ?_⟩
      obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp h2; have hs0 := (mem_powersetCard.mp hW0).1
      exact (suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) heR (SubA2State.c0 D)).elim (mem_filter.mp (hs0 (by simp))).2 (mem_filter.mp (hs0 (by simp))).2
    have hle := card_le_card hsub
    rw [card_sdiff_of_subset (powersetCard_mono (filter_subset _ _)), card_powersetCard, card_powersetCard, (SubA2State.card_W012 D), hW0c, hc2n, hc2n] at hle
    exact hle
  · -- UB_C0_4
    let E0 := (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2
    let W1 := (W012 D).filter fun w => (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w
    let W0 := (W012 D).filter fun w => (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w
    let W1hi := (W012 D).filter fun w => (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w))
    have hW0c : W0.card = 3 - (SubA2State.wA0 D) := by
      have := card_filter_add_card_filter_not (s := (W012 D)) (p := fun w => (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w)
      rw [(SubA2State.card_W012 D)] at this; change (SubA2State.wA0 D) + W0.card = 3 at this; omega
    have hpart : E0.card = (E0.filter fun e => (e ∩ W0).card = 1).card + (E0.filter fun e => (e ∩ W0).card ≠ 1).card := by
      rw [card_filter_add_card_filter_not]
    have h1 : (E0.filter fun e => (e ∩ W0).card = 1).card ≤ (3 - (SubA2State.wA0 D)) * (SubA2State.wA0 D) := by
      calc (E0.filter fun e => (e ∩ W0).card = 1).card
          = ∑ e ∈ E0.filter (fun e => (e ∩ W0).card = 1), (e ∩ W0).card := by
            rw [card_eq_sum_ones]; exact sum_congr rfl fun e he => (mem_filter.mp he).2.symm
        _ = ∑ w ∈ W0, ((E0.filter fun e => (e ∩ W0).card = 1).filter fun e => w ∈ e).card := by have hdc := dbl_count_mem (E0.filter fun e => (e ∩ W0).card = 1) W0 id; dsimp only [id_eq] at hdc; exact hdc.symm
        _ ≤ ∑ _w ∈ W0, W1.card := sum_le_sum fun w hw => by
            refine card_le_card_of_injOn (fun e => if h : (e ∩ W1).Nonempty then Classical.choose h else (SubA2State.x D)) ?_ ?_
            · intro e he; obtain ⟨he1, _⟩ := mem_filter.mp he; obtain ⟨he0, heW0⟩ := mem_filter.mp he1; obtain ⟨_, he2⟩ := mem_filter.mp he0
              have hsp : (e ∩ (W012 D)).card = (e ∩ W0).card + (e ∩ W1).card := by
                rw [← card_union_of_disjoint (by rw [disjoint_left]; intro z a b; exact (mem_filter.mp (mem_inter.mp a).2).2 (mem_filter.mp (mem_inter.mp b).2).2)]
                congr 1; ext z; simp [W0, W1]; tauto
              have hne : (e ∩ W1).Nonempty := card_pos.mp (by omega)
              dsimp only; rw [dif_pos hne]; exact (mem_inter.mp (Classical.choose_spec hne)).2
            · intro e1 h1 e2 h2 heq
              have hmk : ∀ e ∈ (E0.filter fun e => (e ∩ W0).card = 1).filter (fun e => w ∈ e),
                  ∃ hne : (e ∩ W1).Nonempty, e = {w, Classical.choose hne} := fun e he => by
                obtain ⟨he1, hwe⟩ := mem_filter.mp he; obtain ⟨he0, heW0⟩ := mem_filter.mp he1; obtain ⟨heR, he2⟩ := mem_filter.mp he0
                have hsp : (e ∩ (W012 D)).card = (e ∩ W0).card + (e ∩ W1).card := by
                  rw [← card_union_of_disjoint (by rw [disjoint_left]; intro z a b; exact (mem_filter.mp (mem_inter.mp a).2).2 (mem_filter.mp (mem_inter.mp b).2).2)]
                  congr 1; ext z; simp [W0, W1]; tauto
                have hne : (e ∩ W1).Nonempty := card_pos.mp (by omega)
                have hwne : w ≠ Classical.choose hne := fun h => (mem_filter.mp hw).2 (h ▸ (mem_filter.mp (mem_inter.mp (Classical.choose_spec hne)).2).2)
                exact ⟨hne, (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = _ by simpa using hz) with rfl | rfl; exact hwe; exact (mem_inter.mp (Classical.choose_spec hne)).1)
                  (by rw [card_pair hwne, pair2 (mem_sdiff.mp heR).1])).symm⟩
              obtain ⟨hn1, he1⟩ := hmk e1 h1; obtain ⟨hn2, he2⟩ := hmk e2 h2
              dsimp only at heq; rw [dif_pos hn1, dif_pos hn2] at heq; rw [he1, he2, heq]
        _ = (3 - (SubA2State.wA0 D)) * (SubA2State.wA0 D) := by rw [sum_const, smul_eq_mul, hW0c]; rfl
    have h2 : (E0.filter fun e => (e ∩ W0).card ≠ 1).card ≤ ∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w)) then (SubA2State.wA0 D) else 0 := by
      have hge1 : ∀ e ∈ E0.filter (fun e => (e ∩ W0).card ≠ 1), 1 ≤ (e ∩ W1hi).card := fun e he => by
        obtain ⟨he0, hne1⟩ := mem_filter.mp he; obtain ⟨heR, he2⟩ := mem_filter.mp he0
        have h2 := pair2 (mem_sdiff.mp heR).1
        have heW : e ⊆ (W012 D) := subset_of_card_inter_eq (by rw [he2, h2])
        have heE : e ∈ (EnoX D) := mem_filter.mpr ⟨heR, fun hx => (SubA2State.x_not_W012 D) (heW hx)⟩
        obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp h2
        have huW : u ∈ (W012 D) := heW (by simp); have hvW : v ∈ (W012 D) := heW (by simp)
        have hcov := (SubA2State.enox_uO_sum D) heE
        have hu1 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) u := by
          by_contra hu0; have hv1 := hcov.2.1.resolve_left hu0
          have : ({u, v} : B) ∩ W0 = {u} := by
            ext z; simp only [mem_inter, mem_insert, mem_singleton, W0, mem_filter]
            exact ⟨fun ⟨a, b⟩ => a.elim id (fun h => (b.2 (h ▸ hv1)).elim), fun h => ⟨Or.inl h, h ▸ huW, h ▸ hu0⟩⟩
          exact hne1 (by rw [this, card_singleton])
        have hv1 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) v := by
          by_contra hv0
          have : ({u, v} : B) ∩ W0 = {v} := by
            ext z; simp only [mem_inter, mem_insert, mem_singleton, W0, mem_filter]
            exact ⟨fun ⟨a, b⟩ => a.elim (fun h => (b.2 (h ▸ hu1)).elim) id, fun h => ⟨Or.inr h, h ▸ hvW, h ▸ hv0⟩⟩
          exact hne1 (by rw [this, card_singleton])
        have h5 := hcov.2.2 hu1 hv1; rw [(SubA2State.uO_W012 D) huW, (SubA2State.uO_W012 D) hvW] at h5
        by_cases hu3 : 3 ≤ (V0Rec.uO ((v0Of D) u))
        · exact card_pos.mpr ⟨u, mem_inter.mpr ⟨by simp, mem_filter.mpr ⟨huW, by simp [v0Of, hu1], hu3⟩⟩⟩
        · exact card_pos.mpr ⟨v, mem_inter.mpr ⟨by simp, mem_filter.mpr ⟨hvW, by simp [v0Of, hv1], by omega⟩⟩⟩
      calc (E0.filter fun e => (e ∩ W0).card ≠ 1).card
          ≤ ∑ e ∈ E0.filter (fun e => (e ∩ W0).card ≠ 1), (e ∩ W1hi).card := by
            rw [card_eq_sum_ones]; exact sum_le_sum hge1
        _ = ∑ w ∈ W1hi, ((E0.filter fun e => (e ∩ W0).card ≠ 1).filter fun e => w ∈ e).card := by have hdc := dbl_count_mem (E0.filter fun e => (e ∩ W0).card ≠ 1) W1hi id; dsimp only [id_eq] at hdc; exact hdc.symm
        _ ≤ ∑ _w ∈ W1hi, W1.card := sum_le_sum fun w hw => by
            refine card_le_card_of_injOn (fun e => if h : (e.erase w).Nonempty then Classical.choose h else (SubA2State.x D)) ?_ ?_
            · intro e he; obtain ⟨he1, hwe⟩ := mem_filter.mp he; obtain ⟨he0, hne1⟩ := mem_filter.mp he1; obtain ⟨heR, he2⟩ := mem_filter.mp he0
              have h2 := pair2 (mem_sdiff.mp heR).1
              have heW : e ⊆ (W012 D) := subset_of_card_inter_eq (by rw [he2, h2])
              have hne : (e.erase w).Nonempty := card_pos.mp (by rw [card_erase_of_mem hwe, h2]; omega)
              dsimp only; rw [dif_pos hne]
              have hv := Classical.choose_spec hne; have hve := (mem_erase.mp hv).2; have hnev := (mem_erase.mp hv).1
              have hw1 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w := by have := (mem_filter.mp hw).2.1; unfold v0Of at this; by_contra h; simp [h] at this
              refine mem_filter.mpr ⟨heW hve, ?_⟩; by_contra hv0
              have heq : e = {w, Classical.choose hne} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = _ by simpa using hz) with rfl | rfl; exact hwe; exact hve)
                (by rw [card_pair hnev.symm, h2])).symm
              have h0 : ({w, Classical.choose hne} : B) ∩ W0 = {Classical.choose hne} := by
                ext z; simp only [mem_inter, mem_insert, mem_singleton, W0, mem_filter]
                exact ⟨fun ⟨a, b⟩ => a.elim (fun h => (b.2 (h ▸ hw1)).elim) id, fun h => ⟨Or.inr h, h ▸ heW hve, h ▸ hv0⟩⟩
              exact hne1 (by rw [heq, h0, card_singleton])
            · intro e1 h1 e2 h2 heq
              have hmk : ∀ e ∈ (E0.filter fun e => (e ∩ W0).card ≠ 1).filter (fun e => w ∈ e),
                  ∃ hne : (e.erase w).Nonempty, e = {w, Classical.choose hne} := fun e he => by
                obtain ⟨he1, hwe⟩ := mem_filter.mp he; obtain ⟨he0, _⟩ := mem_filter.mp he1; obtain ⟨heR, _⟩ := mem_filter.mp he0
                have h2 := pair2 (mem_sdiff.mp heR).1
                have hne : (e.erase w).Nonempty := card_pos.mp (by rw [card_erase_of_mem hwe, h2]; omega)
                have hnev := (mem_erase.mp (Classical.choose_spec hne)).1
                exact ⟨hne, (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = _ by simpa using hz) with rfl | rfl; exact hwe; exact (mem_erase.mp (Classical.choose_spec hne)).2)
                  (by rw [card_pair hnev.symm, h2])).symm⟩
              obtain ⟨hn1, he1⟩ := hmk e1 h1; obtain ⟨hn2, he2⟩ := hmk e2 h2
              dsimp only at heq; rw [dif_pos hn1, dif_pos hn2] at heq; rw [he1, he2, heq]
        _ = ∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 ∧ 3 ≤ (V0Rec.uO ((v0Of D) w)) then (SubA2State.wA0 D) else 0 := by rw [sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul]; rfl
    change E0.card ≤ _; omega
  · -- UB_C0_5
    let Y0 := (Y D).filter fun y => (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) y
    have hY0c : Y0.card = 6 - (SubA2State.yA0 D) := by
      have := card_filter_add_card_filter_not (s := (Y D)) (p := fun y => (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y)
      rw [(SubA2State.card_Y D)] at this; change (SubA2State.yA0 D) + Y0.card = 6 at this; omega
    have hpart : (sc D) 2 + (sc D) 3 = ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (Y D)).card = 2).card := by
      change ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (Y_hi D)).card = 2).card +
        ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (Y D)).card = 2 ∧ (e ∩ (Y_hi D)).card ≤ 1).card = _
      rw [← card_union_of_disjoint (by rw [disjoint_left]; intro e a b; have := (mem_filter.mp a).2; have := (mem_filter.mp b).2.2; omega)]
      congr 1; ext e; simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨heR, hhi2⟩ | ⟨heR, hY2, _⟩)
        · have hle : (e ∩ (Y_hi D)).card ≤ (e ∩ (Y D)).card := card_le_card (inter_subset_inter_left (filter_subset _ _))
          have h2 := (card_le_card (inter_subset_left : e ∩ (Y D) ⊆ e)).trans (Nat.le_of_eq (pair2 (mem_sdiff.mp heR).1))
          exact ⟨heR, by omega⟩
        · exact ⟨heR, hY2⟩
      · rintro ⟨heR, hY2⟩
        have hle : (e ∩ (Y_hi D)).card ≤ 2 := (card_le_card inter_subset_left).trans (Nat.le_of_eq (pair2 (mem_sdiff.mp heR).1))
        by_cases h2 : (e ∩ (Y_hi D)).card = 2; exact Or.inl ⟨heR, h2⟩; exact Or.inr ⟨heR, hY2, by omega⟩
    rw [hpart]
    have hsub : (remaining (SubA2State.M D) (SubA2State.A D)).filter (fun e => (e ∩ (Y D)).card = 2) ⊆ (Y D).powersetCard 2 \ Y0.powersetCard 2 := fun e he => by
      obtain ⟨heR, he2⟩ := mem_filter.mp he; have h2 := pair2 (mem_sdiff.mp heR).1
      have heY : e ⊆ (Y D) := subset_of_card_inter_eq (by rw [he2, h2])
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨heY, h2⟩, fun hY0 => ?_⟩
      obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp h2; have hs0 := (mem_powersetCard.mp hY0).1
      exact (suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) heR (SubA2State.c0 D)).elim (mem_filter.mp (hs0 (by simp))).2 (mem_filter.mp (hs0 (by simp))).2
    have hle := card_le_card hsub
    rw [card_sdiff_of_subset (powersetCard_mono (filter_subset _ _)), card_powersetCard, card_powersetCard, (SubA2State.card_Y D), hY0c, hc2n, hc2n] at hle
    exact hle
  · -- UB_C0_6
    let W1 := (W012 D).filter fun w => (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w
    have hge1 : ∀ e ∈ (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2, 1 ≤ (e ∩ W1).card := fun e he => by
      obtain ⟨heR, he2⟩ := mem_filter.mp he; have h2 := pair2 (mem_sdiff.mp heR).1
      have heW : e ⊆ (W012 D) := subset_of_card_inter_eq (by rw [he2, h2])
      obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp h2
      rcases suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) heR (SubA2State.c0 D) with hu | hv
      · exact card_pos.mpr ⟨u, mem_inter.mpr ⟨by simp, mem_filter.mpr ⟨heW (by simp), hu⟩⟩⟩
      · exact card_pos.mpr ⟨v, mem_inter.mpr ⟨by simp, mem_filter.mpr ⟨heW (by simp), hv⟩⟩⟩
    calc (sc D) 0 ≤ ∑ e ∈ (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2, (e ∩ W1).card := by
          change ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2).card ≤ _
          rw [card_eq_sum_ones]; exact sum_le_sum hge1
      _ ≤ ∑ e ∈ (EnoX D), (e ∩ W1).card := sum_le_sum_of_subset_of_nonneg (fun e he =>
          mem_filter.mpr ⟨(mem_filter.mp he).1, fun hx => (SubA2State.x_not_W012 D) ((subset_of_card_inter_eq (by rw [(mem_filter.mp he).2, pair2 (mem_sdiff.mp (mem_filter.mp he).1).1])) hx)⟩) fun _ _ _ => Nat.zero_le _
      _ = ∑ w ∈ W1, (degNoX D) w := ((SubA2State.sum_degNoX_eq_sum_inter D) W1).symm
      _ = ∑ w ∈ (W012 D), if (V0Rec.uc0 ((v0Of D) w)) = 1 then (V0Rec.r ((v0Of D) w)) else 0 := by
          rw [sum_filter]; refine sum_congr rfl fun w hw => ?_
          by_cases hc : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w <;> simp [v0Of, hc, (SubA2State.degNoX_W012 D) hw]
  · -- UB_S2
    let P := (W52 D) ∪ (Y52 D)
    let Q := (univ : Finset V).filter fun v => v ≠ (SubA2State.x D) ∧ v ∉ P ∧ 2 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v
    have hxP : (SubA2State.x D) ∉ P := fun h => (mem_union.mp h).elim (fun h1 => (SubA2State.x_not_W012 D) (filter_subset _ _ h1)) (fun h2 => (SubA2State.x_not_Y D) (filter_subset _ _ h2))
    have hPuO : ∀ u ∈ P, uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) u = 2 := fun u hu => by
      rcases mem_union.mp hu with hW | hY
      · have hw := (mem_filter.mp hW).1; have h52 := (mem_filter.mp hW).2
        rw [(SubA2State.uO_W012 D) hw]; unfold V0Rec.isW52 V0Rec.isW52c0 V0Rec.isW52c1 at h52
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h52; rcases h52 with ⟨⟨⟨_, h2⟩, _⟩, _⟩ | ⟨⟨⟨_, h2⟩, _⟩, _⟩ <;> exact h2
      · have hy := (mem_filter.mp hY).1; have h52 := (mem_filter.mp hY).2
        rw [(SubA2State.uO_Y D) hy]; unfold V2Rec.isY52 at h52; simp only [Bool.and_eq_true, beq_iff_eq] at h52; exact h52.1.2
    have hbp := (SubA2State.rem_noX_bipartite D) P Q (fun u v he hu => by
      by_cases hvP : v ∈ P; exact Or.inl hvP
      have h4 := ((SubA2State.enox_uO_sum D) he).1; have hu2 := hPuO u hu
      exact Or.inr (mem_filter.mpr ⟨mem_univ _, fun hx => (mem_filter.mp he).2 (hx ▸ by simp), hvP, by omega⟩))
    have hE14 : ((EnoX D).filter fun e => (e ∩ P).card = 2).card ≤ (sc D) 14 := card_le_card fun e he =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩
    rw [(SubA2State.sum_noX_split D) P hxP, (SubA2State.sum_noX_split D) Q (by simp [Q])] at hbp
    have hPW34 : ∑ w ∈ (W34 D).filter (· ∈ P), (degNoX D) w = 0 := sum_eq_zero fun w hw => by
      exfalso; rcases mem_union.mp (mem_filter.mp hw).2 with h1 | h2
      · exact disjoint_left.mp (SubA2State.disj_W012_W34 D) (filter_subset _ _ h1) (mem_filter.mp hw).1
      · exact disjoint_left.mp (SubA2State.disj_W34_Y D) (mem_filter.mp hw).1 (filter_subset _ _ h2)
    have hPW0 : ∑ w ∈ (W012 D).filter (· ∈ P), (degNoX D) w = ∑ w ∈ (W012 D), if (V0Rec.isW52 ((v0Of D) w)) then (V0Rec.r ((v0Of D) w)) else 0 := by
      rw [sum_filter]; refine sum_congr rfl fun w hw => ?_
      have hnotY : w ∉ (Y52 D) := fun h => disjoint_left.mp (SubA2State.disj_W012_Y D) hw (filter_subset _ _ h)
      simp [P, W52, hw, hnotY, (SubA2State.degNoX_W012 D) hw]
    have hPY : ∑ y ∈ (Y D).filter (· ∈ P), (degNoX D) y = ∑ y ∈ (Y D), if (V2Rec.isY52 ((v2Of D) y)) then (V2Rec.r ((v2Of D) y)) - 1 else 0 := by
      rw [sum_filter]; refine sum_congr rfl fun y hy => ?_
      have hnotW : y ∉ (W52 D) := fun h => disjoint_left.mp (SubA2State.disj_W012_Y D) (filter_subset _ _ h) hy
      simp [P, Y52, hy, hnotW, (SubA2State.degNoX_Y D) hy]
    have hQW0 : ∑ w ∈ (W012 D).filter (· ∈ Q), (degNoX D) w = ∑ w ∈ (W012 D), if !(V0Rec.isW52 ((v0Of D) w)) ∧ 2 ≤ (V0Rec.uO ((v0Of D) w)) then (V0Rec.r ((v0Of D) w)) else 0 := by
      rw [sum_filter]; refine sum_congr rfl fun w hw => ?_
      have hne : w ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_W012 D) (h ▸ hw)
      have hnotY : w ∉ (Y52 D) := fun h => disjoint_left.mp (SubA2State.disj_W012_Y D) hw (filter_subset _ _ h)
      simp [Q, P, W52, hw, hne, hnotY, (SubA2State.uO_W012 D) hw, (SubA2State.degNoX_W012 D) hw]
    have hQW3 : ∑ w ∈ (W34 D).filter (· ∈ Q), (degNoX D) w = ∑ w ∈ (W34 D), if 2 ≤ (V1Rec.uO ((v1Of D) w)) then (V1Rec.r ((v1Of D) w)) else 0 := by
      rw [sum_filter]; refine sum_congr rfl fun w hw => ?_
      have hne : w ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_W34 D) (h ▸ hw)
      have hnotP : w ∉ P := fun h => (mem_union.mp h).elim (fun h1 => disjoint_left.mp (SubA2State.disj_W012_W34 D) (filter_subset _ _ h1) hw)
        (fun h2 => disjoint_left.mp (SubA2State.disj_W34_Y D) hw (filter_subset _ _ h2))
      simp [Q, hne, hnotP, (SubA2State.uO_W34 D) hw, (SubA2State.degNoX_W34 D) hw]
    have hQY : ∑ y ∈ (Y D).filter (· ∈ Q), (degNoX D) y = ∑ y ∈ (Y D), if !(V2Rec.isY52 ((v2Of D) y)) ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) then (V2Rec.r ((v2Of D) y)) - 1 else 0 := by
      rw [sum_filter]; refine sum_congr rfl fun y hy => ?_
      have hne : y ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_Y D) (h ▸ hy)
      have hnotW : y ∉ (W52 D) := fun h => disjoint_left.mp (SubA2State.disj_W012_Y D) (filter_subset _ _ h) hy
      simp [Q, P, Y52, hy, hne, hnotW, (SubA2State.uO_Y D) hy, (SubA2State.degNoX_Y D) hy]
    omega
  · -- UB_U0_4
    let P := (Y D).filter fun y => (V2Rec.uO ((v2Of D) y)) = 0
    let Q := (univ : Finset V).filter fun v => v ≠ (SubA2State.x D) ∧ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v = 4
    have hbp := (SubA2State.rem_noX_bipartite D) P Q (fun u v he hu => by
      have h4 := ((SubA2State.enox_uO_sum D) he).1; have hu0 : uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) u = 0 := (mem_filter.mp hu).2
      have hvle : uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v ≤ 4 := by
        unfold uOOf; calc (used (SubA2State.c D) (SubA2State.A D) v \ (F_cols D)).card ≤ ((univ : Finset I) \ (F_cols D)).card := card_le_card (sdiff_subset_sdiff (subset_univ _) Subset.rfl)
          _ = 4 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, (SubA2State.card_F D)]
      exact Or.inr (mem_filter.mpr ⟨mem_univ _, fun hx => (mem_filter.mp he).2 (hx ▸ by simp), by omega⟩))
    rw [hno_inside P (fun u v he hu hv => by have := ((SubA2State.enox_uO_sum D) he).1; have : uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) u = 0 := (mem_filter.mp hu).2; have : uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v = 0 := (mem_filter.mp hv).2; omega),
        mul_zero, zero_add, (SubA2State.sum_noX_split D) Q (by simp [Q])] at hbp
    have hPL : ∑ y ∈ P, (degNoX D) y = ∑ y ∈ (Y D), if (V2Rec.uO ((v2Of D) y)) = 0 then (V2Rec.r ((v2Of D) y)) - 1 else 0 := by
      rw [sum_filter]; exact sum_congr rfl fun y hy => by split_ifs <;> simp [(SubA2State.degNoX_Y D) hy]
    have hQW0 : ∑ w ∈ (W012 D).filter (· ∈ Q), (degNoX D) w = ∑ w ∈ (W012 D), if (V0Rec.uO ((v0Of D) w)) = 4 then (V0Rec.r ((v0Of D) w)) else 0 := by
      rw [sum_filter]; exact sum_congr rfl fun w hw => by have hne : w ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_W012 D) (h ▸ hw); simp [Q, hne, (SubA2State.uO_W012 D) hw, (SubA2State.degNoX_W012 D) hw]
    have hQW3 : ∑ w ∈ (W34 D).filter (· ∈ Q), (degNoX D) w = ∑ w ∈ (W34 D), if (V1Rec.uO ((v1Of D) w)) = 4 then (V1Rec.r ((v1Of D) w)) else 0 := by
      rw [sum_filter]; exact sum_congr rfl fun w hw => by have hne : w ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_W34 D) (h ▸ hw); simp [Q, hne, (SubA2State.uO_W34 D) hw, (SubA2State.degNoX_W34 D) hw]
    have hQY : ∑ y ∈ (Y D).filter (· ∈ Q), (degNoX D) y = ∑ y ∈ (Y D), if (V2Rec.uO ((v2Of D) y)) = 4 then (V2Rec.r ((v2Of D) y)) - 1 else 0 := by
      rw [sum_filter]; exact sum_congr rfl fun y hy => by have hne : y ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_Y D) (h ▸ hy); simp [Q, hne, (SubA2State.uO_Y D) hy, (SubA2State.degNoX_Y D) hy]
    omega
  · -- UB_U1_3
    let P := (univ : Finset V).filter fun v => v ≠ (SubA2State.x D) ∧ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v ≤ 1
    let Q := (univ : Finset V).filter fun v => v ≠ (SubA2State.x D) ∧ 3 ≤ uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v
    have hbp := (SubA2State.rem_noX_bipartite D) P Q (fun u v he hu => by
      have h4 := ((SubA2State.enox_uO_sum D) he).1; have hu1 := (mem_filter.mp hu).2.2
      exact Or.inr (mem_filter.mpr ⟨mem_univ _, fun hx => (mem_filter.mp he).2 (hx ▸ by simp), by omega⟩))
    rw [hno_inside P (fun u v he hu hv => by have := ((SubA2State.enox_uO_sum D) he).1; have := (mem_filter.mp hu).2.2; have := (mem_filter.mp hv).2.2; omega),
        mul_zero, zero_add, (SubA2State.sum_noX_split D) P (by simp [P]), (SubA2State.sum_noX_split D) Q (by simp [Q])] at hbp
    have hPW0 : ∑ w ∈ (W012 D).filter (· ∈ P), (degNoX D) w = ∑ w ∈ (W012 D), if (V0Rec.uO ((v0Of D) w)) ≤ 1 then (V0Rec.r ((v0Of D) w)) else 0 := by
      rw [sum_filter]; exact sum_congr rfl fun w hw => by have hne : w ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_W012 D) (h ▸ hw); simp [P, hne, (SubA2State.uO_W012 D) hw, (SubA2State.degNoX_W012 D) hw]
    have hPW3 : ∑ w ∈ (W34 D).filter (· ∈ P), (degNoX D) w = ∑ w ∈ (W34 D), if (V1Rec.uO ((v1Of D) w)) ≤ 1 then (V1Rec.r ((v1Of D) w)) else 0 := by
      rw [sum_filter]; exact sum_congr rfl fun w hw => by have hne : w ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_W34 D) (h ▸ hw); simp [P, hne, (SubA2State.uO_W34 D) hw, (SubA2State.degNoX_W34 D) hw]
    have hPY : ∑ y ∈ (Y D).filter (· ∈ P), (degNoX D) y = ∑ y ∈ (Y D), if (V2Rec.uO ((v2Of D) y)) ≤ 1 then (V2Rec.r ((v2Of D) y)) - 1 else 0 := by
      rw [sum_filter]; exact sum_congr rfl fun y hy => by have hne : y ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_Y D) (h ▸ hy); simp [P, hne, (SubA2State.uO_Y D) hy, (SubA2State.degNoX_Y D) hy]
    have hQW0 : ∑ w ∈ (W012 D).filter (· ∈ Q), (degNoX D) w = ∑ w ∈ (W012 D), if 3 ≤ (V0Rec.uO ((v0Of D) w)) then (V0Rec.r ((v0Of D) w)) else 0 := by
      rw [sum_filter]; exact sum_congr rfl fun w hw => by have hne : w ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_W012 D) (h ▸ hw); simp [Q, hne, (SubA2State.uO_W012 D) hw, (SubA2State.degNoX_W012 D) hw]
    have hQW3 : ∑ w ∈ (W34 D).filter (· ∈ Q), (degNoX D) w = ∑ w ∈ (W34 D), if 3 ≤ (V1Rec.uO ((v1Of D) w)) then (V1Rec.r ((v1Of D) w)) else 0 := by
      rw [sum_filter]; exact sum_congr rfl fun w hw => by have hne : w ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_W34 D) (h ▸ hw); simp [Q, hne, (SubA2State.uO_W34 D) hw, (SubA2State.degNoX_W34 D) hw]
    have hQY : ∑ y ∈ (Y D).filter (· ∈ Q), (degNoX D) y = ∑ y ∈ (Y D), if 3 ≤ (V2Rec.uO ((v2Of D) y)) then (V2Rec.r ((v2Of D) y)) - 1 else 0 := by
      rw [sum_filter]; exact sum_congr rfl fun y hy => by have hne : y ≠ (SubA2State.x D) := fun h => (SubA2State.x_not_Y D) (h ▸ hy); simp [Q, hne, (SubA2State.uO_Y D) hy, (SubA2State.degNoX_Y D) hy]
    omega
  · -- UB_RU4
    have h4E : 4 * (EnoX D).card ≤ ∑ v ∈ (univ : Finset V).erase (SubA2State.x D), (degNoX D) v * uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v := by
      have h1 : ∀ e ∈ (EnoX D), 4 ≤ ∑ v ∈ e, uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v := fun e he => by
        obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (pair2 (mem_sdiff.mp (mem_filter.mp he).1).1)
        rw [sum_pair huv]; exact ((SubA2State.enox_uO_sum D) he).1
      calc 4 * (EnoX D).card = ∑ _e ∈ (EnoX D), 4 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ e ∈ (EnoX D), ∑ v ∈ e, uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v := sum_le_sum h1
        _ = ∑ e ∈ (EnoX D), ∑ v ∈ (univ : Finset V).erase (SubA2State.x D), if v ∈ e then uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v else 0 :=
            sum_congr rfl fun e he => by
              rw [← sum_filter]; congr 1; ext v; simp only [mem_filter, mem_erase, mem_univ, and_true]
              exact ⟨fun hv => ⟨fun hx => (mem_filter.mp he).2 (hx ▸ hv), hv⟩, fun h => h.2⟩
        _ = ∑ v ∈ (univ : Finset V).erase (SubA2State.x D), ∑ e ∈ (EnoX D), if v ∈ e then uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v else 0 := sum_comm
        _ = ∑ v ∈ (univ : Finset V).erase (SubA2State.x D), (degNoX D) v * uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) v := by
            refine sum_congr rfl fun v _ => ?_
            rw [← sum_filter, sum_const, smul_eq_mul]; congr 1
            have := (SubA2State.sum_degNoX_eq_sum_inter D) {v}; rw [sum_singleton] at this; rw [this]
            rw [card_eq_sum_ones, sum_filter]
            exact sum_congr rfl fun e _ => by by_cases h : v ∈ e <;> simp [h]
    have hE_eq : (EnoX D).card + (sc D) 0 + (sc D) 1 = (∑ w ∈ (W012 D), (V0Rec.r ((v0Of D) w))) + (∑ w ∈ (W34 D), (V1Rec.r ((v1Of D) w))) + (sc D) 2 + (sc D) 3 := by
      have hW0 : ∑ w ∈ (W012 D), (V0Rec.r ((v0Of D) w)) = ∑ e ∈ (EnoX D), (e ∩ (W012 D)).card := by
        rw [← (SubA2State.sum_degNoX_eq_sum_inter D) (W012 D)]; exact sum_congr rfl fun w hw => ((SubA2State.degNoX_W012 D) hw).symm
      have hW3 : ∑ w ∈ (W34 D), (V1Rec.r ((v1Of D) w)) = ∑ e ∈ (EnoX D), (e ∩ (W34 D)).card := by
        rw [← (SubA2State.sum_degNoX_eq_sum_inter D) (W34 D)]; exact sum_congr rfl fun w hw => ((SubA2State.degNoX_W34 D) hw).symm
      have hsc0 : (sc D) 0 = ((EnoX D).filter fun e => (e ∩ (W012 D)).card = 2).card := by
        change ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 2).card = _; congr 1; ext e; simp only [EnoX, mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, fun hx => (SubA2State.x_not_W012 D) ((subset_of_card_inter_eq (by rw [h2, pair2 (mem_sdiff.mp h1).1])) hx)⟩, h2⟩,
               fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
      have hsc1 : (sc D) 1 = ((EnoX D).filter fun e => (e ∩ (W012 D)).card = 1 ∧ (e ∩ (W34 D)).card = 1).card := by
        change ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (W012 D)).card = 1 ∧ (e ∩ (W34 D)).card = 1).card = _; congr 1; ext e; simp only [EnoX, mem_filter]
        refine ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, fun hx => ?_⟩, h2, h3⟩, fun ⟨⟨h1, _⟩, h2, h3⟩ => ⟨h1, h2, h3⟩⟩
        have hcard := pair2 (mem_sdiff.mp h1).1
        have hu := card_le_card (union_subset (union_subset (inter_subset_left : e ∩ (W012 D) ⊆ e) (inter_subset_left : e ∩ (W34 D) ⊆ e)) (singleton_subset_iff.mpr hx))
        have hd1 : Disjoint (e ∩ (W012 D)) (e ∩ (W34 D)) := (SubA2State.disj_W012_W34 D).mono inter_subset_right inter_subset_right
        have hd2 : Disjoint ((e ∩ (W012 D)) ∪ (e ∩ (W34 D))) {(SubA2State.x D)} := by
          rw [disjoint_singleton_right, mem_union]; rintro (h | h); exact (SubA2State.x_not_W012 D) (mem_inter.mp h).2; exact (SubA2State.x_not_W34 D) (mem_inter.mp h).2
        rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton] at hu; omega
      have hsc23 : (sc D) 2 + (sc D) 3 = ((EnoX D).filter fun e => (e ∩ (Y D)).card = 2).card := by
        have hpart : (sc D) 2 + (sc D) 3 = ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (Y D)).card = 2).card := by
          change ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (Y_hi D)).card = 2).card +
            ((remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (Y D)).card = 2 ∧ (e ∩ (Y_hi D)).card ≤ 1).card = _
          rw [← card_union_of_disjoint (by rw [disjoint_left]; intro e a b; have := (mem_filter.mp a).2; have := (mem_filter.mp b).2.2; omega)]
          congr 1; ext e; simp only [mem_union, mem_filter]
          constructor
          · rintro (⟨heR, hhi2⟩ | ⟨heR, hY2, _⟩)
            · have hle : (e ∩ (Y_hi D)).card ≤ (e ∩ (Y D)).card := card_le_card (inter_subset_inter_left (filter_subset _ _))
              have h2 := (card_le_card (inter_subset_left : e ∩ (Y D) ⊆ e)).trans (Nat.le_of_eq (pair2 (mem_sdiff.mp heR).1))
              exact ⟨heR, by omega⟩
            · exact ⟨heR, hY2⟩
          · rintro ⟨heR, hY2⟩
            have hle : (e ∩ (Y_hi D)).card ≤ 2 := (card_le_card inter_subset_left).trans (Nat.le_of_eq (pair2 (mem_sdiff.mp heR).1))
            by_cases h2 : (e ∩ (Y_hi D)).card = 2; exact Or.inl ⟨heR, h2⟩; exact Or.inr ⟨heR, hY2, by omega⟩
        rw [hpart]; congr 1; ext e; simp only [EnoX, mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, fun hx => (SubA2State.x_not_Y D) ((subset_of_card_inter_eq (by rw [h2, pair2 (mem_sdiff.mp h1).1])) hx)⟩, h2⟩,
               fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
      rw [hW0, hW3, hsc0, hsc1, add_assoc ((∑ e ∈ (EnoX D), (e ∩ (W012 D)).card) + ∑ e ∈ (EnoX D), (e ∩ (W34 D)).card), hsc23]
      have htot : ∀ e ∈ (EnoX D), 1 + (if (e ∩ (W012 D)).card = 2 then 1 else 0) +
          (if (e ∩ (W012 D)).card = 1 ∧ (e ∩ (W34 D)).card = 1 then 1 else 0) =
          (e ∩ (W012 D)).card + (e ∩ (W34 D)).card + (if (e ∩ (Y D)).card = 2 then 1 else 0) := fun e he => by
        have hsp : e.card = (e ∩ (W012 D)).card + (e ∩ (W34 D)).card + (e ∩ (Y D)).card := suba2_block_card_split (SubA2State.F D) (mem_filter.mp he).2
        have h2 := pair2 (mem_sdiff.mp (mem_filter.mp he).1).1
        have h34 := (SubA2State.no_rem_W34 D) e (mem_filter.mp he).1
        split_ifs <;> omega
      have hsum := sum_congr rfl htot
      simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← sum_filter] at hsum; exact hsum
    rw [(SubA2State.sum_noX_split D) ((univ : Finset V).erase (SubA2State.x D)) (by simp)] at h4E
    have hF1 : (W012 D).filter (· ∈ (univ : Finset V).erase (SubA2State.x D)) = (W012 D) := by ext w; simp only [mem_filter, mem_erase, mem_univ, and_true, and_iff_left_iff_imp]; intro hw h; exact (SubA2State.x_not_W012 D) (h ▸ hw)
    have hF2 : (W34 D).filter (· ∈ (univ : Finset V).erase (SubA2State.x D)) = (W34 D) := by ext w; simp only [mem_filter, mem_erase, mem_univ, and_true, and_iff_left_iff_imp]; intro hw h; exact (SubA2State.x_not_W34 D) (h ▸ hw)
    have hF3 : (Y D).filter (· ∈ (univ : Finset V).erase (SubA2State.x D)) = (Y D) := by ext y; simp only [mem_filter, mem_erase, mem_univ, and_true, and_iff_left_iff_imp]; intro hy h; exact (SubA2State.x_not_Y D) (h ▸ hy)
    rw [hF1, hF2, hF3] at h4E
    have hR1 : ∑ w ∈ (W012 D), (degNoX D) w * uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w = ∑ w ∈ (W012 D), (V0Rec.r ((v0Of D) w)) * (V0Rec.uO ((v0Of D) w)) :=
      sum_congr rfl fun w hw => by rw [(SubA2State.degNoX_W012 D) hw, (SubA2State.uO_W012 D) hw]
    have hR2 : ∑ w ∈ (W34 D), (degNoX D) w * uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) w = ∑ w ∈ (W34 D), (V1Rec.r ((v1Of D) w)) * (V1Rec.uO ((v1Of D) w)) :=
      sum_congr rfl fun w hw => by rw [(SubA2State.degNoX_W34 D) hw, (SubA2State.uO_W34 D) hw]
    have hR3 : ∑ y ∈ (Y D), (degNoX D) y * uOOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y = ∑ y ∈ (Y D), (V2Rec.ru ((v2Of D) y)) :=
      sum_congr rfl fun y hy => by rw [(SubA2State.degNoX_Y D) hy, (SubA2State.uO_Y D) hy]; rfl
    rw [hR1, hR2, hR3] at h4E
    have h4W0 : ∑ w ∈ (W012 D), 4 * (V0Rec.r ((v0Of D) w)) = 4 * ∑ w ∈ (W012 D), (V0Rec.r ((v0Of D) w)) := (mul_sum ..).symm
    have h4W3 : ∑ w ∈ (W34 D), 4 * (V1Rec.r ((v1Of D) w)) = 4 * ∑ w ∈ (W34 D), (V1Rec.r ((v1Of D) w)) := (mul_sum ..).symm
    omega

/- ### 3. F-pair bounds: PYW1..4, PYY1..10, PYY55, PYY66 -/

/-- Helper: number of `F`-pairs hitting `w ∈ W012` and `Y` is `≤ (v0Of w).pyw Nc0`. -/
private lemma f_pairs_W_le_pyw {w : V} (hw : w ∈ (W012 D)) :
    ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ w ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1).card ≤ (V0Rec.pyw (SubA2State.Nc0 D) ((v0Of D) w)) := by
  let S_p := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ w ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1
  by_cases h0 : S_p.card = 0
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨p0, hp0⟩ := card_pos.mp (by omega : 0 < S_p.card)
  obtain ⟨hp0A, hp0F, hwp0, hy0⟩ := mem_filter.mp hp0
  obtain ⟨y0, hy0m⟩ := card_pos.mp (by omega : 0 < (p0.1 ∩ (Y D)).card)
  have hwy0 : w ≠ y0 := fun h => disjoint_left.mp (SubA2State.disj_W012_Y D) hw (h ▸ (mem_inter.mp hy0m).2)
  have hp0eq : p0.1 = {w, y0} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = y0 by simpa using hz) with rfl | rfl; exact hwp0; exact (mem_inter.mp hy0m).1)
    (by rw [card_pair hwy0, pair2 ((SubA2State.hA D).1 p0 hp0A).1])).symm
  have hp0A' : (({w, y0} : B), p0.2) ∈ (SubA2State.A D) := by rwa [← hp0eq]
  have hhi : (V0Rec.isHi ((v0Of D) w)) = true := ((SubA2State.wy_f_pair_props D) hw (mem_inter.mp hy0m).2 hp0F hp0A').1
  -- S_p.card ≤ acFcap: each p ∈ S_p has a distinct color in pc A w ∩ F_cols!
  have hle_cap : S_p.card ≤ (V0Rec.acFcap ((v0Of D) w)) := by
    have hinj : S_p.card ≤ (pc (SubA2State.A D) w ∩ (F_cols D)).card := by
      refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p1 h1 p2 h2 heq => ?_)
      · exact mem_inter.mpr ⟨mem_pc.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1, rfl⟩, (mem_filter.mp hp).2.1⟩
      · by_contra hne; exact disjoint_left.mp (((SubA2State.hA D).2 p1 (mem_filter.mp h1).1 p2 (mem_filter.mp h2).1 hne).2 heq)
          (mem_filter.mp h1).2.2.1 (mem_filter.mp h2).2.2.1
    refine hinj.trans (le_min ?_ ((card_le_card inter_subset_right).trans (Nat.le_of_eq (SubA2State.card_F D))))
    -- (pc A w ∩ F_cols).card ≤ ac w - 1 - uc0 w (excluding o_w and c0 if in pc A w!)
    have hxw : ∃ ow ∈ (O_cols D), (({(SubA2State.x D), w} : B), ow) ∈ (SubA2State.A D) := by
      simp only [W012, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl; exact ⟨(SubA2Frame.i0 (SubA2State.F D)), by simp [O_cols], (SubA2Frame.hp0 (SubA2State.F D))⟩; exact ⟨(SubA2Frame.i1 (SubA2State.F D)), by simp [O_cols], (SubA2Frame.hp1 (SubA2State.F D))⟩; exact ⟨(SubA2Frame.i2 (SubA2State.F D)), by simp [O_cols], (SubA2Frame.hp2 (SubA2State.F D))⟩
    obtain ⟨ow, howO, hpow⟩ := hxw
    have how_pc : ow ∈ pc (SubA2State.A D) w := mem_pc.mpr ⟨_, hpow, by simp, rfl⟩
    have how_notF : ow ∉ (F_cols D) := fun hF => (mem_sdiff.mp hF).2 (by simp only [O_cols, mem_insert, mem_singleton] at howO ⊢; tauto)
    have hc0_not_tc : (SubA2State.c0 D) ∉ tc (SubA2State.c D) w := fun htc => by
      obtain ⟨T, hwT, hTc⟩ := mem_tc.mp htc
      have hTx : T = (SubA2Frame.Tx (SubA2State.F D)) := mem_singleton.mp ((SubA2State.cblk_c0_eq D) ▸ mem_filter.mpr ⟨mem_univ _, hTc⟩)
      rw [hTx, (SubA2Frame.hTx_eq (SubA2State.F D))] at hwT
      rcases (show w = (SubA2State.x D) ∨ w = (SubA2Frame.w3 (SubA2State.F D)) ∨ w = (SubA2Frame.w4 (SubA2State.F D)) by simpa using hwT) with rfl | rfl | rfl
      · exact (SubA2State.x_not_W012 D) hw
      · exact disjoint_left.mp (SubA2State.disj_W012_W34 D) hw (by simp [W34])
      · exact disjoint_left.mp (SubA2State.disj_W012_W34 D) hw (by simp [W34])
    by_cases hc0 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w
    · have hc0_pc : (SubA2State.c0 D) ∈ pc (SubA2State.A D) w := (mem_union.mp hc0).resolve_left hc0_not_tc
      have hne : ow ≠ (SubA2State.c0 D) := fun h => (SubA2State.c0_not_O D) (h ▸ howO)
      have hsub : pc (SubA2State.A D) w ∩ (F_cols D) ⊆ pc (SubA2State.A D) w \ {ow, (SubA2State.c0 D)} := fun j hj =>
        mem_sdiff.mpr ⟨(mem_inter.mp hj).1, by simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h => how_notF (h ▸ (mem_inter.mp hj).2), fun h => (SubA2State.c0_not_F D) (h ▸ (mem_inter.mp hj).2)⟩⟩
      have hle := card_le_card hsub
      rw [card_sdiff_of_subset (by intro j hj; rcases (show j = ow ∨ j = (SubA2State.c0 D) by simpa using hj) with rfl | rfl; exact how_pc; exact hc0_pc),
          card_pair hne, (SubA2State.pc_card_eq_ac D) w] at hle
      have : (V0Rec.uc0 ((v0Of D) w)) = 1 := by simp [v0Of, hc0]
      change _ ≤ ac (SubA2State.A D) w - 1 - (V0Rec.uc0 ((v0Of D) w)); omega
    · have hsub : pc (SubA2State.A D) w ∩ (F_cols D) ⊆ (pc (SubA2State.A D) w).erase ow := fun j hj =>
        mem_erase.mpr ⟨fun h => how_notF (h ▸ (mem_inter.mp hj).2), (mem_inter.mp hj).1⟩
      have hle := card_le_card hsub; rw [card_erase_of_mem how_pc, (SubA2State.pc_card_eq_ac D) w] at hle
      have : (V0Rec.uc0 ((v0Of D) w)) = 0 := by simp [v0Of, hc0]
      change _ ≤ ac (SubA2State.A D) w - 1 - (V0Rec.uc0 ((v0Of D) w)); omega
  unfold V0Rec.pyw; rw [if_pos hhi]
  split_ifs with h50
  · refine le_min hle_cap ?_
    have hr5 : (V0Rec.r ((v0Of D) w)) = 5 := by simp only [Bool.and_eq_true, beq_iff_eq] at h50; exact h50.1
    have huc0 : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w := by
      simp only [Bool.and_eq_true, beq_iff_eq] at h50; have := h50.2; unfold v0Of at this; by_contra h; simp [h] at this
    -- nb E w (size 5) and Y-partners of S_p (size S_p.card) are disjoint subsets of {u ≠ x : c0 ∈ used u} (size Nc0)!
    let U_all := (univ : Finset V).filter fun u => u ≠ (SubA2State.x D) ∧ (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) u
    let S_nb := nb (remaining (SubA2State.M D) (SubA2State.A D)) w
    let S_y := S_p.image fun p => if h : (p.1 ∩ (Y D)).Nonempty then Classical.choose h else (SubA2State.x D)
    have hdisj : Disjoint S_nb S_y := by
      rw [disjoint_left]; intro y h1 h2
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
      have hne : (p.1 ∩ (Y D)).Nonempty := card_pos.mp (by have := (mem_filter.mp hp).2.2.2; omega)
      rw [dif_pos hne] at h1
      have hy := Classical.choose_spec hne
      have hwy : w ≠ Classical.choose hne := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) hw (e ▸ (mem_inter.mp hy).2)
      have hpeq : p.1 = {w, Classical.choose hne} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = _ by simpa using hz) with rfl | rfl; exact (mem_filter.mp hp).2.2.1; exact (mem_inter.mp hy).1)
        (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p (mem_filter.mp hp).1).1])).symm
      exact (mem_sdiff.mp (mem_nb.mp h1)).2 (mem_image.mpr ⟨p, (mem_filter.mp hp).1, hpeq⟩)
    have hnb_sub : S_nb ⊆ U_all := fun u hu => by
      have he := mem_nb.mp hu
      have hux : u ≠ (SubA2State.x D) := fun h => by
        subst h; have hxw := (SubA2State.degNoX_W012 D) hw; unfold degNoX at hxw
        have hmem : (SubA2State.x D) ∈ nb (remaining (SubA2State.M D) (SubA2State.A D)) w := hu
        have hxw_ne : (SubA2State.x D) ≠ w := fun e => (SubA2State.x_not_W012 D) (e ▸ hw)
        have hA : ∃ o, (({(SubA2State.x D), w} : B), o) ∈ (SubA2State.A D) := by
          simp only [W012, mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl; exact ⟨(SubA2Frame.i0 (SubA2State.F D)), (SubA2Frame.hp0 (SubA2State.F D))⟩; exact ⟨(SubA2Frame.i1 (SubA2State.F D)), (SubA2Frame.hp1 (SubA2State.F D))⟩; exact ⟨(SubA2Frame.i2 (SubA2State.F D)), (SubA2Frame.hp2 (SubA2State.F D))⟩
        obtain ⟨o, ho⟩ := hA; exact (mem_sdiff.mp he).2 (mem_image.mpr ⟨_, ho, Finset.pair_comm (SubA2State.x D) w⟩)
      exact mem_filter.mpr ⟨mem_univ _, hux, (suba2_edge_cov (SubA2State.hA D) (SubA2State.hmin D) he (SubA2State.c0 D)).resolve_left huc0⟩
    have hy_sub : S_y ⊆ U_all := fun u hu => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
      obtain ⟨hpA, hpF, hwp, hy1⟩ := mem_filter.mp hp
      have hne : (p.1 ∩ (Y D)).Nonempty := card_pos.mp (by omega)
      rw [dif_pos hne]; have hy := Classical.choose_spec hne
      have hwy : w ≠ Classical.choose hne := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) hw (e ▸ (mem_inter.mp hy).2)
      have hpeq : p.1 = {w, Classical.choose hne} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = _ by simpa using hz) with rfl | rfl; exact hwp; exact (mem_inter.mp hy).1)
        (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p hpA).1])).symm
      have hcov := (SubA2State.f_pair_wy_cov D) hpA hpF hpeq hw (mem_inter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _, fun h => (SubA2State.x_not_Y D) (h ▸ (mem_inter.mp hy).2), (mem_union.mp (hcov.symm ▸ mem_univ (SubA2State.c0 D))).resolve_left huc0⟩
    have hinj : S_p.card = S_y.card := by
      symm; refine card_image_of_injOn fun p1 h1 p2 h2 heq => ?_
      have hn1 : (p1.1 ∩ (Y D)).Nonempty := card_pos.mp (by have := (mem_filter.mp h1).2.2.2; omega)
      have hn2 : (p2.1 ∩ (Y D)).Nonempty := card_pos.mp (by have := (mem_filter.mp h2).2.2.2; omega)
      rw [dif_pos hn1, dif_pos hn2] at heq
      have hmk : ∀ p ∈ S_p, ∀ hn : (p.1 ∩ (Y D)).Nonempty, p.1 = {w, Classical.choose hn} := fun p hp hn => by
        have hwy : w ≠ Classical.choose hn := fun e => disjoint_left.mp (SubA2State.disj_W012_Y D) hw (e ▸ (mem_inter.mp (Classical.choose_spec hn)).2)
        exact (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = _ by simpa using hz) with rfl | rfl; exact (mem_filter.mp hp).2.2.1; exact (mem_inter.mp (Classical.choose_spec hn)).1)
          (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p (mem_filter.mp hp).1).1])).symm
      by_contra hne
      exact ((SubA2State.hA D).2 p1 (mem_filter.mp h1).1 p2 (mem_filter.mp h2).1 hne).1 ((hmk p1 h1 hn1).trans (heq ▸ (hmk p2 h2 hn2).symm))
    have hcard := card_le_card (union_subset hnb_sub hy_sub)
    have hnb := nb_card (E := remaining (SubA2State.M D) (SubA2State.A D)) (fun e he => pair2 (mem_sdiff.mp he).1) w; rw [card_union_of_disjoint hdisj, (SubA2State.Nc0_eq_card_used D)] at hcard; change (nb (remaining (SubA2State.M D) (SubA2State.A D)) w).card + S_y.card ≤ _ at hcard; rw [hnb] at hcard
    change (V0Rec.r ((v0Of D) w)) + S_y.card ≤ (SubA2State.Nc0 D) at hcard; change S_p.card ≤ (SubA2State.Nc0 D) - 5; omega
  · exact hle_cap

/-- Helper: number of `F`-pairs hitting `y ∈ Y` (in `W012 × Y` or `Y × Y`) is `≤ (v2Of y).fcap`. -/
private lemma f_pairs_Y_le_fcap {y : V} (hy : y ∈ (Y D)) :
    ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ y ∈ p.1).card ≤ (V2Rec.fcap ((v2Of D) y)) := by
  have hinj : ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ y ∈ p.1).card ≤ (pc (SubA2State.A D) y ∩ (F_cols D)).card := by
    refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p1 h1 p2 h2 heq => ?_)
    · exact mem_inter.mpr ⟨mem_pc.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2.2, rfl⟩, (mem_filter.mp hp).2.1⟩
    · by_contra hne; exact disjoint_left.mp (((SubA2State.hA D).2 p1 (mem_filter.mp h1).1 p2 (mem_filter.mp h2).1 hne).2 heq)
        (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2
  refine hinj.trans (le_min ?_ ((card_le_card inter_subset_right).trans (Nat.le_of_eq (SubA2State.card_F D))))
  have hc0_not_tc : (SubA2State.c0 D) ∉ tc (SubA2State.c D) y := fun htc => by
    obtain ⟨T, hyT, hTc⟩ := mem_tc.mp htc
    have hTx : T = (SubA2Frame.Tx (SubA2State.F D)) := mem_singleton.mp ((SubA2State.cblk_c0_eq D) ▸ mem_filter.mpr ⟨mem_univ _, hTc⟩)
    rw [hTx, (SubA2Frame.hTx_eq (SubA2State.F D))] at hyT
    rcases (show y = (SubA2State.x D) ∨ y = (SubA2Frame.w3 (SubA2State.F D)) ∨ y = (SubA2Frame.w4 (SubA2State.F D)) by simpa using hyT) with rfl | rfl | rfl
    · exact (SubA2State.x_not_Y D) hy
    · exact disjoint_left.mp (SubA2State.disj_W34_Y D) (by simp [W34]) hy
    · exact disjoint_left.mp (SubA2State.disj_W34_Y D) (by simp [W34]) hy
  have hac_eq : (V2Rec.ac ((v2Of D) y)) = (pc (SubA2State.A D) y).card := by
    have hFsub : (F_cols D) ⊆ used (SubA2State.c D) (SubA2State.A D) y := fun f hf =>
      suba2_full_Y (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hmin D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D) hy (mem_sdiff.mp hf).2
    have huF3 : uFOf (F_cols D) (SubA2State.c D) (SubA2State.A D) y = 3 := by unfold uFOf; rw [inter_eq_right.mpr hFsub, (SubA2State.card_F D)]
    have hadd := uF_add_uO (SubA2State.hA D) (SubA2State.hc D) (F_cols D) y
    rw [(SubA2State.pc_card_eq_ac D) y]; unfold V2Rec.ac v2Of; dsimp only; omega
  by_cases hc0 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y
  · have hc0_pc : (SubA2State.c0 D) ∈ pc (SubA2State.A D) y := (mem_union.mp hc0).resolve_left hc0_not_tc
    have hle := card_le_card (show pc (SubA2State.A D) y ∩ (F_cols D) ⊆ (pc (SubA2State.A D) y).erase (SubA2State.c0 D) from fun j hj =>
      mem_erase.mpr ⟨fun h => (SubA2State.c0_not_F D) (h ▸ (mem_inter.mp hj).2), (mem_inter.mp hj).1⟩)
    rw [card_erase_of_mem hc0_pc] at hle
    have : (V2Rec.uc0 ((v2Of D) y)) = 1 := by simp [v2Of, hc0]
    omega
  · have hle := card_le_card (inter_subset_left : pc (SubA2State.A D) y ∩ (F_cols D) ⊆ pc (SubA2State.A D) y)
    have : (V2Rec.uc0 ((v2Of D) y)) = 0 := by simp [v2Of, hc0]
    omega

/-- Helper: every `F`-pair `({w, y}, f)` with `w ∈ W012`, `y ∈ Y` satisfies `used w ∪ used y = univ`! -/
private lemma f_pair_WY_compat {p : Entry} (hpA : p ∈ (SubA2State.A D)) (hpF : p.2 ∈ (F_cols D))
    {w y : V} (hw : w ∈ (W012 D)) (hy : y ∈ (Y D)) (hwp : w ∈ p.1) (hyp : y ∈ p.1) :
    4 ≤ (V0Rec.uO ((v0Of D) w)) + (V2Rec.uO ((v2Of D) y)) ∧
    ((V0Rec.uc0 ((v0Of D) w)) = 1 ∨ (V2Rec.uc0 ((v2Of D) y)) = 1) ∧
    ((V0Rec.uc0 ((v0Of D) w)) = 1 → (V2Rec.uc0 ((v2Of D) y)) = 1 → 5 ≤ (V0Rec.uO ((v0Of D) w)) + (V2Rec.uO ((v2Of D) y))) := by
  have hwy : w ≠ y := fun h => disjoint_left.mp (SubA2State.disj_W012_Y D) hw (h ▸ hy)
  have hpeq : p.1 = {w, y} := (eq_of_subset_of_card_le (by intro z hz; rcases (show z = w ∨ z = y by simpa using hz) with rfl | rfl; exact hwp; exact hyp)
    (by rw [card_pair hwy, pair2 ((SubA2State.hA D).1 p hpA).1])).symm
  have hcov := (SubA2State.f_pair_wy_cov D) hpA hpF hpeq hw hy
  have hc0 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w ∨ (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y := mem_union.mp (hcov.symm ▸ mem_univ (SubA2State.c0 D))
  have hOcov : (univ : Finset I) \ (F_cols D) = (used (SubA2State.c D) (SubA2State.A D) w \ (F_cols D)) ∪ (used (SubA2State.c D) (SubA2State.A D) y \ (F_cols D)) := by
    ext j; simp only [mem_sdiff, mem_union, mem_univ, true_and]
    have := mem_union.mp (hcov.symm ▸ mem_univ j); tauto
  have hcard4 : ((univ : Finset I) \ (F_cols D)).card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, (SubA2State.card_F D)]
  have hcu := card_union_add_card_inter (used (SubA2State.c D) (SubA2State.A D) w \ (F_cols D)) (used (SubA2State.c D) (SubA2State.A D) y \ (F_cols D))
  rw [← hOcov, hcard4] at hcu
  have huw := (SubA2State.uO_W012 D) hw; have huy := (SubA2State.uO_Y D) hy; unfold uOOf at huw huy
  refine ⟨by omega, ?_, fun h1 h2 => ?_⟩
  · rcases hc0 with hw1 | hy1
    · left; simp [v0Of, hw1]
    · right; simp [v2Of, hy1]
  · have hw1 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) w := by unfold v0Of at h1; by_contra h; simp [h] at h1
    have hy1 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) y := by unfold v2Of at h2; by_contra h; simp [h] at h2
    have h1i : 1 ≤ ((used (SubA2State.c D) (SubA2State.A D) w \ (F_cols D)) ∩ (used (SubA2State.c D) (SubA2State.A D) y \ (F_cols D))).card :=
      card_pos.mpr ⟨(SubA2State.c0 D), mem_inter.mpr ⟨mem_sdiff.mpr ⟨hw1, (SubA2State.c0_not_F D)⟩, mem_sdiff.mpr ⟨hy1, (SubA2State.c0_not_F D)⟩⟩⟩
    omega

private lemma ub_pyw_pyy_sound :
    -- PYW1..4
    ((sc D) 8 ≤ ∑ w ∈ (W51 D), (V0Rec.pyw (SubA2State.Nc0 D) ((v0Of D) w))) ∧
    ((sc D) 9 + (sc D) 10 ≤ ∑ w ∈ (W52c0 D), (V0Rec.pyw (SubA2State.Nc0 D) ((v0Of D) w))) ∧
    ((sc D) 11 + (sc D) 12 ≤ ∑ w ∈ (W52c1 D), (V0Rec.pyw (SubA2State.Nc0 D) ((v0Of D) w))) ∧
    ((sc D) 13 ≤ ∑ w ∈ (W6 D), (V0Rec.pyw (SubA2State.Nc0 D) ((v0Of D) w))) ∧
    -- PYY1..10, PYY55, PYY66
    ((sc D) 8 ≤ ∑ y ∈ (Y D), if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) then (V2Rec.fcap ((v2Of D) y)) else 0) ∧
    ((sc D) 9 ≤ ∑ y ∈ (Y52c1 D), (V2Rec.fcap ((v2Of D) y))) ∧
    ((sc D) 8 + (sc D) 10 ≤ ∑ y ∈ (Y D), if !(V2Rec.isY52 ((v2Of D) y)) ∧ (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) then (V2Rec.fcap ((v2Of D) y)) else 0) ∧
    ((sc D) 11 ≤ ∑ y ∈ (Y52c0 D), (V2Rec.fcap ((v2Of D) y))) ∧
    ((sc D) 12 ≤ ∑ y ∈ (Y D), if !(V2Rec.isY52 ((v2Of D) y)) ∧ (((V2Rec.uc0 ((v2Of D) y)) = 0 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y))) ∨ ((V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)))) then (V2Rec.fcap ((v2Of D) y)) else 0) ∧
    ((sc D) 9 + (sc D) 11 + 2 * (sc D) 4 ≤ ∑ y ∈ (Y52 D), (V2Rec.fcap ((v2Of D) y))) ∧
    ((sc D) 9 + (sc D) 4 ≤ ∑ y ∈ (Y52c1 D), (V2Rec.fcap ((v2Of D) y))) ∧
    ((sc D) 11 + (sc D) 4 ≤ ∑ y ∈ (Y52c0 D), (V2Rec.fcap ((v2Of D) y))) ∧
    ((sc D) 8 + (sc D) 10 + (sc D) 12 ≤ ∑ y ∈ (Y D), if !(V2Rec.isY52 ((v2Of D) y)) ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) then (V2Rec.fcap ((v2Of D) y)) else 0) ∧
    ((sc D) 8 + (sc D) 9 + (sc D) 10 + (sc D) 11 + (sc D) 12 + (sc D) 13 + 2 * (sc D) 4 + 2 * (sc D) 5 ≤ ∑ y ∈ (Y D), (V2Rec.fcap ((v2Of D) y))) ∧
    (2 * (sc D) 4 ≤ ∑ y ∈ (Y D), (V2Rec.pyy55cap (SubA2State.Nc0 D) ((v2Of D) y))) ∧
    (2 * (sc D) 5 ≤ ∑ y ∈ (Y D), (V2Rec.pyy66cap ((v2Of D) y))) := by
  -- Helper: double-count a subset S of F-pairs against a vertex set U ⊆ W012 (for PYW) or U ⊆ Y (for PYY)!
  have hPYW_gen : ∀ (U : B), U ⊆ (W012 D) →
      ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card ≤ ∑ w ∈ U, (V0Rec.pyw (SubA2State.Nc0 D) ((v0Of D) w)) := fun U hU => by
    let S := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1
    calc S.card = ∑ p ∈ S, (p.1 ∩ U).card := by rw [card_eq_sum_ones]; exact sum_congr rfl fun p hp => (mem_filter.mp hp).2.2.1.symm
      _ = ∑ w ∈ U, (S.filter fun p => w ∈ p.1).card := (dbl_count_mem S U Prod.fst).symm
      _ ≤ ∑ w ∈ U, ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ w ∈ p.1 ∧ (p.1 ∩ (Y D)).card = 1).card :=
          sum_le_sum fun w _ => card_le_card fun p hp =>
            mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp (mem_filter.mp hp).1).2.1, (mem_filter.mp hp).2, (mem_filter.mp (mem_filter.mp hp).1).2.2.2⟩
      _ ≤ ∑ w ∈ U, (V0Rec.pyw (SubA2State.Nc0 D) ((v0Of D) w)) := sum_le_sum fun w hw => (SubA2State.f_pairs_W_le_pyw D) (hU hw)
  have hPY_split : ∀ U : B, U ⊆ (W012 D) →
      ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1).card +
      ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1).card =
      ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card := fun U hU => by
    have hsp : ∀ p : Entry, (p.1 ∩ (Y D)).card = (p.1 ∩ (Y52 D)).card + (p.1 ∩ ((Y D) \ (Y52 D))).card := fun p => by
      rw [← card_union_of_disjoint (by rw [disjoint_left]; intro z a b; exact (mem_sdiff.mp (mem_inter.mp b).2).2 (mem_inter.mp a).2)]
      congr 1; ext z; simp only [mem_inter, mem_union, mem_sdiff]
      have hsub : (Y52 D) ⊆ (Y D) := filter_subset _ _; constructor
      · intro ⟨hp, hy⟩; by_cases h52 : z ∈ (Y52 D); exact Or.inl ⟨hp, h52⟩; exact Or.inr ⟨hp, hy, h52⟩
      · rintro (⟨hp, h52⟩ | ⟨hp, hy, _⟩); exact ⟨hp, hsub h52⟩; exact ⟨hp, hy⟩
    have hd : Disjoint ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1)
        ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ U).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1) := by
      rw [disjoint_left]; intro p h1 h2
      have h2p := pair2 ((SubA2State.hA D).1 p (mem_filter.mp h1).1).1
      have hUY : Disjoint (p.1 ∩ U) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left hU).mono inter_subset_right inter_subset_right
      have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ U ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
      rw [card_union_of_disjoint hUY, hsp p] at hu
      have := (mem_filter.mp h1).2.2.1; have := (mem_filter.mp h1).2.2.2; have := (mem_filter.mp h2).2.2.2; omega
    rw [← card_union_of_disjoint hd]; congr 1; ext p; simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨hpA, hpF, hU1, h1⟩ | ⟨hpA, hpF, hU1, h2⟩) <;> refine ⟨hpA, hpF, hU1, ?_⟩
      · have h2p := pair2 ((SubA2State.hA D).1 p hpA).1
        have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ U ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
        rw [card_union_of_disjoint (((SubA2State.disj_W012_Y D).mono_left hU).mono inter_subset_right inter_subset_right)] at hu
        have := hsp p; omega
      · have h2p := pair2 ((SubA2State.hA D).1 p hpA).1
        have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ U ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
        rw [card_union_of_disjoint (((SubA2State.disj_W012_Y D).mono_left hU).mono inter_subset_right inter_subset_right)] at hu
        have := hsp p; omega
    · rintro ⟨hpA, hpF, hU1, hY1⟩; have := hsp p
      by_cases h1 : (p.1 ∩ (Y52 D)).card = 1; exact Or.inl ⟨hpA, hpF, hU1, h1⟩; exact Or.inr ⟨hpA, hpF, hU1, by omega⟩
  -- Helper: double-count F-pairs in a family `S ⊆ A` against a subset `TY ⊆ Y` where every p ∈ S has (p ∩ TY).card ≥ k!
  have hPYY_gen : ∀ (S : Finset Entry) (TY : B) (k : Nat),
      S ⊆ (SubA2State.A D).filter (fun p => p.2 ∈ (F_cols D)) → TY ⊆ (Y D) → (∀ p ∈ S, k ≤ (p.1 ∩ TY).card) →
      k * S.card ≤ ∑ y ∈ TY, (V2Rec.fcap ((v2Of D) y)) := fun S TY k hSA hTY hk => by
    calc k * S.card = ∑ _p ∈ S, k := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ S, (p.1 ∩ TY).card := sum_le_sum hk
      _ = ∑ y ∈ TY, (S.filter fun p => y ∈ p.1).card := (dbl_count_mem S TY Prod.fst).symm
      _ ≤ ∑ y ∈ TY, ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ y ∈ p.1).card :=
          sum_le_sum fun y _ => card_le_card fun p hp =>
            mem_filter.mpr ⟨(mem_filter.mp (hSA (mem_filter.mp hp).1)).1, (mem_filter.mp (hSA (mem_filter.mp hp).1)).2, (mem_filter.mp hp).2⟩
      _ ≤ ∑ y ∈ TY, (V2Rec.fcap ((v2Of D) y)) := sum_le_sum fun y hy => (SubA2State.f_pairs_Y_le_fcap D) (hTY hy)
  -- Helper: properties of YY F-pairs!
  have hYY_ends : ∀ p ∈ (SubA2State.A D), p.2 ∈ (F_cols D) → (p.1 ∩ (Y D)).card = 2 →
      (p.1 ∩ (Y52c0 D)).card = 1 ∧ (p.1 ∩ (Y52c1 D)).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 2 := fun p hpA hpF hY2 => by
    have h2 := pair2 ((SubA2State.hA D).1 p hpA).1
    have hpY : p.1 ⊆ (Y D) := subset_of_card_inter_eq (by rw [hY2, h2])
    obtain ⟨y1, y2, hne, hpeq⟩ := card_eq_two.mp h2
    have hy1 : y1 ∈ (Y D) := hpY (hpeq ▸ by simp); have hy2 : y2 ∈ (Y D) := hpY (hpeq ▸ by simp)
    have hpr := (SubA2State.yy_f_pair_props D) hpA hpF hpeq hy1 hy2
    have h52_1 : y1 ∈ (Y52 D) := mem_filter.mpr ⟨hy1, by unfold V2Rec.isY52 v2Of; simp [hpr.1, hpr.2.2.1, hpr.2.2.2.2.1]⟩
    have h52_2 : y2 ∈ (Y52 D) := mem_filter.mpr ⟨hy2, by unfold V2Rec.isY52 v2Of; simp [hpr.2.1, hpr.2.2.2.1, hpr.2.2.2.2.2.1]⟩
    have h52c : (p.1 ∩ (Y52 D)).card = 2 := by
      rw [hpeq, inter_eq_left.mpr (by intro z hz; rcases (show z = y1 ∨ z = y2 by simpa using hz) with rfl | rfl; exact h52_1; exact h52_2), card_pair hne]
    rcases hpr.2.2.2.2.2.2 with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
    · have h0 : p.1 ∩ (Y52c0 D) = {y1} := by
        rw [hpeq]; ext z; simp only [mem_inter, mem_insert, mem_singleton, Y52c0, mem_filter, V2Rec.isY52c0, Bool.and_eq_true, beq_iff_eq]
        exact ⟨fun ⟨a, _, _, hb⟩ => a.elim id (fun h => by subst h; simp [v2Of, hc2] at hb),
               fun h => ⟨Or.inl h, h ▸ hy1, h ▸ (mem_filter.mp h52_1).2, by subst h; simp [v2Of, hc1]⟩⟩
      have h1 : p.1 ∩ (Y52c1 D) = {y2} := by
        rw [hpeq]; ext z; simp only [mem_inter, mem_insert, mem_singleton, Y52c1, mem_filter, V2Rec.isY52c1, Bool.and_eq_true, beq_iff_eq]
        exact ⟨fun ⟨a, _, _, hb⟩ => a.elim (fun h => by subst h; simp [v2Of, hc1] at hb) id,
               fun h => ⟨Or.inr h, h ▸ hy2, h ▸ (mem_filter.mp h52_2).2, by subst h; simp [v2Of, hc2]⟩⟩
      rw [h0, h1, card_singleton, card_singleton]; exact ⟨rfl, rfl, h52c⟩
    · have h0 : p.1 ∩ (Y52c0 D) = {y2} := by
        rw [hpeq]; ext z; simp only [mem_inter, mem_insert, mem_singleton, Y52c0, mem_filter, V2Rec.isY52c0, Bool.and_eq_true, beq_iff_eq]
        exact ⟨fun ⟨a, _, _, hb⟩ => a.elim (fun h => by subst h; simp [v2Of, hc1] at hb) id,
               fun h => ⟨Or.inr h, h ▸ hy2, h ▸ (mem_filter.mp h52_2).2, by subst h; simp [v2Of, hc2]⟩⟩
      have h1 : p.1 ∩ (Y52c1 D) = {y1} := by
        rw [hpeq]; ext z; simp only [mem_inter, mem_insert, mem_singleton, Y52c1, mem_filter, V2Rec.isY52c1, Bool.and_eq_true, beq_iff_eq]
        exact ⟨fun ⟨a, _, _, hb⟩ => a.elim id (fun h => by subst h; simp [v2Of, hc2] at hb),
               fun h => ⟨Or.inl h, h ▸ hy1, h ▸ (mem_filter.mp h52_1).2, by subst h; simp [v2Of, hc1]⟩⟩
      rw [h0, h1, card_singleton, card_singleton]; exact ⟨rfl, rfl, h52c⟩
  -- Helper: given p ∈ A with p.2 ∈ F_cols, (p ∩ UW).card = 1, (p ∩ UY).card = 1 (UW ⊆ W012, UY ⊆ Y), extract (w, y) and apply f_pair_WY_compat!
  have hWY_extract : ∀ {UW UY : B} (_hUW : UW ⊆ (W012 D)) (_hUY : UY ⊆ (Y D)) {p : Entry},
      p ∈ (SubA2State.A D) → p.2 ∈ (F_cols D) → (p.1 ∩ UW).card = 1 → (p.1 ∩ UY).card = 1 →
      ∃ w ∈ UW, ∃ y ∈ UY, w ∈ p.1 ∧ y ∈ p.1 ∧
        4 ≤ (V0Rec.uO ((v0Of D) w)) + (V2Rec.uO ((v2Of D) y)) ∧ ((V0Rec.uc0 ((v0Of D) w)) = 1 ∨ (V2Rec.uc0 ((v2Of D) y)) = 1) ∧
        ((V0Rec.uc0 ((v0Of D) w)) = 1 → (V2Rec.uc0 ((v2Of D) y)) = 1 → 5 ≤ (V0Rec.uO ((v0Of D) w)) + (V2Rec.uO ((v2Of D) y))) := fun {UW UY} hUW hUY {p} hpA hpF h1 h2 => by
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (p.1 ∩ UW).card)
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (p.1 ∩ UY).card)
    exact ⟨w, (mem_inter.mp hw).2, y, (mem_inter.mp hy).2, (mem_inter.mp hw).1, (mem_inter.mp hy).1,
      (SubA2State.f_pair_WY_compat D) hpA hpF (hUW (mem_inter.mp hw).2) (hUY (mem_inter.mp hy).2) (mem_inter.mp hw).1 (mem_inter.mp hy).1⟩
  have hW51_props : ∀ w ∈ (W51 D), (V0Rec.uO ((v0Of D) w)) = 1 ∧ (V0Rec.uc0 ((v0Of D) w)) = 0 := fun w hw => by
    have hh := (mem_filter.mp hw).2; unfold V0Rec.isW51 at hh; simp only [Bool.and_eq_true, beq_iff_eq] at hh
    -- Wait: uO = 1 and w ∈ W012 means its own x-pair color o_w ∈ O_cols is ALREADY in used w \ F_cols, so c0 ∉ used w!
    have hu1 : (V0Rec.uO ((v0Of D) w)) = 1 := hh.1.2
    have hxw : ∃ ow ∈ (O_cols D), (({(SubA2State.x D), w} : B), ow) ∈ (SubA2State.A D) := by
      have hw' := (mem_filter.mp hw).1; simp only [W012, mem_insert, mem_singleton] at hw'
      rcases hw' with rfl | rfl | rfl; exact ⟨(SubA2Frame.i0 (SubA2State.F D)), by simp [O_cols], (SubA2Frame.hp0 (SubA2State.F D))⟩; exact ⟨(SubA2Frame.i1 (SubA2State.F D)), by simp [O_cols], (SubA2Frame.hp1 (SubA2State.F D))⟩; exact ⟨(SubA2Frame.i2 (SubA2State.F D)), by simp [O_cols], (SubA2Frame.hp2 (SubA2State.F D))⟩
    obtain ⟨ow, howO, hpow⟩ := hxw
    have how_in : ow ∈ used (SubA2State.c D) (SubA2State.A D) w \ (F_cols D) := mem_sdiff.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hpow, by simp, rfl⟩), fun hF => (mem_sdiff.mp hF).2 (by simp only [O_cols, mem_insert, mem_singleton] at howO ⊢; tauto)⟩
    have hc0_not : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) w := fun hc0 => by
      have hsub : ({ow, (SubA2State.c0 D)} : Finset I) ⊆ used (SubA2State.c D) (SubA2State.A D) w \ (F_cols D) := by
        intro j hj; rcases (show j = ow ∨ j = (SubA2State.c0 D) by simpa using hj) with rfl | rfl; exact how_in; exact mem_sdiff.mpr ⟨hc0, (SubA2State.c0_not_F D)⟩
      have hne : ow ≠ (SubA2State.c0 D) := fun h => (SubA2State.c0_not_O D) (h ▸ howO)
      have h2 := card_le_card hsub; rw [card_pair hne] at h2
      have huO := (SubA2State.uO_W012 D) (mem_filter.mp hw).1; unfold uOOf at huO; omega
    exact ⟨hu1, by simp [v0Of, hc0_not]⟩
  have hW52c0_props : ∀ w ∈ (W52c0 D), (V0Rec.uO ((v0Of D) w)) = 2 ∧ (V0Rec.uc0 ((v0Of D) w)) = 0 := fun w hw => by
    have hh := (mem_filter.mp hw).2; unfold V0Rec.isW52c0 at hh; simp only [Bool.and_eq_true, beq_iff_eq] at hh; exact ⟨hh.1.1.2, hh.2⟩
  have hW52c1_props : ∀ w ∈ (W52c1 D), (V0Rec.uO ((v0Of D) w)) = 2 ∧ (V0Rec.uc0 ((v0Of D) w)) = 1 := fun w hw => by
    have hh := (mem_filter.mp hw).2; unfold V0Rec.isW52c1 at hh; simp only [Bool.and_eq_true, beq_iff_eq] at hh; exact ⟨hh.1.1.2, hh.2⟩
  have hsc5_zero : (sc D) 5 = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hPYW_gen (W51 D) (filter_subset _ _)
  · rw [show (sc D) 9 + (sc D) 10 = _ from hPY_split (W52c0 D) (filter_subset _ _)]; exact hPYW_gen (W52c0 D) (filter_subset _ _)
  · rw [show (sc D) 11 + (sc D) 12 = _ from hPY_split (W52c1 D) (filter_subset _ _)]; exact hPYW_gen (W52c1 D) (filter_subset _ _)
  · exact hPYW_gen (W6 D) (filter_subset _ _)
  · -- PYY1: sc 8 ≤ ∑_{Y: uc0=1 ∧ uO≥3} fcap
    let TY := (Y D).filter fun y => (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y))
    rw [show ∑ y ∈ (Y D), (if (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)) then (V2Rec.fcap ((v2Of D) y)) else 0) = ∑ y ∈ TY, (V2Rec.fcap ((v2Of D) y)) from (sum_filter ..).symm]
    have hle := hPYY_gen ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W51 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1) TY 1
      (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩) (filter_subset _ _) (fun p hp => by
        obtain ⟨hpA, hpF, h1, h2⟩ := mem_filter.mp hp
        obtain ⟨w, hw, y, hy, _, hyp, huO, hc0, _⟩ := hWY_extract (filter_subset _ _) Subset.rfl hpA hpF h1 h2
        have hw51 := hW51_props w hw
        exact card_pos.mpr ⟨y, mem_inter.mpr ⟨hyp, mem_filter.mpr ⟨hy, by omega, by omega⟩⟩⟩)
    rw [one_mul] at hle; exact hle
  · -- PYY2: sc 9 ≤ ∑_{Y52c1} fcap
    have hle := hPYY_gen ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c0 D)).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1) (Y52c1 D) 1
      (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩) (filter_subset _ _) (fun p hp => by
        obtain ⟨hpA, hpF, h1, h2⟩ := mem_filter.mp hp
        obtain ⟨w, hw, y, hy, _, hyp, _, hc0, _⟩ := hWY_extract (filter_subset _ _) (filter_subset _ _) hpA hpF h1 h2
        have hw0 := hW52c0_props w hw
        exact card_pos.mpr ⟨y, mem_inter.mpr ⟨hyp, mem_filter.mpr ⟨(mem_filter.mp hy).1, by unfold V2Rec.isY52c1; simp [(mem_filter.mp hy).2, show (V2Rec.uc0 ((v2Of D) y)) = 1 by omega]⟩⟩⟩)
    rw [one_mul] at hle; exact hle
  · -- PYY3: sc 8 + sc 10 ≤ ∑_{Y: !isY52 ∧ uc0=1 ∧ uO≥2} fcap
    let TY := (Y D).filter fun y => !(V2Rec.isY52 ((v2Of D) y)) ∧ (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y))
    let S8 := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W51 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1
    let S10 := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c0 D)).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1
    have hdisj : Disjoint S8 S10 := by
      rw [disjoint_left]; intro p h1 h2
      have hdW : Disjoint (W51 D) (W52c0 D) := by
        rw [disjoint_left]; intro w a b; have := (hW51_props w a).1; have := (hW52c0_props w b).1; omega
      have h2p := pair2 ((SubA2State.hA D).1 p (mem_filter.mp h1).1).1
      have hsub : (p.1 ∩ (W51 D)) ∪ (p.1 ∩ (W52c0 D)) ∪ (p.1 ∩ (Y D)) ⊆ p.1 := union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left
      have hu := card_le_card hsub
      have hd12 : Disjoint (p.1 ∩ (W51 D)) (p.1 ∩ (W52c0 D)) := hdW.mono inter_subset_right inter_subset_right
      have hd12Y : Disjoint ((p.1 ∩ (W51 D)) ∪ (p.1 ∩ (W52c0 D))) (p.1 ∩ (Y D)) :=
        disjoint_union_left.mpr ⟨((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right,
          ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right⟩
      rw [card_union_of_disjoint hd12Y, card_union_of_disjoint hd12] at hu
      have := (mem_filter.mp h1).2.2.1; have := (mem_filter.mp h2).2.2.1; have := (mem_filter.mp h1).2.2.2; omega
    rw [show ∑ y ∈ (Y D), (if !(V2Rec.isY52 ((v2Of D) y)) ∧ (V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) then (V2Rec.fcap ((v2Of D) y)) else 0) = ∑ y ∈ TY, (V2Rec.fcap ((v2Of D) y)) from (sum_filter ..).symm]
    have hle := hPYY_gen (S8 ∪ S10) TY 1 (union_subset (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩)
      (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩)) (filter_subset _ _) (fun p hp => by
      rcases mem_union.mp hp with h8 | h10
      · obtain ⟨hpA, hpF, h1, h2⟩ := mem_filter.mp h8
        obtain ⟨w, hw, y, hy, _, hyp, huO, hc0, _⟩ := hWY_extract (filter_subset _ _) Subset.rfl hpA hpF h1 h2
        have hw51 := hW51_props w hw
        have hnot52 : (V2Rec.isY52 ((v2Of D) y)) = false := by
          unfold V2Rec.isY52; have : (V2Rec.uO ((v2Of D) y)) ≠ 2 := by omega
          simp [this]
        exact card_pos.mpr ⟨y, mem_inter.mpr ⟨hyp, mem_filter.mpr ⟨hy, by simp [hnot52], by omega, by omega⟩⟩⟩
      · obtain ⟨hpA, hpF, h1, h2⟩ := mem_filter.mp h10
        obtain ⟨w, hw, y, hy, _, hyp, huO, hc0, _⟩ := hWY_extract (filter_subset _ _) sdiff_subset hpA hpF h1 h2
        have hw0 := hW52c0_props w hw
        have hnot52 : (V2Rec.isY52 ((v2Of D) y)) = false := by
          have := (mem_sdiff.mp hy).2; unfold Y52 at this; simp only [mem_filter, (mem_sdiff.mp hy).1, true_and] at this
          cases h : (V2Rec.isY52 ((v2Of D) y)) <;> simp_all
        exact card_pos.mpr ⟨y, mem_inter.mpr ⟨hyp, mem_filter.mpr ⟨(mem_sdiff.mp hy).1, by simp [hnot52], by omega, by omega⟩⟩⟩)
    rw [one_mul, card_union_of_disjoint hdisj] at hle; exact hle
  · -- PYY4: sc 11 ≤ ∑_{Y52c0} fcap
    have hle := hPYY_gen ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1) (Y52c0 D) 1
      (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩) (filter_subset _ _) (fun p hp => by
        obtain ⟨hpA, hpF, h1, h2⟩ := mem_filter.mp hp
        obtain ⟨w, hw, y, hy, _, hyp, _, _, h5⟩ := hWY_extract (filter_subset _ _) (filter_subset _ _) hpA hpF h1 h2
        have hw1 := hW52c1_props w hw
        have hyu2 : (V2Rec.uO ((v2Of D) y)) = 2 := by have := (mem_filter.mp hy).2; unfold V2Rec.isY52 at this; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.2
        have hyc0 : (V2Rec.uc0 ((v2Of D) y)) = 0 := by
          by_contra hne
          have hyc1 : (V2Rec.uc0 ((v2Of D) y)) = 1 := by unfold v2Of at hne ⊢; dsimp only at hne ⊢; split_ifs at hne ⊢ <;> omega
          have := h5 hw1.2 hyc1; omega
        exact card_pos.mpr ⟨y, mem_inter.mpr ⟨hyp, mem_filter.mpr ⟨(mem_filter.mp hy).1, by unfold V2Rec.isY52c0; simp [(mem_filter.mp hy).2, hyc0]⟩⟩⟩)
    rw [one_mul] at hle; exact hle
  · -- PYY5: sc 12 ≤ ∑_{Y: !isY52 ∧ ((uc0=0 ∧ uO≥2) ∨ (uc0=1 ∧ uO≥3))} fcap
    let TY := (Y D).filter fun y => !(V2Rec.isY52 ((v2Of D) y)) ∧ (((V2Rec.uc0 ((v2Of D) y)) = 0 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y))) ∨ ((V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y))))
    rw [show ∑ y ∈ (Y D), (if !(V2Rec.isY52 ((v2Of D) y)) ∧ (((V2Rec.uc0 ((v2Of D) y)) = 0 ∧ 2 ≤ (V2Rec.uO ((v2Of D) y))) ∨ ((V2Rec.uc0 ((v2Of D) y)) = 1 ∧ 3 ≤ (V2Rec.uO ((v2Of D) y)))) then (V2Rec.fcap ((v2Of D) y)) else 0) = ∑ y ∈ TY, (V2Rec.fcap ((v2Of D) y)) from (sum_filter ..).symm]
    have hle := hPYY_gen ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1) TY 1
      (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩) (filter_subset _ _) (fun p hp => by
        obtain ⟨hpA, hpF, h1, h2⟩ := mem_filter.mp hp
        obtain ⟨w, hw, y, hy, _, hyp, huO, _, h5⟩ := hWY_extract (filter_subset _ _) sdiff_subset hpA hpF h1 h2
        have hw1 := hW52c1_props w hw
        have hnot52 : (V2Rec.isY52 ((v2Of D) y)) = false := by
          have := (mem_sdiff.mp hy).2; unfold Y52 at this; simp only [mem_filter, (mem_sdiff.mp hy).1, true_and] at this
          cases h : (V2Rec.isY52 ((v2Of D) y)) <;> simp_all
        have huc : (V2Rec.uc0 ((v2Of D) y)) = 0 ∨ (V2Rec.uc0 ((v2Of D) y)) = 1 := by unfold v2Of; split_ifs <;> simp
        refine card_pos.mpr ⟨y, mem_inter.mpr ⟨hyp, mem_filter.mpr ⟨(mem_sdiff.mp hy).1, by simp [hnot52], ?_⟩⟩⟩
        rcases huc with h0 | h1
        · exact Or.inl ⟨h0, by omega⟩
        · exact Or.inr ⟨h1, by have := h5 hw1.2 h1; omega⟩)
    rw [one_mul] at hle; exact hle
  · -- PYY6: sc 9 + sc 11 + 2 * sc 4 ≤ ∑_{Y52} fcap
    let S9 := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c0 D)).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1
    let S11 := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1
    let S4 := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (Y D)).card = 2
    have hd9_11 : Disjoint S9 S11 := by
      rw [disjoint_left]; intro p h1 h2
      have hdW : Disjoint (W52c0 D) (W52c1 D) := by rw [disjoint_left]; intro w a b; have := (hW52c0_props w a).2; have := (hW52c1_props w b).2; omega
      have h2p := pair2 ((SubA2State.hA D).1 p (mem_filter.mp h1).1).1
      have hu := card_le_card (union_subset (union_subset (inter_subset_left : p.1 ∩ (W52c0 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (W52c1 D) ⊆ p.1)) (inter_subset_left : p.1 ∩ (Y52 D) ⊆ p.1))
      have hd12 : Disjoint (p.1 ∩ (W52c0 D)) (p.1 ∩ (W52c1 D)) := hdW.mono inter_subset_right inter_subset_right
      have hd12Y : Disjoint ((p.1 ∩ (W52c0 D)) ∪ (p.1 ∩ (W52c1 D))) (p.1 ∩ (Y52 D)) :=
        disjoint_union_left.mpr ⟨((SubA2State.disj_W012_Y D).mono (filter_subset _ _) (filter_subset _ _)).mono inter_subset_right inter_subset_right,
          ((SubA2State.disj_W012_Y D).mono (filter_subset _ _) (filter_subset _ _)).mono inter_subset_right inter_subset_right⟩
      rw [card_union_of_disjoint hd12Y, card_union_of_disjoint hd12] at hu
      have := (mem_filter.mp h1).2.2.1; have := (mem_filter.mp h2).2.2.1; have := (mem_filter.mp h1).2.2.2; omega
    have hd911_4 : Disjoint (S9 ∪ S11) S4 := by
      rw [disjoint_left]; intro p h1 h2
      have h2p := pair2 ((SubA2State.hA D).1 p (mem_filter.mp h2).1).1; have hY2 := (mem_filter.mp h2).2.2
      rcases mem_union.mp h1 with h | h
      · have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c0 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
        have hdj : Disjoint (p.1 ∩ (W52c0 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right
        rw [card_union_of_disjoint hdj] at hu
        have := (mem_filter.mp h).2.2.1; omega
      · have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c1 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
        have hdj : Disjoint (p.1 ∩ (W52c1 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right
        rw [card_union_of_disjoint hdj] at hu
        have := (mem_filter.mp h).2.2.1; omega
    calc (sc D) 9 + (sc D) 11 + 2 * (sc D) 4
        = (∑ p ∈ S9 ∪ S11, (p.1 ∩ (Y52 D)).card) + (∑ p ∈ S4, (p.1 ∩ (Y52 D)).card) := by
          have h1 : ∑ p ∈ S9 ∪ S11, (p.1 ∩ (Y52 D)).card = (S9 ∪ S11).card := by
            rw [card_eq_sum_ones]; refine sum_congr rfl fun p hp => ?_
            rcases mem_union.mp hp with h | h; exact (mem_filter.mp h).2.2.2; exact (mem_filter.mp h).2.2.2
          have h2 : ∑ p ∈ S4, (p.1 ∩ (Y52 D)).card = 2 * S4.card := by
            calc ∑ p ∈ S4, (p.1 ∩ (Y52 D)).card = ∑ _p ∈ S4, 2 := sum_congr rfl fun p hp => (hYY_ends p (mem_filter.mp hp).1 (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2).2.2
              _ = 2 * S4.card := by rw [sum_const, smul_eq_mul, mul_comm]
          rw [h1, card_union_of_disjoint hd9_11, h2]; rfl
      _ = ∑ p ∈ (S9 ∪ S11) ∪ S4, (p.1 ∩ (Y52 D)).card := (sum_union hd911_4).symm
      _ = ∑ y ∈ (Y52 D), (((S9 ∪ S11) ∪ S4).filter fun p => y ∈ p.1).card := (dbl_count_mem _ (Y52 D) Prod.fst).symm
      _ ≤ ∑ y ∈ (Y52 D), ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ y ∈ p.1).card := sum_le_sum fun y _ => card_le_card fun p hp => by
          have hpU := (mem_filter.mp hp).1
          have hpAF : p ∈ (SubA2State.A D) ∧ p.2 ∈ (F_cols D) := by
            rcases mem_union.mp hpU with h | h
            · rcases mem_union.mp h with h | h; exact ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩; exact ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
            · exact ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
          exact mem_filter.mpr ⟨hpAF.1, hpAF.2, (mem_filter.mp hp).2⟩
      _ ≤ ∑ y ∈ (Y52 D), (V2Rec.fcap ((v2Of D) y)) := sum_le_sum fun y hy => (SubA2State.f_pairs_Y_le_fcap D) (filter_subset _ _ hy)
  · -- PYY7: sc 9 + sc 4 ≤ ∑_{Y52c1} fcap
    let S9 := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c0 D)).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1
    let S4 := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (Y D)).card = 2
    have hd : Disjoint S9 S4 := by
      rw [disjoint_left]; intro p h1 h2
      have h2p := pair2 ((SubA2State.hA D).1 p (mem_filter.mp h1).1).1
      have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c0 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
      have hdj : Disjoint (p.1 ∩ (W52c0 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right
      rw [card_union_of_disjoint hdj] at hu
      have := (mem_filter.mp h1).2.2.1; have := (mem_filter.mp h2).2.2; omega
    have hle := hPYY_gen (S9 ∪ S4) (Y52c1 D) 1 (union_subset (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩)
      (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩)) (filter_subset _ _) (fun p hp => by
      rcases mem_union.mp hp with h9 | h4
      · obtain ⟨hpA, hpF, h1, h2⟩ := mem_filter.mp h9
        obtain ⟨w, hw, y, hy, _, hyp, _, hc0, _⟩ := hWY_extract (filter_subset _ _) (filter_subset _ _) hpA hpF h1 h2
        have hw0 := hW52c0_props w hw
        exact card_pos.mpr ⟨y, mem_inter.mpr ⟨hyp, mem_filter.mpr ⟨(mem_filter.mp hy).1, by unfold V2Rec.isY52c1; simp [(mem_filter.mp hy).2, show (V2Rec.uc0 ((v2Of D) y)) = 1 by omega]⟩⟩⟩
      · have := (hYY_ends p (mem_filter.mp h4).1 (mem_filter.mp h4).2.1 (mem_filter.mp h4).2.2).2.1; omega)
    rw [one_mul, card_union_of_disjoint hd] at hle; exact hle
  · -- PYY8: sc 11 + sc 4 ≤ ∑_{Y52c0} fcap
    let S11 := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ (Y52 D)).card = 1
    let S4 := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (Y D)).card = 2
    have hd : Disjoint S11 S4 := by
      rw [disjoint_left]; intro p h1 h2
      have h2p := pair2 ((SubA2State.hA D).1 p (mem_filter.mp h1).1).1
      have hu := card_le_card (union_subset (inter_subset_left : p.1 ∩ (W52c1 D) ⊆ p.1) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
      have hdj : Disjoint (p.1 ∩ (W52c1 D)) (p.1 ∩ (Y D)) := ((SubA2State.disj_W012_Y D).mono_left (filter_subset _ _)).mono inter_subset_right inter_subset_right
      rw [card_union_of_disjoint hdj] at hu
      have := (mem_filter.mp h1).2.2.1; have := (mem_filter.mp h2).2.2; omega
    have hle := hPYY_gen (S11 ∪ S4) (Y52c0 D) 1 (union_subset (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩)
      (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩)) (filter_subset _ _) (fun p hp => by
      rcases mem_union.mp hp with h11 | h4
      · obtain ⟨hpA, hpF, h1, h2⟩ := mem_filter.mp h11
        obtain ⟨w, hw, y, hy, _, hyp, _, _, h5⟩ := hWY_extract (filter_subset _ _) (filter_subset _ _) hpA hpF h1 h2
        have hw1 := hW52c1_props w hw
        have hyu2 : (V2Rec.uO ((v2Of D) y)) = 2 := by have := (mem_filter.mp hy).2; unfold V2Rec.isY52 at this; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.2
        have hyc0 : (V2Rec.uc0 ((v2Of D) y)) = 0 := by by_contra hne; have hyc1 : (V2Rec.uc0 ((v2Of D) y)) = 1 := (by unfold v2Of at hne ⊢; dsimp only at hne ⊢; split_ifs at hne ⊢ <;> omega); have := h5 hw1.2 hyc1; omega
        exact card_pos.mpr ⟨y, mem_inter.mpr ⟨hyp, mem_filter.mpr ⟨(mem_filter.mp hy).1, by unfold V2Rec.isY52c0; simp [(mem_filter.mp hy).2, hyc0]⟩⟩⟩
      · have := (hYY_ends p (mem_filter.mp h4).1 (mem_filter.mp h4).2.1 (mem_filter.mp h4).2.2).1; omega)
    rw [one_mul, card_union_of_disjoint hd] at hle; exact hle
  · -- PYY9: sc 8 + sc 10 + sc 12 ≤ ∑_{Y: !isY52 ∧ uO≥2} fcap
    let TY := (Y D).filter fun y => !(V2Rec.isY52 ((v2Of D) y)) ∧ 2 ≤ (V2Rec.uO ((v2Of D) y))
    let S8 := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W51 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1
    let S10 := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c0 D)).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1
    let S12 := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W52c1 D)).card = 1 ∧ (p.1 ∩ ((Y D) \ (Y52 D))).card = 1
    have hdisjW : ∀ A1 A2 : B, A1 ⊆ (W012 D) → A2 ⊆ (W012 D) → Disjoint A1 A2 →
        Disjoint ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ A1).card = 1 ∧ (p.1 ∩ (Y D)).card ≥ 1)
                 ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ A2).card = 1 ∧ (p.1 ∩ (Y D)).card ≥ 1) := fun A1 A2 hA1 hA2 hd => by
      rw [disjoint_left]; intro p h1 h2
      have h2p := pair2 ((SubA2State.hA D).1 p (mem_filter.mp h1).1).1
      have hu := card_le_card (union_subset (union_subset (inter_subset_left : p.1 ∩ A1 ⊆ p.1) (inter_subset_left : p.1 ∩ A2 ⊆ p.1)) (inter_subset_left : p.1 ∩ (Y D) ⊆ p.1))
      have hd12 : Disjoint (p.1 ∩ A1) (p.1 ∩ A2) := hd.mono inter_subset_right inter_subset_right
      have hd12Y : Disjoint ((p.1 ∩ A1) ∪ (p.1 ∩ A2)) (p.1 ∩ (Y D)) :=
        disjoint_union_left.mpr ⟨((SubA2State.disj_W012_Y D).mono_left hA1).mono inter_subset_right inter_subset_right,
          ((SubA2State.disj_W012_Y D).mono_left hA2).mono inter_subset_right inter_subset_right⟩
      rw [card_union_of_disjoint hd12Y, card_union_of_disjoint hd12] at hu
      have := (mem_filter.mp h1).2.2.1; have := (mem_filter.mp h2).2.2.1; have := (mem_filter.mp h1).2.2.2; omega
    have hsub_ge1 : ∀ {U : B} {p : Entry}, (p.1 ∩ ((Y D) \ (Y52 D))).card = 1 → (p.1 ∩ U).card = 1 → 1 ≤ (p.1 ∩ (Y D)).card := fun {U p} h1 _ =>
      (by omega : 1 ≤ (p.1 ∩ ((Y D) \ (Y52 D))).card).trans (card_le_card (inter_subset_inter_left sdiff_subset))
    have hd8_10 : Disjoint S8 S10 := (hdisjW (W51 D) (W52c0 D) (filter_subset _ _) (filter_subset _ _)
      (by rw [disjoint_left]; intro w a b; have := (hW51_props w a).1; have := (hW52c0_props w b).1; omega)).mono
      (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2.1, by have := (mem_filter.mp hp).2.2.2; omega⟩)
      (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2.1, hsub_ge1 (mem_filter.mp hp).2.2.2 (mem_filter.mp hp).2.2.1⟩)
    have hd8_12 : Disjoint S8 S12 := (hdisjW (W51 D) (W52c1 D) (filter_subset _ _) (filter_subset _ _)
      (by rw [disjoint_left]; intro w a b; have := (hW51_props w a).1; have := (hW52c1_props w b).1; omega)).mono
      (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2.1, by have := (mem_filter.mp hp).2.2.2; omega⟩)
      (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2.1, hsub_ge1 (mem_filter.mp hp).2.2.2 (mem_filter.mp hp).2.2.1⟩)
    have hd10_12 : Disjoint S10 S12 := (hdisjW (W52c0 D) (W52c1 D) (filter_subset _ _) (filter_subset _ _)
      (by rw [disjoint_left]; intro w a b; have := (hW52c0_props w a).2; have := (hW52c1_props w b).2; omega)).mono
      (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2.1, hsub_ge1 (mem_filter.mp hp).2.2.2 (mem_filter.mp hp).2.2.1⟩)
      (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2.1, hsub_ge1 (mem_filter.mp hp).2.2.2 (mem_filter.mp hp).2.2.1⟩)
    rw [show ∑ y ∈ (Y D), (if !(V2Rec.isY52 ((v2Of D) y)) ∧ 2 ≤ (V2Rec.uO ((v2Of D) y)) then (V2Rec.fcap ((v2Of D) y)) else 0) = ∑ y ∈ TY, (V2Rec.fcap ((v2Of D) y)) from (sum_filter ..).symm]
    have hle := hPYY_gen ((S8 ∪ S10) ∪ S12) TY 1
      (union_subset (union_subset (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩)
        (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩))
        (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩)) (filter_subset _ _) (fun p hp => by
      rcases mem_union.mp hp with h810 | h12
      · rcases mem_union.mp h810 with h8 | h10
        · obtain ⟨hpA, hpF, h1, h2⟩ := mem_filter.mp h8
          obtain ⟨w, hw, y, hy, _, hyp, huO, _, _⟩ := hWY_extract (filter_subset _ _) Subset.rfl hpA hpF h1 h2
          have hw51 := hW51_props w hw
          have hnot52 : (V2Rec.isY52 ((v2Of D) y)) = false := by unfold V2Rec.isY52; have : (V2Rec.uO ((v2Of D) y)) ≠ 2 := (by omega); simp [this]
          exact card_pos.mpr ⟨y, mem_inter.mpr ⟨hyp, mem_filter.mpr ⟨hy, by simp [hnot52], by omega⟩⟩⟩
        · obtain ⟨hpA, hpF, h1, h2⟩ := mem_filter.mp h10
          obtain ⟨w, hw, y, hy, _, hyp, huO, _, _⟩ := hWY_extract (filter_subset _ _) sdiff_subset hpA hpF h1 h2
          have hw0 := hW52c0_props w hw
          have hnot52 : (V2Rec.isY52 ((v2Of D) y)) = false := by have h1 := (mem_sdiff.mp hy).2; rw [Y52, mem_filter] at h1; cases h : (V2Rec.isY52 ((v2Of D) y)); rfl; exact absurd ⟨(mem_sdiff.mp hy).1, h⟩ h1
          exact card_pos.mpr ⟨y, mem_inter.mpr ⟨hyp, mem_filter.mpr ⟨(mem_sdiff.mp hy).1, by simp [hnot52], by omega⟩⟩⟩
      · obtain ⟨hpA, hpF, h1, h2⟩ := mem_filter.mp h12
        obtain ⟨w, hw, y, hy, _, hyp, huO, _, _⟩ := hWY_extract (filter_subset _ _) sdiff_subset hpA hpF h1 h2
        have hw1 := hW52c1_props w hw
        have hnot52 : (V2Rec.isY52 ((v2Of D) y)) = false := by have h1 := (mem_sdiff.mp hy).2; rw [Y52, mem_filter] at h1; cases h : (V2Rec.isY52 ((v2Of D) y)); rfl; exact absurd ⟨(mem_sdiff.mp hy).1, h⟩ h1
        exact card_pos.mpr ⟨y, mem_inter.mpr ⟨hyp, mem_filter.mpr ⟨(mem_sdiff.mp hy).1, by simp [hnot52], by omega⟩⟩⟩)
    rw [one_mul, card_union_of_disjoint (disjoint_union_left.mpr ⟨hd8_12, hd10_12⟩), card_union_of_disjoint hd8_10] at hle; exact hle
  · -- PYY10: sc8+..+sc13 + 2*sc4 + 2*sc5 ≤ ∑_Y fcap
    rw [(SubA2State.eq_py1_sound D).symm]
    have h1 := (SubA2State.eq_fy_sound D)
    -- Wait: ∑_F py1 + 2*sc4 + 2*sc5 = ∑_F (py1 + 2*py3_part) ≤ ∑_{p ∈ A, p.2 ∈ F_cols} (p ∩ Y).card = ∑_{y ∈ Y} (A.filter (p.2 ∈ F_cols ∧ y ∈ p.1)).card ≤ ∑_Y fcap!
    have hsum_F : (∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f))) + 2 * (sc D) 4 + 2 * (sc D) 5 ≤ ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 ∈ (F_cols D)), (p.1 ∩ (Y D)).card := by
      have hpy1 : ∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f)) = ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1).card := by
        have hdisj : Set.PairwiseDisjoint ((F_cols D) : Set I) (fun f => ((SubA2State.A D).filter fun p => p.2 = f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1) :=
          fun f1 _ f2 _ hne => by change Disjoint _ _; rw [disjoint_left]; intro p a b; exact hne ((mem_filter.mp (mem_filter.mp a).1).2.symm.trans (mem_filter.mp (mem_filter.mp b).1).2)
        have hbi : (F_cols D).biUnion (fun f => ((SubA2State.A D).filter fun p => p.2 = f).filter fun p => (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1) =
            (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1 := by
          ext p; simp only [mem_biUnion, mem_filter]; exact ⟨fun ⟨f, hf, ⟨hpA, hpf⟩, h2⟩ => ⟨hpA, hpf ▸ hf, h2⟩, fun ⟨hpA, hpF, h2⟩ => ⟨p.2, hpF, ⟨hpA, rfl⟩, h2⟩⟩
        rw [← hbi, card_biUnion hdisj]; refine sum_congr rfl fun f hf => ?_
        have hs := ((SubA2State.v3Of_spec D) hf).2
        have hfx : f ∉ used (SubA2State.c D) (SubA2State.A D) (SubA2State.x D) := by rw [suba2_used_x (SubA2State.hc D) (SubA2State.hA D) (SubA2State.hacx D) (SubA2State.htdx D) (SubA2State.F D)]; exact (mem_sdiff.mp hf).2
        have hPs : ApNoX (SubA2State.A D) (SubA2State.x D) f = (SubA2State.A D).filter fun p => p.2 = f := by
          ext p; simp only [ApNoX, mem_filter]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hx => hfx (mem_union_right _ (mem_pc.mpr ⟨p, h1, hx, h2⟩))⟩⟩
        rw [← hPs]; exact hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hpy1, hsc5_zero, mul_zero, add_zero]
      let S1 := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (W012 D)).card = 1 ∧ (p.1 ∩ (Y D)).card = 1
      let S2 := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (Y D)).card = 2
      have hd : Disjoint S1 S2 := by rw [disjoint_left]; intro p a b; have := (mem_filter.mp a).2.2.2; have := (mem_filter.mp b).2.2; omega
      have hsub : S1 ∪ S2 ⊆ (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) := union_subset
        (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩)
        (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩)
      calc S1.card + 2 * S2.card = (∑ p ∈ S1, (p.1 ∩ (Y D)).card) + ∑ p ∈ S2, (p.1 ∩ (Y D)).card := by
            congr 1
            · rw [card_eq_sum_ones]; exact sum_congr rfl fun p hp => (mem_filter.mp hp).2.2.2.symm
            · rw [show 2 * S2.card = ∑ _p ∈ S2, 2 by rw [sum_const, smul_eq_mul, mul_comm]]; exact sum_congr rfl fun p hp => (mem_filter.mp hp).2.2.symm
        _ = ∑ p ∈ S1 ∪ S2, (p.1 ∩ (Y D)).card := (sum_union hd).symm
        _ ≤ ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 ∈ (F_cols D)), (p.1 ∩ (Y D)).card := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    calc (∑ f ∈ (F_cols D), (V3Rec.py1 ((v3Of D) f))) + 2 * (sc D) 4 + 2 * (sc D) 5
        ≤ ∑ p ∈ (SubA2State.A D).filter (fun p => p.2 ∈ (F_cols D)), (p.1 ∩ (Y D)).card := hsum_F
      _ = ∑ y ∈ (Y D), (((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D)).filter fun p => y ∈ p.1).card := (dbl_count_mem _ (Y D) Prod.fst).symm
      _ ≤ ∑ y ∈ (Y D), (V2Rec.fcap ((v2Of D) y)) := sum_le_sum fun y hy => by
          rw [filter_filter]; exact (card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2⟩).trans ((SubA2State.f_pairs_Y_le_fcap D) hy)
  · -- PYY55: 2 * sc 4 ≤ ∑_Y pyy55cap Nc0
    let S4 := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (Y D)).card = 2
    have hL : 2 * (sc D) 4 = ∑ y ∈ (Y D), (S4.filter fun p => y ∈ p.1).card := by
      rw [dbl_count_mem S4 (Y D) Prod.fst]
      calc 2 * S4.card = ∑ _p ∈ S4, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = ∑ p ∈ S4, (p.1 ∩ (Y D)).card := sum_congr rfl fun p hp => (mem_filter.mp hp).2.2.symm
    rw [hL]; refine sum_le_sum fun y hy => ?_
    by_cases h0 : (S4.filter fun p => y ∈ p.1).card = 0
    · rw [h0]; exact Nat.zero_le _
    obtain ⟨p0, hp0⟩ := card_pos.mp (by omega : 0 < (S4.filter fun p => y ∈ p.1).card)
    have hp0S4 := (mem_filter.mp hp0).1; have hyp0 := (mem_filter.mp hp0).2
    have h52_y : (V2Rec.isY52 ((v2Of D) y)) = true := by
      have h2 := (hYY_ends p0 (mem_filter.mp hp0S4).1 (mem_filter.mp hp0S4).2.1 (mem_filter.mp hp0S4).2.2).2.2
      have hsub : p0.1 ⊆ (Y52 D) := subset_of_card_inter_eq (by rw [h2, pair2 ((SubA2State.hA D).1 p0 (mem_filter.mp hp0S4).1).1])
      exact (mem_filter.mp (hsub hyp0)).2
    have hfcap : (S4.filter fun p => y ∈ p.1).card ≤ (V2Rec.fcap ((v2Of D) y)) :=
      (card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp (mem_filter.mp hp).1).2.1, (mem_filter.mp hp).2⟩).trans ((SubA2State.f_pairs_Y_le_fcap D) hy)
    unfold V2Rec.pyy55cap; rw [if_pos h52_y]
    split_ifs with hc0
    · refine le_min hfcap ?_
      have hyc0 : (SubA2State.c0 D) ∉ used (SubA2State.c D) (SubA2State.A D) y := by simp only [beq_iff_eq] at hc0; unfold v2Of at hc0; by_contra h; simp [h] at hc0
      have hr5 : (V2Rec.r ((v2Of D) y)) = 5 := by unfold V2Rec.isY52 at h52_y; simp only [Bool.and_eq_true, beq_iff_eq] at h52_y; exact h52_y.1.1
      -- nb EnoX y (size r-1 = 4) and S4-partners (all in Y52c1) are disjoint subsets of {u ≠ x : c0 ∈ used u} (size Nc0)!
      let U_all := (univ : Finset V).filter fun u => u ≠ (SubA2State.x D) ∧ (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) u
      let S_nb := nb (EnoX D) y
      let S_p := (S4.filter fun p => y ∈ p.1).image fun p => if h : (p.1.erase y).Nonempty then Classical.choose h else (SubA2State.x D)
      have hdisj : Disjoint S_nb S_p := by
        rw [disjoint_left]; intro z h1 h2
        obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
        have h2p := pair2 ((SubA2State.hA D).1 p (mem_filter.mp (mem_filter.mp hp).1).1).1
        have hne : (p.1.erase y).Nonempty := card_pos.mp (by rw [card_erase_of_mem (mem_filter.mp hp).2, h2p]; omega)
        rw [dif_pos hne] at h1
        have hpeq : p.1 = {y, Classical.choose hne} := (eq_of_subset_of_card_le (by intro v hv; rcases (show v = y ∨ v = _ by simpa using hv) with rfl | rfl; exact (mem_filter.mp hp).2; exact (mem_erase.mp (Classical.choose_spec hne)).2)
          (by rw [card_pair (mem_erase.mp (Classical.choose_spec hne)).1.symm, h2p])).symm
        exact (mem_sdiff.mp (mem_filter.mp (mem_nb.mp h1)).1).2 (mem_image.mpr ⟨p, (mem_filter.mp (mem_filter.mp hp).1).1, hpeq⟩)
      have hnb_sub : S_nb ⊆ U_all := fun u hu => by
        have he := mem_nb.mp hu
        exact mem_filter.mpr ⟨mem_univ _, fun hx => (mem_filter.mp he).2 (hx ▸ by simp), ((SubA2State.enox_uO_sum D) he).2.1.resolve_left hyc0⟩
      have hp_sub : S_p ⊆ U_all := fun u hu => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
        have hpS4 := (mem_filter.mp hp).1; have hyp := (mem_filter.mp hp).2
        have h2p := pair2 ((SubA2State.hA D).1 p (mem_filter.mp hpS4).1).1
        have hne : (p.1.erase y).Nonempty := card_pos.mp (by rw [card_erase_of_mem hyp, h2p]; omega)
        rw [dif_pos hne]; have hz := Classical.choose_spec hne
        have hpY : p.1 ⊆ (Y D) := subset_of_card_inter_eq (by rw [(mem_filter.mp hpS4).2.2, h2p])
        have hpeq : p.1 = {y, Classical.choose hne} := (eq_of_subset_of_card_le (by intro v hv; rcases (show v = y ∨ v = _ by simpa using hv) with rfl | rfl; exact hyp; exact (mem_erase.mp hz).2)
          (by rw [card_pair (mem_erase.mp hz).1.symm, h2p])).symm
        have hpr := (SubA2State.yy_f_pair_props D) (mem_filter.mp hpS4).1 (mem_filter.mp hpS4).2.1 hpeq hy (hpY (mem_erase.mp hz).2)
        have hzc0 : (SubA2State.c0 D) ∈ used (SubA2State.c D) (SubA2State.A D) (Classical.choose hne) := hpr.2.2.2.2.2.2.elim (fun h => h.2) (fun h => (hyc0 h.1).elim)
        exact mem_filter.mpr ⟨mem_univ _, fun h => (SubA2State.x_not_Y D) (h ▸ hpY (mem_erase.mp hz).2), hzc0⟩
      have hinj : (S4.filter fun p => y ∈ p.1).card = S_p.card := by
        symm; refine card_image_of_injOn fun p1 h1 p2 h2 heq => ?_
        have hmk : ∀ p ∈ S4.filter fun p => y ∈ p.1, ∃ hn : (p.1.erase y).Nonempty, p.1 = {y, Classical.choose hn} := fun p hp => by
          have h2p := pair2 ((SubA2State.hA D).1 p (mem_filter.mp (mem_filter.mp hp).1).1).1
          have hn : (p.1.erase y).Nonempty := card_pos.mp (by rw [card_erase_of_mem (mem_filter.mp hp).2, h2p]; omega)
          exact ⟨hn, (eq_of_subset_of_card_le (by intro v hv; rcases (show v = y ∨ v = _ by simpa using hv) with rfl | rfl; exact (mem_filter.mp hp).2; exact (mem_erase.mp (Classical.choose_spec hn)).2)
            (by rw [card_pair (mem_erase.mp (Classical.choose_spec hn)).1.symm, h2p])).symm⟩
        obtain ⟨hn1, he1⟩ := hmk p1 h1; obtain ⟨hn2, he2⟩ := hmk p2 h2
        rw [dif_pos hn1, dif_pos hn2] at heq
        by_contra hne; exact ((SubA2State.hA D).2 p1 (mem_filter.mp (mem_filter.mp h1).1).1 p2 (mem_filter.mp (mem_filter.mp h2).1).1 hne).1 (he1.trans (heq ▸ he2.symm))
      have hcard := card_le_card (union_subset hnb_sub hp_sub)
      rw [card_union_of_disjoint hdisj, (SubA2State.Nc0_eq_card_used D), show S_nb.card = (degNoX D) y from rfl, (SubA2State.degNoX_Y D) hy] at hcard
      omega
    · exact hfcap
  · -- PYY66: 2 * sc 5 = 0 ≤ ∑_Y pyy66cap
    rw [hsc5_zero]; exact Nat.zero_le _

/- ### 4. Y-degree & Y_hi/Y_lo UBs: LO1, LO2, NY1, NY2, LO012, LO34, HIY -/

private lemma ub_lo_ny_hiy_sound :
    -- UB_LO1
    ((sc D) 3 + (sc D) 6 + (sc D) 7 ≤ ∑ y ∈ (Y D), if !(V2Rec.isHi ((v2Of D) y)) then (V2Rec.r ((v2Of D) y)) - 1 else 0) ∧
    -- UB_LO2
    ((∑ w ∈ (W012 D), (V0Rec.r ((v0Of D) w))) + (∑ w ∈ (W34 D), (V1Rec.r ((v1Of D) w))) + 2 * (sc D) 2 ≤
      2 * (sc D) 0 + 2 * (sc D) 1 + (sc D) 6 + (sc D) 7 + ∑ y ∈ (Y D), if (V2Rec.isHi ((v2Of D) y)) then (V2Rec.r ((v2Of D) y)) - 1 else 0) ∧
    -- UB_NY1
    ((sc D) 2 + (sc D) 4 + (sc D) 5 ≤ c2n (SubA2State.ny D)) ∧
    -- UB_NY2
    (2 * (sc D) 4 + 2 * (sc D) 5 ≤ 3 * (SubA2State.ny D)) ∧
    -- UB_LO012
    ((∑ w ∈ (W012 D), ((V0Rec.r ((v0Of D) w)) - min (V0Rec.r ((v0Of D) w)) (SubA2State.ny D))) ≤ 2 * (sc D) 0 + (sc D) 1 + (sc D) 6) ∧
    -- UB_LO34
    ((∑ w ∈ (W34 D), ((V1Rec.r ((v1Of D) w)) - min (V1Rec.r ((v1Of D) w)) (SubA2State.ny D))) ≤ (sc D) 1 + (sc D) 7) ∧
    -- UB_HIY
    ((∑ y ∈ (Y D), if (V2Rec.isHi ((v2Of D) y)) then (V2Rec.r ((v2Of D) y)) - 1 else 0) ≤
      2 * (sc D) 2 + (sc D) 3 + (∑ w ∈ (W012 D), min (V0Rec.r ((v0Of D) w)) (SubA2State.ny D)) + ∑ w ∈ (W34 D), min (V1Rec.r ((v1Of D) w)) (SubA2State.ny D)) := by
  let Ylo := (Y D) \ (Y_hi D)
  have hY_split : ∀ b : B, (b ∩ (Y D)).card = (b ∩ (Y_hi D)).card + (b ∩ Ylo).card := fun b => by
    rw [← card_union_of_disjoint (by rw [disjoint_left]; intro z a c; exact (mem_sdiff.mp (mem_inter.mp c).2).2 (mem_inter.mp a).2)]
    congr 1; ext z; simp only [mem_inter, mem_union, Ylo, mem_sdiff]
    have hsub : (Y_hi D) ⊆ (Y D) := filter_subset _ _; constructor
    · intro ⟨hb, hy⟩; by_cases hh : z ∈ (Y_hi D); exact Or.inl ⟨hb, hh⟩; exact Or.inr ⟨hb, hy, hh⟩
    · rintro (⟨hb, hh⟩ | ⟨hb, hy, _⟩); exact ⟨hb, hsub hh⟩; exact ⟨hb, hy⟩
  have hYlo_eq : Ylo = (Y D).filter fun y => !(V2Rec.isHi ((v2Of D) y)) := by
    ext y; simp only [Ylo, Y_hi, mem_sdiff, mem_filter]; constructor
    · rintro ⟨hy, hnot⟩; exact ⟨hy, by cases h : (V2Rec.isHi ((v2Of D) y)) <;> simp_all⟩
    · rintro ⟨hy, hnot⟩; exact ⟨hy, fun h => by simp [h.2] at hnot⟩
  have hdeg_Ylo : ∑ y ∈ (Y D), (if !(V2Rec.isHi ((v2Of D) y)) then (V2Rec.r ((v2Of D) y)) - 1 else 0) = ∑ e ∈ (EnoX D), (e ∩ Ylo).card := by
    rw [← sum_filter, ← hYlo_eq, ← (SubA2State.sum_degNoX_eq_sum_inter D) Ylo]
    exact sum_congr rfl fun y hy => ((SubA2State.degNoX_Y D) (sdiff_subset hy)).symm
  have hdeg_Yhi : ∑ y ∈ (Y D), (if (V2Rec.isHi ((v2Of D) y)) then (V2Rec.r ((v2Of D) y)) - 1 else 0) = ∑ e ∈ (EnoX D), (e ∩ (Y_hi D)).card := by
    rw [← sum_filter]; change ∑ y ∈ (Y_hi D), _ = _; rw [← (SubA2State.sum_degNoX_eq_sum_inter D) (Y_hi D)]
    exact sum_congr rfl fun y hy => ((SubA2State.degNoX_Y D) (filter_subset _ _ hy)).symm
  have hsc_enox : ∀ P : B → Prop, [DecidablePred P] → (∀ e ∈ remaining (SubA2State.M D) (SubA2State.A D), P e → (SubA2State.x D) ∉ e) →
      ((remaining (SubA2State.M D) (SubA2State.A D)).filter P).card = ((EnoX D).filter P).card := fun P _ h => by
    congr 1; ext e; simp only [EnoX, mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨⟨a, h e a b⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩
  have hsc0E : (sc D) 0 = ((EnoX D).filter fun e => (e ∩ (W012 D)).card = 2).card :=
    hsc_enox _ fun e he h2 hx => (SubA2State.x_not_W012 D) ((subset_of_card_inter_eq (by rw [h2, pair2 (mem_sdiff.mp he).1])) hx)
  have hsc1E : (sc D) 1 = ((EnoX D).filter fun e => (e ∩ (W012 D)).card = 1 ∧ (e ∩ (W34 D)).card = 1).card :=
    hsc_enox _ fun e he ⟨h1, h2⟩ hx => by
      have hu := card_le_card (union_subset (union_subset (inter_subset_left : e ∩ (W012 D) ⊆ e) (inter_subset_left : e ∩ (W34 D) ⊆ e)) (singleton_subset_iff.mpr hx))
      have hd1 : Disjoint (e ∩ (W012 D)) (e ∩ (W34 D)) := (SubA2State.disj_W012_W34 D).mono inter_subset_right inter_subset_right
      have hd2 : Disjoint ((e ∩ (W012 D)) ∪ (e ∩ (W34 D))) {(SubA2State.x D)} := by rw [disjoint_singleton_right, mem_union]; rintro (h | h); exact (SubA2State.x_not_W012 D) (mem_inter.mp h).2; exact (SubA2State.x_not_W34 D) (mem_inter.mp h).2
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton] at hu; have := pair2 (mem_sdiff.mp he).1; omega
  have hsc2E : (sc D) 2 = ((EnoX D).filter fun e => (e ∩ (Y_hi D)).card = 2).card :=
    hsc_enox _ fun e he h2 hx => (SubA2State.x_not_Y D) (filter_subset _ _ (subset_of_card_inter_eq (b := (Y_hi D)) (by rw [h2, pair2 (mem_sdiff.mp he).1]) hx))
  have hsc3E : (sc D) 3 = ((EnoX D).filter fun e => (e ∩ (Y D)).card = 2 ∧ (e ∩ (Y_hi D)).card ≤ 1).card :=
    hsc_enox _ fun e he ⟨h2, _⟩ hx => (SubA2State.x_not_Y D) ((subset_of_card_inter_eq (by rw [h2, pair2 (mem_sdiff.mp he).1])) hx)
  have hsc6E : (sc D) 6 = ((EnoX D).filter fun e => (e ∩ (W012 D)).card = 1 ∧ (e ∩ Ylo).card = 1).card :=
    hsc_enox _ fun e he ⟨h1, h2⟩ hx => by
      change (e ∩ Ylo).card = 1 at h2
      have hu := card_le_card (union_subset (union_subset (inter_subset_left : e ∩ (W012 D) ⊆ e) (inter_subset_left : e ∩ Ylo ⊆ e)) (singleton_subset_iff.mpr hx))
      have hd1 : Disjoint (e ∩ (W012 D)) (e ∩ Ylo) := ((SubA2State.disj_W012_Y D).mono_right sdiff_subset).mono inter_subset_right inter_subset_right
      have hd2 : Disjoint ((e ∩ (W012 D)) ∪ (e ∩ Ylo)) {(SubA2State.x D)} := by rw [disjoint_singleton_right, mem_union]; rintro (h | h); exact (SubA2State.x_not_W012 D) (mem_inter.mp h).2; exact (SubA2State.x_not_Y D) (sdiff_subset (mem_inter.mp h).2)
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton] at hu; have := pair2 (mem_sdiff.mp he).1; omega
  have hsc7E : (sc D) 7 = ((EnoX D).filter fun e => (e ∩ (W34 D)).card = 1 ∧ (e ∩ Ylo).card = 1).card :=
    hsc_enox _ fun e he ⟨h1, h2⟩ hx => by
      change (e ∩ Ylo).card = 1 at h2
      have hu := card_le_card (union_subset (union_subset (inter_subset_left : e ∩ (W34 D) ⊆ e) (inter_subset_left : e ∩ Ylo ⊆ e)) (singleton_subset_iff.mpr hx))
      have hd1 : Disjoint (e ∩ (W34 D)) (e ∩ Ylo) := ((SubA2State.disj_W34_Y D).mono_right sdiff_subset).mono inter_subset_right inter_subset_right
      have hd2 : Disjoint ((e ∩ (W34 D)) ∪ (e ∩ Ylo)) {(SubA2State.x D)} := by rw [disjoint_singleton_right, mem_union]; rintro (h | h); exact (SubA2State.x_not_W34 D) (mem_inter.mp h).2; exact (SubA2State.x_not_Y D) (sdiff_subset (mem_inter.mp h).2)
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton] at hu; have := pair2 (mem_sdiff.mp he).1; omega
  have hW0E : ∑ w ∈ (W012 D), (V0Rec.r ((v0Of D) w)) = ∑ e ∈ (EnoX D), (e ∩ (W012 D)).card := by
    rw [← (SubA2State.sum_degNoX_eq_sum_inter D) (W012 D)]; exact sum_congr rfl fun w hw => ((SubA2State.degNoX_W012 D) hw).symm
  have hW3E : ∑ w ∈ (W34 D), (V1Rec.r ((v1Of D) w)) = ∑ e ∈ (EnoX D), (e ∩ (W34 D)).card := by
    rw [← (SubA2State.sum_degNoX_eq_sum_inter D) (W34 D)]; exact sum_congr rfl fun w hw => ((SubA2State.degNoX_W34 D) hw).symm
  have hcross_W0_Yhi : ∑ e ∈ (EnoX D).filter (fun e => (e ∩ (W012 D)).card = 1 ∧ (e ∩ (Y_hi D)).card = 1), 1 =
      ∑ w ∈ (W012 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (Y_hi D)).card := by
    rw [sum_const, smul_eq_mul, mul_one, ← hsc_enox _ fun e he ⟨h1, h2⟩ hx => by
      have hu := card_le_card (union_subset (union_subset (inter_subset_left : e ∩ (W012 D) ⊆ e) (inter_subset_left : e ∩ (Y_hi D) ⊆ e)) (singleton_subset_iff.mpr hx))
      have hd1 : Disjoint (e ∩ (W012 D)) (e ∩ (Y_hi D)) := ((SubA2State.disj_W012_Y D).mono_right (filter_subset _ _)).mono inter_subset_right inter_subset_right
      have hd2 : Disjoint ((e ∩ (W012 D)) ∪ (e ∩ (Y_hi D))) {(SubA2State.x D)} := by rw [disjoint_singleton_right, mem_union]; rintro (h | h); exact (SubA2State.x_not_W012 D) (mem_inter.mp h).2; exact (SubA2State.x_not_Y D) (filter_subset _ _ (mem_inter.mp h).2)
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton] at hu; have := pair2 (mem_sdiff.mp he).1; omega]
    exact (SubA2State.rem_cross_eq D) (W012 D) (Y_hi D) ((SubA2State.disj_W012_Y D).mono_right (filter_subset _ _))
  have hcross_W3_Yhi : ∑ e ∈ (EnoX D).filter (fun e => (e ∩ (W34 D)).card = 1 ∧ (e ∩ (Y_hi D)).card = 1), 1 =
      ∑ w ∈ (W34 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (Y_hi D)).card := by
    rw [sum_const, smul_eq_mul, mul_one, ← hsc_enox _ fun e he ⟨h1, h2⟩ hx => by
      have hu := card_le_card (union_subset (union_subset (inter_subset_left : e ∩ (W34 D) ⊆ e) (inter_subset_left : e ∩ (Y_hi D) ⊆ e)) (singleton_subset_iff.mpr hx))
      have hd1 : Disjoint (e ∩ (W34 D)) (e ∩ (Y_hi D)) := ((SubA2State.disj_W34_Y D).mono_right (filter_subset _ _)).mono inter_subset_right inter_subset_right
      have hd2 : Disjoint ((e ∩ (W34 D)) ∪ (e ∩ (Y_hi D))) {(SubA2State.x D)} := by rw [disjoint_singleton_right, mem_union]; rintro (h | h); exact (SubA2State.x_not_W34 D) (mem_inter.mp h).2; exact (SubA2State.x_not_Y D) (filter_subset _ _ (mem_inter.mp h).2)
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton] at hu; have := pair2 (mem_sdiff.mp he).1; omega]
    exact (SubA2State.rem_cross_eq D) (W34 D) (Y_hi D) ((SubA2State.disj_W34_Y D).mono_right (filter_subset _ _))
  have hnb_Yhi_W0 : ∑ w ∈ (W012 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (Y_hi D)).card ≤ ∑ w ∈ (W012 D), min (V0Rec.r ((v0Of D) w)) (SubA2State.ny D) :=
    sum_le_sum fun w _ => le_min ((card_le_card inter_subset_left).trans (Nat.le_of_eq (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) w))) (card_le_card inter_subset_right)
  have hnb_Yhi_W3 : ∑ w ∈ (W34 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (Y_hi D)).card ≤ ∑ w ∈ (W34 D), min (V1Rec.r ((v1Of D) w)) (SubA2State.ny D) :=
    sum_le_sum fun w _ => le_min ((card_le_card inter_subset_left).trans (Nat.le_of_eq (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) w))) (card_le_card inter_subset_right)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- UB_LO1
    rw [hdeg_Ylo, hsc3E, hsc6E, hsc7E]
    have hL : ((EnoX D).filter fun e => (e ∩ (Y D)).card = 2 ∧ (e ∩ (Y_hi D)).card ≤ 1).card +
        ((EnoX D).filter fun e => (e ∩ (W012 D)).card = 1 ∧ (e ∩ Ylo).card = 1).card +
        ((EnoX D).filter fun e => (e ∩ (W34 D)).card = 1 ∧ (e ∩ Ylo).card = 1).card =
        ∑ e ∈ (EnoX D), ((if (e ∩ (Y D)).card = 2 ∧ (e ∩ (Y_hi D)).card ≤ 1 then 1 else 0) +
          (if (e ∩ (W012 D)).card = 1 ∧ (e ∩ Ylo).card = 1 then 1 else 0) +
          (if (e ∩ (W34 D)).card = 1 ∧ (e ∩ Ylo).card = 1 then 1 else 0)) := by
      simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [hL]; refine sum_le_sum fun e he => ?_
    have hsp : e.card = (e ∩ (W012 D)).card + (e ∩ (W34 D)).card + (e ∩ (Y D)).card := suba2_block_card_split (SubA2State.F D) (mem_filter.mp he).2
    have h2 := pair2 (mem_sdiff.mp (mem_filter.mp he).1).1
    have hY := hY_split e
    split_ifs <;> omega
  · -- UB_LO2
    rw [hW0E, hW3E, hsc0E, hsc1E, hsc2E, hsc6E, hsc7E, hdeg_Yhi]
    have hL : (∑ e ∈ (EnoX D), (e ∩ (W012 D)).card) + (∑ e ∈ (EnoX D), (e ∩ (W34 D)).card) + 2 * ((EnoX D).filter fun e => (e ∩ (Y_hi D)).card = 2).card =
        ∑ e ∈ (EnoX D), ((e ∩ (W012 D)).card + (e ∩ (W34 D)).card + if (e ∩ (Y_hi D)).card = 2 then 2 else 0) := by
      simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_comm 2]
    have hR : 2 * ((EnoX D).filter fun e => (e ∩ (W012 D)).card = 2).card + 2 * ((EnoX D).filter fun e => (e ∩ (W012 D)).card = 1 ∧ (e ∩ (W34 D)).card = 1).card +
        ((EnoX D).filter fun e => (e ∩ (W012 D)).card = 1 ∧ (e ∩ Ylo).card = 1).card +
        ((EnoX D).filter fun e => (e ∩ (W34 D)).card = 1 ∧ (e ∩ Ylo).card = 1).card + ∑ e ∈ (EnoX D), (e ∩ (Y_hi D)).card =
        ∑ e ∈ (EnoX D), ((if (e ∩ (W012 D)).card = 2 then 2 else 0) + (if (e ∩ (W012 D)).card = 1 ∧ (e ∩ (W34 D)).card = 1 then 2 else 0) +
          (if (e ∩ (W012 D)).card = 1 ∧ (e ∩ Ylo).card = 1 then 1 else 0) + (if (e ∩ (W34 D)).card = 1 ∧ (e ∩ Ylo).card = 1 then 1 else 0) + (e ∩ (Y_hi D)).card) := by
      simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one, mul_comm 2]
    rw [hL, hR]; refine sum_le_sum fun e he => ?_
    have hsp : e.card = (e ∩ (W012 D)).card + (e ∩ (W34 D)).card + (e ∩ (Y D)).card := suba2_block_card_split (SubA2State.F D) (mem_filter.mp he).2
    have h2 := pair2 (mem_sdiff.mp (mem_filter.mp he).1).1
    have h34 := (SubA2State.no_rem_W34 D) e (mem_filter.mp he).1
    have hY := hY_split e
    split_ifs <;> omega
  · -- UB_NY1
    have hsc5 : (sc D) 5 = 0 := rfl; rw [hsc5, add_zero]
    let E2 := (remaining (SubA2State.M D) (SubA2State.A D)).filter fun e => (e ∩ (Y_hi D)).card = 2
    let A4 := ((SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (Y D)).card = 2).image Prod.fst
    have hd : Disjoint E2 A4 := by
      rw [disjoint_left]; intro e h1 h2; obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
      exact (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_image.mpr ⟨p, (mem_filter.mp hp).1, rfl⟩)
    have hcard4 : A4.card = (sc D) 4 := card_image_of_injOn fun p1 h1 p2 h2 heq => by
      by_contra hne; exact ((SubA2State.hA D).2 p1 (mem_filter.mp h1).1 p2 (mem_filter.mp h2).1 hne).1 heq
    have hsub : E2 ∪ A4 ⊆ (Y_hi D).powersetCard 2 := union_subset
      (fun e he => by
        have h2 := pair2 (mem_sdiff.mp (mem_filter.mp he).1).1
        exact mem_powersetCard.mpr ⟨subset_of_card_inter_eq (by rw [(mem_filter.mp he).2, h2]), h2⟩)
      (fun e he => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp he; obtain ⟨hpA, hpF, hY2⟩ := mem_filter.mp hp
        have h2 := pair2 ((SubA2State.hA D).1 p hpA).1
        have hpY : p.1 ⊆ (Y D) := subset_of_card_inter_eq (by rw [hY2, h2])
        obtain ⟨y1, y2, _, hpeq⟩ := card_eq_two.mp h2
        have hpr := (SubA2State.yy_f_pair_props D) hpA hpF hpeq (hpY (hpeq ▸ by simp)) (hpY (hpeq ▸ by simp))
        refine mem_powersetCard.mpr ⟨fun z hz => ?_, h2⟩
        rw [hpeq] at hz; rcases (show z = y1 ∨ z = y2 by simpa using hz) with rfl | rfl
        · exact mem_filter.mpr ⟨hpY (hpeq ▸ by simp), by unfold V2Rec.isHi v2Of; simp [hpr.1]⟩
        · exact mem_filter.mpr ⟨hpY (hpeq ▸ by simp), by unfold V2Rec.isHi v2Of; simp [hpr.2.1]⟩)
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hd, hcard4, card_powersetCard, Nat.choose_two_right] at hle; exact hle
  · -- UB_NY2
    have hsc5 : (sc D) 5 = 0 := rfl; rw [hsc5, mul_zero, add_zero]
    let S4 := (SubA2State.A D).filter fun p => p.2 ∈ (F_cols D) ∧ (p.1 ∩ (Y D)).card = 2
    have h1 : 2 * S4.card = ∑ y ∈ (Y_hi D), (S4.filter fun p => y ∈ p.1).card := by
      rw [dbl_count_mem S4 (Y_hi D) Prod.fst]
      calc 2 * S4.card = ∑ _p ∈ S4, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = ∑ p ∈ S4, (p.1 ∩ (Y_hi D)).card := sum_congr rfl fun p hp => by
            obtain ⟨hpA, hpF, hY2⟩ := mem_filter.mp hp; have h2 := pair2 ((SubA2State.hA D).1 p hpA).1
            have hpY : p.1 ⊆ (Y D) := subset_of_card_inter_eq (by rw [hY2, h2])
            obtain ⟨y1, y2, hne, hpeq⟩ := card_eq_two.mp h2
            have hpr := (SubA2State.yy_f_pair_props D) hpA hpF hpeq (hpY (hpeq ▸ by simp)) (hpY (hpeq ▸ by simp))
            have hsub : p.1 ⊆ (Y_hi D) := fun z hz => by
              rw [hpeq] at hz; rcases (show z = y1 ∨ z = y2 by simpa using hz) with rfl | rfl
              · exact mem_filter.mpr ⟨hpY (hpeq ▸ by simp), by unfold V2Rec.isHi v2Of; simp [hpr.1]⟩
              · exact mem_filter.mpr ⟨hpY (hpeq ▸ by simp), by unfold V2Rec.isHi v2Of; simp [hpr.2.1]⟩
            rw [inter_eq_left.mpr hsub, h2]
    change 2 * S4.card ≤ 3 * (Y_hi D).card; rw [h1]
    calc ∑ y ∈ (Y_hi D), (S4.filter fun p => y ∈ p.1).card
        ≤ ∑ y ∈ (Y_hi D), (V2Rec.fcap ((v2Of D) y)) := sum_le_sum fun y hy =>
          (card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp (mem_filter.mp hp).1).2.1, (mem_filter.mp hp).2⟩).trans ((SubA2State.f_pairs_Y_le_fcap D) (filter_subset _ _ hy))
      _ ≤ ∑ _y ∈ (Y_hi D), 3 := sum_le_sum fun y _ => min_le_right _ _
      _ = 3 * (Y_hi D).card := by rw [sum_const, smul_eq_mul, mul_comm]
  · -- UB_LO012
    have hper : ∀ w ∈ (W012 D), (V0Rec.r ((v0Of D) w)) - min (V0Rec.r ((v0Of D) w)) (SubA2State.ny D) + min (V0Rec.r ((v0Of D) w)) (SubA2State.ny D) = (V0Rec.r ((v0Of D) w)) := fun w _ =>
      Nat.sub_add_cancel (min_le_left _ _)
    have hsum_r : (∑ w ∈ (W012 D), ((V0Rec.r ((v0Of D) w)) - min (V0Rec.r ((v0Of D) w)) (SubA2State.ny D))) + ∑ w ∈ (W012 D), min (V0Rec.r ((v0Of D) w)) (SubA2State.ny D) = ∑ w ∈ (W012 D), (V0Rec.r ((v0Of D) w)) := by
      rw [← sum_add_distrib]; exact sum_congr rfl hper
    have hE : ∑ w ∈ (W012 D), (V0Rec.r ((v0Of D) w)) = 2 * (sc D) 0 + (sc D) 1 + (sc D) 6 + ∑ w ∈ (W012 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (Y_hi D)).card := by
      rw [hW0E, hsc0E, hsc1E, hsc6E, ← hcross_W0_Yhi]
      have hR : 2 * ((EnoX D).filter fun e => (e ∩ (W012 D)).card = 2).card +
          ((EnoX D).filter fun e => (e ∩ (W012 D)).card = 1 ∧ (e ∩ (W34 D)).card = 1).card +
          ((EnoX D).filter fun e => (e ∩ (W012 D)).card = 1 ∧ (e ∩ Ylo).card = 1).card +
          (∑ e ∈ (EnoX D).filter (fun e => (e ∩ (W012 D)).card = 1 ∧ (e ∩ (Y_hi D)).card = 1), 1) =
          ∑ e ∈ (EnoX D), ((if (e ∩ (W012 D)).card = 2 then 2 else 0) +
            (if (e ∩ (W012 D)).card = 1 ∧ (e ∩ (W34 D)).card = 1 then 1 else 0) +
            (if (e ∩ (W012 D)).card = 1 ∧ (e ∩ Ylo).card = 1 then 1 else 0) +
            (if (e ∩ (W012 D)).card = 1 ∧ (e ∩ (Y_hi D)).card = 1 then 1 else 0)) := by
        simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one, mul_comm 2]
      rw [hR]
      refine sum_congr rfl fun e he => ?_
      have hsp : e.card = (e ∩ (W012 D)).card + (e ∩ (W34 D)).card + (e ∩ (Y D)).card := suba2_block_card_split (SubA2State.F D) (mem_filter.mp he).2
      have h2 := pair2 (mem_sdiff.mp (mem_filter.mp he).1).1
      have hY := hY_split e; split_ifs <;> omega
    omega
  · -- UB_LO34
    have hper : ∀ w ∈ (W34 D), (V1Rec.r ((v1Of D) w)) - min (V1Rec.r ((v1Of D) w)) (SubA2State.ny D) + min (V1Rec.r ((v1Of D) w)) (SubA2State.ny D) = (V1Rec.r ((v1Of D) w)) := fun w _ =>
      Nat.sub_add_cancel (min_le_left _ _)
    have hsum_r : (∑ w ∈ (W34 D), ((V1Rec.r ((v1Of D) w)) - min (V1Rec.r ((v1Of D) w)) (SubA2State.ny D))) + ∑ w ∈ (W34 D), min (V1Rec.r ((v1Of D) w)) (SubA2State.ny D) = ∑ w ∈ (W34 D), (V1Rec.r ((v1Of D) w)) := by
      rw [← sum_add_distrib]; exact sum_congr rfl hper
    have hE : ∑ w ∈ (W34 D), (V1Rec.r ((v1Of D) w)) = (sc D) 1 + (sc D) 7 + ∑ w ∈ (W34 D), (nb (remaining (SubA2State.M D) (SubA2State.A D)) w ∩ (Y_hi D)).card := by
      rw [hW3E, hsc1E, hsc7E, ← hcross_W3_Yhi]
      have hR : ((EnoX D).filter fun e => (e ∩ (W012 D)).card = 1 ∧ (e ∩ (W34 D)).card = 1).card +
          ((EnoX D).filter fun e => (e ∩ (W34 D)).card = 1 ∧ (e ∩ Ylo).card = 1).card +
          (∑ e ∈ (EnoX D).filter (fun e => (e ∩ (W34 D)).card = 1 ∧ (e ∩ (Y_hi D)).card = 1), 1) =
          ∑ e ∈ (EnoX D), ((if (e ∩ (W012 D)).card = 1 ∧ (e ∩ (W34 D)).card = 1 then 1 else 0) +
            (if (e ∩ (W34 D)).card = 1 ∧ (e ∩ Ylo).card = 1 then 1 else 0) +
            (if (e ∩ (W34 D)).card = 1 ∧ (e ∩ (Y_hi D)).card = 1 then 1 else 0)) := by
        simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one]
      rw [hR]
      refine sum_congr rfl fun e he => ?_
      have hsp : e.card = (e ∩ (W012 D)).card + (e ∩ (W34 D)).card + (e ∩ (Y D)).card := suba2_block_card_split (SubA2State.F D) (mem_filter.mp he).2
      have h2 := pair2 (mem_sdiff.mp (mem_filter.mp he).1).1
      have h34 := (SubA2State.no_rem_W34 D) e (mem_filter.mp he).1
      have hY := hY_split e; split_ifs <;> omega
    omega
  · -- UB_HIY
    have hE : ∑ e ∈ (EnoX D), (e ∩ (Y_hi D)).card ≤ 2 * (sc D) 2 + (sc D) 3 +
        (∑ e ∈ (EnoX D).filter (fun e => (e ∩ (W012 D)).card = 1 ∧ (e ∩ (Y_hi D)).card = 1), 1) +
        (∑ e ∈ (EnoX D).filter (fun e => (e ∩ (W34 D)).card = 1 ∧ (e ∩ (Y_hi D)).card = 1), 1) := by
      rw [hsc2E, hsc3E]
      have hR : 2 * ((EnoX D).filter fun e => (e ∩ (Y_hi D)).card = 2).card +
          ((EnoX D).filter fun e => (e ∩ (Y D)).card = 2 ∧ (e ∩ (Y_hi D)).card ≤ 1).card +
          (∑ e ∈ (EnoX D).filter (fun e => (e ∩ (W012 D)).card = 1 ∧ (e ∩ (Y_hi D)).card = 1), 1) +
          (∑ e ∈ (EnoX D).filter (fun e => (e ∩ (W34 D)).card = 1 ∧ (e ∩ (Y_hi D)).card = 1), 1) =
          ∑ e ∈ (EnoX D), ((if (e ∩ (Y_hi D)).card = 2 then 2 else 0) +
            (if (e ∩ (Y D)).card = 2 ∧ (e ∩ (Y_hi D)).card ≤ 1 then 1 else 0) +
            (if (e ∩ (W012 D)).card = 1 ∧ (e ∩ (Y_hi D)).card = 1 then 1 else 0) +
            (if (e ∩ (W34 D)).card = 1 ∧ (e ∩ (Y_hi D)).card = 1 then 1 else 0)) := by
        simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one, mul_comm 2]
      rw [hR]; refine sum_le_sum fun e he => ?_
      have hsp : e.card = (e ∩ (W012 D)).card + (e ∩ (W34 D)).card + (e ∩ (Y D)).card := suba2_block_card_split (SubA2State.F D) (mem_filter.mp he).2
      have h2 := pair2 (mem_sdiff.mp (mem_filter.mp he).1).1
      have hY := hY_split e; split_ifs <;> omega
    rw [hdeg_Yhi]; omega

end SubA2State

end SubA2Setup

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1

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
      30 < 2 * (Triples M).card + 3 * ((Triples M).filter fun T => T.card = 4).card → False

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
      2 * (Triples M).card + 3 * ((Triples M).filter fun T => T.card = 4).card ≤ 30 → False

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0 hb0 A hA hmin x hrx hac htd T0 hxT0 hc1
  by_cases hle : 2 * (Triples M).card + 3 * ((Triples M).filter fun T => T.card = 4).card ≤ 30
  · exact h2 L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0 hb0 A hA hmin x hrx hac htd T0 hxT0 hc1 hle
  · exact h1 L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0 hb0 A hA hmin x hrx hac htd T0 hxT0 hc1 (by omega)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
