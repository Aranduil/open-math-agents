import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
open private minN maxN c2 minC2_2 b2n pow2 bit pop3 pop5 and3 or3 diff3 sub3 and5 or5 sub5 maskToForb disj10 or10
  edgeIdx degW freeDegW freeW12 minC2F tbl4A0E0 minR4Tbl DpA0E0Ok buW td0W tdMinW qdW uYW mfW minExRu canExtraV
  soloColMaskV buildIndep5 buildIndep3 minFree5 minFree3 computeEB5 computeEB3 computeEB3F computeSpCap forcedAYc
  needYv extraTripleInfo extraTripleInfo3 EOpt UOpt buildEOpts buildUOpts checkULeafV7 checkEwV7 checkEwTree capW
  maxAc1W tdEffW maxAc2W acMinW uHi0W okW checkPairV7 EOpt.mk EOpt.p EOpt.r EOpt.nw EOpt.pd EOpt.ru EOpt.f2 EOpt.f3
  EOpt.f4 EOpt.f5 EOpt.uh EOpt.mf EOpt.ma EOpt.acM EOpt.pt EOpt.rm EOpt.freeY EOpt.canEx EOpt.nv UOpt.mk UOpt.u UOpt.uh
  UOpt.na UOpt.dPd UOpt.dRu UOpt.fIn
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi phi2 cblk csz balScore nb cover
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private E19H4Absorb7Pd9H3_H2.a1a0_F4 E19H4Absorb7Pd9H3_H2.a1a0_AY E19H4Absorb7Pd9H3_H2.a1a0_Y5
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
private abbrev a1a0_F4 := E19H4Absorb7Pd9H3_H2.a1a0_F4
private abbrev a1a0_AY := E19H4Absorb7Pd9H3_H2.a1a0_AY
private abbrev a1a0_Y5 := E19H4Absorb7Pd9H3_H2.a1a0_Y5
private abbrev p5 {α : Type} (a0 a1 a2 a3 a4 : α) (k : Fin 5) : α :=
  match k.1 with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4
private abbrev p3 {α : Type} (a0 a1 a2 : α) (j : Fin 3) : α :=
  match j.1 with | 0 => a0 | 1 => a1 | _ => a2
private lemma min_max_le_max_min {a b c d : Nat} (h : a ≤ d) : min a (max b c) ≤ max b (min d c) := by omega
namespace E19H4Absorb7Pd9H3_H2_H1_Bridge
open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 E19H4Absorb7Pd9H3_H2 E19H4Absorb7Pd9H3_H2_H1 SubA0E0Decide
open scoped Classical
private lemma subA0_eb_bounds {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c)
    {x : V} {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {Y W : B} (hYcard : Y.card = 6) (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4})
    (hdisj_YW : Disjoint Y W) (hxY : x ∉ Y) (hxW : x ∉ W) (hun_V : insert x Y ∪ W = univ)
    {B0 : ↑(Triples M)} {col : I} (hB0c : c B0 = col)
    {badE f0 f1 f2 f3 f4 : Nat}
    (hcsz_le4 : csz c col ≤ 4) (hcsz_ge1 : 1 ≤ csz c col)
    (hT_ok : ∀ T ∈ cblk c col, T ≠ B0 →
      x ∉ T.1 ∧
      (∀ (a b : Fin 5), a ≠ b → ws a ∈ T.1 → ws b ∈ T.1 → bit badE (edgeIdx a.1 b.1) = false) ∧
      (∀ k : Fin 5, ws k ∈ T.1 → (T.1 ∩ Y).card ≤ match k.1 with | 0 => f0 | 1 => f1 | 2 => f2 | 3 => f3 | _ => f4)) :
    let exS := (cblk c col).erase B0
    let yEx := ∑ T ∈ exS, (T.1 ∩ Y).card
    let c2Ex := ∑ T ∈ exS, (T.1 ∩ Y).card.choose 2
    let s8Ex := ∑ T ∈ exS, (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2
    (∀ wm, 2 ≤ csz c col → (∀ T ∈ exS, ∀ k : Fin 5, ws k ∈ T.1 → bit wm k.1 = true) →
      let r := computeEB5 (buildIndep5 badE) wm 2 f0 f1 f2 f3 f4
      r.1 ≤ yEx ∧ r.2.1 ≤ c2Ex ∧ r.2.2 ≤ s8Ex) ∧
    (B0.1 = {x, ws 3, ws 4} →
      (let alpha012 := if disj10 (maskToForb 7) badE then 3 else if !bit badE 0 || !bit badE 1 || !bit badE 4 then 2 else 1
       let t2p := if csz c col == 1 then 0 else if csz c col == 4 then 6 else if csz c col == 2 then 3 - alpha012 else maxN (2 * (3 - alpha012)) (6 - minN (2 * alpha012) 3)
       let c2p := if csz c col == 1 then 0 else if csz c col == 4 then 3 else if csz c col == 2 then c2 t2p else minC2_2 t2p
       t2p ≤ yEx ∧ c2p ≤ c2Ex) ∧
      (∀ wm, (∀ T ∈ exS, ∀ k : Fin 3, ws ⟨k.1, by omega⟩ ∈ T.1 → bit wm k.1 = true) →
        let r := computeEB3 (buildIndep3 badE) wm (csz c col) f0 f1 f2
        r.1 ≤ yEx ∧ r.2.1 ≤ c2Ex ∧ r.2.2 ≤ s8Ex) ∧
      (∀ wm fM, 2 ≤ csz c col →
        (∀ T ∈ exS, ∀ k : Fin 3, ws ⟨k.1, by omega⟩ ∈ T.1 → bit wm k.1 = true) →
        (∀ k : Fin 3, bit fM k.1 = true → ∃ T ∈ exS, ws ⟨k.1, by omega⟩ ∈ T.1) →
        let r := computeEB3F (buildIndep3 badE) wm fM (csz c col) f0 f1 f2
        r.1 = true ∧ r.2.1 ≤ yEx ∧ r.2.2.1 ≤ c2Ex ∧ r.2.2.2 ≤ s8Ex)) := by
  intro exS yEx c2Ex s8Ex
  have hB0m : B0 ∈ cblk c col := mem_filter.mpr ⟨mem_attach _ _, hB0c⟩
  have hexS_card : exS.card = csz c col - 1 := by dsimp only [exS, csz]; rw [card_erase_of_mem hB0m]
  have hT_mask : ∀ T ∈ exS,
      let tot := b2n (decide (ws 0 ∈ T.1)) + b2n (decide (ws 1 ∈ T.1)) * 2 + b2n (decide (ws 2 ∈ T.1)) * 4 +
                 b2n (decide (ws 3 ∈ T.1)) * 8 + b2n (decide (ws 4 ∈ T.1)) * 16
      tot ≤ 31 ∧ disj10 (maskToForb tot) badE = true ∧ pop5 tot ≤ 4 ∧
      3 - pop5 tot ≤ minFree5 tot f0 f1 f2 f3 f4 ∧
      pop5 tot = (T.1 ∩ W).card ∧ 3 - pop5 tot ≤ (T.1 ∩ Y).card ∧
      3 - pop5 (and5 tot 25) ≤ (T.1 ∩ (Y ∪ {ws 1, ws 2})).card ∧
      (∀ k : Fin 5, bit tot k.1 = decide (ws k ∈ T.1)) := fun T hT => by
    have hTne := (mem_erase.mp hT).1; have hTcb := (mem_erase.mp hT).2
    obtain ⟨hxT, hbadT, hfreeT⟩ := hT_ok T hTcb hTne
    intro tot
    have htb := sa0_bit_mk5 (decide (ws 0 ∈ T.1)) (decide (ws 1 ∈ T.1)) (decide (ws 2 ∈ T.1)) (decide (ws 3 ∈ T.1)) (decide (ws 4 ∈ T.1))
    have htbit : ∀ k : Fin 5, bit tot k.1 = decide (ws k ∈ T.1) := fun k => by
      fin_cases k; exact htb.2.1; exact htb.2.2.1; exact htb.2.2.2.1; exact htb.2.2.2.2.1; exact htb.2.2.2.2.2
    have hpop : pop5 tot = (T.1 ∩ W).card := by
      have heq : T.1 ∩ W = W.filter (· ∈ T.1) := by ext v; simp [and_comm]
      rw [heq, sa0_filter_W hws_inj hWeq]; unfold pop5
      rw [show bit tot 0 = _ from htbit 0, show bit tot 1 = _ from htbit 1, show bit tot 2 = _ from htbit 2,
          show bit tot 3 = _ from htbit 3, show bit tot 4 = _ from htbit 4]
    have hT3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
    have hT4 : T.1.card ≤ 4 := QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
    have hsubYW : T.1 ⊆ (T.1 ∩ W) ∪ (T.1 ∩ Y) := fun v hv => by
      rcases mem_union.mp (hun_V ▸ mem_univ v) with h1 | hW'
      · rcases mem_insert.mp h1 with rfl | hY'; exact (hxT hv).elim; exact mem_union_right _ (mem_inter.mpr ⟨hv, hY'⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨hv, hW'⟩)
    have hsplit : (T.1 ∩ W).card + (T.1 ∩ Y).card = T.1.card := by
      have hd : Disjoint (T.1 ∩ W) (T.1 ∩ Y) := disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hdisj_YW (mem_inter.mp h2).2 (mem_inter.mp h1).2
      rw [← card_union_of_disjoint hd, subset_antisymm (union_subset inter_subset_left inter_subset_left) hsubYW]
    have hpop25 : pop5 (and5 tot 25) = (T.1 ∩ ({ws 0, ws 3, ws 4} : B)).card := by
      have h034 : ({ws 0, ws 3, ws 4} : B).filter (· ∈ T.1) = T.1 ∩ {ws 0, ws 3, ws 4} := by ext v; simp [and_comm]
      rw [← h034, card_filter, sum_insert (by simp [hws_inj.ne (by decide : (0 : Fin 5) ≠ 3), hws_inj.ne (by decide : (0 : Fin 5) ≠ 4)]),
          sum_pair (hws_inj.ne (by decide : (3 : Fin 5) ≠ 4))]
      have hb25 : ∀ j : Fin 5, bit (and5 tot 25) j.1 = (bit tot j.1 && bit 25 j.1) := fun j => by
        unfold and5; have h := sa0_bit_mk5 (bit tot 0 && bit 25 0) (bit tot 1 && bit 25 1) (bit tot 2 && bit 25 2) (bit tot 3 && bit 25 3) (bit tot 4 && bit 25 4)
        fin_cases j; exact h.2.1; exact h.2.2.1; exact h.2.2.2.1; exact h.2.2.2.2.1; exact h.2.2.2.2.2
      unfold pop5
      rw [show bit (and5 tot 25) 0 = (bit tot 0 && bit 25 0) from hb25 0,
          show bit (and5 tot 25) 1 = (bit tot 1 && bit 25 1) from hb25 1,
          show bit (and5 tot 25) 2 = (bit tot 2 && bit 25 2) from hb25 2,
          show bit (and5 tot 25) 3 = (bit tot 3 && bit 25 3) from hb25 3,
          show bit (and5 tot 25) 4 = (bit tot 4 && bit 25 4) from hb25 4,
          show bit tot 0 = _ from htbit 0, show bit tot 1 = _ from htbit 1,
          show bit tot 2 = _ from htbit 2, show bit tot 3 = _ from htbit 3,
          show bit tot 4 = _ from htbit 4]
      change _ = (if ws 0 ∈ T.1 then 1 else 0) + ((if ws 3 ∈ T.1 then 1 else 0) + (if ws 4 ∈ T.1 then 1 else 0))
      by_cases h0 : ws 0 ∈ T.1 <;> by_cases h3 : ws 3 ∈ T.1 <;> by_cases h4 : ws 4 ∈ T.1 <;>
        simp [h0, h3, h4, b2n, bit, pow2] <;> omega
    have hs8_ge : 3 - pop5 (and5 tot 25) ≤ (T.1 ∩ (Y ∪ {ws 1, ws 2})).card := by
      have hsub : T.1 ⊆ (T.1 ∩ {ws 0, ws 3, ws 4}) ∪ (T.1 ∩ (Y ∪ {ws 1, ws 2})) := fun v hv => by
        rcases mem_union.mp (hun_V ▸ mem_univ v) with h1 | hW'
        · rcases mem_insert.mp h1 with rfl | hY'; exact (hxT hv).elim; exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_union_left _ hY'⟩)
        · rw [hWeq] at hW'; rcases (show v = ws 0 ∨ v = ws 1 ∨ v = ws 2 ∨ v = ws 3 ∨ v = ws 4 by simpa using hW') with rfl | rfl | rfl | rfl | rfl
          · exact mem_union_left _ (mem_inter.mpr ⟨hv, by simp⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_union_right _ (by simp)⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_union_right _ (by simp)⟩)
          · exact mem_union_left _ (mem_inter.mpr ⟨hv, by simp⟩)
          · exact mem_union_left _ (mem_inter.mpr ⟨hv, by simp⟩)
      have hu := (card_le_card hsub).trans (card_union_le _ _)
      clear * - hT3 hu hpop25; omega
    have hdisj10 : disj10 (maskToForb tot) badE = true := by
      have hpr : ∀ (a b : Fin 5), a ≠ b → bit tot a.1 = true → bit tot b.1 = true → bit badE (edgeIdx a.1 b.1) = false := fun a b hab ha hb =>
        hbadT a b hab (of_decide_eq_true ((htbit a).symm.trans ha)) (of_decide_eq_true ((htbit b).symm.trans hb))
      have hchk : ∀ t : Fin 32,
          bit (maskToForb t.1) 0 = (bit t.1 0 && bit t.1 1) ∧ bit (maskToForb t.1) 1 = (bit t.1 0 && bit t.1 2) ∧
          bit (maskToForb t.1) 2 = (bit t.1 0 && bit t.1 3) ∧ bit (maskToForb t.1) 3 = (bit t.1 0 && bit t.1 4) ∧
          bit (maskToForb t.1) 4 = (bit t.1 1 && bit t.1 2) ∧ bit (maskToForb t.1) 5 = (bit t.1 1 && bit t.1 3) ∧
          bit (maskToForb t.1) 6 = (bit t.1 1 && bit t.1 4) ∧ bit (maskToForb t.1) 7 = (bit t.1 2 && bit t.1 3) ∧
          bit (maskToForb t.1) 8 = (bit t.1 2 && bit t.1 4) ∧ bit (maskToForb t.1) 9 = (bit t.1 3 && bit t.1 4) := by decide
      have hc' := hchk ⟨tot, htb.1⟩
      have hbit_and : ∀ (a b : Fin 5) (i : Nat), a ≠ b → i = edgeIdx a.1 b.1 →
          bit (maskToForb tot) i = (bit tot a.1 && bit tot b.1) → (bit (maskToForb tot) i && bit badE i) = false := by
        intro a b i hab he hm
        rw [hm]
        cases ha : bit tot a.1; rfl
        cases hb : bit tot b.1; rfl
        rw [he, hpr a b hab ha hb]; rfl
      exact sa0_disj10_of
        (hbit_and 0 1 0 (by decide) rfl hc'.1) (hbit_and 0 2 1 (by decide) rfl hc'.2.1)
        (hbit_and 0 3 2 (by decide) rfl hc'.2.2.1) (hbit_and 0 4 3 (by decide) rfl hc'.2.2.2.1)
        (hbit_and 1 2 4 (by decide) rfl hc'.2.2.2.2.1) (hbit_and 1 3 5 (by decide) rfl hc'.2.2.2.2.2.1)
        (hbit_and 1 4 6 (by decide) rfl hc'.2.2.2.2.2.2.1) (hbit_and 2 3 7 (by decide) rfl hc'.2.2.2.2.2.2.2.1)
        (hbit_and 2 4 8 (by decide) rfl hc'.2.2.2.2.2.2.2.2.1) (hbit_and 3 4 9 (by decide) rfl hc'.2.2.2.2.2.2.2.2.2)
    have hmf5 : 3 - pop5 tot ≤ minFree5 tot f0 f1 f2 f3 f4 := by
      have hk : ∀ k : Fin 5, bit tot k.1 = true → 3 - pop5 tot ≤ (match k.1 with | 0 => f0 | 1 => f1 | 2 => f2 | 3 => f3 | _ => f4) := fun k hb => by
        have hwk := of_decide_eq_true ((htbit k).symm.trans hb)
        have hf := hfreeT k hwk; clear * - hT3 hsplit hpop hf; omega
      exact minFree5_ge (by omega) (hk 0) (hk 1) (hk 2) (hk 3) (hk 4)
    refine ⟨by have := htb.1; omega, hdisj10, by omega, hmf5, hpop, by omega, hs8_ge, htbit⟩
  have hc2_eq : ∀ n, c2 n = n.choose 2 := sa0_c2_eq_choose
  have hcho_mono : ∀ a b : Nat, a ≤ b → a.choose 2 ≤ b.choose 2 := fun a b hab => by
    rw [← hc2_eq, ← hc2_eq]; exact c2_mono hab
  constructor
  ·
    intro wm hcsz2 hwm
    have hpos_ex : 0 < exS.card := by omega
    obtain ⟨T, hT⟩ := card_pos.mp hpos_ex
    obtain ⟨ht31, hd10, hp4, hmf5, _, hy_ge, hs8_ge, htbit⟩ := hT_mask T hT
    set tot := b2n (decide (ws 0 ∈ T.1)) + b2n (decide (ws 1 ∈ T.1)) * 2 + b2n (decide (ws 2 ∈ T.1)) * 4 +
               b2n (decide (ws 3 ∈ T.1)) * 8 + b2n (decide (ws 4 ∈ T.1)) * 16
    have hsub : sub5 tot wm = true := by
      unfold sub5; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      have hk : ∀ k : Fin 5, bit tot k.1 = false ∨ bit wm k.1 = true := fun k => by
        cases hb : bit tot k.1; left; rfl; right; exact hwm T hT k (of_decide_eq_true ((htbit k).symm.trans hb))
      exact ⟨⟨⟨⟨hk 0, hk 1⟩, hk 2⟩, hk 3⟩, hk 4⟩
    have h5 := computeEB5_sound_2 ht31 hsub hd10 hp4 hmf5
    have hmem_y : (T.1 ∩ Y).card ≤ yEx :=
      single_le_sum (f := fun U : ↑(Triples M) => (U.1 ∩ Y).card) (fun _ _ => Nat.zero_le _) hT
    have hmem_c2 : (T.1 ∩ Y).card.choose 2 ≤ c2Ex :=
      single_le_sum (f := fun U : ↑(Triples M) => (U.1 ∩ Y).card.choose 2) (fun _ _ => Nat.zero_le _) hT
    have hmem_s8 : (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2 ≤ s8Ex :=
      single_le_sum (f := fun U : ↑(Triples M) => (U.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2) (fun _ _ => Nat.zero_le _) hT
    exact ⟨h5.1.trans (hy_ge.trans hmem_y),
      h5.2.1.trans ((show c2 (3 - pop5 tot) ≤ (T.1 ∩ Y).card.choose 2 by rw [hc2_eq]; exact hcho_mono _ _ hy_ge).trans hmem_c2),
      h5.2.2.trans ((show c2 (3 - pop5 (and5 tot 25)) ≤ (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2 by rw [hc2_eq]; exact hcho_mono _ _ hs8_ge).trans hmem_s8)⟩
  ·
    intro hB0_eq
    have hT_no34 : ∀ T ∈ exS, ws 3 ∉ T.1 ∧ ws 4 ∉ T.1 := fun T hT => by
      have hTne := (mem_erase.mp hT).1; have hTc := (mem_filter.mp (mem_erase.mp hT).2).2
      constructor
      · intro h3; exact hc T B0 hTne ⟨ws 3, mem_inter.mpr ⟨h3, by rw [hB0_eq]; simp⟩⟩ (hTc.trans hB0c.symm)
      · intro h4; exact hc T B0 hTne ⟨ws 4, mem_inter.mpr ⟨h4, by rw [hB0_eq]; simp⟩⟩ (hTc.trans hB0c.symm)
    have hT_mask3 : ∀ T ∈ exS,
        let tot := b2n (decide (ws 0 ∈ T.1)) + b2n (decide (ws 1 ∈ T.1)) * 2 + b2n (decide (ws 2 ∈ T.1)) * 4
        tot < 8 ∧
        (bit tot 0 = true → bit tot 1 = true → bit badE 0 = false) ∧
        (bit tot 0 = true → bit tot 2 = true → bit badE 1 = false) ∧
        (bit tot 1 = true → bit tot 2 = true → bit badE 4 = false) ∧
        3 - pop3 tot ≤ minFree3 tot f0 f1 f2 ∧
        pop3 tot = (T.1 ∩ W).card ∧ 3 - pop3 tot ≤ (T.1 ∩ Y).card ∧
        3 - b2n (bit tot 0) ≤ (T.1 ∩ (Y ∪ {ws 1, ws 2})).card ∧
        (∀ k : Fin 3, bit tot k.1 = decide (ws ⟨k.1, by omega⟩ ∈ T.1)) := fun T hT => by
      obtain ⟨_, _, _, hmf5, hpop5, hy5, hs85, ht5⟩ := hT_mask T hT
      obtain ⟨hno3, hno4⟩ := hT_no34 T hT
      have htot_eq : b2n (decide (ws 0 ∈ T.1)) + b2n (decide (ws 1 ∈ T.1)) * 2 + b2n (decide (ws 2 ∈ T.1)) * 4 +
          b2n (decide (ws 3 ∈ T.1)) * 8 + b2n (decide (ws 4 ∈ T.1)) * 16 =
          b2n (decide (ws 0 ∈ T.1)) + b2n (decide (ws 1 ∈ T.1)) * 2 + b2n (decide (ws 2 ∈ T.1)) * 4 := by
        simp [hno3, hno4, b2n]
      rw [htot_eq] at hmf5 hpop5 hy5 hs85 ht5
      intro tot
      have htb3 := sa0_bit_mk3 (decide (ws 0 ∈ T.1)) (decide (ws 1 ∈ T.1)) (decide (ws 2 ∈ T.1))
      have ht3 : ∀ k : Fin 3, bit tot k.1 = decide (ws ⟨k.1, by omega⟩ ∈ T.1) := fun k => by
        fin_cases k; exact htb3.2.1; exact htb3.2.2.1; exact htb3.2.2.2
      have hpop3_eq : pop3 tot = pop5 tot := by
        rw [pop3_eq tot htb3.1]; unfold pop5
        have h3 : bit tot 3 = false := by rw [show bit tot 3 = _ from ht5 3]; simp [hno3]
        have h4 : bit tot 4 = false := by rw [show bit tot 4 = _ from ht5 4]; simp [hno4]
        rw [h3, h4]; simp [b2n]
      have hpop25_eq : pop5 (and5 tot 25) = b2n (bit tot 0) := by
        have hlt8 : tot < 8 := htb3.1
        have hchk : ∀ t : Fin 8, pop5 (and5 t.1 25) = b2n (bit t.1 0) := by decide
        exact hchk ⟨tot, hlt8⟩
      have hmf3 : 3 - pop3 tot ≤ minFree3 tot f0 f1 f2 := by
        rw [hpop3_eq]; unfold minFree3; unfold minFree5 at hmf5
        have h3 : bit tot 3 = false := by rw [show bit tot 3 = _ from ht5 3]; simp [hno3]
        have h4 : bit tot 4 = false := by rw [show bit tot 4 = _ from ht5 4]; simp [hno4]
        rw [h3, h4] at hmf5; simp only [Bool.false_eq_true, ↓reduceIte, minN_eq] at hmf5 ⊢; omega
      have hbadT := (hT_ok T (mem_erase.mp hT).2 (mem_erase.mp hT).1).2.1
      refine ⟨htb3.1,
        fun h0 h1 => hbadT 0 1 (by decide) (of_decide_eq_true ((ht3 0).symm.trans h0)) (of_decide_eq_true ((ht3 1).symm.trans h1)),
        fun h0 h2 => hbadT 0 2 (by decide) (of_decide_eq_true ((ht3 0).symm.trans h0)) (of_decide_eq_true ((ht3 2).symm.trans h2)),
        fun h1 h2 => hbadT 1 2 (by decide) (of_decide_eq_true ((ht3 1).symm.trans h1)) (of_decide_eq_true ((ht3 2).symm.trans h2)),
        hmf3, hpop3_eq.trans hpop5, hpop3_eq ▸ hy5, hpop25_eq ▸ hs85, ht3⟩
    have hcsz4_bd : csz c col = 4 → 6 ≤ yEx ∧ 3 ≤ c2Ex ∧ 3 ≤ s8Ex := fun h4 => by
      have hcard3 : exS.card = 3 := by omega
      have hT_sub9 : ∀ T ∈ exS, T.1 ⊆ Y ∪ ({ws 0, ws 1, ws 2} : B) := fun T hT v hv => by
        obtain ⟨hno3, hno4⟩ := hT_no34 T hT
        have hxT := (hT_ok T (mem_erase.mp hT).2 (mem_erase.mp hT).1).1
        rcases mem_union.mp (hun_V ▸ mem_univ v) with h1 | hW'
        · rcases mem_insert.mp h1 with rfl | hY'; exact (hxT hv).elim; exact mem_union_left _ hY'
        · rw [hWeq] at hW'; rcases (show v = ws 0 ∨ v = ws 1 ∨ v = ws 2 ∨ v = ws 3 ∨ v = ws 4 by simpa using hW') with rfl | rfl | rfl | rfl | rfl
          · exact mem_union_right _ (by simp)
          · exact mem_union_right _ (by simp)
          · exact mem_union_right _ (by simp)
          · exact (hno3 hv).elim
          · exact (hno4 hv).elim
      have hdisj_ex : (exS : Set ↑(Triples M)).PairwiseDisjoint (fun T => T.1) := fun T1 h1 T2 h2 hne => by
        change Disjoint _ _; rw [disjoint_left]; intro v hv1 hv2
        exact hc T1 T2 hne ⟨v, mem_inter.mpr ⟨hv1, hv2⟩⟩ ((mem_filter.mp (mem_erase.mp h1).2).2.trans (mem_filter.mp (mem_erase.mp h2).2).2.symm)
      have hsum_ge9 : 9 ≤ ∑ T ∈ exS, T.1.card := by
        calc 9 = ∑ _T ∈ exS, 3 := by rw [sum_const, smul_eq_mul, hcard3]
          _ ≤ ∑ T ∈ exS, T.1.card := sum_le_sum fun T _ => (mem_filter.mp T.2).2
      have hsum_W_le3 : ∑ T ∈ exS, (T.1 ∩ ({ws 0, ws 1, ws 2} : B)).card ≤ 3 := by
        have hd : (exS : Set ↑(Triples M)).PairwiseDisjoint (fun T => T.1 ∩ {ws 0, ws 1, ws 2}) := fun T1 h1 T2 h2 hne =>
          Disjoint.mono inter_subset_left inter_subset_left (hdisj_ex h1 h2 hne)
        rw [← card_biUnion hd]
        have hsub : exS.biUnion (fun T => T.1 ∩ {ws 0, ws 1, ws 2}) ⊆ {ws 0, ws 1, ws 2} := biUnion_subset.mpr fun _ _ => inter_subset_right
        exact (card_le_card hsub).trans (by exact card_le_three)
      have hsplit_T : ∀ T ∈ exS, T.1.card = (T.1 ∩ Y).card + (T.1 ∩ {ws 0, ws 1, ws 2}).card := fun T hT => by
        have hd : Disjoint (T.1 ∩ Y) (T.1 ∩ {ws 0, ws 1, ws 2}) := disjoint_left.mpr fun v h1 h2 => by
          have hvW : v ∈ W := by rw [hWeq]; rcases (show v = ws 0 ∨ v = ws 1 ∨ v = ws 2 by simpa using (mem_inter.mp h2).2) with rfl | rfl | rfl <;> simp
          exact disjoint_left.mp hdisj_YW (mem_inter.mp h1).2 hvW
        rw [← card_union_of_disjoint hd, subset_antisymm (union_subset inter_subset_left inter_subset_left) (fun v hv => by
          rcases mem_union.mp (hT_sub9 T hT hv) with hY' | h3'; exact mem_union_left _ (mem_inter.mpr ⟨hv, hY'⟩); exact mem_union_right _ (mem_inter.mpr ⟨hv, h3'⟩))]
      have hy_ge6 : 6 ≤ yEx := by
        have hs := sum_congr rfl hsplit_T; rw [sum_add_distrib] at hs
        dsimp only [yEx]; clear * - hsum_ge9 hsum_W_le3 hs; omega
      have hc2_ge3 : 3 ≤ c2Ex := by
        have hlin : ∀ T ∈ exS, (T.1 ∩ Y).card ≤ (T.1 ∩ Y).card.choose 2 + 1 := fun T _ => (sa0_c2_linear_ineq _).1
        have hs := sum_le_sum hlin; rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hcard3] at hs
        dsimp only [yEx, c2Ex] at hy_ge6 hs ⊢; omega
      have hs8_ge3 : 3 ≤ s8Ex := hc2_ge3.trans (sum_le_sum fun T _ => hcho_mono _ _ (card_le_card (subset_inter inter_subset_left (inter_subset_right.trans subset_union_left))))
      exact ⟨hy_ge6, hc2_ge3, hs8_ge3⟩
    have hcsz_cases : csz c col = 1 ∨ csz c col = 2 ∨ csz c col = 3 ∨ csz c col = 4 := by omega
    refine ⟨?_, ?_, ?_⟩
    ·
      intro alpha012 t2p c2p
      have hpop_le_alpha : ∀ T ∈ exS, (T.1 ∩ W).card ≤ alpha012 := fun T hT => by
        obtain ⟨ht8, h01, h02, h12, _, hpop3, _, _, _⟩ := hT_mask3 T hT
        rw [← hpop3]
        dsimp only [alpha012]
        by_cases h7 : disj10 (maskToForb 7) badE = true
        · rw [if_pos h7]; rw [pop3_eq _ ht8]; unfold b2n; split_ifs <;> omega
        · rw [if_neg h7]
          have hnot3 : pop3 (b2n (decide (ws 0 ∈ T.1)) + b2n (decide (ws 1 ∈ T.1)) * 2 + b2n (decide (ws 2 ∈ T.1)) * 4) ≤ 2 := by
            by_contra hgt; push_neg at hgt
            rw [pop3_eq _ ht8] at hgt
            have hb0 : bit (b2n (decide (ws 0 ∈ T.1)) + b2n (decide (ws 1 ∈ T.1)) * 2 + b2n (decide (ws 2 ∈ T.1)) * 4) 0 = true := by
              by_contra hf; rw [Bool.eq_false_iff.mpr hf] at hgt; unfold b2n at hgt; split_ifs at hgt <;> omega
            have hb1 : bit (b2n (decide (ws 0 ∈ T.1)) + b2n (decide (ws 1 ∈ T.1)) * 2 + b2n (decide (ws 2 ∈ T.1)) * 4) 1 = true := by
              by_contra hf; rw [Bool.eq_false_iff.mpr hf] at hgt; unfold b2n at hgt; split_ifs at hgt <;> omega
            have hb2 : bit (b2n (decide (ws 0 ∈ T.1)) + b2n (decide (ws 1 ∈ T.1)) * 2 + b2n (decide (ws 2 ∈ T.1)) * 4) 2 = true := by
              by_contra hf; rw [Bool.eq_false_iff.mpr hf] at hgt; unfold b2n at hgt; split_ifs at hgt <;> omega
            have e0 := h01 hb0 hb1; have e1 := h02 hb0 hb2; have e4 := h12 hb1 hb2
            apply h7; have h7f : maskToForb 7 = 19 := by decide
            rw [h7f]; exact sa0_disj10_of
              (by rw [show bit 19 0 = true by decide, e0]; rfl) (by rw [show bit 19 1 = true by decide, e1]; rfl)
              (by rw [show bit 19 2 = false by decide]; rfl) (by rw [show bit 19 3 = false by decide]; rfl)
              (by rw [show bit 19 4 = true by decide, e4]; rfl) (by rw [show bit 19 5 = false by decide]; rfl)
              (by rw [show bit 19 6 = false by decide]; rfl) (by rw [show bit 19 7 = false by decide]; rfl)
              (by rw [show bit 19 8 = false by decide]; rfl) (by rw [show bit 19 9 = false by decide]; rfl)
          by_cases h2 : (!bit badE 0 || !bit badE 1 || !bit badE 4) = true
          · rw [if_pos h2]; exact hnot3
          · rw [if_neg h2]
            have h0t : bit badE 0 = true := by by_contra hf; exact h2 (by simp [Bool.eq_false_iff.mpr hf])
            have h1t : bit badE 1 = true := by by_contra hf; exact h2 (by simp [Bool.eq_false_iff.mpr hf])
            have h4t : bit badE 4 = true := by by_contra hf; exact h2 (by simp [Bool.eq_false_iff.mpr hf])
            rw [pop3_eq _ ht8]
            cases hb0 : bit (b2n (decide (ws 0 ∈ T.1)) + b2n (decide (ws 1 ∈ T.1)) * 2 + b2n (decide (ws 2 ∈ T.1)) * 4) 0 <;>
              cases hb1 : bit (b2n (decide (ws 0 ∈ T.1)) + b2n (decide (ws 1 ∈ T.1)) * 2 + b2n (decide (ws 2 ∈ T.1)) * 4) 1 <;>
              cases hb2 : bit (b2n (decide (ws 0 ∈ T.1)) + b2n (decide (ws 1 ∈ T.1)) * 2 + b2n (decide (ws 2 ∈ T.1)) * 4) 2
            all_goals try (simp [b2n]; done)
            · exact absurd (h12 hb1 hb2) (by rw [h4t]; decide)
            · exact absurd (h02 hb0 hb2) (by rw [h1t]; decide)
            · exact absurd (h01 hb0 hb1) (by rw [h0t]; decide)
            · exact absurd (h01 hb0 hb1) (by rw [h0t]; decide)
      rcases hcsz_cases with h1 | h2 | h3 | h4
      · dsimp only [t2p, c2p]; rw [h1]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · obtain ⟨T, hTeq⟩ := card_eq_one.mp (by omega : exS.card = 1)
        have hTm : T ∈ exS := hTeq ▸ mem_singleton_self T
        obtain ⟨_, _, _, _, _, hpop3, hy3, _, _⟩ := hT_mask3 T hTm
        have ha := hpop_le_alpha T hTm
        have hy_ge : 3 - alpha012 ≤ (T.1 ∩ Y).card := by omega
        dsimp only [t2p, c2p, yEx, c2Ex]; rw [h2, hTeq, sum_singleton, sum_singleton]
        exact ⟨hy_ge, by rw [hc2_eq]; exact hcho_mono _ _ hy_ge⟩
      · obtain ⟨T1, T2, hne, hTeq⟩ := card_eq_two.mp (by omega : exS.card = 2)
        have h1m : T1 ∈ exS := hTeq ▸ by simp
        have h2m : T2 ∈ exS := hTeq ▸ by simp
        obtain ⟨_, _, _, _, _, hp1, hy1, _, _⟩ := hT_mask3 T1 h1m
        obtain ⟨_, _, _, _, _, hp2, hy2, _, _⟩ := hT_mask3 T2 h2m
        have ha1 := hpop_le_alpha T1 h1m; have ha2 := hpop_le_alpha T2 h2m
        have hW3 : (T1.1 ∩ W).card + (T2.1 ∩ W).card ≤ 3 := by
          have hd : Disjoint (T1.1 ∩ W) (T2.1 ∩ W) := disjoint_left.mpr fun v h1 h2 =>
            hc T1 T2 hne ⟨v, mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩⟩
              ((mem_filter.mp (mem_erase.mp h1m).2).2.trans (mem_filter.mp (mem_erase.mp h2m).2).2.symm)
          rw [← card_union_of_disjoint hd]
          have hsub : (T1.1 ∩ W) ∪ (T2.1 ∩ W) ⊆ {ws 0, ws 1, ws 2} := fun v hv => by
            have hT : v ∈ T1.1 ∨ v ∈ T2.1 := (mem_union.mp hv).elim (fun h => Or.inl (mem_inter.mp h).1) (fun h => Or.inr (mem_inter.mp h).1)
            have hvW : v ∈ W := (mem_union.mp hv).elim (fun h => (mem_inter.mp h).2) (fun h => (mem_inter.mp h).2)
            rw [hWeq] at hvW
            rcases (show v = ws 0 ∨ v = ws 1 ∨ v = ws 2 ∨ v = ws 3 ∨ v = ws 4 by simpa using hvW) with rfl | rfl | rfl | rfl | rfl
            · simp
            · simp
            · simp
            · exact (hT.elim (hT_no34 T1 h1m).1 (hT_no34 T2 h2m).1).elim
            · exact (hT.elim (hT_no34 T1 h1m).2 (hT_no34 T2 h2m).2).elim
          exact (card_le_card hsub).trans card_le_three
        have hy_ge : maxN (2 * (3 - alpha012)) (6 - minN (2 * alpha012) 3) ≤ (T1.1 ∩ Y).card + (T2.1 ∩ Y).card := by
          rw [maxN_eq, minN_eq]; omega
        dsimp only [t2p, c2p, yEx, c2Ex]; rw [h3, hTeq, sum_pair hne, sum_pair hne]
        refine ⟨hy_ge, ?_⟩
        rw [← hc2_eq, ← hc2_eq]; exact (minC2_2_mono hy_ge).trans (minC2_2_le _ _)
      · obtain ⟨hy6, hc3, _⟩ := hcsz4_bd h4
        dsimp only [t2p, c2p]; rw [h4]; exact ⟨hy6, hc3⟩
    ·
      intro wm hwm
      rcases hcsz_cases with h1 | h2 | h3 | h4
      · rw [h1]; unfold computeEB3; exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      · obtain ⟨T, hTeq⟩ := card_eq_one.mp (by omega : exS.card = 1)
        have hTm : T ∈ exS := hTeq ▸ mem_singleton_self T
        obtain ⟨ht8, h01, h02, h12, hmf3, _, hy3, hs83, ht3⟩ := hT_mask3 T hTm
        set tot := b2n (decide (ws 0 ∈ T.1)) + b2n (decide (ws 1 ∈ T.1)) * 2 + b2n (decide (ws 2 ∈ T.1)) * 4
        have hsub : sub3 tot wm = true := by
          unfold sub3; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
          have hk : ∀ k : Fin 3, bit tot k.1 = false ∨ bit wm k.1 = true := fun k => by
            cases hb : bit tot k.1; left; rfl; right; exact hwm T hTm k (of_decide_eq_true ((ht3 k).symm.trans hb))
          exact ⟨⟨hk 0, hk 1⟩, hk 2⟩
        have hr := computeEB3_sound_2 ht8 hsub h01 h02 h12 hmf3
        rw [h2]; dsimp only [yEx, c2Ex, s8Ex]; rw [hTeq, sum_singleton, sum_singleton, sum_singleton]
        exact ⟨hr.1.trans hy3, hr.2.1.trans (by rw [hc2_eq]; exact hcho_mono _ _ hy3), hr.2.2.trans (by rw [hc2_eq]; exact hcho_mono _ _ hs83)⟩
      · obtain ⟨T1, T2, hne, hTeq⟩ := card_eq_two.mp (by omega : exS.card = 2)
        have h1m : T1 ∈ exS := hTeq ▸ by simp
        have h2m : T2 ∈ exS := hTeq ▸ by simp
        obtain ⟨ht1, h01_1, h02_1, h12_1, hmf1, _, hy1, hs81, ht3_1⟩ := hT_mask3 T1 h1m
        obtain ⟨ht2, h01_2, h02_2, h12_2, hmf2, _, hy2, hs82, ht3_2⟩ := hT_mask3 T2 h2m
        set t1 := b2n (decide (ws 0 ∈ T1.1)) + b2n (decide (ws 1 ∈ T1.1)) * 2 + b2n (decide (ws 2 ∈ T1.1)) * 4
        set t2 := b2n (decide (ws 0 ∈ T2.1)) + b2n (decide (ws 1 ∈ T2.1)) * 2 + b2n (decide (ws 2 ∈ T2.1)) * 4
        have hs1 : sub3 t1 wm = true := by
          unfold sub3; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
          have hk : ∀ k : Fin 3, bit t1 k.1 = false ∨ bit wm k.1 = true := fun k => by
            cases hb : bit t1 k.1; left; rfl; right; exact hwm T1 h1m k (of_decide_eq_true ((ht3_1 k).symm.trans hb))
          exact ⟨⟨hk 0, hk 1⟩, hk 2⟩
        have hs2 : sub3 t2 wm = true := by
          unfold sub3; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
          have hk : ∀ k : Fin 3, bit t2 k.1 = false ∨ bit wm k.1 = true := fun k => by
            cases hb : bit t2 k.1; left; rfl; right; exact hwm T2 h2m k (of_decide_eq_true ((ht3_2 k).symm.trans hb))
          exact ⟨⟨hk 0, hk 1⟩, hk 2⟩
        have hd12 : and3 t1 t2 = 0 := by
          unfold and3
          have hk : ∀ k : Fin 3, (bit t1 k.1 && bit t2 k.1) = false := fun k => by
            cases hb1 : bit t1 k.1; rfl; cases hb2 : bit t2 k.1; rfl
            exfalso; exact hc T1 T2 hne ⟨ws ⟨k.1, by omega⟩, mem_inter.mpr ⟨of_decide_eq_true ((ht3_1 k).symm.trans hb1), of_decide_eq_true ((ht3_2 k).symm.trans hb2)⟩⟩
              ((mem_filter.mp (mem_erase.mp h1m).2).2.trans (mem_filter.mp (mem_erase.mp h2m).2).2.symm)
          rw [show (bit t1 0 && bit t2 0) = false from hk 0, show (bit t1 1 && bit t2 1) = false from hk 1, show (bit t1 2 && bit t2 2) = false from hk 2]; rfl
        have hr := computeEB3_sound_3 ht1 ht2 hd12 hs1 hs2 h01_1 h02_1 h12_1 h01_2 h02_2 h12_2 hmf1 hmf2
        rw [h3]; dsimp only [yEx, c2Ex, s8Ex]; rw [hTeq, sum_pair hne, sum_pair hne, sum_pair hne]
        exact ⟨hr.1.trans (Nat.add_le_add hy1 hy2),
          hr.2.1.trans (Nat.add_le_add (by rw [hc2_eq]; exact hcho_mono _ _ hy1) (by rw [hc2_eq]; exact hcho_mono _ _ hy2)),
          hr.2.2.trans (Nat.add_le_add (by rw [hc2_eq]; exact hcho_mono _ _ hs81) (by rw [hc2_eq]; exact hcho_mono _ _ hs82))⟩
      · rw [h4]; unfold computeEB3; exact hcsz4_bd h4
    ·
      intro wm fM hcsz2 hwm hfM
      have hfw : sub3 fM wm = true := by
        unfold sub3; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
        have hk : ∀ k : Fin 3, bit fM k.1 = false ∨ bit wm k.1 = true := fun k => by
          cases hb : bit fM k.1; left; rfl; right; obtain ⟨T, hT, hwkT⟩ := hfM k hb; exact hwm T hT k hwkT
        exact ⟨⟨hk 0, hk 1⟩, hk 2⟩
      rcases hcsz_cases with h1 | h2 | h3 | h4
      · omega
      · obtain ⟨T, hTeq⟩ := card_eq_one.mp (by omega : exS.card = 1)
        have hTm : T ∈ exS := hTeq ▸ mem_singleton_self T
        obtain ⟨ht8, h01, h02, h12, hmf3, _, hy3, hs83, ht3⟩ := hT_mask3 T hTm
        set tot := b2n (decide (ws 0 ∈ T.1)) + b2n (decide (ws 1 ∈ T.1)) * 2 + b2n (decide (ws 2 ∈ T.1)) * 4
        have hsub : sub3 tot wm = true := by
          unfold sub3; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
          have hk : ∀ k : Fin 3, bit tot k.1 = false ∨ bit wm k.1 = true := fun k => by
            cases hb : bit tot k.1; left; rfl; right; exact hwm T hTm k (of_decide_eq_true ((ht3 k).symm.trans hb))
          exact ⟨⟨hk 0, hk 1⟩, hk 2⟩
        have hft : sub3 fM tot = true := by
          unfold sub3; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
          have hk : ∀ k : Fin 3, bit fM k.1 = false ∨ bit tot k.1 = true := fun k => by
            cases hb : bit fM k.1; left; rfl; right
            obtain ⟨T', hT', hwkT'⟩ := hfM k hb
            have hTT' : T' = T := mem_singleton.mp (hTeq ▸ hT')
            exact (ht3 k).trans (decide_eq_true (hTT' ▸ hwkT'))
          exact ⟨⟨hk 0, hk 1⟩, hk 2⟩
        have hr := computeEB3F_sound_2 ht8 hft hsub h01 h02 h12 hmf3
        rw [h2]; dsimp only [yEx, c2Ex, s8Ex]; rw [hTeq, sum_singleton, sum_singleton, sum_singleton]
        exact ⟨hr.1, hr.2.1.trans hy3, hr.2.2.1.trans (by rw [hc2_eq]; exact hcho_mono _ _ hy3), hr.2.2.2.trans (by rw [hc2_eq]; exact hcho_mono _ _ hs83)⟩
      · obtain ⟨T1, T2, hne, hTeq⟩ := card_eq_two.mp (by omega : exS.card = 2)
        have h1m : T1 ∈ exS := hTeq ▸ by simp
        have h2m : T2 ∈ exS := hTeq ▸ by simp
        obtain ⟨ht1, h01_1, h02_1, h12_1, hmf1, _, hy1, hs81, ht3_1⟩ := hT_mask3 T1 h1m
        obtain ⟨ht2, h01_2, h02_2, h12_2, hmf2, _, hy2, hs82, ht3_2⟩ := hT_mask3 T2 h2m
        set t1 := b2n (decide (ws 0 ∈ T1.1)) + b2n (decide (ws 1 ∈ T1.1)) * 2 + b2n (decide (ws 2 ∈ T1.1)) * 4
        set t2 := b2n (decide (ws 0 ∈ T2.1)) + b2n (decide (ws 1 ∈ T2.1)) * 2 + b2n (decide (ws 2 ∈ T2.1)) * 4
        have hs1 : sub3 t1 wm = true := by
          unfold sub3; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
          have hk : ∀ k : Fin 3, bit t1 k.1 = false ∨ bit wm k.1 = true := fun k => by
            cases hb : bit t1 k.1; left; rfl; right; exact hwm T1 h1m k (of_decide_eq_true ((ht3_1 k).symm.trans hb))
          exact ⟨⟨hk 0, hk 1⟩, hk 2⟩
        have hs2 : sub3 t2 wm = true := by
          unfold sub3; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
          have hk : ∀ k : Fin 3, bit t2 k.1 = false ∨ bit wm k.1 = true := fun k => by
            cases hb : bit t2 k.1; left; rfl; right; exact hwm T2 h2m k (of_decide_eq_true ((ht3_2 k).symm.trans hb))
          exact ⟨⟨hk 0, hk 1⟩, hk 2⟩
        have hd12 : and3 t1 t2 = 0 := by
          unfold and3
          have hk : ∀ k : Fin 3, (bit t1 k.1 && bit t2 k.1) = false := fun k => by
            cases hb1 : bit t1 k.1; rfl; cases hb2 : bit t2 k.1; rfl
            exfalso; exact hc T1 T2 hne ⟨ws ⟨k.1, by omega⟩, mem_inter.mpr ⟨of_decide_eq_true ((ht3_1 k).symm.trans hb1), of_decide_eq_true ((ht3_2 k).symm.trans hb2)⟩⟩
              ((mem_filter.mp (mem_erase.mp h1m).2).2.trans (mem_filter.mp (mem_erase.mp h2m).2).2.symm)
          rw [show (bit t1 0 && bit t2 0) = false from hk 0, show (bit t1 1 && bit t2 1) = false from hk 1, show (bit t1 2 && bit t2 2) = false from hk 2]; rfl
        have hr := computeEB3_sound_3 ht1 ht2 hd12 hs1 hs2 h01_1 h02_1 h12_1 h01_2 h02_2 h12_2 hmf1 hmf2
        rw [h3]; unfold computeEB3F; rw [if_neg (by decide), if_neg (by simp [hfw]), if_neg (by decide)]
        dsimp only [yEx, c2Ex, s8Ex]; rw [hTeq, sum_pair hne, sum_pair hne, sum_pair hne]
        exact ⟨rfl, hr.1.trans (Nat.add_le_add hy1 hy2),
          hr.2.1.trans (Nat.add_le_add (by rw [hc2_eq]; exact hcho_mono _ _ hy1) (by rw [hc2_eq]; exact hcho_mono _ _ hy2)),
          hr.2.2.trans (Nat.add_le_add (by rw [hc2_eq]; exact hcho_mono _ _ hs81) (by rw [hc2_eq]; exact hcho_mono _ _ hs82))⟩
      · rw [h4]; unfold computeEB3F; rw [if_pos (by decide)]; exact ⟨rfl, hcsz4_bd h4⟩
private lemma sa0_csz_le3_of_no_x {M : S} {c : Paint M 7} (hc : Proper c)
    {x : V} {col : I} (hno : ∀ T ∈ cblk c col, x ∉ T.1) : csz c col ≤ 3 := by
  have hdisj : ((cblk c col) : Set ↑(Triples M)).PairwiseDisjoint (fun T => T.1) := fun T1 h1 T2 h2 hne => by
    change Disjoint _ _; rw [disjoint_left]; intro v hv1 hv2
    exact hc T1 T2 hne ⟨v, mem_inter.mpr ⟨hv1, hv2⟩⟩ ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
  have hsub : (cblk c col).biUnion (fun T => T.1) ⊆ (univ : B).erase x :=
    biUnion_subset.mpr fun T hT v hv => mem_erase.mpr ⟨fun he => hno T hT (he ▸ hv), mem_univ v⟩
  have hsum : 3 * csz c col ≤ ((cblk c col).biUnion (fun T => T.1)).card := by
    rw [card_biUnion hdisj]
    calc 3 * csz c col = ∑ _T ∈ cblk c col, 3 := by unfold csz; rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ T ∈ cblk c col, T.1.card := sum_le_sum fun T _ => (mem_filter.mp T.2).2
  have her : ((univ : B).erase x).card = 11 := by rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
  have hle := hsum.trans ((card_le_card hsub).trans_eq her)
  omega
private lemma sa0_csz_le4 {M : S} {c : Paint M 7} (hc : Proper c) (col : I) : csz c col ≤ 4 := by
  have hdisj : ((cblk c col) : Set ↑(Triples M)).PairwiseDisjoint (fun T => T.1) := fun T1 h1 T2 h2 hne => by
    change Disjoint _ _; rw [disjoint_left]; intro v hv1 hv2
    exact hc T1 T2 hne ⟨v, mem_inter.mpr ⟨hv1, hv2⟩⟩ ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
  have hsum : 3 * csz c col ≤ ((cblk c col).biUnion (fun T => T.1)).card := by
    rw [card_biUnion hdisj]
    calc 3 * csz c col = ∑ _T ∈ cblk c col, 3 := by unfold csz; rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ T ∈ cblk c col, T.1.card := sum_le_sum fun T _ => (mem_filter.mp T.2).2
  have hle := hsum.trans ((card_le_card (subset_univ _)).trans_eq (by rw [card_univ, Fintype.card_fin]))
  omega
private lemma sa0_csz4_cover {M : S} {c : Paint M 7} (hc : Proper c)
    {col : I} (h4 : csz c col = 4) (v : V) : col ∈ tc c v := by
  have hdisj : ((cblk c col) : Set ↑(Triples M)).PairwiseDisjoint (fun T => T.1) := fun T1 h1 T2 h2 hne => by
    change Disjoint _ _; rw [disjoint_left]; intro u hu1 hu2
    exact hc T1 T2 hne ⟨u, mem_inter.mpr ⟨hu1, hu2⟩⟩ ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
  have hcard : ((cblk c col).biUnion (fun T => T.1)).card = 12 := by
    apply le_antisymm
    · exact (card_le_card (subset_univ _)).trans_eq (by rw [card_univ, Fintype.card_fin])
    · rw [card_biUnion hdisj]
      have hcsz4 : (cblk c col).card = 4 := h4
      calc 12 = ∑ _T ∈ cblk c col, 3 := by rw [sum_const, smul_eq_mul, hcsz4]
        _ ≤ ∑ T ∈ cblk c col, T.1.card := sum_le_sum fun T _ => (mem_filter.mp T.2).2
  have hun : (cblk c col).biUnion (fun T => T.1) = univ :=
    eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
  obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp (hun.symm ▸ mem_univ v)
  exact mem_tc.mpr ⟨T, hvT, (mem_filter.mp hT).2⟩
private lemma sa0_sum_pd_126 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    (∑ v : V, pd M v) + 6 * (Triples M).card ≤ 126 := by
  have h132 := E19H4Absorb7Pd9H1.sum_pd_add_6m_6q_le_132 hL hM
  obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL
  have hq1 : 1 ≤ (L.filter fun b => b.card = 4).card := card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4⟩⟩
  have hsub : Triples M ⊆ large L := filter_subset_filter _ (QuadCore.subset hM)
  have hle := card_le_card hsub
  omega
private lemma sa0_triples_split {M : S} {c : Paint M 7} {A : Assign} {x : V} {ws : Fin 5 → V}
    {is : Fin 4 → I} (his_inj : Function.Injective is) {p0 : Entry} (hp0_eq : p0 = ({x, ws 0}, is 0))
    (hux : used c A x = {is 0, is 1, is 2, is 3}) :
    let F4 := a1a0_F4 M c A x p0
    let RF4 := (Triples M).attach.filter fun T => c T ∈ F4
    RF4.card = ∑ f ∈ F4, csz c f ∧
    (Triples M).card = RF4.card + csz c (is 1) + csz c (is 2) + csz c (is 3) := by
  intro F4 RF4
  have hFU := sa0_F4_eq_insert his_inj hp0_eq hux
  have hrf4 : RF4.card = ∑ f ∈ F4, csz c f := by
    have hb : RF4 = F4.biUnion (cblk c) := by
      ext T; simp only [RF4, cblk, mem_filter, mem_attach, true_and, mem_biUnion]
      exact ⟨fun h => ⟨c T, h, rfl⟩, fun ⟨f, hf, hcf⟩ => hcf ▸ hf⟩
    rw [hb, card_biUnion (fun f1 _ f2 _ hne => disjoint_left.mpr fun T h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
    rfl
  refine ⟨hrf4, ?_⟩
  have htot : (Triples M).card = ∑ col : I, csz c col := by
    have hb : (Triples M).attach = univ.biUnion (cblk c) := by
      ext T; simp only [cblk, mem_attach, mem_biUnion, mem_univ, mem_filter, true_and, true_iff]
      exact ⟨c T, rfl⟩
    rw [← card_attach, hb, card_biUnion (fun f1 _ f2 _ hne => disjoint_left.mpr fun T h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
    rfl
  rw [htot, ← hFU.2.1, sum_union hFU.1,
      sum_insert (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
      sum_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
  change RF4.card = ∑ f ∈ E19H4Absorb7Pd9H3_H2.a1a0_F4 M c A x p0, csz c f at hrf4; omega
private lemma sa0_badE_bits {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {B1 B2 : ↑(Triples M)} {m1 m2 ew : Nat}
    (hm1_bit : ∀ k : Fin 5, bit m1 k.1 = decide (ws k ∈ B1.1))
    (hm2_bit : ∀ k : Fin 5, bit m2 k.1 = decide (ws k ∈ B2.1))
    (hew_bit : ∀ a b : Fin 5, a ≠ b → bit ew (edgeIdx a.1 b.1) = decide (({ws a, ws b} : B) ∈ remaining M A))
    (hm1_lt : m1 < 32) (hm2_lt : m2 < 32) :
    let forbE := or10 (maskToForb m1) (maskToForb m2)
    let badE := or10 ew forbE
    (∀ a b : Fin 5, a ≠ b →
      bit forbE (edgeIdx a.1 b.1) = ((decide (ws a ∈ B1.1) && decide (ws b ∈ B1.1)) || (decide (ws a ∈ B2.1) && decide (ws b ∈ B2.1)))) ∧
    (∀ a b : Fin 5, a ≠ b →
      bit badE (edgeIdx a.1 b.1) = (decide (({ws a, ws b} : B) ∈ remaining M A) ||
        (decide (ws a ∈ B1.1) && decide (ws b ∈ B1.1)) || (decide (ws a ∈ B2.1) && decide (ws b ∈ B2.1)))) ∧
    (∀ a b : Fin 5, a ≠ b → (∃ q ∈ A, q.1 = {ws a, ws b}) → bit badE (edgeIdx a.1 b.1) = false) ∧
    (∀ (T : ↑(Triples M)), T ≠ B1 → T ≠ B2 → ∀ a b : Fin 5, a ≠ b → ws a ∈ T.1 → ws b ∈ T.1 → bit badE (edgeIdx a.1 b.1) = false) := by
  intro forbE badE
  have hm2f : ∀ m < 32, ∀ a b : Fin 5, a ≠ b → bit (maskToForb m) (edgeIdx a.1 b.1) = (bit m a.1 && bit m b.1) := by
    intro m hm a b hab
    have hchk : ∀ (t : Fin 32) (x y : Fin 5), x ≠ y → bit (maskToForb t.1) (edgeIdx x.1 y.1) = (bit t.1 x.1 && bit t.1 y.1) := by decide
    exact hchk ⟨m, hm⟩ a b hab
  have hor10_bit : ∀ x y : Nat, ∀ a b : Fin 5, a ≠ b → bit (or10 x y) (edgeIdx a.1 b.1) = (bit x (edgeIdx a.1 b.1) || bit y (edgeIdx a.1 b.1)) := by
    intro x y a b hab
    unfold or10
    have h10 := sa0_bit_mk10 (bit x 0 || bit y 0) (bit x 1 || bit y 1) (bit x 2 || bit y 2) (bit x 3 || bit y 3) (bit x 4 || bit y 4)
      (bit x 5 || bit y 5) (bit x 6 || bit y 6) (bit x 7 || bit y 7) (bit x 8 || bit y 8) (bit x 9 || bit y 9)
    fin_cases a <;> fin_cases b
    all_goals first | exact (hab rfl).elim | exact h10.2.1 | exact h10.2.2.1 | exact h10.2.2.2.1 | exact h10.2.2.2.2.1 | exact h10.2.2.2.2.2.1 | exact h10.2.2.2.2.2.2.1 | exact h10.2.2.2.2.2.2.2.1 | exact h10.2.2.2.2.2.2.2.2.1 | exact h10.2.2.2.2.2.2.2.2.2.1 | exact h10.2.2.2.2.2.2.2.2.2.2
  have hforb : ∀ a b : Fin 5, a ≠ b →
      bit forbE (edgeIdx a.1 b.1) = ((decide (ws a ∈ B1.1) && decide (ws b ∈ B1.1)) || (decide (ws a ∈ B2.1) && decide (ws b ∈ B2.1))) := fun a b hab => by
    dsimp only [forbE]; rw [hor10_bit _ _ a b hab, hm2f m1 hm1_lt a b hab, hm2f m2 hm2_lt a b hab, hm1_bit a, hm1_bit b, hm2_bit a, hm2_bit b]
  have hbad : ∀ a b : Fin 5, a ≠ b →
      bit badE (edgeIdx a.1 b.1) = (decide (({ws a, ws b} : B) ∈ remaining M A) ||
        (decide (ws a ∈ B1.1) && decide (ws b ∈ B1.1)) || (decide (ws a ∈ B2.1) && decide (ws b ∈ B2.1))) := fun a b hab => by
    dsimp only [badE]; rw [hor10_bit _ _ a b hab, hew_bit a b hab, hforb a b hab, Bool.or_assoc]
  refine ⟨hforb, hbad, ?_, ?_⟩
  · intro a b hab ⟨q, hqA, hq1⟩
    rw [hbad a b hab]
    have hnr : ({ws a, ws b} : B) ∉ remaining M A := fun hr => (mem_sdiff.mp hr).2 (mem_image.mpr ⟨q, hqA, hq1⟩)
    have hP : ({ws a, ws b} : B) ∈ Pairs M := hq1 ▸ (hA.1 q hqA).1
    have hnb1 : ¬ (ws a ∈ B1.1 ∧ ws b ∈ B1.1) := fun ⟨ha, hb⟩ => E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := B1) (hws_inj.ne hab) ha hb hP
    have hnb2 : ¬ (ws a ∈ B2.1 ∧ ws b ∈ B2.1) := fun ⟨ha, hb⟩ => E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := B2) (hws_inj.ne hab) ha hb hP
    simp only [decide_eq_false hnr, Bool.false_or, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨not_and_or.mp hnb1, not_and_or.mp hnb2⟩
  · intro T hTB1 hTB2 a b hab ha hb
    rw [hbad a b hab]
    have hnr : ({ws a, ws b} : B) ∉ remaining M A := fun hr => E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := T) (hws_inj.ne hab) ha hb (mem_sdiff.mp hr).1
    have hnb1 : ¬ (ws a ∈ B1.1 ∧ ws b ∈ B1.1) := fun ⟨ha1, hb1⟩ => by
      have hlin := QuadFrame.linear hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1) B1.1 (QuadCore.subset hM (mem_filter.mp B1.2).1) (fun h => hTB1 (Subtype.ext h))
      have h2 : ({ws a, ws b} : B) ⊆ T.1 ∩ B1.1 := fun v hv => by
        rcases (show v = ws a ∨ v = ws b by simpa using hv) with rfl | rfl; exact mem_inter.mpr ⟨ha, ha1⟩; exact mem_inter.mpr ⟨hb, hb1⟩
      have hc := card_le_card h2; rw [card_pair (hws_inj.ne hab)] at hc; omega
    have hnb2 : ¬ (ws a ∈ B2.1 ∧ ws b ∈ B2.1) := fun ⟨ha2, hb2⟩ => by
      have hlin := QuadFrame.linear hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1) B2.1 (QuadCore.subset hM (mem_filter.mp B2.2).1) (fun h => hTB2 (Subtype.ext h))
      have h2 : ({ws a, ws b} : B) ⊆ T.1 ∩ B2.1 := fun v hv => by
        rcases (show v = ws a ∨ v = ws b by simpa using hv) with rfl | rfl; exact mem_inter.mpr ⟨ha, ha2⟩; exact mem_inter.mpr ⟨hb, hb2⟩
      have hc := card_le_card h2; rw [card_pair (hws_inj.ne hab)] at hc; omega
    simp only [decide_eq_false hnr, Bool.false_or, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨not_and_or.mp hnb1, not_and_or.mp hnb2⟩
set_option maxHeartbeats 1600000 in
private lemma subA0_checkULeaf_true (hDp : DpA0E0Ok) {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6) {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c') (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {is : Fin 4 → I} (his_inj : Function.Injective is)
    {Y W : B} (hYeq : Y = nb (remaining M A) x) (hYcard : Y.card = 6)
    (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4})
    (hdisj_YW : Disjoint Y W) (hxY : x ∉ Y) (hxW : x ∉ W) (hun_V : insert x Y ∪ W = univ)
    {p0 : Entry} (hp0_eq : p0 = ({x, ws 0}, is 0))
    (hux : used c A x = {is 0, is 1, is 2, is 3})
    {f0 : I} (hf0x : f0 ∉ used c A x) (hf0w0 : f0 ∉ used c A (ws 0))
    (hF0_12 : ∀ f : I, f ∉ used c A x → f ∈ used c A (ws 1) ∧ f ∈ used c A (ws 2))
    (hA0 : (({x, ws 0} : B), is 0) ∈ A) (hA1 : (({x, ws 1} : B), is 1) ∈ A) (hA2 : (({x, ws 2} : B), is 2) ∈ A)
    {B1 B2 T0 : ↑(Triples M)} (hT0 : T0.1 = {x, ws 3, ws 4}) (hT0c : c T0 = is 3)
    (hB1c : c B1 = is 1) (hB2c : c B2 = is 2)
    (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 1) (hpdx : pd M x = 9)
    (hT0_only_x : ∀ T : ↑(Triples M), x ∈ T.1 → T = T0)
    (hF4_sub_Y : ∀ y ∈ Y, a1a0_F4 M c A x p0 ⊆ used c A y)
    (hnoAY : ∀ q ∈ A, q.2 ∈ a1a0_F4 M c A x p0 → ¬ q.1 ⊆ Y)
    (hno_xY : ∀ y ∈ Y, ∀ q ∈ A, ¬ (x ∈ q.1 ∧ y ∈ q.1))
    (hcsz3_34 : csz c (is 3) = 1 → 3 ≤ td M (ws 3) ∧ 3 ≤ td M (ws 4) ∧ pd M (ws 3) + pd M (ws 4) ≤ 6 ∧
      ∀ f ∈ a1a0_F4 M c A x p0, csz c f ≤ 2)
    {m1 m2 ew forbE badE b0 b1 csz2 maxExPd : Nat}
    (hm1_lt : m1 < 32) (hm2_lt : m2 < 32)
    (hm1_bit : ∀ k : Fin 5, bit m1 k.1 = decide (ws k ∈ B1.1))
    (hm2_bit : ∀ k : Fin 5, bit m2 k.1 = decide (ws k ∈ B2.1))
    (hm1_pop : pop5 m1 = (B1.1 ∩ W).card) (hm2_pop : pop5 m2 = (B2.1 ∩ W).card)
    (hew_bit : ∀ a b : Fin 5, a ≠ b → bit ew (edgeIdx a.1 b.1) = decide (({ws a, ws b} : B) ∈ remaining M A))
    (hforbE : forbE = or10 (maskToForb m1) (maskToForb m2))
    (hbadE : badE = or10 ew forbE)
    (hb0_01 : b0 = 0 ∨ b0 = 1) (hb1_01 : b1 = 0 ∨ b1 = 1)
    (hb0_iff : b0 = 1 ↔ 2 ≤ csz c (is 1)) (hb1_iff : b1 = 1 ↔ 2 ≤ csz c (is 2))
    (hcsz2_def : csz2 = b0 + b1 * 2 + (if Nat.ble 2 (csz c (is 3)) then 4 else 0))
    {o0 o1 o2 o3 o4 : EOpt}
    (ho_p : ∀ k : Fin 5, (EOpt.p (p5 o0 o1 o2 o3 o4 k)) =
      (A.filter fun q => q.2 ∈ a1a0_F4 M c A x p0 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card)
    (ho_r : ∀ k : Fin 5, (EOpt.r (p5 o0 o1 o2 o3 o4 k)) ≤ rdeg M A (ws k))
    (ho_nw : ∀ k : Fin 5, (EOpt.nw (p5 o0 o1 o2 o3 o4 k)) ≤ (nb (remaining M A) (ws k) ∩ Y).card)
    (ho_ma : ∀ k : Fin 5, ac A (ws k) ≤ (EOpt.ma (p5 o0 o1 o2 o3 o4 k)))
    (ho_mf : ∀ k : Fin 5, (EOpt.mf (p5 o0 o1 o2 o3 o4 k)) ≤ (used c A (ws k) ∩ a1a0_F4 M c A x p0).card)
    (ho_freeY : ∀ k : Fin 5, (EOpt.freeY (p5 o0 o1 o2 o3 o4 k)) =
      6 - ((EOpt.nw (p5 o0 o1 o2 o3 o4 k)) +
           (EOpt.p (p5 o0 o1 o2 o3 o4 k)) + uYW m1 m2 k.1))
    (ho_pd_eq : ∀ k : Fin 5, (EOpt.pd (p5 o0 o1 o2 o3 o4 k)) =
      (EOpt.r (p5 o0 o1 o2 o3 o4 k)) +
      (EOpt.acM (p5 o0 o1 o2 o3 o4 k)) +
      (EOpt.nw (p5 o0 o1 o2 o3 o4 k)) +
      (EOpt.p (p5 o0 o1 o2 o3 o4 k)))
    (ho_ru_eq : ∀ k : Fin 5, (EOpt.ru (p5 o0 o1 o2 o3 o4 k)) =
      (EOpt.r (p5 o0 o1 o2 o3 o4 k)) +
      (pop3 (buW m1 m2 k.1) + (EOpt.mf (p5 o0 o1 o2 o3 o4 k))) +
      (EOpt.nw (p5 o0 o1 o2 o3 o4 k)))
    (ho_tdM : ∀ k : Fin 5, tdMinW m1 m2 (csz c (is 3)) k.1 ≤ td M (ws k))
    (ho_qd : ∀ k : Fin 5, qdW m1 m2 k.1 ≤ (M.filter fun b => b.card = 4 ∧ ws k ∈ b).card)
    {u0 u1 u2 u3 u4 : UOpt}
    (hu_u : ∀ k : Fin 5, (UOpt.u (p5 u0 u1 u2 u3 u4 k)) =
      b2n (decide (is 1 ∈ used c A (ws k))) + b2n (decide (is 2 ∈ used c A (ws k))) * 2 + b2n (decide (is 3 ∈ used c A (ws k))) * 4)
    (hu_na : ∀ k : Fin 5, (UOpt.na (p5 u0 u1 u2 u3 u4 k)) ≤ ac A (ws k))
    (hu_na_ge : ∀ k : Fin 5, (EOpt.acM (p5 o0 o1 o2 o3 o4 k)) ≤
      (UOpt.na (p5 u0 u1 u2 u3 u4 k)))
    (hu_dPd : ∀ k : Fin 5, (UOpt.dPd (p5 u0 u1 u2 u3 u4 k)) =
      (UOpt.na (p5 u0 u1 u2 u3 u4 k)) -
      (EOpt.acM (p5 o0 o1 o2 o3 o4 k)))
    (hu_dRu : ∀ k : Fin 5, (UOpt.dRu (p5 u0 u1 u2 u3 u4 k)) =
      pop3 (UOpt.u (p5 u0 u1 u2 u3 u4 k)) - pop3 (buW m1 m2 k.1))
    (hu_uh : ∀ k : Fin 5, (used c A (ws k)).card ≤ (UOpt.uh (p5 u0 u1 u2 u3 u4 k)))
    (hu_fIn : ∀ k : Fin 5, ∀ j : Fin 3,
      bit (UOpt.fIn (p5 u0 u1 u2 u3 u4 k)) j.1 = true →
      ∃ T ∈ cblk c (is ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩), T ≠ B1 ∧ T ≠ B2 ∧ T ≠ T0 ∧ ws k ∈ T.1)
    (hu_fu_ex : ∀ k : Fin 5, ∀ j : Fin 3,
      bit (diff3 (diff3 (UOpt.u (p5 u0 u1 u2 u3 u4 k)) (buW m1 m2 k.1)) csz2) j.1 = true →
      ∃ q ∈ A, q.2 = is ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ∧ ws k ∈ q.1 ∧ x ∉ q.1)
    (hu_sub : ∀ k : Fin 5, sub3 (buW m1 m2 k.1) (UOpt.u (p5 u0 u1 u2 u3 u4 k)) = true)
    (hpd_cap : ∀ a3 a4 : Nat,
      a3 ≤ ac A (ws 3) → a4 ≤ ac A (ws 4) → (UOpt.na u3) ≤ a3 → (UOpt.na u4) ≤ a4 →
      ((UOpt.dPd u0) + (UOpt.dPd u1) + (UOpt.dPd u2) + (UOpt.dPd u3) + (UOpt.dPd u4)) + (a3 - (UOpt.na u3)) + (a4 - (UOpt.na u4)) ≤ maxExPd)
    {rq0 rq1 rq2 : Nat}
    (hrq : ∀ j : Fin 3, (p3 rq0 rq1 rq2 j) ≤
      (Y.filter fun y => is ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ∈ used c A y).card) :
    let csz3 := csz c (is 3)
    let bu0 := buW m1 m2 0; let bu1 := buW m1 m2 1; let bu2 := buW m1 m2 2; let bu3 := buW m1 m2 3; let bu4 := buW m1 m2 4
    let td0_0 := td0W m1 m2 0; let td0_1 := td0W m1 m2 1; let td0_2 := td0W m1 m2 2; let td0_3 := td0W m1 m2 3; let td0_4 := td0W m1 m2 4
    let tdM0 := tdMinW m1 m2 csz3 0; let tdM1 := tdMinW m1 m2 csz3 1; let tdM2 := tdMinW m1 m2 csz3 2
    let tdM3 := tdMinW m1 m2 csz3 3; let tdM4 := tdMinW m1 m2 csz3 4
    let qd0 := qdW m1 m2 0; let qd1 := qdW m1 m2 1; let qd2 := qdW m1 m2 2; let qd3 := qdW m1 m2 3; let qd4 := qdW m1 m2 4
    let fd1 := freeDegW badE 1; let fd2 := freeDegW badE 2
    let t1m := 3 - pop5 m1; let t2m := 3 - pop5 m2
    let c2Base := c2 t1m + c2 t2m
    let maxCszF := if csz3 == 1 then 2 else 3
    let pdA := (EOpt.pd o0) + (EOpt.pd o1) + (EOpt.pd o2) + (EOpt.pd o3) + (EOpt.pd o4)
    let ruA := (EOpt.ru o0) + (EOpt.ru o1) + (EOpt.ru o2) + (EOpt.ru o3) + (EOpt.ru o4)
    let P := (EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4)
    let mpF := b2n (Nat.blt 0 (EOpt.p o0)) + b2n (Nat.blt 0 (EOpt.p o1)) + b2n (Nat.blt 0 (EOpt.p o2)) + b2n (Nat.blt 0 (EOpt.p o3)) + b2n (Nat.blt 0 (EOpt.p o4))
    let hb0 := 12 + P - ((EOpt.nw o0) + (EOpt.nw o1) + (EOpt.nw o2) + (EOpt.nw o3) + (EOpt.nw o4))
    let exPd := (UOpt.dPd u0) + (UOpt.dPd u1) + (UOpt.dPd u2) + (UOpt.dPd u3) + (UOpt.dPd u4)
    let exRu := (UOpt.dRu u0) + (UOpt.dRu u1) + (UOpt.dRu u2) + (UOpt.dRu u3) + (UOpt.dRu u4)
    checkULeafV7 m1 m2 csz3 ew badE bu0 bu1 bu2 bu3 bu4 td0_0 td0_1 td0_2 td0_3 td0_4
      tdM0 tdM1 tdM2 tdM3 tdM4 qd0 qd1 qd2 qd3 qd4 fd1 fd2 t1m t2m c2Base maxCszF
      o0 o1 o2 o3 o4 pdA ruA P mpF hb0 b0 b1 csz2 maxExPd u0 u1 u2 u3 u4 exPd exRu rq0 rq1 rq2 = true := by
  intro csz3 bu0 bu1 bu2 bu3 bu4 td0_0 td0_1 td0_2 td0_3 td0_4 tdM0 tdM1 tdM2 tdM3 tdM4
    qd0 qd1 qd2 qd3 qd4 fd1 fd2 t1m t2m c2Base maxCszF pdA ruA P mpF hb0 exPd exRu
  have hFU := sa0_F4_eq_insert his_inj hp0_eq hux
  let F4 := a1a0_F4 M c A x p0
  let U3 : Finset I := {is 1, is 2, is 3}
  let RF4 := (Triples M).attach.filter fun T => c T ∈ F4
  let RU3 := (Triples M).attach.filter fun T => c T ∈ U3
  let AYU := A.filter fun q => q.2 ∈ U3 ∧ q.1 ⊆ Y
  have hbadB := sa0_badE_bits hL hM hA hws_inj hm1_bit hm2_bit hew_bit hm1_lt hm2_lt
  dsimp only at hbadB; rw [← hforbE, ← hbadE] at hbadB
  have hcsz3_14 : csz3 = 1 ∨ csz3 = 2 ∨ csz3 = 3 ∨ csz3 = 4 := by
    have h1 := hpos (is 3); have h4 := sa0_csz_le4 hc (is 3); omega
  have hno_x_ne3 : ∀ col : I, col ≠ is 3 → ∀ T ∈ cblk c col, x ∉ T.1 := fun col hne T hT hxT =>
    hne ((mem_filter.mp hT).2.symm.trans ((congrArg c (hT0_only_x T hxT)).trans hT0c))
  have hc1_le3 : csz c (is 1) ≤ 3 := sa0_csz_le3_of_no_x hc (hno_x_ne3 (is 1) (his_inj.ne (by decide)))
  have hc2_le3 : csz c (is 2) ≤ 3 := sa0_csz_le3_of_no_x hc (hno_x_ne3 (is 2) (his_inj.ne (by decide)))
  have hF4_le3 : ∀ f ∈ F4, csz c f ≤ 3 := fun f hf =>
    sa0_csz_le3_of_no_x hc (hno_x_ne3 f (fun he => disjoint_left.mp hFU.1 hf (by rw [he]; simp)))
  have hF4_le_max : ∀ f ∈ F4, csz c f ≤ maxCszF := fun f hf => by
    dsimp only [maxCszF]; split_ifs with h1
    · exact (hcsz3_34 (beq_iff_eq.mp h1)).2.2.2 f hf
    · exact hF4_le3 f hf
  have hu_bit : ∀ k : Fin 5, ∀ j : Fin 3,
      bit (p5 (UOpt.u u0) (UOpt.u u1) (UOpt.u u2) (UOpt.u u3) (UOpt.u u4) k) j.1 =
      decide (is ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ∈ used c A (ws k)) := fun k j => by
    have hk := hu_u k
    have hb := sa0_bit_mk3 (decide (is 1 ∈ used c A (ws k))) (decide (is 2 ∈ used c A (ws k))) (decide (is 3 ∈ used c A (ws k)))
    have hku : (p5 (UOpt.u u0) (UOpt.u u1) (UOpt.u u2) (UOpt.u u3) (UOpt.u u4) k) =
        b2n (decide (is 1 ∈ used c A (ws k))) + b2n (decide (is 2 ∈ used c A (ws k))) * 2 + b2n (decide (is 3 ∈ used c A (ws k))) * 4 := by
      fin_cases k <;> exact hk
    rw [hku]; fin_cases j; exact hb.2.1; exact hb.2.2.1; exact hb.2.2.2
  have hu_pop : ∀ k : Fin 5,
      pop3 (p5 (UOpt.u u0) (UOpt.u u1) (UOpt.u u2) (UOpt.u u3) (UOpt.u u4) k) =
      (used c A (ws k) ∩ U3).card := fun k => by
    have hlt : (p5 (UOpt.u u0) (UOpt.u u1) (UOpt.u u2) (UOpt.u u3) (UOpt.u u4) k) < 8 := by
      have hk := hu_u k
      have hku : (p5 (UOpt.u u0) (UOpt.u u1) (UOpt.u u2) (UOpt.u u3) (UOpt.u u4) k) =
          b2n (decide (is 1 ∈ used c A (ws k))) + b2n (decide (is 2 ∈ used c A (ws k))) * 2 + b2n (decide (is 3 ∈ used c A (ws k))) * 4 := by
        fin_cases k <;> exact hk
      rw [hku]; exact (sa0_bit_mk3 _ _ _).1
    rw [pop3_eq _ hlt, show bit _ 0 = _ from hu_bit k 0, show bit _ 1 = _ from hu_bit k 1, show bit _ 2 = _ from hu_bit k 2]
    have h12 : is 1 ≠ is 2 := his_inj.ne (by decide); have h13 : is 1 ≠ is 3 := his_inj.ne (by decide); have h23 : is 2 ≠ is 3 := his_inj.ne (by decide)
    have heq : used c A (ws k) ∩ U3 = U3.filter (· ∈ used c A (ws k)) := by ext i; simp [and_comm]
    rw [heq, card_filter]; dsimp only [U3]
    rw [sum_insert (by simp [h12, h13]), sum_pair h23]
    by_cases h1 : is 1 ∈ used c A (ws k) <;> by_cases h2 : is 2 ∈ used c A (ws k) <;> by_cases h3 : is 3 ∈ used c A (ws k) <;> simp [h1, h2, h3, b2n]
  have hcsz2_bits : (bit csz2 0 = decide (2 ≤ csz c (is 1))) ∧ (bit csz2 1 = decide (2 ≤ csz c (is 2))) ∧ (bit csz2 2 = decide (2 ≤ csz3)) := by
    have hb0e : b0 = b2n (decide (2 ≤ csz c (is 1))) := by
      by_cases h : 2 ≤ csz c (is 1); simp [h, b2n, hb0_iff.mpr h]; simp [h, b2n]; rcases hb0_01 with h0 | h1; exact h0; exact (h (hb0_iff.mp h1)).elim
    have hb1e : b1 = b2n (decide (2 ≤ csz c (is 2))) := by
      by_cases h : 2 ≤ csz c (is 2); simp [h, b2n, hb1_iff.mpr h]; simp [h, b2n]; rcases hb1_01 with h0 | h1; exact h0; exact (h (hb1_iff.mp h1)).elim
    have hb2e : (if Nat.ble 2 csz3 then 4 else 0) = b2n (decide (2 ≤ csz3)) * 4 := by
      by_cases h : 2 ≤ csz3; simp [Nat.ble_eq, h, b2n]; simp [Nat.ble_eq, h, b2n]
    have hmk := sa0_bit_mk3 (decide (2 ≤ csz c (is 1))) (decide (2 ≤ csz c (is 2))) (decide (2 ≤ csz3))
    rw [hcsz2_def, hb0e, hb1e, hb2e]; exact ⟨hmk.2.1, hmk.2.2.1, hmk.2.2.2⟩
  have hcsz2_f : ∀ j : Fin 3, bit csz2 j.1 = false → csz c (is ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) = 1 := fun j hf => by
    have hp := hpos (is ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
    fin_cases j
    · rw [hcsz2_bits.1, decide_eq_false_iff_not] at hf; change 1 ≤ csz c (is 1) at hp; change csz c (is 1) = 1; omega
    · rw [hcsz2_bits.2.1, decide_eq_false_iff_not] at hf; change 1 ≤ csz c (is 2) at hp; change csz c (is 2) = 1; omega
    · rw [hcsz2_bits.2.2, decide_eq_false_iff_not] at hf; change 1 ≤ csz c (is 3) at hp; dsimp only [csz3] at hf; change csz c (is 3) = 1; omega
  let no0_1 := (UOpt.uh u1) == pop3 (UOpt.u u1) + 3; let no0_2 := (UOpt.uh u2) == pop3 (UOpt.u u2) + 3
  let mfEff3 := maxN (EOpt.mf o3) (b2n (bit ew 2) + b2n ((no0_1 && bit ew 5) || (no0_2 && bit ew 7)))
  let mfEff4 := maxN (EOpt.mf o4) (b2n (bit ew 3) + b2n ((no0_1 && bit ew 6) || (no0_2 && bit ew 8)))
  let ac3_3 := if Nat.blt (EOpt.mf o3) mfEff3 then maxN (UOpt.na u3) (2 * (pop3 (UOpt.u u3) + mfEff3) + (EOpt.r o3) + qd3 - 11) else (UOpt.na u3)
  let ac3_4 := if Nat.blt (EOpt.mf o4) mfEff4 then maxN (UOpt.na u4) (2 * (pop3 (UOpt.u u4) + mfEff4) + (EOpt.r o4) + qd4 - 11) else (UOpt.na u4)
  have hmf3_le : mfEff3 ≤ (used c A (ws 3) ∩ F4).card := by
    dsimp only [mfEff3]; rw [maxN_eq]; apply max_le (ho_mf 3)
    exact subA0_mfEff_34 hA hmin his_inj hp0_eq hux hf0x hf0w0 hF0_12 hew_bit (hu_pop 1) (hu_pop 2) (hu_uh 1) (hu_uh 2) 3 (Or.inl rfl)
  have hmf4_le : mfEff4 ≤ (used c A (ws 4) ∩ F4).card := by
    dsimp only [mfEff4]; rw [maxN_eq]; apply max_le (ho_mf 4)
    exact subA0_mfEff_34 hA hmin his_inj hp0_eq hux hf0x hf0w0 hF0_12 hew_bit (hu_pop 1) (hu_pop 2) (hu_uh 1) (hu_uh 2) 4 (Or.inr rfl)
  have hused_split : ∀ k : Fin 5, (used c A (ws k)).card = (used c A (ws k) ∩ U3).card + (used c A (ws k) ∩ F4).card := fun k => by
    have hd : Disjoint (used c A (ws k) ∩ U3) (used c A (ws k) ∩ F4) :=
      disjoint_left.mpr fun col h1 h2 => disjoint_left.mp hFU.1 (mem_inter.mp h2).2 (mem_inter.mp h1).2
    rw [← card_union_of_disjoint hd]
    congr 1; ext col; simp only [mem_union, mem_inter]
    constructor
    · intro h; rcases mem_union.mp (hFU.2.1.symm ▸ mem_univ col) with hF | hU; exact Or.inr ⟨h, hF⟩; exact Or.inl ⟨h, hU⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hu3_mf : pop3 (UOpt.u u3) + mfEff3 ≤ (used c A (ws 3)).card := by have h3 : pop3 (UOpt.u u3) = (used c A (ws 3) ∩ U3).card := hu_pop 3; rw [hused_split 3, ← h3]; omega
  have hu4_mf : pop3 (UOpt.u u4) + mfEff4 ≤ (used c A (ws 4)).card := by have h4 : pop3 (UOpt.u u4) = (used c A (ws 4) ∩ U3).card := hu_pop 4; rw [hused_split 4, ← h4]; omega
  have hac3_3_le : ac3_3 ≤ ac A (ws 3) := by
    dsimp only [ac3_3]; split_ifs with hlt
    · rw [maxN_eq]; apply max_le (hu_na 3)
      have hdb := sa0_d_bound_quad hM (ws 3); have hsp := residual_split hA (ws 3); have huc := used_card hc hA (ws 3)
      have hr3 : (EOpt.r o3) ≤ rdeg M A (ws 3) := ho_r 3; have hq3 : qd3 ≤ _ := ho_qd 3; omega
    · exact hu_na 3
  have hac3_4_le : ac3_4 ≤ ac A (ws 4) := by
    dsimp only [ac3_4]; split_ifs with hlt
    · rw [maxN_eq]; apply max_le (hu_na 4)
      have hdb := sa0_d_bound_quad hM (ws 4); have hsp := residual_split hA (ws 4); have huc := used_card hc hA (ws 4)
      have hr4 : (EOpt.r o4) ≤ rdeg M A (ws 4) := ho_r 4; have hq4 : qd4 ≤ _ := ho_qd 4; omega
    · exact hu_na 4
  have hu3_na_le : (UOpt.na u3) ≤ ac3_3 := by dsimp only [ac3_3]; split_ifs; rw [maxN_eq]; exact le_max_left _ _; exact le_rfl
  have hu4_na_le : (UOpt.na u4) ≤ ac3_4 := by dsimp only [ac3_4]; split_ifs; rw [maxN_eq]; exact le_max_left _ _; exact le_rfl
  let fu0 := diff3 (diff3 (UOpt.u u0) bu0) csz2; let fu1 := diff3 (diff3 (UOpt.u u1) bu1) csz2
  let fu2 := diff3 (diff3 (UOpt.u u2) bu2) csz2; let fu3 := diff3 (diff3 (UOpt.u u3) bu3) csz2; let fu4 := diff3 (diff3 (UOpt.u u4) bu4) csz2
  have hfu_bit : ∀ k : Fin 5, ∀ j : Fin 3,
      bit (p5 fu0 fu1 fu2 fu3 fu4 k) j.1 =
      (decide (is ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ∈ used c A (ws k)) && !bit (buW m1 m2 k.1) j.1 && !bit csz2 j.1) := fun k j => by
    have hdiff : ∀ x y : Nat, ∀ j' : Fin 3, bit (diff3 x y) j'.1 = (bit x j'.1 && !bit y j'.1) := fun x y j' => by
      unfold diff3; have h := sa0_bit_mk3 (bit x 0 && !bit y 0) (bit x 1 && !bit y 1) (bit x 2 && !bit y 2)
      fin_cases j'; exact h.2.1; exact h.2.2.1; exact h.2.2.2
    have hfk : bit (p5 fu0 fu1 fu2 fu3 fu4 k) j.1 =
        bit (diff3 (diff3 (p5 (UOpt.u u0) (UOpt.u u1) (UOpt.u u2) (UOpt.u u3) (UOpt.u u4) k) (buW m1 m2 k.1)) csz2) j.1 := by
      fin_cases k <;> rfl
    rw [hfk, hdiff, hdiff, hu_bit k j]
  have hsolo := subA0_solo_U3 hL hM hA hws_inj his_inj hWeq hYcard hdisj_YW hxY hxW hun_V hp0_eq hux hA1 hA2
    hT0 hT0c hB1c hB2c hm1_bit hm2_bit (fun a b hab ⟨q, hqA, _, hq1⟩ => hbadB.2.2.1 a b hab ⟨q, hqA, hq1⟩)
    hfu_bit (fun k j hj => by
      apply hu_fu_ex k j; fin_cases k <;> exact hj)
  let t1 := (B1.1 ∩ Y).card; let t2 := (B2.1 ∩ Y).card
  have ht1_bd : t1m ≤ t1 ∧ t1 ≤ 4 - pop5 m1 := by
    have h3 : 3 ≤ B1.1.card := (mem_filter.mp B1.2).2
    have h4 : B1.1.card ≤ 4 := QuadFrame.maxSize hL B1.1 (QuadCore.subset hM (mem_filter.mp B1.2).1)
    have hxB1 : x ∉ B1.1 := hno_x_ne3 (is 1) (his_inj.ne (by decide)) B1 (mem_filter.mpr ⟨mem_attach _ _, hB1c⟩)
    have hsp : (B1.1 ∩ W).card + (B1.1 ∩ Y).card = B1.1.card := by
      have hd : Disjoint (B1.1 ∩ W) (B1.1 ∩ Y) := disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hdisj_YW (mem_inter.mp h2).2 (mem_inter.mp h1).2
      rw [← card_union_of_disjoint hd, subset_antisymm (union_subset inter_subset_left inter_subset_left) (fun v hv => by
        rcases mem_union.mp (hun_V ▸ mem_univ v) with h1 | hW'
        · rcases mem_insert.mp h1 with rfl | hY'; exact (hxB1 hv).elim; exact mem_union_right _ (mem_inter.mpr ⟨hv, hY'⟩)
        · exact mem_union_left _ (mem_inter.mpr ⟨hv, hW'⟩))]
    dsimp only [t1m, t1]; rw [hm1_pop]; omega
  have ht2_bd : t2m ≤ t2 ∧ t2 ≤ 4 - pop5 m2 := by
    have h3 : 3 ≤ B2.1.card := (mem_filter.mp B2.2).2
    have h4 : B2.1.card ≤ 4 := QuadFrame.maxSize hL B2.1 (QuadCore.subset hM (mem_filter.mp B2.2).1)
    have hxB2 : x ∉ B2.1 := hno_x_ne3 (is 2) (his_inj.ne (by decide)) B2 (mem_filter.mpr ⟨mem_attach _ _, hB2c⟩)
    have hsp : (B2.1 ∩ W).card + (B2.1 ∩ Y).card = B2.1.card := by
      have hd : Disjoint (B2.1 ∩ W) (B2.1 ∩ Y) := disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hdisj_YW (mem_inter.mp h2).2 (mem_inter.mp h1).2
      rw [← card_union_of_disjoint hd, subset_antisymm (union_subset inter_subset_left inter_subset_left) (fun v hv => by
        rcases mem_union.mp (hun_V ▸ mem_univ v) with h1 | hW'
        · rcases mem_insert.mp h1 with rfl | hY'; exact (hxB2 hv).elim; exact mem_union_right _ (mem_inter.mpr ⟨hv, hY'⟩)
        · exact mem_union_left _ (mem_inter.mpr ⟨hv, hW'⟩))]
    dsimp only [t2m, t2]; rw [hm2_pop]; omega
  let fIn (ci : Nat) : Nat := b2n (bit (UOpt.fIn u0) ci) + b2n (bit (UOpt.fIn u1) ci) * 2 + b2n (bit (UOpt.fIn u2) ci) * 4 + b2n (bit (UOpt.fIn u3) ci) * 8 + b2n (bit (UOpt.fIn u4) ci) * 16
  let msU (ci : Nat) : Nat := match ci with | 0 => or5 m1 2 | 1 => or5 m2 4 | _ => 24
  let ce0 := canExtraV 0 (EOpt.r o0) (UOpt.na u0) (EOpt.p o0) (EOpt.ma o0) td0_0 tdM0 qd0 0
  let ce1 := canExtraV 1 (EOpt.r o1) (UOpt.na u1) (EOpt.p o1) (EOpt.ma o1) td0_1 tdM1 qd1 fd1
  let ce2 := canExtraV 2 (EOpt.r o2) (UOpt.na u2) (EOpt.p o2) (EOpt.ma o2) td0_2 tdM2 qd2 fd2
  let ce3 := canExtraV 3 (EOpt.r o3) ac3_3 (EOpt.p o3) (EOpt.ma o3) td0_3 tdM3 qd3 0
  let ce4 := canExtraV 4 (EOpt.r o4) ac3_4 (EOpt.p o4) (EOpt.ma o4) td0_4 tdM4 qd4 0
  let wMaskOf (ci : Nat) : Nat :=
    let ms := msU ci
    b2n (!bit ms 0 && bit (UOpt.u u0) ci && ce0) + b2n (!bit ms 1 && bit (UOpt.u u1) ci && ce1) * 2 +
    b2n (!bit ms 2 && bit (UOpt.u u2) ci && ce2) * 4 + b2n (!bit ms 3 && bit (UOpt.u u3) ci && ce3) * 8 +
    b2n (!bit ms 4 && bit (UOpt.u u4) ci && ce4) * 16
  have hwm_bit : ∀ (j : Fin 3) (k : Fin 5),
      bit (wMaskOf j.1) k.1 = (!bit (msU j.1) k.1 && bit (p5 (UOpt.u u0) (UOpt.u u1) (UOpt.u u2) (UOpt.u u3) (UOpt.u u4) k) j.1 &&
        (p5 ce0 ce1 ce2 ce3 ce4 k)) := fun j k => by
    dsimp only [wMaskOf]; have h := sa0_bit_mk5 (!bit (msU j.1) 0 && bit (UOpt.u u0) j.1 && ce0) (!bit (msU j.1) 1 && bit (UOpt.u u1) j.1 && ce1)
      (!bit (msU j.1) 2 && bit (UOpt.u u2) j.1 && ce2) (!bit (msU j.1) 3 && bit (UOpt.u u3) j.1 && ce3) (!bit (msU j.1) 4 && bit (UOpt.u u4) j.1 && ce4)
    fin_cases k; exact h.2.1; exact h.2.2.1; exact h.2.2.2.1; exact h.2.2.2.2.1; exact h.2.2.2.2.2
  have hfin_bit : ∀ (j : Fin 3) (k : Fin 5),
      bit (fIn j.1) k.1 = bit (p5 (UOpt.fIn u0) (UOpt.fIn u1) (UOpt.fIn u2) (UOpt.fIn u3) (UOpt.fIn u4) k) j.1 := fun j k => by
    dsimp only [fIn]; have h := sa0_bit_mk5 (bit (UOpt.fIn u0) j.1) (bit (UOpt.fIn u1) j.1) (bit (UOpt.fIn u2) j.1) (bit (UOpt.fIn u3) j.1) (bit (UOpt.fIn u4) j.1)
    fin_cases k; exact h.2.1; exact h.2.2.1; exact h.2.2.2.1; exact h.2.2.2.2.1; exact h.2.2.2.2.2
  have hT_in_wm : ∀ (j : Fin 3), ∀ T ∈ cblk c (is ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩),
      T ≠ (p3 B1 B2 T0 j) → ∀ k : Fin 5, ws k ∈ T.1 → bit (wMaskOf j.1) k.1 = true := fun j T hT hTne k hwkT => by
    rw [hwm_bit j k, Bool.and_eq_true, Bool.and_eq_true]
    have hTc := (mem_filter.mp hT).2
    have hnot_ms : bit (msU j.1) k.1 = false := by
      have hor5 : ∀ a b : Nat, ∀ k' : Fin 5, bit (or5 a b) k'.1 = (bit a k'.1 || bit b k'.1) := fun a b k' => by
        unfold or5; have h := sa0_bit_mk5 (bit a 0 || bit b 0) (bit a 1 || bit b 1) (bit a 2 || bit b 2) (bit a 3 || bit b 3) (bit a 4 || bit b 4)
        fin_cases k'; exact h.2.1; exact h.2.2.1; exact h.2.2.2.1; exact h.2.2.2.2.1; exact h.2.2.2.2.2
      fin_cases j
      · change bit (or5 m1 2) k.1 = false; rw [hor5]
        have hnb1 : ws k ∉ B1.1 := fun h => hc T B1 hTne ⟨ws k, mem_inter.mpr ⟨hwkT, h⟩⟩ (hTc.trans hB1c.symm)
        have hnk1 : k ≠ 1 := fun he => by subst he; exact disjoint_left.mp ((hA.1 _ hA1).2 T hTc) hwkT (by simp)
        rw [hm1_bit k, decide_eq_false hnb1]; fin_cases k <;> first | exact (hnk1 rfl).elim | decide
      · change bit (or5 m2 4) k.1 = false; rw [hor5]
        have hnb2 : ws k ∉ B2.1 := fun h => hc T B2 hTne ⟨ws k, mem_inter.mpr ⟨hwkT, h⟩⟩ (hTc.trans hB2c.symm)
        have hnk2 : k ≠ 2 := fun he => by subst he; exact disjoint_left.mp ((hA.1 _ hA2).2 T hTc) hwkT (by simp)
        rw [hm2_bit k, decide_eq_false hnb2]; fin_cases k <;> first | exact (hnk2 rfl).elim | decide
      · change bit 24 k.1 = false
        have hnt0 : ws k ∉ T0.1 := fun h => hc T T0 hTne ⟨ws k, mem_inter.mpr ⟨hwkT, h⟩⟩ (hTc.trans hT0c.symm)
        have hnk3 : k ≠ 3 := fun he => hnt0 (by rw [he, hT0]; simp)
        have hnk4 : k ≠ 4 := fun he => hnt0 (by rw [he, hT0]; simp)
        fin_cases k <;> first | exact (hnk3 rfl).elim | exact (hnk4 rfl).elim | decide
    have hu_t : bit (p5 (UOpt.u u0) (UOpt.u u1) (UOpt.u u2) (UOpt.u u3) (UOpt.u u4) k) j.1 = true :=
      (hu_bit k j).trans (decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨T, hwkT, hTc⟩)))
    have hce_t : (p5 ce0 ce1 ce2 ce3 ce4 k) = true := by
      have hT_ne_all : T ≠ B1 ∧ T ≠ B2 ∧ T ≠ T0 := by
        fin_cases j
        · exact ⟨hTne, fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 2) (hTc.symm.trans (h ▸ hB2c)),
                       fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 3) (hTc.symm.trans (h ▸ hT0c))⟩
        · exact ⟨fun h => his_inj.ne (by decide : (2 : Fin 4) ≠ 1) (hTc.symm.trans (h ▸ hB1c)), hTne,
                 fun h => his_inj.ne (by decide : (2 : Fin 4) ≠ 3) (hTc.symm.trans (h ▸ hT0c))⟩
        · exact ⟨fun h => his_inj.ne (by decide : (3 : Fin 4) ≠ 1) (hTc.symm.trans (h ▸ hB1c)),
                 fun h => his_inj.ne (by decide : (3 : Fin 4) ≠ 2) (hTc.symm.trans (h ▸ hB2c)), hTne⟩
      have hbase := subA0_canExtraV_of_extra hM hc hA hws_inj hWeq hdisj_YW hxW hun_V his_inj hux hF0_12 hA0 hA1 hA2
        hT0 hT0c hB1c hB2c (csz3 := csz3) hm1_bit hm2_bit (fun a b hab ⟨q, hqA, _, hq1⟩ => hbadB.2.2.1 a b hab ⟨q, hqA, hq1⟩) (k := k)
        (rd := (EOpt.r (p5 o0 o1 o2 o3 o4 k)))
        (acv := p5 (UOpt.na u0) (UOpt.na u1) (UOpt.na u2) ac3_3 ac3_4 k)
        (pz := (EOpt.p (p5 o0 o1 o2 o3 o4 k)))
        (ma := (EOpt.ma (p5 o0 o1 o2 o3 o4 k)))
        (ho_r k) (by fin_cases k; exact hu_na 0; exact hu_na 1; exact hu_na 2; exact hac3_3_le; exact hac3_4_le)
        (ho_ma k) (hp0_eq ▸ ho_p k)
        (ho_tdM k) (ho_qd k) hwkT (by fin_cases j <;> simp [hTc]) hT_ne_all
      fin_cases k <;> (unfold p5 at hbase ⊢; dsimp only [ce0, ce1, ce2, ce3, ce4, fd1, fd2] at hbase ⊢; exact hbase)
    exact ⟨⟨by rw [hnot_ms]; rfl, hu_t⟩, hce_t⟩
  have hfi_sub : ∀ j : Fin 3, sub5 (fIn j.1) (wMaskOf j.1) = true := fun j => by
    unfold sub5; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    have hk : ∀ k : Fin 5, bit (fIn j.1) k.1 = false ∨ bit (wMaskOf j.1) k.1 = true := fun k => by
      cases hb : bit (fIn j.1) k.1; left; rfl; right
      rw [hfin_bit j k] at hb
      have hb' : bit (UOpt.fIn (p5 u0 u1 u2 u3 u4 k)) j.1 = true := by fin_cases k <;> exact hb
      obtain ⟨T, hT, h1, h2, h3, hwkT⟩ := hu_fIn k j hb'
      exact hT_in_wm j T hT (by fin_cases j; exact h1; exact h2; exact h3) k hwkT
    exact ⟨⟨⟨⟨hk 0, hk 1⟩, hk 2⟩, hk 3⟩, hk 4⟩
  have hT_freeY : ∀ (T : ↑(Triples M)), T ≠ B1 → T ≠ B2 → T ≠ T0 → ∀ k : Fin 5, ws k ∈ T.1 →
      (T.1 ∩ Y).card ≤ (EOpt.freeY (p5 o0 o1 o2 o3 o4 k)) := fun T h1 h2 h3 k hwkT => by
    have hdisj_sets :
        Disjoint (T.1 ∩ Y) (nb (remaining M A) (ws k) ∩ Y) ∧
        Disjoint (T.1 ∩ Y) ((A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).biUnion fun q => q.1 ∩ Y) ∧
        Disjoint (nb (remaining M A) (ws k) ∩ Y) ((A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).biUnion fun q => q.1 ∩ Y) := by
      refine ⟨disjoint_left.mpr fun y hT' hnb => E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := T)
          (fun he => disjoint_left.mp hdisj_YW (mem_inter.mp hT').2 (by rw [← he, hWeq]; fin_cases k <;> simp))
          hwkT (mem_inter.mp hT').1 (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hnb).1)).1,
        disjoint_left.mpr fun y hT' hq => ?_,
        disjoint_left.mpr fun y hnb hq => ?_⟩
      · obtain ⟨q, hqF, hyq⟩ := mem_biUnion.mp hq
        have hP := (hA.1 q (mem_filter.mp hqF).1).1
        have hwkq := (mem_filter.mp hqF).2.2.1
        obtain ⟨z, hze, hq1⟩ := ends (pair2 hP) hwkq
        have hyz : y = z := (show y = ws k ∨ y = z by simpa [hq1] using (mem_inter.mp hyq).1).resolve_left
          (fun he => disjoint_left.mp hdisj_YW (mem_inter.mp hyq).2 (by rw [he, hWeq]; fin_cases k <;> simp))
        exact E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := T) (by rw [hyz]; exact hze.symm) hwkT (mem_inter.mp hT').1 (by rw [hyz, ← hq1]; exact hP)
      · obtain ⟨q, hqF, hyq⟩ := mem_biUnion.mp hq
        have hP := (hA.1 q (mem_filter.mp hqF).1).1
        have hwkq := (mem_filter.mp hqF).2.2.1
        obtain ⟨z, _, hq1⟩ := ends (pair2 hP) hwkq
        have hyz : y = z := (show y = ws k ∨ y = z by simpa [hq1] using (mem_inter.mp hyq).1).resolve_left
          (fun he => disjoint_left.mp hdisj_YW (mem_inter.mp hyq).2 (by rw [he, hWeq]; fin_cases k <;> simp))
        exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hnb).1)).2 (mem_image.mpr ⟨q, (mem_filter.mp hqF).1, by rw [hq1, hyz]⟩)
    let pzS := A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty
    let S_A := pzS.biUnion fun q => q.1 ∩ Y
    let S_B1 := if bit m1 k.1 then B1.1 ∩ Y else ∅
    let S_B2 := if bit m2 k.1 then B2.1 ∩ Y else ∅
    have hSA_card : S_A.card = pzS.card := by
      have hdisjA : (pzS : Set Entry).PairwiseDisjoint (fun q => q.1 ∩ Y) := fun q1 h1' q2 h2' hne => by
        change Disjoint _ _; rw [disjoint_left]; intro y hy1 hy2
        have hwk1 := (mem_filter.mp h1').2.2.1; have hwk2 := (mem_filter.mp h2').2.2.1
        obtain ⟨z1, _, he1⟩ := ends (pair2 (hA.1 q1 (mem_filter.mp h1').1).1) hwk1
        obtain ⟨z2, _, he2⟩ := ends (pair2 (hA.1 q2 (mem_filter.mp h2').1).1) hwk2
        have hne_yk : y ≠ ws k := fun he => disjoint_left.mp hdisj_YW (mem_inter.mp hy1).2 (by rw [he, hWeq]; fin_cases k <;> simp)
        have h1y : z1 = y := ((show y = ws k ∨ y = z1 by simpa [he1] using (mem_inter.mp hy1).1).resolve_left hne_yk).symm
        have h2y : z2 = y := ((show y = ws k ∨ y = z2 by simpa [he2] using (mem_inter.mp hy2).1).resolve_left hne_yk).symm
        exact (hA.2 q1 (mem_filter.mp h1').1 q2 (mem_filter.mp h2').1 hne).1 (by rw [he1, he2, h1y, h2y])
      rw [card_biUnion hdisjA]
      calc ∑ q ∈ pzS, (q.1 ∩ Y).card = ∑ _q ∈ pzS, 1 := sum_congr rfl fun q hq => by
            obtain ⟨z, hne, he⟩ := ends (pair2 (hA.1 q (mem_filter.mp hq).1).1) (mem_filter.mp hq).2.2.1
            obtain ⟨y, hy⟩ := (mem_filter.mp hq).2.2.2
            have hne_yk : y ≠ ws k := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (by rw [h, hWeq]; fin_cases k <;> simp)
            have hzy : z = y := ((show y = ws k ∨ y = z by simpa [he] using (mem_inter.mp hy).1).resolve_left hne_yk).symm
            have hqY : q.1 ∩ Y = {y} := by
              ext u; simp only [mem_inter, mem_singleton, he, hzy]
              constructor
              · rintro ⟨hu, huY⟩; exact (show u = ws k ∨ u = y by simpa using hu).resolve_left
                  (fun h => disjoint_left.mp hdisj_YW huY (by rw [h, hWeq]; fin_cases k <;> simp))
              · rintro rfl; exact ⟨by simp, (mem_inter.mp hy).2⟩
            rw [hqY, card_singleton]
        _ = pzS.card := by rw [sum_const, smul_eq_mul, mul_one]
    have hdisj_B : Disjoint (T.1 ∩ Y) S_B1 ∧ Disjoint (T.1 ∩ Y) S_B2 ∧
        Disjoint (nb (remaining M A) (ws k) ∩ Y) S_B1 ∧ Disjoint (nb (remaining M A) (ws k) ∩ Y) S_B2 ∧
        Disjoint S_A S_B1 ∧ Disjoint S_A S_B2 ∧ Disjoint S_B1 S_B2 := by
      have hTB : ∀ (U : ↑(Triples M)), T ≠ U → ws k ∈ U.1 → Disjoint (T.1 ∩ Y) (U.1 ∩ Y) := fun U hne hwkU =>
        disjoint_left.mpr fun y h1' h2' => by
          have hlin := QuadFrame.linear hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1) U.1 (QuadCore.subset hM (mem_filter.mp U.2).1) (fun h => hne (Subtype.ext h))
          have hne_yk : ws k ≠ y := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp h1').2 (by rw [← h, hWeq]; fin_cases k <;> simp)
          have h2sub : ({ws k, y} : B) ⊆ T.1 ∩ U.1 := fun v hv => by
            rcases (show v = ws k ∨ v = y by simpa using hv) with rfl | rfl; exact mem_inter.mpr ⟨hwkT, hwkU⟩; exact mem_inter.mpr ⟨(mem_inter.mp h1').1, (mem_inter.mp h2').1⟩
          have hc' := card_le_card h2sub; rw [card_pair hne_yk] at hc'; omega
      have hnbB : ∀ (U : ↑(Triples M)), ws k ∈ U.1 → Disjoint (nb (remaining M A) (ws k) ∩ Y) (U.1 ∩ Y) := fun U hwkU =>
        disjoint_left.mpr fun y h1' h2' => E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := U)
          (fun h => disjoint_left.mp hdisj_YW (mem_inter.mp h1').2 (by rw [← h, hWeq]; fin_cases k <;> simp))
          hwkU (mem_inter.mp h2').1 (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1').1)).1
      have hAB : ∀ (U : ↑(Triples M)), ws k ∈ U.1 → Disjoint S_A (U.1 ∩ Y) := fun U hwkU =>
        disjoint_left.mpr fun y h1' h2' => by
          obtain ⟨q, hqF, hyq⟩ := mem_biUnion.mp h1'
          have hP := (hA.1 q (mem_filter.mp hqF).1).1
          obtain ⟨z, hne, he⟩ := ends (pair2 hP) (mem_filter.mp hqF).2.2.1
          have hne_yk : y ≠ ws k := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hyq).2 (by rw [h, hWeq]; fin_cases k <;> simp)
          have hyz : y = z := (show y = ws k ∨ y = z by simpa [he] using (mem_inter.mp hyq).1).resolve_left hne_yk
          exact E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := U) (by rw [hyz]; exact hne.symm) hwkU (mem_inter.mp h2').1 (by rw [hyz, ← he]; exact hP)
      have hB12 : ws k ∈ B1.1 → ws k ∈ B2.1 → Disjoint (B1.1 ∩ Y) (B2.1 ∩ Y) := fun h1' h2' =>
        disjoint_left.mpr fun y hy1 hy2 => by
          have hne12 : B1 ≠ B2 := fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 2) (hB1c.symm.trans (h ▸ hB2c))
          have hlin := QuadFrame.linear hL B1.1 (QuadCore.subset hM (mem_filter.mp B1.2).1) B2.1 (QuadCore.subset hM (mem_filter.mp B2.2).1) (fun h => hne12 (Subtype.ext h))
          have hne_yk : ws k ≠ y := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hy1).2 (by rw [← h, hWeq]; fin_cases k <;> simp)
          have h2sub : ({ws k, y} : B) ⊆ B1.1 ∩ B2.1 := fun v hv => by
            rcases (show v = ws k ∨ v = y by simpa using hv) with rfl | rfl; exact mem_inter.mpr ⟨h1', h2'⟩; exact mem_inter.mpr ⟨(mem_inter.mp hy1).1, (mem_inter.mp hy2).1⟩
          have hc' := card_le_card h2sub; rw [card_pair hne_yk] at hc'; omega
      dsimp only [S_B1, S_B2]
      cases hb1 : bit m1 k.1 <;> cases hb2 : bit m2 k.1 <;> simp only [Bool.false_eq_true, ↓reduceIte, disjoint_empty_right, disjoint_empty_left, true_and, and_true]
      · have hwk2 := of_decide_eq_true ((hm2_bit k).symm.trans hb2); exact ⟨hTB B2 h2 hwk2, hnbB B2 hwk2, hAB B2 hwk2⟩
      · have hwk1 := of_decide_eq_true ((hm1_bit k).symm.trans hb1); exact ⟨hTB B1 h1 hwk1, hnbB B1 hwk1, hAB B1 hwk1⟩
      · have hwk1 := of_decide_eq_true ((hm1_bit k).symm.trans hb1); have hwk2 := of_decide_eq_true ((hm2_bit k).symm.trans hb2)
        exact ⟨hTB B1 h1 hwk1, hTB B2 h2 hwk2, hnbB B1 hwk1, hnbB B2 hwk2, hAB B1 hwk1, hAB B2 hwk2, hB12 hwk1 hwk2⟩
    have hsubY : (T.1 ∩ Y) ∪ (nb (remaining M A) (ws k) ∩ Y) ∪ S_A ∪ S_B1 ∪ S_B2 ⊆ Y :=
      union_subset (union_subset (union_subset (union_subset inter_subset_right inter_subset_right)
        (biUnion_subset.mpr fun _ _ => inter_subset_right))
        (by dsimp only [S_B1]; split_ifs; exact inter_subset_right; exact empty_subset _))
        (by dsimp only [S_B2]; split_ifs; exact inter_subset_right; exact empty_subset _)
    have hcard := card_le_card hsubY
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_B.2.1, hdisj_B.2.2.2.1⟩, hdisj_B.2.2.2.2.2.1⟩, hdisj_B.2.2.2.2.2.2⟩),
        card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_B.1, hdisj_B.2.2.1⟩, hdisj_B.2.2.2.2.1⟩),
        card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_sets.2.1, hdisj_sets.2.2⟩),
        card_union_of_disjoint hdisj_sets.1, hSA_card, hYcard] at hcard
    have hSB_ge : uYW m1 m2 k.1 ≤ S_B1.card + S_B2.card := by
      unfold uYW; dsimp only [S_B1, S_B2]
      have h1' : (if bit m1 k.1 then 3 - pop5 m1 else 0) ≤ (if bit m1 k.1 then (B1.1 ∩ Y).card else 0) := by split_ifs; exact ht1_bd.1; exact le_rfl
      have h2' : (if bit m2 k.1 then 3 - pop5 m2 else 0) ≤ (if bit m2 k.1 then (B2.1 ∩ Y).card else 0) := by split_ifs; exact ht2_bd.1; exact le_rfl
      have hs1 : (if bit m1 k.1 = true then B1.1 ∩ Y else ∅).card = if bit m1 k.1 = true then (B1.1 ∩ Y).card else 0 := by split_ifs <;> simp
      have hs2 : (if bit m2 k.1 = true then B2.1 ∩ Y else ∅).card = if bit m2 k.1 = true then (B2.1 ∩ Y).card else 0 := by split_ifs <;> simp
      rw [hs1, hs2]; omega
    have hnw := ho_nw k; have hp := ho_p k; have hfy := ho_freeY k
    change (EOpt.p (p5 o0 o1 o2 o3 o4 k)) = pzS.card at hp
    omega
  have hT_ok_eval : ∀ (j : Fin 3), ∀ T ∈ cblk c (is ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩), T ≠ (p3 B1 B2 T0 j) →
      x ∉ T.1 ∧
      (let m := b2n (decide (ws 0 ∈ T.1)) + b2n (decide (ws 1 ∈ T.1)) * 2 + b2n (decide (ws 2 ∈ T.1)) * 4 +
                b2n (decide (ws 3 ∈ T.1)) * 8 + b2n (decide (ws 4 ∈ T.1)) * 16
       m ≤ 31 ∧ sub5 m (wMaskOf j.1) = true ∧ disj10 (maskToForb m) badE = true ∧
       pop5 m ≤ 4 ∧ 3 - pop5 m ≤ minFree5 m (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4) ∧
       pop5 m = (T.1 ∩ W).card ∧
       pop5 (and5 m 25) = (T.1 ∩ ({ws 0, ws 3, ws 4} : B)).card ∧
       3 - pop5 m ≤ (T.1 ∩ Y).card ∧
       3 - pop5 (and5 m 25) ≤ (T.1 ∩ (Y ∪ {ws 1, ws 2})).card) := fun j T hT hTne => by
    have hTc := (mem_filter.mp hT).2
    have hT_ne_all : T ≠ B1 ∧ T ≠ B2 ∧ T ≠ T0 := by
      fin_cases j
      · exact ⟨hTne, fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 2) (hTc.symm.trans (h ▸ hB2c)),
                     fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 3) (hTc.symm.trans (h ▸ hT0c))⟩
      · exact ⟨fun h => his_inj.ne (by decide : (2 : Fin 4) ≠ 1) (hTc.symm.trans (h ▸ hB1c)), hTne,
               fun h => his_inj.ne (by decide : (2 : Fin 4) ≠ 3) (hTc.symm.trans (h ▸ hT0c))⟩
      · exact ⟨fun h => his_inj.ne (by decide : (3 : Fin 4) ≠ 1) (hTc.symm.trans (h ▸ hB1c)),
               fun h => his_inj.ne (by decide : (3 : Fin 4) ≠ 2) (hTc.symm.trans (h ▸ hB2c)), hTne⟩
    have hxT : x ∉ T.1 := fun hx => hT_ne_all.2.2 (hT0_only_x T hx)
    refine ⟨hxT, ?_⟩
    intro m
    have htb := sa0_bit_mk5 (decide (ws 0 ∈ T.1)) (decide (ws 1 ∈ T.1)) (decide (ws 2 ∈ T.1)) (decide (ws 3 ∈ T.1)) (decide (ws 4 ∈ T.1))
    have htbit : ∀ k : Fin 5, bit m k.1 = decide (ws k ∈ T.1) := fun k => by
      fin_cases k; exact htb.2.1; exact htb.2.2.1; exact htb.2.2.2.1; exact htb.2.2.2.2.1; exact htb.2.2.2.2.2
    have hpop : pop5 m = (T.1 ∩ W).card := by
      have heq : T.1 ∩ W = W.filter (· ∈ T.1) := by ext v; simp [and_comm]
      rw [heq, sa0_filter_W hws_inj hWeq]; unfold pop5
      rw [show bit m 0 = _ from htbit 0, show bit m 1 = _ from htbit 1, show bit m 2 = _ from htbit 2,
          show bit m 3 = _ from htbit 3, show bit m 4 = _ from htbit 4]
    have hT3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
    have hT4 : T.1.card ≤ 4 := QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
    have hsplit : (T.1 ∩ W).card + (T.1 ∩ Y).card = T.1.card := by
      have hd : Disjoint (T.1 ∩ W) (T.1 ∩ Y) := disjoint_left.mpr fun v h1' h2' => disjoint_left.mp hdisj_YW (mem_inter.mp h2').2 (mem_inter.mp h1').2
      rw [← card_union_of_disjoint hd, subset_antisymm (union_subset inter_subset_left inter_subset_left) (fun v hv => by
        rcases mem_union.mp (hun_V ▸ mem_univ v) with h1' | hW'
        · rcases mem_insert.mp h1' with rfl | hY'; exact (hxT hv).elim; exact mem_union_right _ (mem_inter.mpr ⟨hv, hY'⟩)
        · exact mem_union_left _ (mem_inter.mpr ⟨hv, hW'⟩))]
    have hsub_wm : sub5 m (wMaskOf j.1) = true := by
      unfold sub5; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      have hk : ∀ k : Fin 5, bit m k.1 = false ∨ bit (wMaskOf j.1) k.1 = true := fun k => by
        cases hb : bit m k.1; left; rfl; right
        exact hT_in_wm j T hT hTne k (of_decide_eq_true ((htbit k).symm.trans hb))
      exact ⟨⟨⟨⟨hk 0, hk 1⟩, hk 2⟩, hk 3⟩, hk 4⟩
    have hdisj10 : disj10 (maskToForb m) badE = true := by
      have hchk : ∀ t : Fin 32,
          bit (maskToForb t.1) 0 = (bit t.1 0 && bit t.1 1) ∧ bit (maskToForb t.1) 1 = (bit t.1 0 && bit t.1 2) ∧
          bit (maskToForb t.1) 2 = (bit t.1 0 && bit t.1 3) ∧ bit (maskToForb t.1) 3 = (bit t.1 0 && bit t.1 4) ∧
          bit (maskToForb t.1) 4 = (bit t.1 1 && bit t.1 2) ∧ bit (maskToForb t.1) 5 = (bit t.1 1 && bit t.1 3) ∧
          bit (maskToForb t.1) 6 = (bit t.1 1 && bit t.1 4) ∧ bit (maskToForb t.1) 7 = (bit t.1 2 && bit t.1 3) ∧
          bit (maskToForb t.1) 8 = (bit t.1 2 && bit t.1 4) ∧ bit (maskToForb t.1) 9 = (bit t.1 3 && bit t.1 4) := by decide
      have hc' := hchk ⟨m, htb.1⟩
      have hba : ∀ (a b : Fin 5) (i : Nat), a ≠ b → i = edgeIdx a.1 b.1 →
          bit (maskToForb m) i = (bit m a.1 && bit m b.1) → (bit (maskToForb m) i && bit badE i) = false := fun a b i hab he hm => by
        rw [hm]; cases ha : bit m a.1; rfl; cases hb : bit m b.1; rfl
        rw [he, hbadB.2.2.2 T hT_ne_all.1 hT_ne_all.2.1 a b hab (of_decide_eq_true ((htbit a).symm.trans ha)) (of_decide_eq_true ((htbit b).symm.trans hb))]; rfl
      exact sa0_disj10_of (hba 0 1 0 (by decide) rfl hc'.1) (hba 0 2 1 (by decide) rfl hc'.2.1)
        (hba 0 3 2 (by decide) rfl hc'.2.2.1) (hba 0 4 3 (by decide) rfl hc'.2.2.2.1)
        (hba 1 2 4 (by decide) rfl hc'.2.2.2.2.1) (hba 1 3 5 (by decide) rfl hc'.2.2.2.2.2.1)
        (hba 1 4 6 (by decide) rfl hc'.2.2.2.2.2.2.1) (hba 2 3 7 (by decide) rfl hc'.2.2.2.2.2.2.2.1)
        (hba 2 4 8 (by decide) rfl hc'.2.2.2.2.2.2.2.2.1) (hba 3 4 9 (by decide) rfl hc'.2.2.2.2.2.2.2.2.2)
    have hmf5 : 3 - pop5 m ≤ minFree5 m (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4) := by
      have hk : ∀ k : Fin 5, bit m k.1 = true → 3 - pop5 m ≤ (p5 (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4) k) := fun k hb => by
        have hf := hT_freeY T hT_ne_all.1 hT_ne_all.2.1 hT_ne_all.2.2 k (of_decide_eq_true ((htbit k).symm.trans hb))
        have heq : (p5 (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4) k) =
            (EOpt.freeY (p5 o0 o1 o2 o3 o4 k)) := by fin_cases k <;> rfl
        rw [heq]; clear * - hT3 hsplit hpop hf; omega
      exact minFree5_ge (by omega) (hk 0) (hk 1) (hk 2) (hk 3) (hk 4)
    have hpop25 : pop5 (and5 m 25) = (T.1 ∩ ({ws 0, ws 3, ws 4} : B)).card := by
      have h034 : ({ws 0, ws 3, ws 4} : B).filter (· ∈ T.1) = T.1 ∩ {ws 0, ws 3, ws 4} := by ext v; simp [and_comm]
      rw [← h034, card_filter, sum_insert (by simp [hws_inj.ne (by decide : (0 : Fin 5) ≠ 3), hws_inj.ne (by decide : (0 : Fin 5) ≠ 4)]),
          sum_pair (hws_inj.ne (by decide : (3 : Fin 5) ≠ 4))]
      have hb25 : ∀ j' : Fin 5, bit (and5 m 25) j'.1 = (bit m j'.1 && bit 25 j'.1) := fun j' => by
        unfold and5; have h := sa0_bit_mk5 (bit m 0 && bit 25 0) (bit m 1 && bit 25 1) (bit m 2 && bit 25 2) (bit m 3 && bit 25 3) (bit m 4 && bit 25 4)
        fin_cases j'; exact h.2.1; exact h.2.2.1; exact h.2.2.2.1; exact h.2.2.2.2.1; exact h.2.2.2.2.2
      unfold pop5
      rw [show bit (and5 m 25) 0 = (bit m 0 && bit 25 0) from hb25 0, show bit (and5 m 25) 1 = (bit m 1 && bit 25 1) from hb25 1,
          show bit (and5 m 25) 2 = (bit m 2 && bit 25 2) from hb25 2, show bit (and5 m 25) 3 = (bit m 3 && bit 25 3) from hb25 3,
          show bit (and5 m 25) 4 = (bit m 4 && bit 25 4) from hb25 4,
          show bit m 0 = _ from htbit 0, show bit m 1 = _ from htbit 1, show bit m 2 = _ from htbit 2,
          show bit m 3 = _ from htbit 3, show bit m 4 = _ from htbit 4]
      change _ = (if ws 0 ∈ T.1 then 1 else 0) + ((if ws 3 ∈ T.1 then 1 else 0) + (if ws 4 ∈ T.1 then 1 else 0))
      by_cases h0 : ws 0 ∈ T.1 <;> by_cases h3 : ws 3 ∈ T.1 <;> by_cases h4 : ws 4 ∈ T.1 <;> simp [h0, h3, h4, b2n, bit, pow2] <;> omega
    have hs8_ge : 3 - pop5 (and5 m 25) ≤ (T.1 ∩ (Y ∪ {ws 1, ws 2})).card := by
      have hsub : T.1 ⊆ (T.1 ∩ {ws 0, ws 3, ws 4}) ∪ (T.1 ∩ (Y ∪ {ws 1, ws 2})) := fun v hv => by
        rcases mem_union.mp (hun_V ▸ mem_univ v) with h1' | hW'
        · rcases mem_insert.mp h1' with rfl | hY'; exact (hxT hv).elim; exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_union_left _ hY'⟩)
        · rw [hWeq] at hW'; rcases (show v = ws 0 ∨ v = ws 1 ∨ v = ws 2 ∨ v = ws 3 ∨ v = ws 4 by simpa using hW') with rfl | rfl | rfl | rfl | rfl
          · exact mem_union_left _ (mem_inter.mpr ⟨hv, by simp⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_union_right _ (by simp)⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨hv, mem_union_right _ (by simp)⟩)
          · exact mem_union_left _ (mem_inter.mpr ⟨hv, by simp⟩)
          · exact mem_union_left _ (mem_inter.mpr ⟨hv, by simp⟩)
      have hu := (card_le_card hsub).trans (card_union_le _ _)
      clear * - hT3 hu hpop25; omega
    exact ⟨by have := htb.1; omega, hsub_wm, hdisj10, by omega, hmf5, hpop, hpop25, by omega, hs8_ge⟩
  have hev0 := subA0_evalCsz_bounds hL hM hc hA hws_inj his_inj hYcard hWeq hdisj_YW hxY hxW hun_V hB1c
    (by omega) (hpos (is 1)) (fun h => by omega) (hfi_sub 0)
    (fun k hk => by rw [hfin_bit 0 k] at hk; have hk' : bit (UOpt.fIn (p5 u0 u1 u2 u3 u4 k)) 0 = true := by (fin_cases k <;> exact hk)
                    obtain ⟨T, hT, h1, _, _, hwk⟩ := hu_fIn k 0 hk'; exact ⟨T, hT, h1, hwk⟩)
    (hT_ok_eval 0)
  have hev1 := subA0_evalCsz_bounds hL hM hc hA hws_inj his_inj hYcard hWeq hdisj_YW hxY hxW hun_V hB2c
    (by omega) (hpos (is 2)) (fun h => by omega) (hfi_sub 1)
    (fun k hk => by rw [hfin_bit 1 k] at hk; have hk' : bit (UOpt.fIn (p5 u0 u1 u2 u3 u4 k)) 1 = true := by (fin_cases k <;> exact hk)
                    obtain ⟨T, hT, _, h2, _, hwk⟩ := hu_fIn k 1 hk'; exact ⟨T, hT, h2, hwk⟩)
    (hT_ok_eval 1)
  have hev2 := subA0_evalCsz_bounds hL hM hc hA hws_inj his_inj hYcard hWeq hdisj_YW hxY hxW hun_V hT0c
    (sa0_csz_le4 hc (is 3)) (hpos (is 3)) (fun _ => by rw [hT0]; simp) (hfi_sub 2)
    (fun k hk => by rw [hfin_bit 2 k] at hk; have hk' : bit (UOpt.fIn (p5 u0 u1 u2 u3 u4 k)) 2 = true := by (fin_cases k <;> exact hk)
                    obtain ⟨T, hT, _, _, h3, hwk⟩ := hu_fIn k 2 hk'; exact ⟨T, hT, h3, hwk⟩)
    (hT_ok_eval 2)
  have hYU3 := subA0_Y_U3_counts hL hM hc hA hws_inj his_inj hYeq hYcard hWeq hdisj_YW hxY hxW hun_V hp0_eq hux hA0 hA1 hA2
    hT0 hT0c hB1c hB2c hrx hacx htdx hF4_sub_Y hnoAY hno_xY hm1_bit hm2_bit
    (fun k => by fin_cases k <;> exact (ho_p _).symm)
    (fun k => by fin_cases k <;> exact ho_nw _)
    (fun k => by fin_cases k <;> exact ho_ma _)
    (ho_r 3) (ho_r 4) (fun h1 => (hcsz3_34 h1).2.2.1) hu_bit
  have hYS8 := subA0_Y_and_S8_pairs hL hM hc hA hws_inj his_inj hYeq hYcard hWeq hdisj_YW hxY hxW hun_V hp0_eq hux hF4_sub_Y hnoAY hno_xY
  let c1 := csz c (is 1); let c2c := csz c (is 2)
  let R_act := RF4.card
  let sp_act := ∑ v : V, pd M v
  let q4_act := ∑ T ∈ RF4, (T.1 ∩ Y).card.choose 2
  let yEx0 := ∑ T ∈ (cblk c (is 1)).erase B1, (T.1 ∩ Y).card
  let yEx1 := ∑ T ∈ (cblk c (is 2)).erase B2, (T.1 ∩ Y).card
  let yEx2 := ∑ T ∈ (cblk c (is 3)).erase T0, (T.1 ∩ Y).card
  let t2m0 := (if c1 == 1 then (true, 0, 3) else if c1 == 4 then (true, 6, 3) else if c1 == 2 then let r := extraTripleInfo badE (fIn 0) (wMaskOf 0) (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4); (r.1, 3 - r.2.1, r.2.2) else extraTripleInfo3 badE (fIn 0) (wMaskOf 0) (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4)).2.1
  let t2m1 := (if c2c == 1 then (true, 0, 3) else if c2c == 4 then (true, 6, 3) else if c2c == 2 then let r := extraTripleInfo badE (fIn 1) (wMaskOf 1) (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4); (r.1, 3 - r.2.1, r.2.2) else extraTripleInfo3 badE (fIn 1) (wMaskOf 1) (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4)).2.1
  let t2m2 := (if csz3 == 1 then (true, 0, 3) else if csz3 == 4 then (true, 6, 3) else if csz3 == 2 then let r := extraTripleInfo badE (fIn 2) (wMaskOf 2) (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4); (r.1, 3 - r.2.1, r.2.2) else extraTripleInfo3 badE (fIn 2) (wMaskOf 2) (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4)).2.1
  let y0 := if bit csz2 0 then minN yEx0 (maxN t2m0 (rq0 - t1)) else 0
  let y1 := if bit csz2 1 then minN yEx1 (maxN t2m1 (rq1 - t2)) else 0
  let y2 := if bit csz2 2 then minN yEx2 (maxN t2m2 rq2) else 0
  have htsplit := sa0_triples_split his_inj hp0_eq hux
  have hR4 : 4 ≤ R_act := by
    have hF4c : F4.card = 4 := by
      have hu := card_union_of_disjoint hFU.1
      have hU3c : U3.card = 3 := by
        dsimp only [U3]; rw [card_insert_of_notMem (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
          card_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
      change (a1a0_F4 M c A x p0 ∪ {is 1, is 2, is 3}).card = F4.card + U3.card at hu
      rw [hFU.2.1, card_univ, Fintype.card_fin, hU3c] at hu; omega
    calc 4 = ∑ _f ∈ F4, 1 := by rw [sum_const, smul_eq_mul, mul_one, hF4c]
      _ ≤ ∑ f ∈ F4, csz c f := sum_le_sum fun f _ => hpos f
      _ = R_act := htsplit.1.symm
  have hR_13 : R_act + 3 + ((c1 - 1) + (c2c - 1) + (csz3 - 1)) ≤ 13 := by
    have hlc := large_count hL hM; have hts : (Triples M).card = R_act + c1 + c2c + csz3 := htsplit.2
    have h1 : 1 ≤ c1 := hpos (is 1); have h2 : 1 ≤ c2c := hpos (is 2); have h3 : 1 ≤ csz3 := hpos (is 3)
    clear * - hlc hts h1 h2 h3; omega
  have hR_csz1 : csz3 = 1 → R_act ≤ 8 := fun h1 => by
    have hF4c : F4.card = 4 := by
      have hu := card_union_of_disjoint hFU.1
      have hU3c : U3.card = 3 := by
        dsimp only [U3]; rw [card_insert_of_notMem (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
          card_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
      change (a1a0_F4 M c A x p0 ∪ {is 1, is 2, is 3}).card = F4.card + U3.card at hu
      rw [hFU.2.1, card_univ, Fintype.card_fin, hU3c] at hu; omega
    calc R_act = ∑ f ∈ F4, csz c f := htsplit.1
      _ ≤ ∑ _f ∈ F4, 2 := sum_le_sum fun f hf => (hcsz3_34 h1).2.2.2 f hf
      _ = 8 := by rw [sum_const, smul_eq_mul, hF4c]
  have hsp126 : sp_act + 6 * (R_act + 3 + ((c1 - 1) + (c2c - 1) + (csz3 - 1))) ≤ 126 := by
    have h126 : sp_act + 6 * (Triples M).card ≤ 126 := sa0_sum_pd_126 hL hM; have hts : (Triples M).card = R_act + c1 + c2c + csz3 := htsplit.2
    have h1 : 1 ≤ c1 := hpos (is 1); have h2 : 1 ≤ c2c := hpos (is 2); have h3 : 1 ≤ csz3 := hpos (is 3)
    clear * - h126 hts h1 h2 h3; omega
  have hP18 : P ≤ 18 := by
    have hp_le : P ≤ ∑ y ∈ Y, ac A y := by
      have hPe : ∑ k : Fin 5, (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = P := by
        rw [sa0_sum_fin5]; dsimp only [P]; rw [← show (EOpt.p o0) = _ from ho_p 0, ← show (EOpt.p o1) = _ from ho_p 1, ← show (EOpt.p o2) = _ from ho_p 2, ← show (EOpt.p o3) = _ from ho_p 3, ← show (EOpt.p o4) = _ from ho_p 4]
      exact hPe ▸ hYS8.2.2.2.2.2.2.1
    have hY24 : ∑ T ∈ RF4, (T.1 ∩ Y).card = 24 - P := by
      have hPe : ∑ k : Fin 5, (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = P := by
        rw [sa0_sum_fin5]; dsimp only [P]; rw [← show (EOpt.p o0) = _ from ho_p 0, ← show (EOpt.p o1) = _ from ho_p 1, ← show (EOpt.p o2) = _ from ho_p 2, ← show (EOpt.p o3) = _ from ho_p 3, ← show (EOpt.p o4) = _ from ho_p 4]
      exact hPe ▸ hYS8.2.2.1
    have hpz_le : ∀ k : Fin 5, (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card ≤ if k.1 = 0 then 2 else 4 := fun k => by
      let S := A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty
      have hinj : Set.InjOn Prod.snd (S : Set Entry) := fun q1 h1 q2 h2 heq => by
        by_contra hne
        exact disjoint_left.mp ((hA.2 q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne).2 heq)
          (mem_filter.mp h1).2.2.1 (mem_filter.mp h2).2.2.1
      rw [← card_image_of_injOn hinj]
      have hF4c : F4.card = 4 := by
        have hu := card_union_of_disjoint hFU.1
        have hU3c : U3.card = 3 := by
          dsimp only [U3]; rw [card_insert_of_notMem (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
            card_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
        change (a1a0_F4 M c A x p0 ∪ {is 1, is 2, is 3}).card = F4.card + U3.card at hu
        rw [hFU.2.1, card_univ, Fintype.card_fin, hU3c] at hu; omega
      split_ifs with hk0
      · have hk' : k = 0 := Fin.ext hk0; subst hk'
        have hi0 : is 0 ∈ F4 := by dsimp only [F4, a1a0_F4, E19H4Absorb7Pd9H3_H2.a1a0_F4]; rw [hp0_eq]; simp
        have hf0m : f0 ∈ F4 := by dsimp only [F4, a1a0_F4]; exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hf0x⟩)
        have hne : is 0 ≠ f0 := fun h => hf0x (h ▸ by rw [hux]; simp)
        have hsub : S.image Prod.snd ⊆ (F4.erase (is 0)).erase f0 := fun col hcol => by
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hcol
          refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, (mem_filter.mp hq).2.1⟩⟩
          · intro hf; exact hf0w0 (mem_union_right _ (mem_pc.mpr ⟨q, (mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1, hf⟩))
          · intro hi; have hqne : q ≠ ({x, ws 0}, is 0) := fun he => by
              obtain ⟨y, hy⟩ := (mem_filter.mp hq).2.2.2
              have hyin : y ∈ ({x, ws 0} : B) := by have hq1 : q.1 = {x, ws 0} := congrArg Prod.fst he; rw [← hq1]; exact (mem_inter.mp hy).1
              rcases (show y = x ∨ y = ws 0 by simpa using hyin) with rfl | rfl
              · exact hxY (mem_inter.mp hy).2
              · exact disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (by rw [hWeq]; simp)
            exact disjoint_left.mp ((hA.2 q (mem_filter.mp hq).1 _ hA0 hqne).2 hi) (mem_filter.mp hq).2.2.1 (by simp)
        exact (card_le_card hsub).trans_eq (by rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hf0m⟩), card_erase_of_mem hi0, hF4c])
      · exact (card_le_card (image_subset_iff.mpr fun q hq => (mem_filter.mp hq).2.1)).trans_eq hF4c
    have h0 := hpz_le 0; have h1 := hpz_le 1; have h2 := hpz_le 2; have h3 := hpz_le 3; have h4 := hpz_le 4
    dsimp only [P]; rw [show (EOpt.p o0) = _ from ho_p 0, show (EOpt.p o1) = _ from ho_p 1, show (EOpt.p o2) = _ from ho_p 2, show (EOpt.p o3) = _ from ho_p 3, show (EOpt.p o4) = _ from ho_p 4]
    dsimp only [F4] at h0 h1 h2 h3 h4; change _ ≤ 2 at h0; change _ ≤ 4 at h1; change _ ≤ 4 at h2; change _ ≤ 4 at h3; change _ ≤ 4 at h4; clear * - h0 h1 h2 h3 h4; omega
  have hmpF5 : mpF ≤ 5 := by
    have hb2n1 : ∀ b : Bool, b2n b ≤ 1 := fun b => by cases b <;> decide
    have h0 := hb2n1 (Nat.blt 0 (EOpt.p o0)); have h1 := hb2n1 (Nat.blt 0 (EOpt.p o1)); have h2 := hb2n1 (Nat.blt 0 (EOpt.p o2))
    have h3 := hb2n1 (Nat.blt 0 (EOpt.p o3)); have h4 := hb2n1 (Nat.blt 0 (EOpt.p o4))
    dsimp only [mpF]; omega
  apply checkULeafV7_sound hDp (c1 := c1) (c2c := c2c) (t1 := t1) (t2 := t2)
    (y0 := y0) (y1 := y1) (y2 := y2) (q4_act := q4_act) (R_act := R_act) (sp_act := sp_act)
    hcsz3_14 hP18 hmpF5 rfl
  ·
    refine ⟨hu3_mf.trans (hu_uh 3), hac3_3_le.trans (ho_ma 3), hu4_mf.trans (hu_uh 4), hac3_4_le.trans (ho_ma 4),
      hpd_cap ac3_3 ac3_4 hac3_3_le hac3_4_le hu3_na_le hu4_na_le,
      fun h1 => by
        have h34 := (hcsz3_34 h1).2.2.1
        have hs3 := residual_split hA (ws 3); have hs4 := residual_split hA (ws 4)
        have hr3 : (EOpt.r o3) ≤ rdeg M A (ws 3) := ho_r 3; have hr4 : (EOpt.r o4) ≤ rdeg M A (ws 4) := ho_r 4
        change ((EOpt.r o3) + ac3_3) + ((EOpt.r o4) + ac3_4) ≤ 6
        clear * - h34 hs3 hs4 hr3 hr4 hac3_3_le hac3_4_le; omega,
      ?_, ?_, ?_, ?_, ?_, fun _ => hfi_sub 0, fun _ => hfi_sub 1, fun _ => hfi_sub 2⟩
    all_goals
      have hneed : ∀ k : Fin 5, needYv fu0 fu1 fu2 fu3 fu4 badE k.1 ≤ (EOpt.freeY (p5 o0 o1 o2 o3 o4 k)) := fun k => by
        have hs := hsolo.2.1 k; have hnw := ho_nw k; have hp := ho_p k; have hfy := ho_freeY k
        have huY_le : uYW m1 m2 k.1 ≤ (if bit m1 k.1 then (B1.1 ∩ Y).card else 0) + (if bit m2 k.1 then (B2.1 ∩ Y).card else 0) := by
          unfold uYW
          have a1 : (if bit m1 k.1 then 3 - pop5 m1 else 0) ≤ (if bit m1 k.1 then (B1.1 ∩ Y).card else 0) := by split_ifs; exact ht1_bd.1; exact le_rfl
          have a2 : (if bit m2 k.1 then 3 - pop5 m2 else 0) ≤ (if bit m2 k.1 then (B2.1 ∩ Y).card else 0) := by split_ifs; exact ht2_bd.1; exact le_rfl
          clear * - a1 a2; omega
        have hs' : needYv fu0 fu1 fu2 fu3 fu4 badE k.1 + (nb (remaining M A) (ws k) ∩ Y).card +
            (A.filter fun q => q.2 ∈ a1a0_F4 M c A x p0 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card +
            ((if bit m1 k.1 then (B1.1 ∩ Y).card else 0) + (if bit m2 k.1 then (B2.1 ∩ Y).card else 0)) ≤ 6 := hs
        change needYv fu0 fu1 fu2 fu3 fu4 badE k.1 ≤ (EOpt.freeY (p5 o0 o1 o2 o3 o4 k))
        clear * - hs' hnw hp hfy huY_le; omega
      first | exact hneed 0 | exact hneed 1 | exact hneed 2 | exact hneed 3 | exact hneed 4
  ·
    have hp := hpos (is 1); rcases hb0_01 with h0 | h1
    · rw [h0]; simp; have hn : ¬ (2 ≤ c1) := fun h => by have := hb0_iff.mpr h; omega
      dsimp only [c1]; omega
    · rw [h1]; simp; exact ⟨hb0_iff.mp h1, hc1_le3⟩
  ·
    have hp := hpos (is 2); rcases hb1_01 with h0 | h1
    · rw [h0]; simp; have hn : ¬ (2 ≤ c2c) := fun h => by have := hb1_iff.mpr h; omega
      dsimp only [c2c]; omega
    · rw [h1]; simp; exact ⟨hb1_iff.mp h1, hc2_le3⟩
  · exact ht1_bd
  · exact ht2_bd
  · exact hR4
  · omega
  · exact hR_csz1
  · exact hR_13
  · exact sa0_sum_pd_even
  · exact E19H4Absorb7Pd9H1.sum_pd_le_72 hL hM
  · exact hsp126
  ·
    dsimp only
    have hRU3_c2 : ∑ T ∈ RU3, (T.1 ∩ Y).card.choose 2 =
        c2 t1 + c2 t2 + (∑ T ∈ (cblk c (is 1)).erase B1, (T.1 ∩ Y).card.choose 2) +
        (∑ T ∈ (cblk c (is 2)).erase B2, (T.1 ∩ Y).card.choose 2) +
        (∑ T ∈ (cblk c (is 3)).erase T0, (T.1 ∩ Y).card.choose 2) := by
      have hb : RU3 = cblk c (is 1) ∪ cblk c (is 2) ∪ cblk c (is 3) := by
        ext T; simp only [RU3, U3, cblk, mem_filter, mem_attach, true_and, mem_union, mem_insert, mem_singleton, or_assoc]
      have hd12 : Disjoint (cblk c (is 1)) (cblk c (is 2)) := disjoint_left.mpr fun T h1 h2 =>
        his_inj.ne (by decide : (1 : Fin 4) ≠ 2) ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hd123 : Disjoint (cblk c (is 1) ∪ cblk c (is 2)) (cblk c (is 3)) := disjoint_union_left.mpr
        ⟨disjoint_left.mpr fun T h1 h2 => his_inj.ne (by decide : (1 : Fin 4) ≠ 3) ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2),
         disjoint_left.mpr fun T h1 h2 => his_inj.ne (by decide : (2 : Fin 4) ≠ 3) ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)⟩
      rw [hb, sum_union hd123, sum_union hd12]
      rw [← add_sum_erase (cblk c (is 1)) _ (mem_filter.mpr ⟨mem_attach _ _, hB1c⟩ : B1 ∈ cblk c (is 1)),
          ← add_sum_erase (cblk c (is 2)) _ (mem_filter.mpr ⟨mem_attach _ _, hB2c⟩ : B2 ∈ cblk c (is 2)),
          ← add_sum_erase (cblk c (is 3)) _ (mem_filter.mpr ⟨mem_attach _ _, hT0c⟩ : T0 ∈ cblk c (is 3))]
      have hT0Y : (T0.1 ∩ Y).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
        rw [mem_inter, hT0] at hv; rcases (show v = x ∨ v = ws 3 ∨ v = ws 4 by simpa using hv.1) with rfl | rfl | rfl
        · exact hxY hv.2
        · exact disjoint_left.mp hdisj_YW hv.2 (by rw [hWeq]; simp)
        · exact disjoint_left.mp hdisj_YW hv.2 (by rw [hWeq]; simp))
      rw [hT0Y, show (0 : Nat).choose 2 = 0 by decide, Nat.zero_add, ← sa0_c2_eq_choose t1, ← sa0_c2_eq_choose t2]
      ac_rfl
    have hRU3_s8 : ∑ T ∈ RU3, (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2 =
        c2 (t1 + pop5 (and5 m1 6)) + c2 (t2 + pop5 (and5 m2 6)) +
        (∑ T ∈ (cblk c (is 1)).erase B1, (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2) +
        (∑ T ∈ (cblk c (is 2)).erase B2, (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2) +
        (∑ T ∈ (cblk c (is 3)).erase T0, (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2) := by
      have hb : RU3 = cblk c (is 1) ∪ cblk c (is 2) ∪ cblk c (is 3) := by
        ext T; simp only [RU3, U3, cblk, mem_filter, mem_attach, true_and, mem_union, mem_insert, mem_singleton, or_assoc]
      have hd12 : Disjoint (cblk c (is 1)) (cblk c (is 2)) := disjoint_left.mpr fun T h1 h2 =>
        his_inj.ne (by decide : (1 : Fin 4) ≠ 2) ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hd123 : Disjoint (cblk c (is 1) ∪ cblk c (is 2)) (cblk c (is 3)) := disjoint_union_left.mpr
        ⟨disjoint_left.mpr fun T h1 h2 => his_inj.ne (by decide : (1 : Fin 4) ≠ 3) ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2),
         disjoint_left.mpr fun T h1 h2 => his_inj.ne (by decide : (2 : Fin 4) ≠ 3) ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)⟩
      rw [hb, sum_union hd123, sum_union hd12]
      rw [← add_sum_erase (cblk c (is 1)) _ (mem_filter.mpr ⟨mem_attach _ _, hB1c⟩ : B1 ∈ cblk c (is 1)),
          ← add_sum_erase (cblk c (is 2)) _ (mem_filter.mpr ⟨mem_attach _ _, hB2c⟩ : B2 ∈ cblk c (is 2)),
          ← add_sum_erase (cblk c (is 3)) _ (mem_filter.mpr ⟨mem_attach _ _, hT0c⟩ : T0 ∈ cblk c (is 3))]
      have hT0S8 : (T0.1 ∩ (Y ∪ {ws 1, ws 2})).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
        rw [mem_inter, hT0] at hv; rcases (show v = x ∨ v = ws 3 ∨ v = ws 4 by simpa using hv.1) with rfl | rfl | rfl
        · rcases mem_union.mp hv.2 with hY' | h12; exact hxY hY'
          rcases (show v = ws 1 ∨ v = ws 2 by simpa using h12) with h | h <;> exact hxW (h ▸ by rw [hWeq]; simp)
        · rcases mem_union.mp hv.2 with hY' | h12; exact disjoint_left.mp hdisj_YW hY' (by rw [hWeq]; simp)
          rcases (show ws 3 = ws 1 ∨ ws 3 = ws 2 by simpa using h12) with h | h
          · exact hws_inj.ne (by decide : (3 : Fin 5) ≠ 1) h
          · exact hws_inj.ne (by decide : (3 : Fin 5) ≠ 2) h
        · rcases mem_union.mp hv.2 with hY' | h12; exact disjoint_left.mp hdisj_YW hY' (by rw [hWeq]; simp)
          rcases (show ws 4 = ws 1 ∨ ws 4 = ws 2 by simpa using h12) with h | h
          · exact hws_inj.ne (by decide : (4 : Fin 5) ≠ 1) h
          · exact hws_inj.ne (by decide : (4 : Fin 5) ≠ 2) h)
      have hpop6 : ∀ (B0 : ↑(Triples M)) (m : Nat), (∀ k : Fin 5, bit m k.1 = decide (ws k ∈ B0.1)) →
          (B0.1 ∩ (Y ∪ {ws 1, ws 2})).card = (B0.1 ∩ Y).card + pop5 (and5 m 6) := fun B0 m hm => by
        have hd : Disjoint (B0.1 ∩ Y) (B0.1 ∩ {ws 1, ws 2}) := disjoint_left.mpr fun v h1 h2 =>
          disjoint_left.mp hdisj_YW (mem_inter.mp h1).2 (by rw [hWeq]; rcases (show v = ws 1 ∨ v = ws 2 by simpa using (mem_inter.mp h2).2) with rfl | rfl <;> simp)
        have heq : B0.1 ∩ (Y ∪ {ws 1, ws 2}) = (B0.1 ∩ Y) ∪ (B0.1 ∩ {ws 1, ws 2}) := inter_union_distrib_left _ _ _
        rw [heq, card_union_of_disjoint hd]
        congr 1
        have h12 : ({ws 1, ws 2} : B).filter (· ∈ B0.1) = B0.1 ∩ {ws 1, ws 2} := by ext v; simp [and_comm]
        rw [← h12, card_filter, sum_pair (hws_inj.ne (by decide : (1 : Fin 5) ≠ 2))]
        have hb6 : ∀ j' : Fin 5, bit (and5 m 6) j'.1 = (bit m j'.1 && bit 6 j'.1) := fun j' => by
          unfold and5; have h := sa0_bit_mk5 (bit m 0 && bit 6 0) (bit m 1 && bit 6 1) (bit m 2 && bit 6 2) (bit m 3 && bit 6 3) (bit m 4 && bit 6 4)
          fin_cases j'; exact h.2.1; exact h.2.2.1; exact h.2.2.2.1; exact h.2.2.2.2.1; exact h.2.2.2.2.2
        unfold pop5
        rw [show bit (and5 m 6) 0 = (bit m 0 && bit 6 0) from hb6 0, show bit (and5 m 6) 1 = (bit m 1 && bit 6 1) from hb6 1,
            show bit (and5 m 6) 2 = (bit m 2 && bit 6 2) from hb6 2, show bit (and5 m 6) 3 = (bit m 3 && bit 6 3) from hb6 3,
            show bit (and5 m 6) 4 = (bit m 4 && bit 6 4) from hb6 4,
            show bit m 1 = _ from hm 1, show bit m 2 = _ from hm 2]
        by_cases h1 : ws 1 ∈ B0.1 <;> by_cases h2 : ws 2 ∈ B0.1 <;> simp [h1, h2, b2n, bit, pow2]
      rw [hT0S8, show (0 : Nat).choose 2 = 0 by decide, Nat.zero_add,
          hpop6 B1 m1 hm1_bit, hpop6 B2 m2 hm2_bit, ← sa0_c2_eq_choose, ← sa0_c2_eq_choose]
      dsimp only [t1, t2]; ac_rfl
    have hy0_bd : (if bit csz2 0 then t2m0 else 0) ≤ y0 ∧ y0 ≤ (if bit csz2 0 then maxN t2m0 (minN (if c1 == 2 then 4 else 6) (rq0 - t1)) else 0) ∧ y0 ≤ yEx0 := by
      dsimp only [y0]; by_cases hb : bit csz2 0 = true
      · simp only [hb, ↓reduceIte]
        have h1 := hev0.2.1; have h2 := hev0.2.2.1
        have h2' : yEx0 ≤ if c1 == 2 then 4 else 6 := by
          have hc1_ge2 : 2 ≤ c1 := of_decide_eq_true (hcsz2_bits.1.symm.trans hb)
          have hne1 : (csz c (is 1) == 1) = false := beq_eq_false_iff_ne.mpr (by dsimp only [c1] at hc1_ge2; omega)
          simpa only [hne1, Bool.false_eq_true, ↓reduceIte] using h2
        rw [minN_eq, maxN_eq, maxN_eq, minN_eq]; exact ⟨le_min h1 (le_max_left _ _), min_max_le_max_min h2', min_le_left _ _⟩
      · simp only [hb, ↓reduceIte]; exact ⟨le_rfl, le_rfl, Nat.zero_le _⟩
    have hy1_bd : (if bit csz2 1 then t2m1 else 0) ≤ y1 ∧ y1 ≤ (if bit csz2 1 then maxN t2m1 (minN (if c2c == 2 then 4 else 6) (rq1 - t2)) else 0) ∧ y1 ≤ yEx1 := by
      dsimp only [y1]; by_cases hb : bit csz2 1 = true
      · simp only [hb, ↓reduceIte]
        have h1 := hev1.2.1; have h2 := hev1.2.2.1
        have h2' : yEx1 ≤ if c2c == 2 then 4 else 6 := by
          have hc2_ge2 : 2 ≤ c2c := of_decide_eq_true (hcsz2_bits.2.1.symm.trans hb)
          have hne1 : (csz c (is 2) == 1) = false := beq_eq_false_iff_ne.mpr (by dsimp only [c2c] at hc2_ge2; omega)
          simpa only [hne1, Bool.false_eq_true, ↓reduceIte] using h2
        rw [minN_eq, maxN_eq, maxN_eq, minN_eq]; exact ⟨le_min h1 (le_max_left _ _), min_max_le_max_min h2', min_le_left _ _⟩
      · simp only [hb, ↓reduceIte]; exact ⟨le_rfl, le_rfl, Nat.zero_le _⟩
    have hy2_bd : (if bit csz2 2 then t2m2 else 0) ≤ y2 ∧ y2 ≤ (if bit csz2 2 then maxN t2m2 (minN (if csz3 == 2 then 4 else 6) rq2) else 0) ∧ y2 ≤ yEx2 := by
      dsimp only [y2]; by_cases hb : bit csz2 2 = true
      · simp only [hb, ↓reduceIte]
        have h1 := hev2.2.1; have h2 := hev2.2.2.1
        have h2' : yEx2 ≤ if csz3 == 2 then 4 else 6 := by
          have hc3_ge2 : 2 ≤ csz3 := of_decide_eq_true (hcsz2_bits.2.2.symm.trans hb)
          have hne1 : (csz c (is 3) == 1) = false := beq_eq_false_iff_ne.mpr (by dsimp only [csz3] at hc3_ge2; omega)
          simpa only [hne1, Bool.false_eq_true, ↓reduceIte] using h2
        rw [minN_eq, maxN_eq, maxN_eq, minN_eq]; exact ⟨le_min h1 (le_max_left _ _), min_max_le_max_min h2', min_le_left _ _⟩
      · simp only [hb, ↓reduceIte]; exact ⟨le_rfl, le_rfl, Nat.zero_le _⟩
    have hc2_y0 := hev0.2.2.2.2.2 y0 hy0_bd.2.2
    have hc2_y1 := hev1.2.2.2.2.2 y1 hy1_bd.2.2
    have hc2_y2 := hev2.2.2.2.2.2 y2 hy2_bd.2.2
    have hc2_t0 := hev0.2.2.2.2.2 t2m0 hev0.2.1
    have hc2_t1 := hev1.2.2.2.2.2 t2m1 hev1.2.1
    have hc2_t2 := hev2.2.2.2.2.2 t2m2 hev2.2.1
    have hcov_card : ∀ j : Fin 3, (Y.filter fun y => is ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ∈ used c A y).card ≤ 6 := fun j =>
      (card_le_card (filter_subset _ _)).trans_eq hYcard
    have hcov0 := hYU3.1 0; have hcov1 := hYU3.1 1; have hcov2 := hYU3.1 2
    have hrq0 := hrq 0; have hrq1 := hrq 1; have hrq2 := hrq 2
    have hAWU_le : ∀ j : Fin 3,
        (A.filter fun q => q.2 = is ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card ≤ _ := hYU3.2.2.1
    have hAYU_split : AYU.card =
        (A.filter fun q => q.2 = is 1 ∧ q.1 ⊆ Y).card +
        (A.filter fun q => q.2 = is 2 ∧ q.1 ⊆ Y).card +
        (A.filter fun q => q.2 = is 3 ∧ q.1 ⊆ Y).card := by
      have heq : AYU = (A.filter fun q => q.2 = is 1 ∧ q.1 ⊆ Y) ∪ (A.filter fun q => q.2 = is 2 ∧ q.1 ⊆ Y) ∪ (A.filter fun q => q.2 = is 3 ∧ q.1 ⊆ Y) := by
        ext q; simp only [AYU, U3, mem_filter, mem_union, mem_insert, mem_singleton]
        exact ⟨fun ⟨h1, h2, h3⟩ => by rcases h2 with h2 | h2 | h2; exact Or.inl (Or.inl ⟨h1, h2, h3⟩); exact Or.inl (Or.inr ⟨h1, h2, h3⟩); exact Or.inr ⟨h1, h2, h3⟩, fun h => by rcases h with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩; exact ⟨h1, Or.inl h2, h3⟩; exact ⟨h1, Or.inr (Or.inl h2), h3⟩; exact ⟨h1, Or.inr (Or.inr h2), h3⟩⟩
      have hd12 : Disjoint (A.filter fun q => q.2 = is 1 ∧ q.1 ⊆ Y) (A.filter fun q => q.2 = is 2 ∧ q.1 ⊆ Y) :=
        disjoint_left.mpr fun q h1 h2 => his_inj.ne (by decide : (1 : Fin 4) ≠ 2) ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
      have hd123 : Disjoint ((A.filter fun q => q.2 = is 1 ∧ q.1 ⊆ Y) ∪ (A.filter fun q => q.2 = is 2 ∧ q.1 ⊆ Y)) (A.filter fun q => q.2 = is 3 ∧ q.1 ⊆ Y) :=
        disjoint_union_left.mpr ⟨disjoint_left.mpr fun q h1 h2 => his_inj.ne (by decide : (1 : Fin 4) ≠ 3) ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1),
          disjoint_left.mpr fun q h1 h2 => his_inj.ne (by decide : (2 : Fin 4) ≠ 3) ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)⟩
      rw [heq, card_union_of_disjoint hd123, card_union_of_disjoint hd12]
    have hAYU_le_yRem :
        (A.filter fun q => q.2 = is 1 ∧ q.1 ⊆ Y).card +
        (A.filter fun q => q.2 = is 2 ∧ q.1 ⊆ Y).card +
        (A.filter fun q => q.2 = is 3 ∧ q.1 ⊆ Y).card ≤
        15 - ((c2 t1 + c2 t2) + ((if c1 == 1 then 0 else if c1 == 4 then 3 else if c1 == 2 then c2 y0 else minC2_2 y0) +
              (if c2c == 1 then 0 else if c2c == 4 then 3 else if c2c == 2 then c2 y1 else minC2_2 y1) +
              (if csz3 == 1 then 0 else if csz3 == 4 then 3 else if csz3 == 2 then c2 y2 else minC2_2 y2))) - q4_act := by
      have h15 := hYS8.1; rw [hRU3_c2, hAYU_split] at h15
      have hc0 := hc2_y0.1; have hc1' := hc2_y1.1; have hc2' := hc2_y2.1
      have h15' : (c2 t1 + c2 t2 + (∑ T ∈ (cblk c (is 1)).erase B1, (T.1 ∩ Y).card.choose 2) + (∑ T ∈ (cblk c (is 2)).erase B2, (T.1 ∩ Y).card.choose 2) + (∑ T ∈ (cblk c (is 3)).erase T0, (T.1 ∩ Y).card.choose 2)) + q4_act + ((A.filter fun q => q.2 = is 1 ∧ q.1 ⊆ Y).card + (A.filter fun q => q.2 = is 2 ∧ q.1 ⊆ Y).card + (A.filter fun q => q.2 = is 3 ∧ q.1 ⊆ Y).card) ≤ 15 := h15
      dsimp only [c1, c2c, csz3] at hc0 hc1' hc2' ⊢; clear * - h15' hc0 hc1' hc2'; omega
    have hdf0 : rq0 - t1 - y0 ≤ (A.filter fun q => q.2 = is 1 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 1 ∧ q.1 ⊆ Y).card := by
      change (Y.filter fun y => is 1 ∈ used c A y).card = t1 + yEx0 + (A.filter fun q => q.2 = is 1 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 1 ∧ q.1 ⊆ Y).card at hcov0
      dsimp only [y0]; split_ifs with hb
      · rw [minN_eq, maxN_eq]; have hr0 : rq0 ≤ (Y.filter fun y => is 1 ∈ used c A y).card := hrq0; clear * - hcov0 hr0; omega
      · have hc1_1 : c1 = 1 := hcsz2_f 0 (Bool.eq_false_iff.mpr hb)
        have hy0_z : yEx0 = 0 := by have h2 := hev0.2.2.1; dsimp only [c1] at hc1_1; simp only [hc1_1, beq_self_eq_true, ↓reduceIte, Nat.le_zero] at h2; exact h2
        have hr0 : rq0 ≤ (Y.filter fun y => is 1 ∈ used c A y).card := hrq0; clear * - hcov0 hr0 hy0_z; omega
    have hdf1 : rq1 - t2 - y1 ≤ (A.filter fun q => q.2 = is 2 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 2 ∧ q.1 ⊆ Y).card := by
      change (Y.filter fun y => is 2 ∈ used c A y).card = t2 + yEx1 + (A.filter fun q => q.2 = is 2 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 2 ∧ q.1 ⊆ Y).card at hcov1
      dsimp only [y1]; split_ifs with hb
      · rw [minN_eq, maxN_eq]; have hr1 : rq1 ≤ (Y.filter fun y => is 2 ∈ used c A y).card := hrq1; clear * - hcov1 hr1; omega
      · have hc2_1 : c2c = 1 := hcsz2_f 1 (Bool.eq_false_iff.mpr hb)
        have hy1_z : yEx1 = 0 := by have h2 := hev1.2.2.1; dsimp only [c2c] at hc2_1; simp only [hc2_1, beq_self_eq_true, ↓reduceIte, Nat.le_zero] at h2; exact h2
        have hr1 : rq1 ≤ (Y.filter fun y => is 2 ∈ used c A y).card := hrq1; clear * - hcov1 hr1 hy1_z; omega
    have hdf2 : rq2 - y2 ≤ (A.filter fun q => q.2 = is 3 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 3 ∧ q.1 ⊆ Y).card := by
      change (Y.filter fun y => is 3 ∈ used c A y).card = 0 + yEx2 + (A.filter fun q => q.2 = is 3 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 3 ∧ q.1 ⊆ Y).card at hcov2
      dsimp only [y2]; split_ifs with hb
      · rw [minN_eq, maxN_eq]; have hr2 : rq2 ≤ (Y.filter fun y => is 3 ∈ used c A y).card := hrq2; clear * - hcov2 hr2; omega
      · have hc3_1 : csz3 = 1 := hcsz2_f 2 (Bool.eq_false_iff.mpr hb)
        have hy2_z : yEx2 = 0 := by have h2 := hev2.2.2.1; dsimp only [csz3] at hc3_1; simp only [hc3_1, beq_self_eq_true, ↓reduceIte, Nat.le_zero] at h2; exact h2
        have hr2 : rq2 ≤ (Y.filter fun y => is 3 ∈ used c A y).card := hrq2; clear * - hcov2 hr2 hy2_z; omega
    have hdef_le :
        maxN (if !bit csz2 0 then forcedAYc fu0 fu1 fu2 fu3 fu4 badE 0 else 0) (rq0 - t1 - y0) +
        maxN (if !bit csz2 1 then forcedAYc fu0 fu1 fu2 fu3 fu4 badE 1 else 0) (rq1 - t2 - y1) +
        maxN (if !bit csz2 2 then forcedAYc fu0 fu1 fu2 fu3 fu4 badE 2 else 0) (rq2 - y2) ≤
        ∑ y ∈ Y, (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card := by
      rw [hYU3.2.1]
      have hf0 := hsolo.2.2 0; have hf1 := hsolo.2.2 1; have hf2 := hsolo.2.2 2
      simp only [maxN_eq]
      have b0' : (if !bit csz2 0 then forcedAYc fu0 fu1 fu2 fu3 fu4 badE 0 else 0) ≤
          (A.filter fun q => q.2 = is 1 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card := by split_ifs; exact hf0; exact Nat.zero_le _
      have b1' : (if !bit csz2 1 then forcedAYc fu0 fu1 fu2 fu3 fu4 badE 1 else 0) ≤
          (A.filter fun q => q.2 = is 2 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card := by split_ifs; exact hf1; exact Nat.zero_le _
      have b2' : (if !bit csz2 2 then forcedAYc fu0 fu1 fu2 fu3 fu4 badE 2 else 0) ≤
          (A.filter fun q => q.2 = is 3 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card := by split_ifs; exact hf2; exact Nat.zero_le _
      change _ ≤ (A.filter fun q => q.2 = is 1 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + (A.filter fun q => q.2 = is 2 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + (A.filter fun q => q.2 = is 3 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * ((A.filter fun q => q.2 = is 1 ∧ q.1 ⊆ Y).card + (A.filter fun q => q.2 = is 2 ∧ q.1 ⊆ Y).card + (A.filter fun q => q.2 = is 3 ∧ q.1 ⊆ Y).card)
      clear * - b0' b1' b2' hdf0 hdf1 hdf2; omega
    have hpop1_le :
        let pop1One (uV nwV pV : Nat) : Nat := if pop3 uV == 1 && Nat.blt 0 nwV then nwV * (3 - (mpF - b2n (Nat.blt 0 pV))) else 0
        maxN (pop1One (UOpt.u u0) (EOpt.nw o0) (EOpt.p o0)) (maxN (pop1One (UOpt.u u1) (EOpt.nw o1) (EOpt.p o1)) (maxN (pop1One (UOpt.u u2) (EOpt.nw o2) (EOpt.p o2)) (maxN (pop1One (UOpt.u u3) (EOpt.nw o3) (EOpt.p o3)) (pop1One (UOpt.u u4) (EOpt.nw o4) (EOpt.p o4))))) ≤
        ∑ y ∈ Y, (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card := by
      intro pop1One
      have hpk : ∀ k : Fin 5, pop1One (p5 (UOpt.u u0) (UOpt.u u1) (UOpt.u u2) (UOpt.u u3) (UOpt.u u4) k)
          (match k.1 with | 0 => (EOpt.nw o0) | 1 => (EOpt.nw o1) | 2 => (EOpt.nw o2) | 3 => (EOpt.nw o3) | _ => (EOpt.nw o4))
          (match k.1 with | 0 => (EOpt.p o0) | 1 => (EOpt.p o1) | 2 => (EOpt.p o2) | 3 => (EOpt.p o3) | _ => (EOpt.p o4)) ≤
          ∑ y ∈ Y, (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card := fun k =>
        subA0_pop1_U3 hM hc hA hmin hws_inj his_inj hYeq hWeq hdisj_YW hxW hun_V hp0_eq hux hF4_sub_Y hnoAY hno_xY
          (fun k' => by fin_cases k' <;> exact (ho_p _).symm) k
          (by fin_cases k; exact hu_u 0; exact hu_u 1; exact hu_u 2; exact hu_u 3; exact hu_u 4) (by fin_cases k; exact ho_nw 0; exact ho_nw 1; exact ho_nw 2; exact ho_nw 3; exact ho_nw 4) (by fin_cases k <;> rfl)
      simp only [maxN_eq]
      exact max_le (hpk 0) (max_le (hpk 1) (max_le (hpk 2) (max_le (hpk 3) (hpk 4))))
    have htdF_k : ∀ k : Fin 5,
        ((Triples M).attach.filter fun T => c T ∈ F4 ∧ ws k ∈ T.1).card ≤
        (let ba := if Nat.blt k.1 3 then 1 else 0
         let rd := (EOpt.r (p5 o0 o1 o2 o3 o4 k))
         let ac3v := match k.1 with | 0 => (UOpt.na u0) | 1 => (UOpt.na u1) | 2 => (UOpt.na u2) | 3 => ac3_3 | _ => ac3_4
         let maV := (EOpt.ma (p5 o0 o1 o2 o3 o4 k))
         let pV := (EOpt.p (p5 o0 o1 o2 o3 o4 k))
         let qdV := qdW m1 m2 k.1
         let uV := match k.1 with | 0 => (UOpt.u u0) | 1 => (UOpt.u u1) | 2 => (UOpt.u u2) | 3 => (UOpt.u u3) | _ => (UOpt.u u4)
         let mxTd := (11 - rd - ac3v - qdV) / 2
         let extraU := pop3 (diff3 uV (buW m1 m2 k.1))
         let maxAU := minN extraU (maV - ba - pV)
         let tdFv := mxTd - (td0W m1 m2 k.1 + (extraU - maxAU))
         if k.1 = 0 then minN 2 tdFv else tdFv) := fun k =>
      subA0_tdF_bound hM hc hA hws_inj his_inj hWeq hdisj_YW hxY hxW hp0_eq hux ⟨f0, hf0x, hf0w0⟩
        hA0 hA1 hA2 hT0 hT0c hB1c hB2c hm1_bit hm2_bit k
        (ho_r k) (by fin_cases k; exact hu_na 0; exact hu_na 1; exact hu_na 2; exact hac3_3_le; exact hac3_4_le)
        (ho_ma k) (ho_p k) (ho_qd k) (hu_bit k)
    have hpd_sum_eq : pdA + (exPd + (ac3_3 - (UOpt.na u3)) + (ac3_4 - (UOpt.na u4))) =
        ((EOpt.r o0) + (UOpt.na u0)) + ((EOpt.r o1) + (UOpt.na u1)) + ((EOpt.r o2) + (UOpt.na u2)) + ((EOpt.r o3) + ac3_3) + ((EOpt.r o4) + ac3_4) +
        ((EOpt.nw o0) + (EOpt.nw o1) + (EOpt.nw o2) + (EOpt.nw o3) + (EOpt.nw o4)) + P := by
      have p0 := ho_pd_eq 0; have p1 := ho_pd_eq 1; have p2 := ho_pd_eq 2; have p3 := ho_pd_eq 3; have p4 := ho_pd_eq 4
      have d0 := hu_dPd 0; have d1 := hu_dPd 1; have d2 := hu_dPd 2; have d3 := hu_dPd 3; have d4 := hu_dPd 4
      have g0 := hu_na_ge 0; have g1 := hu_na_ge 1; have g2 := hu_na_ge 2; have g3 := hu_na_ge 3; have g4 := hu_na_ge 4
      change (EOpt.pd o0) = (EOpt.r o0) + (EOpt.acM o0) + (EOpt.nw o0) + (EOpt.p o0) at p0; change (EOpt.pd o1) = (EOpt.r o1) + (EOpt.acM o1) + (EOpt.nw o1) + (EOpt.p o1) at p1
      change (EOpt.pd o2) = (EOpt.r o2) + (EOpt.acM o2) + (EOpt.nw o2) + (EOpt.p o2) at p2; change (EOpt.pd o3) = (EOpt.r o3) + (EOpt.acM o3) + (EOpt.nw o3) + (EOpt.p o3) at p3; change (EOpt.pd o4) = (EOpt.r o4) + (EOpt.acM o4) + (EOpt.nw o4) + (EOpt.p o4) at p4
      change (UOpt.dPd u0) = (UOpt.na u0) - (EOpt.acM o0) at d0; change (UOpt.dPd u1) = (UOpt.na u1) - (EOpt.acM o1) at d1; change (UOpt.dPd u2) = (UOpt.na u2) - (EOpt.acM o2) at d2; change (UOpt.dPd u3) = (UOpt.na u3) - (EOpt.acM o3) at d3; change (UOpt.dPd u4) = (UOpt.na u4) - (EOpt.acM o4) at d4
      change (EOpt.acM o0) ≤ (UOpt.na u0) at g0; change (EOpt.acM o1) ≤ (UOpt.na u1) at g1; change (EOpt.acM o2) ≤ (UOpt.na u2) at g2; change (EOpt.acM o3) ≤ (UOpt.na u3) at g3; change (EOpt.acM o4) ≤ (UOpt.na u4) at g4
      dsimp only [pdA, exPd, P]; clear * - p0 p1 p2 p3 p4 d0 d1 d2 d3 d4 g0 g1 g2 g3 g4 hu3_na_le hu4_na_le; omega
    have hsp_split : sp_act = 9 + (∑ y ∈ Y, pd M y) + (pd M (ws 0) + pd M (ws 1) + pd M (ws 2) + pd M (ws 3) + pd M (ws 4)) := by
      have hdisj_xYW : Disjoint (insert x Y) W := disjoint_insert_left.mpr ⟨hxW, hdisj_YW⟩
      have h1 : ∑ v : V, pd M v = (∑ v ∈ insert x Y, pd M v) + ∑ w ∈ W, pd M w := by rw [← sum_union hdisj_xYW, hun_V]
      dsimp only [sp_act]; rw [h1, sum_insert hxY, hpdx, sa0_sum_W hws_inj hWeq]
    let tdFOf (v rd ac3v maV pV td0V qdV buV uV : Nat) : Nat :=
      let ba := if Nat.blt v 3 then 1 else 0; let mxTd := (11 - rd - ac3v - qdV) / 2
      let extraU := pop3 (diff3 uV buV); let maxAU := minN extraU (maV - ba - pV)
      mxTd - (td0V + (extraU - maxAU))
    let tdF0 := minN 2 (tdFOf 0 (EOpt.r o0) (UOpt.na u0) (EOpt.ma o0) (EOpt.p o0) td0_0 qd0 bu0 (UOpt.u u0))
    let tdF1 := tdFOf 1 (EOpt.r o1) (UOpt.na u1) (EOpt.ma o1) (EOpt.p o1) td0_1 qd1 bu1 (UOpt.u u1)
    let tdF2 := tdFOf 2 (EOpt.r o2) (UOpt.na u2) (EOpt.ma o2) (EOpt.p o2) td0_2 qd2 bu2 (UOpt.u u2)
    let tdF3 := tdFOf 3 (EOpt.r o3) ac3_3 (EOpt.ma o3) (EOpt.p o3) td0_3 qd3 bu3 (UOpt.u u3)
    let tdF4 := tdFOf 4 (EOpt.r o4) ac3_4 (EOpt.ma o4) (EOpt.p o4) td0_4 qd4 bu4 (UOpt.u u4)
    let blkW := b2n (tdF0 == 0) + b2n (tdF1 == 0) * 2 + b2n (tdF2 == 0) * 4 + b2n (tdF3 == 0) * 8 + b2n (tdF4 == 0) * 16
    let curMc := if (!bit csz2 0 && Nat.ble (pop5 m1 + t1 - pop5 (and5 m1 blkW)) 2) ||
                    (!bit csz2 1 && Nat.ble (pop5 m2 + t2 - pop5 (and5 m2 blkW)) 2) then 2 else maxCszF
    have hcurMc_le : ∀ f ∈ F4, csz c f ≤ curMc := by
      dsimp only [curMc]; split_ifs with hc2'
      · apply subA0_curMc2_R8 hM hno6 hc hbal hA hws_inj his_inj hWeq hdisj_YW hxY hxW hun_V hp0_eq hux hT0 hT0c hB1c hB2c htdx hT0_only_x
          hm1_bit hm2_bit hm1_pop hm2_pop rfl rfl (hcsz2_f 0) (hcsz2_f 1)
          (fun k hbk => by
            have hmk := sa0_bit_mk5 (tdF0 == 0) (tdF1 == 0) (tdF2 == 0) (tdF3 == 0) (tdF4 == 0)
            have htk := htdF_k k
            fin_cases k
            · rw [hmk.2.1, beq_iff_eq] at hbk; simp only [Fin.val_zero, ↓reduceIte] at htk; change _ ≤ tdF0 at htk; exact Nat.eq_zero_of_le_zero (hbk ▸ htk)
            · rw [hmk.2.2.1, beq_iff_eq] at hbk; simp only [Fin.val_one, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at htk; change _ ≤ tdF1 at htk; exact Nat.eq_zero_of_le_zero (hbk ▸ htk)
            · rw [hmk.2.2.2.1, beq_iff_eq] at hbk; simp only [Fin.val_two, show (2 : Nat) ≠ 0 by decide, ↓reduceIte] at htk; change _ ≤ tdF2 at htk; exact Nat.eq_zero_of_le_zero (hbk ▸ htk)
            · rw [hmk.2.2.2.2.1, beq_iff_eq] at hbk; simp only [show (3 : Fin 5).1 ≠ 0 by decide, ↓reduceIte] at htk; change _ ≤ tdF3 at htk; exact Nat.eq_zero_of_le_zero (hbk ▸ htk)
            · rw [hmk.2.2.2.2.2, beq_iff_eq] at hbk; simp only [show (4 : Fin 5).1 ≠ 0 by decide, ↓reduceIte] at htk; change _ ≤ tdF4 at htk; exact Nat.eq_zero_of_le_zero (hbk ▸ htk))
          (Or.inr hc2')
      · exact hF4_le_max
    have hcurMc_23 : curMc = 2 ∨ curMc = 3 := by dsimp only [curMc, maxCszF]; split_ifs <;> simp
    have hcurMc2_8 : curMc = 2 → R_act ≤ 8 := fun h2 => by
      have hF4c : F4.card = 4 := by
        have hu := card_union_of_disjoint hFU.1
        have hU3c : U3.card = 3 := by
          dsimp only [U3]; rw [card_insert_of_notMem (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
            card_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
        change (a1a0_F4 M c A x p0 ∪ {is 1, is 2, is 3}).card = F4.card + U3.card at hu
        rw [hFU.2.1, card_univ, Fintype.card_fin, hU3c] at hu; omega
      calc R_act = ∑ f ∈ F4, csz c f := htsplit.1
        _ ≤ ∑ _f ∈ F4, 2 := sum_le_sum fun f hf => h2 ▸ hcurMc_le f hf
        _ = 8 := by rw [sum_const, smul_eq_mul, hF4c]
    have htbl_any : ∀ mc : Nat, (mc = 2 ∨ mc = 3) → (∀ f ∈ F4, csz c f ≤ mc) → tbl4A0E0 mc mpF P R_act ≤ q4_act := fun mc hmc hfm => by
      obtain ⟨f1, f2, f3, hf12, hf13, hf23, hF0_eq⟩ := sa0_F0_card3 his_inj hux
      have hF4_eq : F4 = {is 0, f1, f2, f3} := by
        ext f; rw [show (f ∈ F4) ↔ f ≠ is 1 ∧ f ≠ is 2 ∧ f ≠ is 3 from hFU.2.2 f]; have hm0 : f ∈ ({f1, f2, f3} : Finset I) ↔ f ∉ ({is 0, is 1, is 2, is 3} : Finset I) := (by rw [← hF0_eq, ← hux, mem_sdiff]; simp); simp only [mem_insert, mem_singleton] at hm0 ⊢; exact ⟨fun ⟨h1, h2, h3⟩ => if h0 : f = is 0 then Or.inl h0 else Or.inr (hm0.mpr fun h => by rcases h with rfl | rfl | rfl | rfl; exact h0 rfl; exact h1 rfl; exact h2 rfl; exact h3 rfl), fun h => by rcases h with rfl | hf'; exact ⟨his_inj.ne (by decide), his_inj.ne (by decide), his_inj.ne (by decide)⟩; have hn := hm0.mp hf'; exact ⟨fun h => hn (Or.inr (Or.inl h)), fun h => hn (Or.inr (Or.inr (Or.inl h))), fun h => hn (Or.inr (Or.inr (Or.inr h)))⟩⟩
      have hne01 : is 0 ≠ f1 := fun h => (mem_sdiff.mp (hF0_eq.symm ▸ by simp : f1 ∈ univ \ used c A x)).2 (h ▸ by rw [hux]; simp)
      have hne02 : is 0 ≠ f2 := fun h => (mem_sdiff.mp (hF0_eq.symm ▸ by simp : f2 ∈ univ \ used c A x)).2 (h ▸ by rw [hux]; simp)
      have hne03 : is 0 ≠ f3 := fun h => (mem_sdiff.mp (hF0_eq.symm ▸ by simp : f3 ∈ univ \ used c A x)).2 (h ▸ by rw [hux]; simp)
      have hcol_bd : ∀ f ∈ F4,
          let pf := (A.filter fun q => q.2 = f ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card
          pf ≤ mpF ∧ 1 ≤ csz c f ∧ csz c f ≤ mc ∧ 2 * pf + 3 * csz c f ≤ 11 ∧
          minC2F (6 - pf) (csz c f) (5 - pf) ≤ ∑ T ∈ cblk c f, (T.1 ∩ Y).card.choose 2 := fun f hf => by
        have hcs := subA0_col_c2_and_s8 hDp hL hM hc hpos hA hws_inj hYcard hWeq hdisj_YW hxY hxW hun_V
          (fun y hy => hF4_sub_Y y hy hf) (fun q hqA hqf => hnoAY q hqA (hqf ▸ hf)) hno_xY
          (hno_x_ne3 f (fun he => disjoint_left.mp hFU.1 hf (by rw [he]; simp))) (hF4_le3 f hf)
        have hpf_le_mp : (A.filter fun q => q.2 = f ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card ≤ mpF := by
          let Qf := A.filter fun q => q.2 = f ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty
          let Wpos := (univ : Finset (Fin 5)).filter fun k => 0 < (EOpt.p (p5 o0 o1 o2 o3 o4 k))
          have hWpos_card : Wpos.card = mpF := by
            rw [card_filter, sa0_sum_fin5]; dsimp only [mpF]; unfold b2n
            simp only [Nat.blt_eq]; rfl
          have hexW : ∀ q ∈ Qf, ∃ k : Fin 5, ws k ∈ q.1 ∧ k ∈ Wpos := fun q hq => by
            obtain ⟨hqA, hqf, ⟨w, hw⟩, hqY⟩ := mem_filter.mp hq
            have hwW := (mem_inter.mp hw).2; rw [hWeq] at hwW
            have hexk : ∃ k : Fin 5, ws k = w := by
              rcases (show w = ws 0 ∨ w = ws 1 ∨ w = ws 2 ∨ w = ws 3 ∨ w = ws 4 by simpa using hwW) with rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
              · exact ⟨2, rfl⟩
              · exact ⟨3, rfl⟩
              · exact ⟨4, rfl⟩
            obtain ⟨k, rfl⟩ := hexk
            refine ⟨k, (mem_inter.mp hw).1, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
            rw [ho_p k]; exact card_pos.mpr ⟨q, mem_filter.mpr ⟨hqA, hqf ▸ hf, (mem_inter.mp hw).1, hqY⟩⟩
          rw [← hWpos_card]
          exact card_le_card_of_injOn (fun q => if h : q ∈ Qf then (hexW q h).choose else 0)
            (fun q hq => by dsimp only; have hq' : q ∈ Qf := hq; rw [dif_pos hq']; exact Finset.mem_coe.mpr (hexW q hq').choose_spec.2)
            (fun q1 h1 q2 h2 heq => by
              dsimp only at heq; have h1' : q1 ∈ Qf := h1; have h2' : q2 ∈ Qf := h2; rw [dif_pos h1', dif_pos h2'] at heq
              by_contra hne
              have hw1 := (hexW q1 h1').choose_spec.1; have hw2 := (hexW q2 h2').choose_spec.1
              rw [← heq] at hw2
              exact disjoint_left.mp ((hA.2 q1 (mem_filter.mp h1').1 q2 (mem_filter.mp h2').1 hne).2
                ((mem_filter.mp h1').2.1.trans (mem_filter.mp h2').2.1.symm)) hw1 hw2)
        exact ⟨hpf_le_mp, hpos f, hfm f hf, hcs.2.2.1, hcs.2.2.2⟩
      have h0 := hcol_bd (is 0) (by rw [hF4_eq]; simp)
      have h1 := hcol_bd f1 (by rw [hF4_eq]; simp)
      have h2 := hcol_bd f2 (by rw [hF4_eq]; simp)
      have h3 := hcol_bd f3 (by rw [hF4_eq]; simp)
      have hpSum : (A.filter fun q => q.2 = is 0 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card +
          (A.filter fun q => q.2 = f1 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card +
          (A.filter fun q => q.2 = f2 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card +
          (A.filter fun q => q.2 = f3 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card = P := by
        let Qall := A.filter fun q => q.2 ∈ F4 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty
        have hbyF : Qall.card = ∑ f ∈ F4, (A.filter fun q => q.2 = f ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card := by
          have hb : Qall = F4.biUnion fun f => A.filter fun q => q.2 = f ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty := by
            ext q; simp only [Qall, mem_filter, mem_biUnion]
            exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨q.2, h2, h1, rfl, h3, h4⟩, fun ⟨f, hf, h1, heq, h3, h4⟩ => ⟨h1, heq ▸ hf, h3, h4⟩⟩
          rw [hb, card_biUnion (fun a _ b _ hne => disjoint_left.mpr fun q ha hb => hne ((mem_filter.mp ha).2.1.symm.trans (mem_filter.mp hb).2.1))]
        have hbyW : Qall.card = ∑ k : Fin 5, (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card := by
          have hb : Qall = (univ : Finset (Fin 5)).biUnion fun k => A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty := by
            ext q; simp only [Qall, mem_filter, mem_biUnion, mem_univ, true_and]
            constructor
            · rintro ⟨h1, h2, ⟨w, hw⟩, h4⟩
              have hwW := (mem_inter.mp hw).2; rw [hWeq] at hwW
              rcases (show w = ws 0 ∨ w = ws 1 ∨ w = ws 2 ∨ w = ws 3 ∨ w = ws 4 by simpa using hwW) with rfl | rfl | rfl | rfl | rfl
              · exact ⟨0, h1, h2, (mem_inter.mp hw).1, h4⟩
              · exact ⟨1, h1, h2, (mem_inter.mp hw).1, h4⟩
              · exact ⟨2, h1, h2, (mem_inter.mp hw).1, h4⟩
              · exact ⟨3, h1, h2, (mem_inter.mp hw).1, h4⟩
              · exact ⟨4, h1, h2, (mem_inter.mp hw).1, h4⟩
            · rintro ⟨k, h1, h2, hwk, h4⟩; exact ⟨h1, h2, ⟨ws k, mem_inter.mpr ⟨hwk, by rw [hWeq]; fin_cases k <;> simp⟩⟩, h4⟩
          rw [hb, card_biUnion (fun k1 _ k2 _ hne => disjoint_left.mpr fun q h1 h2 => by
            obtain ⟨y, hy⟩ := (mem_filter.mp h1).2.2.2
            have hq2 := pair2 (hA.1 q (mem_filter.mp h1).1).1
            have h3sub : ({ws k1, ws k2, y} : B) ⊆ q.1 := fun v hv => by
              rcases (show v = ws k1 ∨ v = ws k2 ∨ v = y by simpa using hv) with rfl | rfl | rfl
              · exact (mem_filter.mp h1).2.2.1
              · exact (mem_filter.mp h2).2.2.1
              · exact (mem_inter.mp hy).1
            have hne1y : ws k1 ≠ y := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (by rw [← h, hWeq]; fin_cases k1 <;> simp)
            have hne2y : ws k2 ≠ y := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (by rw [← h, hWeq]; fin_cases k2 <;> simp)
            have hc3 : ({ws k1, ws k2, y} : B).card = 3 := by
              rw [card_insert_of_notMem (by simp [hws_inj.ne hne, hne1y]), card_pair hne2y]
            have hle := card_le_card h3sub; omega)]
        rw [hF4_eq, sum_insert (by simp [hne01, hne02, hne03]), sum_insert (by simp [hf12, hf13]), sum_pair hf23] at hbyF
        rw [sa0_sum_fin5] at hbyW; dsimp only [P]
        rw [← ho_p 0, ← ho_p 1, ← ho_p 2, ← ho_p 3, ← ho_p 4] at hbyW; change Qall.card = (EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4) at hbyW; have heq := hbyF.symm.trans hbyW; rw [← heq]; ac_rfl
      have hkSum : csz c (is 0) + csz c f1 + csz c f2 + csz c f3 = R_act := by
        have ht : R_act = ∑ f ∈ F4, csz c f := htsplit.1; rw [hF4_eq, sum_insert (by simp [hne01, hne02, hne03]), sum_insert (by simp [hf12, hf13]), sum_pair hf23] at ht
        rw [ht]; ac_rfl
      have hcSum : (∑ T ∈ cblk c (is 0), (T.1 ∩ Y).card.choose 2) + (∑ T ∈ cblk c f1, (T.1 ∩ Y).card.choose 2) +
          (∑ T ∈ cblk c f2, (T.1 ∩ Y).card.choose 2) + (∑ T ∈ cblk c f3, (T.1 ∩ Y).card.choose 2) = q4_act := by
        have hb : RF4 = F4.biUnion (cblk c) := by
          ext T; simp only [RF4, cblk, mem_filter, mem_attach, true_and, mem_biUnion]
          exact ⟨fun h => ⟨c T, h, rfl⟩, fun ⟨f, hf, hcf⟩ => hcf ▸ hf⟩
        have hq4e : q4_act = ∑ f ∈ F4, ∑ T ∈ cblk c f, (T.1 ∩ Y).card.choose 2 := by
          dsimp only [q4_act]; rw [hb, sum_biUnion (fun a _ b _ hne => disjoint_left.mpr fun T ha hb => hne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))]
        rw [hF4_eq, sum_insert (by simp [hne01, hne02, hne03]), sum_insert (by simp [hf12, hf13]), sum_pair hf23] at hq4e; rw [hq4e]; ac_rfl
      rw [← hcSum]
      exact subA0_tbl4_bound hDp hmc hmpF5 hP18 le_rfl (by omega) hpSum hkSum
        h0.1 h1.1 h2.1 h3.1 ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1⟩ ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1⟩
        ⟨h2.2.1, h2.2.2.1, h2.2.2.2.1⟩ ⟨h3.2.1, h3.2.2.1, h3.2.2.2.1⟩
        h0.2.2.2.2 h1.2.2.2.2 h2.2.2.2.2 h3.2.2.2.2
    have htbl_cur : tbl4A0E0 curMc mpF P R_act ≤ q4_act := htbl_any curMc hcurMc_23 hcurMc_le
    have htbl_base : tbl4A0E0 maxCszF mpF P R_act ≤ q4_act := htbl_any maxCszF (by dsimp only [maxCszF]; split_ifs <;> simp) hF4_le_max
    let c2B := c2 t1 + c2 t2
    let c2ExCur := (if c1 == 1 then 0 else if c1 == 4 then 3 else if c1 == 2 then c2 y0 else minC2_2 y0) +
                   (if c2c == 1 then 0 else if c2c == 4 then 3 else if c2c == 2 then c2 y1 else minC2_2 y1) +
                   (if csz3 == 1 then 0 else if csz3 == 4 then 3 else if csz3 == 2 then c2 y2 else minC2_2 y2)
    let yRem := 15 - (c2B + c2ExCur)
    let rMinE := minR4Tbl curMc mpF P yRem
    have hrMinE_le : rMinE ≤ R_act :=
      minR4Tbl_le hDp hcurMc_23 hmpF5 hP18 (by dsimp only [yRem]; clear * -; omega) hR4 (by clear * - hR_13; omega)
        (htbl_cur.trans (by have h15 := hYS8.1; rw [hRU3_c2] at h15; have hc0 := hc2_y0.1; have hc1' := hc2_y1.1; have hc2' := hc2_y2.1; dsimp only [yRem, c2B, c2ExCur, q4_act, RF4, F4, a1a0_F4]; dsimp only [c1, c2c, csz3] at hc0 hc1' hc2' ⊢; clear * - h15 hc0 hc1' hc2'; omega))
    let extraU3Y_v : Nat :=
      maxN (maxN (if !bit csz2 0 then forcedAYc fu0 fu1 fu2 fu3 fu4 badE 0 else 0) (rq0 - t1 - y0) +
            maxN (if !bit csz2 1 then forcedAYc fu0 fu1 fu2 fu3 fu4 badE 1 else 0) (rq1 - t2 - y1) +
            maxN (if !bit csz2 2 then forcedAYc fu0 fu1 fu2 fu3 fu4 badE 2 else 0) (rq2 - y2))
           (let pop1One (uV nwV pV : Nat) : Nat := if pop3 uV == 1 && Nat.blt 0 nwV then nwV * (3 - (mpF - b2n (Nat.blt 0 pV))) else 0
            maxN (pop1One (UOpt.u u0) (EOpt.nw o0) (EOpt.p o0)) (maxN (pop1One (UOpt.u u1) (EOpt.nw o1) (EOpt.p o1)) (maxN (pop1One (UOpt.u u2) (EOpt.nw o2) (EOpt.p o2)) (maxN (pop1One (UOpt.u u3) (EOpt.nw o3) (EOpt.p o3)) (pop1One (UOpt.u u4) (EOpt.nw o4) (EOpt.p o4))))))
    let acap_f (j : Nat) :=
      b2n (Nat.blt 0 (minN ((EOpt.ma o0) - 1 - (EOpt.p o0)) (EOpt.freeY o0)) && !bit bu0 j && bit (UOpt.u u0) j) +
      b2n (Nat.blt 0 (minN ((EOpt.ma o1) - 1 - (EOpt.p o1)) (EOpt.freeY o1)) && !bit bu1 j && bit (UOpt.u u1) j) +
      b2n (Nat.blt 0 (minN ((EOpt.ma o2) - 1 - (EOpt.p o2)) (EOpt.freeY o2)) && !bit bu2 j && bit (UOpt.u u2) j) +
      minN (b2n (Nat.blt 0 (minN (minN ((EOpt.ma o3) - (EOpt.p o3)) (EOpt.freeY o3)) (if csz3 == 1 then 6 - (EOpt.r o3) - (EOpt.r o4) - (EOpt.p o3) - (EOpt.p o4) else 99)) && !bit bu3 j && bit (UOpt.u u3) j) +
            b2n (Nat.blt 0 (minN (minN ((EOpt.ma o4) - (EOpt.p o4)) (EOpt.freeY o4)) (if csz3 == 1 then 6 - (EOpt.r o3) - (EOpt.r o4) - (EOpt.p o3) - (EOpt.p o4) else 99)) && !bit bu4 j && bit (UOpt.u u4) j))
           (if csz3 == 1 then 6 - (EOpt.r o3) - (EOpt.r o4) - (EOpt.p o3) - (EOpt.p o4) else 99)
    have hAWU_f : ∀ j : Fin 3,
        (A.filter fun q => q.2 = is ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card ≤ acap_f j.1 := fun j => by
      have ha := hAWU_le j; dsimp only at ha
      have hp0 : p5 o0 o1 o2 o3 o4 ⟨0, by decide⟩ = o0 := rfl; have hp1 : p5 o0 o1 o2 o3 o4 ⟨1, by decide⟩ = o1 := rfl; have hp2 : p5 o0 o1 o2 o3 o4 ⟨2, by decide⟩ = o2 := rfl; have hp3 : p5 o0 o1 o2 o3 o4 ⟨3, by decide⟩ = o3 := rfl; have hp4 : p5 o0 o1 o2 o3 o4 ⟨4, by decide⟩ = o4 := rfl
      have hp3n : p5 o0 o1 o2 o3 o4 3 = o3 := rfl; have hp4n : p5 o0 o1 o2 o3 o4 4 = o4 := rfl
      have hf0 : 6 - (EOpt.nw o0) - (EOpt.p o0) - uYW m1 m2 0 = (EOpt.freeY o0) := by have h := ho_freeY 0; change (EOpt.freeY o0) = 6 - ((EOpt.nw o0) + (EOpt.p o0) + uYW m1 m2 0) at h; clear * - h; omega
      have hf1 : 6 - (EOpt.nw o1) - (EOpt.p o1) - uYW m1 m2 1 = (EOpt.freeY o1) := by have h := ho_freeY 1; change (EOpt.freeY o1) = 6 - ((EOpt.nw o1) + (EOpt.p o1) + uYW m1 m2 1) at h; clear * - h; omega
      have hf2 : 6 - (EOpt.nw o2) - (EOpt.p o2) - uYW m1 m2 2 = (EOpt.freeY o2) := by have h := ho_freeY 2; change (EOpt.freeY o2) = 6 - ((EOpt.nw o2) + (EOpt.p o2) + uYW m1 m2 2) at h; clear * - h; omega
      have hf3 : 6 - (EOpt.nw o3) - (EOpt.p o3) - uYW m1 m2 3 = (EOpt.freeY o3) := by have h := ho_freeY 3; change (EOpt.freeY o3) = 6 - ((EOpt.nw o3) + (EOpt.p o3) + uYW m1 m2 3) at h; clear * - h; omega
      have hf4 : 6 - (EOpt.nw o4) - (EOpt.p o4) - uYW m1 m2 4 = (EOpt.freeY o4) := by have h := ho_freeY 4; change (EOpt.freeY o4) = 6 - ((EOpt.nw o4) + (EOpt.p o4) + uYW m1 m2 4) at h; clear * - h; omega
      rw [hp0, hp1, hp2, hp3, hp4, hp3n, hp4n, hf0, hf1, hf2, hf3, hf4] at ha; exact ha
    have hsp_rW := subA0_rWMax2_and_spEx hL hM hc hA hws_inj his_inj hWeq hdisj_YW hxY hxW hun_V hp0_eq hux hA0 hA1 hA2
      hT0 hT0c hB1c hB2c hpdx hm1_bit hm2_bit (fun a b hab ⟨q, hqA, _, hq1⟩ => hbadB.2.2.1 a b hab ⟨q, hqA, hq1⟩)
      (p0v := (EOpt.p o0)) (p1v := (EOpt.p o1)) (p2v := (EOpt.p o2)) (p3v := (EOpt.p o3)) (p4v := (EOpt.p o4))
      (r0v := (EOpt.r o0)) (r1v := (EOpt.r o1)) (r2v := (EOpt.r o2)) (r3v := (EOpt.r o3)) (r4v := (EOpt.r o4))
      (ac30 := (UOpt.na u0)) (ac31 := (UOpt.na u1)) (ac32 := (UOpt.na u2)) (ac33 := ac3_3) (ac34 := ac3_4)
      (ma0 := (EOpt.ma o0)) (ma1 := (EOpt.ma o1)) (ma2 := (EOpt.ma o2)) (ma3 := (EOpt.ma o3)) (ma4 := (EOpt.ma o4))
      (u0v := (UOpt.u u0)) (u1v := (UOpt.u u1)) (u2v := (UOpt.u u2)) (u3v := (UOpt.u u3)) (u4v := (UOpt.u u4))
      (fun k => by fin_cases k; exact (ho_p 0).symm; exact (ho_p 1).symm; exact (ho_p 2).symm; exact (ho_p 3).symm; exact (ho_p 4).symm)
      (fun k => by fin_cases k; exact ho_r 0; exact ho_r 1; exact ho_r 2; exact ho_r 3; exact ho_r 4)
      (fun k => by fin_cases k; exact hu_na 0; exact hu_na 1; exact hu_na 2; exact hac3_3_le; exact hac3_4_le)
      (fun k => by fin_cases k; exact ho_ma 0; exact ho_ma 1; exact ho_ma 2; exact ho_ma 3; exact ho_ma 4)
      hu_bit hcsz2_f
      (spY_lo := 6 + ((EOpt.nw o0) + (EOpt.nw o1) + (EOpt.nw o2) + (EOpt.nw o3) + (EOpt.nw o4)) + P + extraU3Y_v)
      (exT := (c1 - 1) + (c2c - 1) + (csz3 - 1)) (rMinE := rMinE)
      (by dsimp only [extraU3Y_v]; rw [maxN_eq]; have hspY := hYU3.2.2.2.2.1; change 6 + ((EOpt.nw o0) + (EOpt.nw o1) + (EOpt.nw o2) + (EOpt.nw o3) + (EOpt.nw o4)) + P + _ ≤ ∑ y ∈ Y, pd M y at hspY; have hle := max_le hdef_le hpop1_le; dsimp only [P, U3] at hspY hle ⊢; clear * - hspY hle; omega)
      (by exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 6 (by clear * - hrMinE_le; omega)) sp_act) hsp126)
      (fun j => by fin_cases j; exact hdf0; exact hdf1; exact hdf2)
      (fun j => by fin_cases j; exact hAWU_f 0; exact hAWU_f 1; exact hAWU_f 2)
      hAYU_le_yRem
    have hspRaw_eq : 9 + (6 + ((EOpt.nw o0) + (EOpt.nw o1) + (EOpt.nw o2) + (EOpt.nw o3) + (EOpt.nw o4)) + P + extraU3Y_v) + ((EOpt.r o0) + (UOpt.na u0)) + ((EOpt.r o1) + (UOpt.na u1)) + ((EOpt.r o2) + (UOpt.na u2)) + ((EOpt.r o3) + ac3_3) + ((EOpt.r o4) + ac3_4) = 15 + pdA + (exPd + (ac3_3 - (UOpt.na u3)) + (ac3_4 - (UOpt.na u4))) + extraU3Y_v := by
      have hpd' := hpd_sum_eq; generalize extraU3Y_v = ex; clear * - hpd'; omega
    let Psp (sp : Nat) : Prop :=
      let fc0 := and3 (diff3 (UOpt.u u0) bu0) csz2; let fc1 := and3 (diff3 (UOpt.u u1) bu1) csz2
      let fc2 := and3 (diff3 (UOpt.u u2) bu2) csz2; let fc3 := and3 (diff3 (UOpt.u u3) bu3) csz2; let fc4 := and3 (diff3 (UOpt.u u4) bu4) csz2
      let remA0 := (EOpt.ma o0) - 1 - (EOpt.p o0) - pop3 fu0; let remA1 := (EOpt.ma o1) - 1 - (EOpt.p o1) - pop3 fu1
      let remA2 := (EOpt.ma o2) - 1 - (EOpt.p o2) - pop3 fu2; let remA3 := (EOpt.ma o3) - (EOpt.p o3) - pop3 fu3; let remA4 := (EOpt.ma o4) - (EOpt.p o4) - pop3 fu4
      let pAll0 := (UOpt.na u0) - (1 + (EOpt.p o0) + pop3 fu0); let pAll1 := (UOpt.na u1) - (1 + (EOpt.p o1) + pop3 fu1)
      let pAll2 := (UOpt.na u2) - (1 + (EOpt.p o2) + pop3 fu2); let pAll3 := ac3_3 - ((EOpt.p o3) + pop3 fu3); let pAll4 := ac3_4 - ((EOpt.p o4) + pop3 fu4)
      let sumPaidAll := pAll0 + pAll1 + pAll2 + pAll3 + pAll4
      let sumPaidCsz2 := minN pAll0 (pop3 fc0) + minN pAll1 (pop3 fc1) + minN pAll2 (pop3 fc2) + minN pAll3 (pop3 fc3) + minN pAll4 (pop3 fc4)
      let acSl12 := ((EOpt.ma o1) - 1 - (EOpt.p o1)) + ((EOpt.ma o2) - 1 - (EOpt.p o2))
      let rWMax := minN 6 (minN (freeW12 badE) acSl12)
      let freeW12_2 :=
        b2n (!bit badE 0 && Nat.blt 0 remA0 && Nat.blt 0 remA1) + b2n (!bit badE 1 && Nat.blt 0 remA0 && Nat.blt 0 remA2) +
        b2n (!bit badE 4 && Nat.blt 0 remA1 && Nat.blt 0 remA2) + b2n (!bit badE 5 && Nat.blt 0 remA1 && Nat.blt 0 remA3) +
        b2n (!bit badE 6 && Nat.blt 0 remA1 && Nat.blt 0 remA4) + b2n (!bit badE 7 && Nat.blt 0 remA2 && Nat.blt 0 remA3) +
        b2n (!bit badE 8 && Nat.blt 0 remA2 && Nat.blt 0 remA4)
      let rWMax2 := minN rWMax (minN freeW12_2 (minN (remA1 + remA2) ((126 - 6 * (rMinE + 3 + ((c1 - 1) + (c2c - 1) + (csz3 - 1))) - (sp - sumPaidAll)) / 2)))
      let df0 := rq0 - t1 - y0; let df1 := rq1 - t2 - y1; let df2 := rq2 - y2
      let qc0 := if Nat.blt (acap_f 0) df0 then (df0 - acap_f 0 + 1) / 2 else 0
      let qc1 := if Nat.blt (acap_f 1) df1 then (df1 - acap_f 1 + 1) / 2 else 0
      let qc2 := if Nat.blt (acap_f 2) df2 then (df2 - acap_f 2 + 1) / 2 else 0
      let defCsz2 := (if bit csz2 0 then df0 else 0) + (if bit csz2 1 then df1 else 0) + (if bit csz2 2 then df2 else 0)
      let qOther := (if !bit csz2 0 then qc0 else 0) + (if !bit csz2 1 then qc1 else 0) + (if !bit csz2 2 then qc2 else 0)
      (A.filter fun q => q.2 ∉ used c A x ∧ q.1 ⊆ W ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty).card ≤ rWMax2 ∧
      (∀ remQ, yRem - q4_act ≤ remQ → sp + ((defCsz2 - 2 * (remQ - qOther)) - sumPaidCsz2) ≤ sp_act)
    have hsp_rW2 : Psp (15 + pdA + (exPd + (ac3_3 - (UOpt.na u3)) + (ac3_4 - (UOpt.na u4))) + extraU3Y_v) := hspRaw_eq ▸ (hsp_rW : Psp _)
    have hspRaw_le : 15 + pdA + (exPd + (ac3_3 - (UOpt.na u3)) + (ac3_4 - (UOpt.na u4))) +
        maxN (maxN (if !bit csz2 0 then forcedAYc fu0 fu1 fu2 fu3 fu4 badE 0 else 0) (rq0 - t1 - y0) +
              maxN (if !bit csz2 1 then forcedAYc fu0 fu1 fu2 fu3 fu4 badE 1 else 0) (rq1 - t2 - y1) +
              maxN (if !bit csz2 2 then forcedAYc fu0 fu1 fu2 fu3 fu4 badE 2 else 0) (rq2 - y2))
             (let pop1One (uV nwV pV : Nat) : Nat := if pop3 uV == 1 && Nat.blt 0 nwV then nwV * (3 - (mpF - b2n (Nat.blt 0 pV))) else 0
              maxN (pop1One (UOpt.u u0) (EOpt.nw o0) (EOpt.p o0)) (maxN (pop1One (UOpt.u u1) (EOpt.nw o1) (EOpt.p o1)) (maxN (pop1One (UOpt.u u2) (EOpt.nw o2) (EOpt.p o2)) (maxN (pop1One (UOpt.u u3) (EOpt.nw o3) (EOpt.p o3)) (pop1One (UOpt.u u4) (EOpt.nw o4) (EOpt.p o4)))))) ≤ sp_act := by
      have hspY := hYU3.2.2.2.2.1; rw [maxN_eq]
      have hle := max_le hdef_le hpop1_le
      have hpd0 := residual_split hA (ws 0); have hpd1 := residual_split hA (ws 1); have hpd2 := residual_split hA (ws 2)
      have hpd3 := residual_split hA (ws 3); have hpd4 := residual_split hA (ws 4)
      have hr0 := ho_r 0; have hr1 := ho_r 1; have hr2 := ho_r 2; have hr3 := ho_r 3; have hr4 := ho_r 4
      have ha0 := hu_na 0; have ha1 := hu_na 1; have ha2 := hu_na 2
      change 6 + ((EOpt.nw o0) + (EOpt.nw o1) + (EOpt.nw o2) + (EOpt.nw o3) + (EOpt.nw o4)) + P + _ ≤ ∑ y ∈ Y, pd M y at hspY
      change (EOpt.r o0) ≤ _ at hr0; change (EOpt.r o1) ≤ _ at hr1; change (EOpt.r o2) ≤ _ at hr2; change (EOpt.r o3) ≤ _ at hr3; change (EOpt.r o4) ≤ _ at hr4
      change (UOpt.na u0) ≤ _ at ha0; change (UOpt.na u1) ≤ _ at ha1; change (UOpt.na u2) ≤ _ at ha2
      rw [Nat.add_assoc 15, hpd_sum_eq, hsp_split]; dsimp only [P, U3, ac3_3, ac3_4] at hspY hle hac3_3_le hac3_4_le ⊢; clear * - hspY hle hpd0 hpd1 hpd2 hpd3 hpd4 hr0 hr1 hr2 hr3 hr4 ha0 ha1 ha2 hac3_3_le hac3_4_le; omega
    have hsumRU2_le : ruA + exRu + (mfEff3 - (EOpt.mf o3)) + (mfEff4 - (EOpt.mf o4)) ≤
        ((EOpt.nw o0) + (EOpt.nw o1) + (EOpt.nw o2) + (EOpt.nw o3) + (EOpt.nw o4)) + ∑ k : Fin 5, (rdeg M A (ws k) + (used c A (ws k)).card) := by
      rw [sa0_sum_fin5]
      have r0 := ho_ru_eq 0; have r1 := ho_ru_eq 1; have r2 := ho_ru_eq 2; have r3 := ho_ru_eq 3; have r4 := ho_ru_eq 4
      have d0 := hu_dRu 0; have d1 := hu_dRu 1; have d2 := hu_dRu 2; have d3 := hu_dRu 3; have d4 := hu_dRu 4
      have sb0 : pop3 bu0 ≤ pop3 (UOpt.u u0) := pop3_mono (buW_lt8 _ _ _) (by change (UOpt.u (p5 u0 u1 u2 u3 u4 0)) < 8; rw [hu_u 0]; exact (sa0_bit_mk3 _ _ _).1) (hu_sub 0)
      have sb1 : pop3 bu1 ≤ pop3 (UOpt.u u1) := pop3_mono (buW_lt8 _ _ _) (by change (UOpt.u (p5 u0 u1 u2 u3 u4 1)) < 8; rw [hu_u 1]; exact (sa0_bit_mk3 _ _ _).1) (hu_sub 1)
      have sb2 : pop3 bu2 ≤ pop3 (UOpt.u u2) := pop3_mono (buW_lt8 _ _ _) (by change (UOpt.u (p5 u0 u1 u2 u3 u4 2)) < 8; rw [hu_u 2]; exact (sa0_bit_mk3 _ _ _).1) (hu_sub 2)
      have sb3 : pop3 bu3 ≤ pop3 (UOpt.u u3) := pop3_mono (buW_lt8 _ _ _) (by change (UOpt.u (p5 u0 u1 u2 u3 u4 3)) < 8; rw [hu_u 3]; exact (sa0_bit_mk3 _ _ _).1) (hu_sub 3)
      have sb4 : pop3 bu4 ≤ pop3 (UOpt.u u4) := pop3_mono (buW_lt8 _ _ _) (by change (UOpt.u (p5 u0 u1 u2 u3 u4 4)) < 8; rw [hu_u 4]; exact (sa0_bit_mk3 _ _ _).1) (hu_sub 4)
      have u0u : pop3 (UOpt.u u0) + (EOpt.mf o0) ≤ (used c A (ws 0)).card := by have hp := hu_pop 0; change pop3 (UOpt.u u0) = _ at hp; rw [hused_split 0, ← hp]; have hm := ho_mf 0; change (EOpt.mf o0) ≤ _ at hm; dsimp only [F4]; clear * - hm; omega
      have u1u : pop3 (UOpt.u u1) + (EOpt.mf o1) ≤ (used c A (ws 1)).card := by have hp := hu_pop 1; change pop3 (UOpt.u u1) = _ at hp; rw [hused_split 1, ← hp]; have hm := ho_mf 1; change (EOpt.mf o1) ≤ _ at hm; dsimp only [F4]; clear * - hm; omega
      have u2u : pop3 (UOpt.u u2) + (EOpt.mf o2) ≤ (used c A (ws 2)).card := by have hp := hu_pop 2; change pop3 (UOpt.u u2) = _ at hp; rw [hused_split 2, ← hp]; have hm := ho_mf 2; change (EOpt.mf o2) ≤ _ at hm; dsimp only [F4]; clear * - hm; omega
      have hmf3_ge : (EOpt.mf o3) ≤ mfEff3 := by dsimp only [mfEff3]; rw [maxN_eq]; exact le_max_left _ _
      have hmf4_ge : (EOpt.mf o4) ≤ mfEff4 := by dsimp only [mfEff4]; rw [maxN_eq]; exact le_max_left _ _
      have hr0 := ho_r 0; have hr1 := ho_r 1; have hr2 := ho_r 2; have hr3 := ho_r 3; have hr4 := ho_r 4
      change (EOpt.ru o0) = (EOpt.r o0) + (pop3 bu0 + (EOpt.mf o0)) + (EOpt.nw o0) at r0; change (EOpt.ru o1) = (EOpt.r o1) + (pop3 bu1 + (EOpt.mf o1)) + (EOpt.nw o1) at r1; change (EOpt.ru o2) = (EOpt.r o2) + (pop3 bu2 + (EOpt.mf o2)) + (EOpt.nw o2) at r2; change (EOpt.ru o3) = (EOpt.r o3) + (pop3 bu3 + (EOpt.mf o3)) + (EOpt.nw o3) at r3; change (EOpt.ru o4) = (EOpt.r o4) + (pop3 bu4 + (EOpt.mf o4)) + (EOpt.nw o4) at r4
      change (UOpt.dRu u0) = pop3 (UOpt.u u0) - pop3 bu0 at d0; change (UOpt.dRu u1) = pop3 (UOpt.u u1) - pop3 bu1 at d1; change (UOpt.dRu u2) = pop3 (UOpt.u u2) - pop3 bu2 at d2; change (UOpt.dRu u3) = pop3 (UOpt.u u3) - pop3 bu3 at d3; change (UOpt.dRu u4) = pop3 (UOpt.u u4) - pop3 bu4 at d4
      change (EOpt.r o0) ≤ _ at hr0; change (EOpt.r o1) ≤ _ at hr1; change (EOpt.r o2) ≤ _ at hr2; change (EOpt.r o3) ≤ _ at hr3; change (EOpt.r o4) ≤ _ at hr4
      dsimp only [ruA, exRu]; clear * - r0 r1 r2 r3 r4 d0 d1 d2 d3 d4 sb0 sb1 sb2 sb3 sb4 u0u u1u u2u hu3_mf hu4_mf hmf3_ge hmf4_ge hr0 hr1 hr2 hr3 hr4; omega
    have hc0_le : maxN rq0 (t1m + t2m0) ≤ (Y.filter fun y => is 1 ∈ used c A y).card := by
      rw [maxN_eq]; exact max_le hrq0 (by change (Y.filter fun y => is 1 ∈ used c A y).card = t1 + yEx0 + (A.filter fun q => q.2 = is 1 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 1 ∧ q.1 ⊆ Y).card at hcov0; have h1 : t2m0 ≤ yEx0 := hev0.2.1; have ht1 : t1m ≤ t1 := ht1_bd.1; clear * - hcov0 h1 ht1; omega)
    have hc1_le : maxN rq1 (t2m + t2m1) ≤ (Y.filter fun y => is 2 ∈ used c A y).card := by
      rw [maxN_eq]; exact max_le hrq1 (by change (Y.filter fun y => is 2 ∈ used c A y).card = t2 + yEx1 + (A.filter fun q => q.2 = is 2 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 2 ∧ q.1 ⊆ Y).card at hcov1; have h1 : t2m1 ≤ yEx1 := hev1.2.1; have ht2 : t2m ≤ t2 := ht2_bd.1; clear * - hcov1 h1 ht2; omega)
    have hc2_le : maxN rq2 t2m2 ≤ (Y.filter fun y => is 3 ∈ used c A y).card := by
      rw [maxN_eq]; exact max_le hrq2 (by change (Y.filter fun y => is 3 ∈ used c A y).card = 0 + yEx2 + (A.filter fun q => q.2 = is 3 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 3 ∧ q.1 ⊆ Y).card at hcov2; have h1 : t2m2 ≤ yEx2 := hev2.2.1; clear * - hcov2 h1; omega)
    have hhb_le : (t1m + t2m + t2m0 + t2m1 + t2m2) + (maxN rq0 (t1m + t2m0) + maxN rq1 (t2m + t2m1) + maxN rq2 t2m2) ≤ hb0 := by
      have hh := hYU3.2.2.2.2.2.1
      have h0 := hev0.2.1; have h1 := hev1.2.1; have h2 := hev2.2.1
      change (t1 + t2 + yEx0 + yEx1 + yEx2) + _ ≤ hb0 at hh
      have h0' : t2m0 ≤ yEx0 := h0; have h1' : t2m1 ≤ yEx1 := h1; have h2' : t2m2 ≤ yEx2 := h2; have ht1 : t1m ≤ t1 := ht1_bd.1; have ht2 : t2m ≤ t2 := ht2_bd.1; clear * - hh h0' h1' h2' ht1 ht2 hc0_le hc1_le hc2_le; omega
    let b034_0 := (if c1 == 1 then (true, 0, 3) else if c1 == 4 then (true, 6, 3) else if c1 == 2 then let r := extraTripleInfo badE (fIn 0) (wMaskOf 0) (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4); (r.1, 3 - r.2.1, r.2.2) else extraTripleInfo3 badE (fIn 0) (wMaskOf 0) (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4)).2.2
    let b034_1 := (if c2c == 1 then (true, 0, 3) else if c2c == 4 then (true, 6, 3) else if c2c == 2 then let r := extraTripleInfo badE (fIn 1) (wMaskOf 1) (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4); (r.1, 3 - r.2.1, r.2.2) else extraTripleInfo3 badE (fIn 1) (wMaskOf 1) (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4)).2.2
    let b034_2 := (if csz3 == 1 then (true, 0, 3) else if csz3 == 4 then (true, 6, 3) else if csz3 == 2 then let r := extraTripleInfo badE (fIn 2) (wMaskOf 2) (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4); (r.1, 3 - r.2.1, r.2.2) else extraTripleInfo3 badE (fIn 2) (wMaskOf 2) (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4)).2.2
    have hs8_cur_le :
        c2 (t1 + pop5 (and5 m1 6)) + c2 (t2 + pop5 (and5 m2 6)) +
        ((if c1 == 1 then 0 else if c1 == 4 then 3 else if c1 == 2 then c2 (maxN y0 (3 - b034_0)) else minC2_2 (maxN y0 (6 - b034_0))) +
         (if c2c == 1 then 0 else if c2c == 4 then 3 else if c2c == 2 then c2 (maxN y1 (3 - b034_1)) else minC2_2 (maxN y1 (6 - b034_1))) +
         (if csz3 == 1 then 0 else if csz3 == 4 then 3 else if csz3 == 2 then c2 (maxN y2 (3 - b034_2)) else minC2_2 (maxN y2 (6 - b034_2)))) +
        b2n (bit ew 4) + (EOpt.nw o1) + (EOpt.nw o2) + (EOpt.p o1) + (EOpt.p o2) +
        (∑ T ∈ RF4, (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2) +
        (A.filter fun q => q.2 ∈ (univ : Finset I) \ used c A x ∧ q.1 = {ws 1, ws 2}).card ≤ 28 := by
      have h28 := hYS8.2.1; rw [hRU3_s8] at h28
      have hs0 : (if c1 == 1 then 0 else if c1 == 4 then 3 else if c1 == 2 then c2 (maxN y0 (3 - b034_0)) else minC2_2 (maxN y0 (6 - b034_0))) ≤ _ := hc2_y0.2
      have hs1 : (if c2c == 1 then 0 else if c2c == 4 then 3 else if c2c == 2 then c2 (maxN y1 (3 - b034_1)) else minC2_2 (maxN y1 (6 - b034_1))) ≤ _ := hc2_y1.2
      have hs2 : (if csz3 == 1 then 0 else if csz3 == 4 then 3 else if csz3 == 2 then c2 (maxN y2 (3 - b034_2)) else minC2_2 (maxN y2 (6 - b034_2))) ≤ _ := hc2_y2.2
      have hnw1 := ho_nw 1; have hnw2 := ho_nw 2; have hp1 := ho_p 1; have hp2 := ho_p 2
      change (EOpt.nw o1) ≤ _ at hnw1; change (EOpt.nw o2) ≤ _ at hnw2; change (EOpt.p o1) = _ at hp1; change (EOpt.p o2) = _ at hp2
      have hew4 : b2n (bit ew 4) = if ({ws 1, ws 2} : B) ∈ remaining M A then 1 else 0 := by
        rw [show bit ew 4 = _ from hew_bit 1 2 (by decide)]
        by_cases h : ({ws 1, ws 2} : B) ∈ remaining M A <;> simp [h, b2n]
      rw [hew4]; dsimp only [c1, c2c, csz3, RF4, F4, a1a0_F4] at h28 hs0 hs1 hs2 hp1 hp2 ⊢; clear * - h28 hs0 hs1 hs2 hnw1 hnw2 hp1 hp2; omega
    refine ⟨hev0.1, hev1.1, hev2.1, ?_, hc0_le.trans (hcov_card 0), hc1_le.trans (hcov_card 1), hc2_le.trans (hcov_card 2), ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, hy0_bd.1, hy0_bd.2.1, hy1_bd.1, hy1_bd.2.1, hy2_bd.1, hy2_bd.2.1,
      hhb_le.trans (Nat.le_add_right _ _), hspRaw_le, hcurMc2_8, ?_, (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hs8_cur_le), htbl_cur, ?_, ?_, ?_, ?_, ?_⟩
    ·
      rw [minN_eq]; have hsp72 := E19H4Absorb7Pd9H1.sum_pd_le_72 hL hM
      have hle1 : pdA + (exPd + (ac3_3 - (UOpt.na u3)) + (ac3_4 - (UOpt.na u4))) + 15 ≤ sp_act := by rw [Nat.add_comm _ 15, ← Nat.add_assoc]; exact (Nat.le_add_right _ _).trans hspRaw_le
      exact le_min (by change pdA + (exPd + (ac3_3 - (UOpt.na u3)) + (ac3_4 - (UOpt.na u4))) ≤ 57; clear * - hle1 hsp72; omega) (by change pdA + (exPd + (ac3_3 - (UOpt.na u3)) + (ac3_4 - (UOpt.na u4))) ≤ 69 - 6 * _; clear * - hle1 hsp126 hR4; omega)
    ·
      exact (Nat.add_le_add (Nat.add_le_add_left hsumRU2_le 40) (Nat.add_le_add (Nat.add_le_add hc0_le hc1_le) hc2_le)).trans (by have h100 := hYU3.2.2.2.2.2.2; change 40 + ((EOpt.nw o0) + (EOpt.nw o1) + (EOpt.nw o2) + (EOpt.nw o3) + (EOpt.nw o4)) + _ + _ ≤ 100 at h100; rw [← Nat.add_assoc 40]; exact h100)
    ·
      have h15 := hYS8.1; rw [hRU3_c2] at h15
      have hc0 := hc2_t0.1; have hc1' := hc2_t1.1; have hc2' := hc2_t2.1
      have hm1c := c2_mono ht1_bd.1; have hm2c := c2_mono ht2_bd.1
      have h15' : (c2 t1 + c2 t2 + (∑ T ∈ (cblk c (is 1)).erase B1, (T.1 ∩ Y).card.choose 2) + (∑ T ∈ (cblk c (is 2)).erase B2, (T.1 ∩ Y).card.choose 2) + (∑ T ∈ (cblk c (is 3)).erase T0, (T.1 ∩ Y).card.choose 2)) + q4_act + AYU.card ≤ 15 := h15
      have hc0' : (if c1 == 1 then 0 else if c1 == 4 then 3 else if c1 == 2 then c2 t2m0 else minC2_2 t2m0) ≤ _ := hc0
      have hc1'' : (if c2c == 1 then 0 else if c2c == 4 then 3 else if c2c == 2 then c2 t2m1 else minC2_2 t2m1) ≤ _ := hc1'
      have hc2'' : (if csz3 == 1 then 0 else if csz3 == 4 then 3 else if csz3 == 2 then c2 t2m2 else minC2_2 t2m2) ≤ _ := hc2'
      change c2Base + ((if c1 == 1 then 0 else if c1 == 4 then 3 else if c1 == 2 then c2 t2m0 else minC2_2 t2m0) + (if c2c == 1 then 0 else if c2c == 4 then 3 else if c2c == 2 then c2 t2m1 else minC2_2 t2m1) + (if csz3 == 1 then 0 else if csz3 == 4 then 3 else if csz3 == 2 then c2 t2m2 else minC2_2 t2m2)) + tbl4A0E0 maxCszF mpF P R_act ≤ 15
      dsimp only [c2Base, t1m, t2m, q4_act, RF4, F4, a1a0_F4] at h15' htbl_base hm1c hm2c ⊢; clear * - h15' hc0' hc1'' hc2'' hm1c hm2c htbl_base; omega
    ·
      have hz : (t1m + t2m + t2m0 + t2m1 + t2m2 + (maxN rq0 (t1m + t2m0) + maxN rq1 (t2m + t2m1) + maxN rq2 t2m2)) - hb0 = 0 := Nat.sub_eq_zero_of_le hhb_le
      change 15 + pdA + (exPd + (ac3_3 - (UOpt.na u3)) + (ac3_4 - (UOpt.na u4))) + ((t1m + t2m + t2m0 + t2m1 + t2m2 + (maxN rq0 (t1m + t2m0) + maxN rq1 (t2m + t2m1) + maxN rq2 t2m2)) - hb0) ≤ sp_act
      rw [hz, Nat.add_zero]; exact (Nat.le_add_right _ _).trans hspRaw_le
    · have hs := hsolo.2.1 0; have hnw := ho_nw 0; have hp := ho_p 0; change (EOpt.nw o0) ≤ _ at hnw; change (EOpt.p o0) = _ at hp; change needYv fu0 fu1 fu2 fu3 fu4 badE 0 + _ + _ + ((if bit m1 0 then t1 else 0) + (if bit m2 0 then t2 else 0)) ≤ 6 at hs; dsimp only [fu0, fu1, fu2, fu3, fu4, a1a0_F4] at hs hp; clear * - hs hnw hp; omega
    · have hs := hsolo.2.1 1; have hnw := ho_nw 1; have hp := ho_p 1; change (EOpt.nw o1) ≤ _ at hnw; change (EOpt.p o1) = _ at hp; change needYv fu0 fu1 fu2 fu3 fu4 badE 1 + _ + _ + ((if bit m1 1 then t1 else 0) + (if bit m2 1 then t2 else 0)) ≤ 6 at hs; dsimp only [fu0, fu1, fu2, fu3, fu4, a1a0_F4] at hs hp; clear * - hs hnw hp; omega
    · have hs := hsolo.2.1 2; have hnw := ho_nw 2; have hp := ho_p 2; change (EOpt.nw o2) ≤ _ at hnw; change (EOpt.p o2) = _ at hp; change needYv fu0 fu1 fu2 fu3 fu4 badE 2 + _ + _ + ((if bit m1 2 then t1 else 0) + (if bit m2 2 then t2 else 0)) ≤ 6 at hs; dsimp only [fu0, fu1, fu2, fu3, fu4, a1a0_F4] at hs hp; clear * - hs hnw hp; omega
    · have hs := hsolo.2.1 3; have hnw := ho_nw 3; have hp := ho_p 3; change (EOpt.nw o3) ≤ _ at hnw; change (EOpt.p o3) = _ at hp; change needYv fu0 fu1 fu2 fu3 fu4 badE 3 + _ + _ + ((if bit m1 3 then t1 else 0) + (if bit m2 3 then t2 else 0)) ≤ 6 at hs; dsimp only [fu0, fu1, fu2, fu3, fu4, a1a0_F4] at hs hp; clear * - hs hnw hp; omega
    · have hs := hsolo.2.1 4; have hnw := ho_nw 4; have hp := ho_p 4; change (EOpt.nw o4) ≤ _ at hnw; change (EOpt.p o4) = _ at hp; change needYv fu0 fu1 fu2 fu3 fu4 badE 4 + _ + _ + ((if bit m1 4 then t1 else 0) + (if bit m2 4 then t2 else 0)) ≤ 6 at hs; dsimp only [fu0, fu1, fu2, fu3, fu4, a1a0_F4] at hs hp; clear * - hs hnw hp; omega
    ·
      have h15 := hYS8.1; rw [hRU3_c2] at h15
      have hc0 := hc2_y0.1; have hc1' := hc2_y1.1; have hc2' := hc2_y2.1
      have h15' : (c2 t1 + c2 t2 + (∑ T ∈ (cblk c (is 1)).erase B1, (T.1 ∩ Y).card.choose 2) + (∑ T ∈ (cblk c (is 2)).erase B2, (T.1 ∩ Y).card.choose 2) + (∑ T ∈ (cblk c (is 3)).erase T0, (T.1 ∩ Y).card.choose 2)) + q4_act + AYU.card ≤ 15 := h15
      dsimp only [c1, c2c, csz3] at hc0 hc1' hc2' ⊢; clear * - h15' hc0 hc1' hc2'; omega
    ·
      have hsA := hYU3.2.2.2.1; rw [maxN_eq]
      dsimp only at hsA
      have hp0 : p5 o0 o1 o2 o3 o4 ⟨0, by decide⟩ = o0 := rfl; have hp1 : p5 o0 o1 o2 o3 o4 ⟨1, by decide⟩ = o1 := rfl; have hp2 : p5 o0 o1 o2 o3 o4 ⟨2, by decide⟩ = o2 := rfl; have hp3 : p5 o0 o1 o2 o3 o4 ⟨3, by decide⟩ = o3 := rfl; have hp4 : p5 o0 o1 o2 o3 o4 ⟨4, by decide⟩ = o4 := rfl
      have hf0 : 6 - (EOpt.nw o0) - (EOpt.p o0) - uYW m1 m2 0 = (EOpt.freeY o0) := by have h := ho_freeY 0; change (EOpt.freeY o0) = 6 - ((EOpt.nw o0) + (EOpt.p o0) + uYW m1 m2 0) at h; clear * - h; omega
      have hf1 : 6 - (EOpt.nw o1) - (EOpt.p o1) - uYW m1 m2 1 = (EOpt.freeY o1) := by have h := ho_freeY 1; change (EOpt.freeY o1) = 6 - ((EOpt.nw o1) + (EOpt.p o1) + uYW m1 m2 1) at h; clear * - h; omega
      have hf2 : 6 - (EOpt.nw o2) - (EOpt.p o2) - uYW m1 m2 2 = (EOpt.freeY o2) := by have h := ho_freeY 2; change (EOpt.freeY o2) = 6 - ((EOpt.nw o2) + (EOpt.p o2) + uYW m1 m2 2) at h; clear * - h; omega
      have hf3 : 6 - (EOpt.nw o3) - (EOpt.p o3) - uYW m1 m2 3 = (EOpt.freeY o3) := by have h := ho_freeY 3; change (EOpt.freeY o3) = 6 - ((EOpt.nw o3) + (EOpt.p o3) + uYW m1 m2 3) at h; clear * - h; omega
      have hf4 : 6 - (EOpt.nw o4) - (EOpt.p o4) - uYW m1 m2 4 = (EOpt.freeY o4) := by have h := ho_freeY 4; change (EOpt.freeY o4) = 6 - ((EOpt.nw o4) + (EOpt.p o4) + uYW m1 m2 4) at h; clear * - h; omega
      rw [hp0, hp1, hp2, hp3, hp4, hf0, hf1, hf2, hf3, hf4] at hsA
      have hle := max_le hdef_le hpop1_le; rw [hYU3.2.1] at hle
      have hcomb := Nat.add_le_add_left (hle.trans (Nat.add_le_add hsA (Nat.mul_le_mul_left 2 hAYU_le_yRem))) P
      rw [← Nat.add_assoc] at hcomb; exact hcomb
    ·
      have hh := hYU3.2.2.2.2.2.1; have hsA := hYU3.2.2.2.1; dsimp only at hsA
      have hp0 : p5 o0 o1 o2 o3 o4 ⟨0, by decide⟩ = o0 := rfl; have hp1 : p5 o0 o1 o2 o3 o4 ⟨1, by decide⟩ = o1 := rfl; have hp2 : p5 o0 o1 o2 o3 o4 ⟨2, by decide⟩ = o2 := rfl; have hp3 : p5 o0 o1 o2 o3 o4 ⟨3, by decide⟩ = o3 := rfl; have hp4 : p5 o0 o1 o2 o3 o4 ⟨4, by decide⟩ = o4 := rfl
      have hf0 : 6 - (EOpt.nw o0) - (EOpt.p o0) - uYW m1 m2 0 = (EOpt.freeY o0) := by have h := ho_freeY 0; change (EOpt.freeY o0) = 6 - ((EOpt.nw o0) + (EOpt.p o0) + uYW m1 m2 0) at h; clear * - h; omega
      have hf1 : 6 - (EOpt.nw o1) - (EOpt.p o1) - uYW m1 m2 1 = (EOpt.freeY o1) := by have h := ho_freeY 1; change (EOpt.freeY o1) = 6 - ((EOpt.nw o1) + (EOpt.p o1) + uYW m1 m2 1) at h; clear * - h; omega
      have hf2 : 6 - (EOpt.nw o2) - (EOpt.p o2) - uYW m1 m2 2 = (EOpt.freeY o2) := by have h := ho_freeY 2; change (EOpt.freeY o2) = 6 - ((EOpt.nw o2) + (EOpt.p o2) + uYW m1 m2 2) at h; clear * - h; omega
      have hf3 : 6 - (EOpt.nw o3) - (EOpt.p o3) - uYW m1 m2 3 = (EOpt.freeY o3) := by have h := ho_freeY 3; change (EOpt.freeY o3) = 6 - ((EOpt.nw o3) + (EOpt.p o3) + uYW m1 m2 3) at h; clear * - h; omega
      have hf4 : 6 - (EOpt.nw o4) - (EOpt.p o4) - uYW m1 m2 4 = (EOpt.freeY o4) := by have h := ho_freeY 4; change (EOpt.freeY o4) = 6 - ((EOpt.nw o4) + (EOpt.p o4) + uYW m1 m2 4) at h; clear * - h; omega
      rw [hp0, hp1, hp2, hp3, hp4, hf0, hf1, hf2, hf3, hf4] at hsA
      change (t1 + t2 + yEx0 + yEx1 + yEx2) + _ ≤ hb0 at hh
      change (Y.filter fun y => is 1 ∈ used c A y).card = t1 + yEx0 + (A.filter fun q => q.2 = is 1 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 1 ∧ q.1 ⊆ Y).card at hcov0
      change (Y.filter fun y => is 2 ∈ used c A y).card = t2 + yEx1 + (A.filter fun q => q.2 = is 2 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 2 ∧ q.1 ⊆ Y).card at hcov1
      change (Y.filter fun y => is 3 ∈ used c A y).card = 0 + yEx2 + (A.filter fun q => q.2 = is 3 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 3 ∧ q.1 ⊆ Y).card at hcov2
      have h2c : 2 * (maxN rq0 (t1m + t2m0) + maxN rq1 (t2m + t2m1) + maxN rq2 t2m2) ≤
          hb0 + ((A.filter fun q => q.2 = is 1 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card +
                 (A.filter fun q => q.2 = is 2 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card +
                 (A.filter fun q => q.2 = is 3 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card) +
          2 * ((A.filter fun q => q.2 = is 1 ∧ q.1 ⊆ Y).card + (A.filter fun q => q.2 = is 2 ∧ q.1 ⊆ Y).card + (A.filter fun q => q.2 = is 3 ∧ q.1 ⊆ Y).card) := by
        clear * - hh hcov0 hcov1 hcov2 hc0_le hc1_le hc2_le; omega
      exact h2c.trans (Nat.add_le_add (Nat.add_le_add_left hsA hb0) (Nat.mul_le_mul_left 2 hAYU_le_yRem))
    ·
      have ha0 : (A.filter fun q => q.2 = is 1 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card ≤ acap_f 0 := hAWU_f 0
      have ha1 : (A.filter fun q => q.2 = is 2 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card ≤ acap_f 1 := hAWU_f 1
      have ha2 : (A.filter fun q => q.2 = is 3 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card ≤ acap_f 2 := hAWU_f 2
      have hq0 : (if Nat.blt (acap_f 0) (rq0 - t1 - y0) then (rq0 - t1 - y0 - acap_f 0 + 1) / 2 else 0) ≤ (A.filter fun q => q.2 = is 1 ∧ q.1 ⊆ Y).card := by
        split_ifs with hlt; rw [Nat.blt_eq] at hlt; generalize acap_f 0 = a0 at hlt ha0 ⊢; clear * - hlt ha0 hdf0; omega; exact Nat.zero_le _
      have hq1 : (if Nat.blt (acap_f 1) (rq1 - t2 - y1) then (rq1 - t2 - y1 - acap_f 1 + 1) / 2 else 0) ≤ (A.filter fun q => q.2 = is 2 ∧ q.1 ⊆ Y).card := by
        split_ifs with hlt; rw [Nat.blt_eq] at hlt; generalize acap_f 1 = a1 at hlt ha1 ⊢; clear * - hlt ha1 hdf1; omega; exact Nat.zero_le _
      have hq2 : (if Nat.blt (acap_f 2) (rq2 - y2) then (rq2 - y2 - acap_f 2 + 1) / 2 else 0) ≤ (A.filter fun q => q.2 = is 3 ∧ q.1 ⊆ Y).card := by
        split_ifs with hlt; rw [Nat.blt_eq] at hlt; generalize acap_f 2 = a2 at hlt ha2 ⊢; clear * - hlt ha2 hdf2; omega; exact Nat.zero_le _
      exact (Nat.add_le_add (Nat.add_le_add hq0 hq1) hq2).trans hAYU_le_yRem
    ·
      intro curMR hR_le
      apply subA0_exactF4S8_bound hDp hL hM hc hpos hA hws_inj his_inj hYcard hWeq hdisj_YW hxY hxW hun_V hp0_eq hux hA0
        hF0_12 hF4_sub_Y hnoAY hno_xY
        (fun k => by fin_cases k; exact (ho_p 0).symm; exact (ho_p 1).symm; exact (ho_p 2).symm; exact (ho_p 3).symm; exact (ho_p 4).symm)
        (fun k => by
          have htk := htdF_k k
          fin_cases k
          · simp only [Fin.val_zero, ↓reduceIte] at htk; exact htk
          · simp only [Fin.val_one, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at htk; exact htk
          · simp only [Fin.val_two, show (2 : Nat) ≠ 0 by decide, ↓reduceIte] at htk; exact htk
          · simp only [show (3 : Fin 5).1 ≠ 0 by decide, ↓reduceIte] at htk; exact htk
          · simp only [show (4 : Fin 5).1 ≠ 0 by decide, ↓reduceIte] at htk; exact htk)
        (fun T hTF a b hab ha hb => hbadB.2.2.2 T
          (fun h => disjoint_left.mp hFU.1 hTF (by rw [h, hB1c]; simp))
          (fun h => disjoint_left.mp hFU.1 hTF (by rw [h, hB2c]; simp)) a b hab ha hb)
        (fun a b hab ⟨q, hqA, _, hq1⟩ => hbadB.2.2.1 a b hab ⟨q, hqA, hq1⟩)
        (fun T hTc0 => by
          have hne : T ≠ T0 := fun h => his_inj.ne (by decide : (0 : Fin 4) ≠ 3) (hTc0.symm.trans (h ▸ hT0c))
          have hlin := QuadFrame.linear hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1) T0.1 (QuadCore.subset hM (mem_filter.mp T0.2).1) (fun h => hne (Subtype.ext h))
          exact (card_le_card (subset_inter inter_subset_left (inter_subset_right.trans (by rw [hT0]; intro v hv; simp only [mem_insert, mem_singleton] at hv ⊢; exact Or.inr hv)))).trans hlin)
        hcurMc_le (by rcases hcurMc_23 with h | h <;> (clear * - h; omega))
        (by rw [← htsplit.1]; exact hR_le)
        hsp_rW2.1
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide))
        (Nat.le_sub_of_add_le' (by have h15 := hYS8.1; rw [hRU3_c2] at h15; exact (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add hc2_y0.1 hc2_y1.1) hc2_y2.1) (c2 t1 + c2 t2)) q4_act).trans (by rw [← Nat.add_assoc (c2 t1 + c2 t2), ← Nat.add_assoc (c2 t1 + c2 t2)]; exact (Nat.le_add_right _ _).trans h15)))
        (Nat.le_sub_of_add_le' (by have hfeq : (A.filter fun q => q.2 ∉ used c A x ∧ q.1 = {ws 1, ws 2}).card = (A.filter fun q => q.2 ∈ (univ : Finset I) \ used c A x ∧ q.1 = {ws 1, ws 2}).card := congrArg Finset.card (Finset.filter_congr fun q _ => by simp); rw [hfeq, ← Nat.add_assoc]; exact hs8_cur_le))
    ·
      intro remQ hremQ
      exact hsp_rW2.2 remQ hremQ
set_option maxHeartbeats 4000000 in
private lemma subA0_checkEw_true (hDp : DpA0E0Ok) {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6) {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c') (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A)
    (hr6 : ∀ v : V, rdeg M A v ≤ 6) (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {is : Fin 4 → I} (his_inj : Function.Injective is)
    {Y W : B} (hYeq : Y = nb (remaining M A) x) (hYcard : Y.card = 6)
    (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4})
    (hdisj_YW : Disjoint Y W) (hxY : x ∉ Y) (hxW : x ∉ W) (hun_V : insert x Y ∪ W = univ)
    {p0 : Entry} (hp0_eq : p0 = ({x, ws 0}, is 0))
    (hux : used c A x = {is 0, is 1, is 2, is 3})
    {f0 : I} (hf0x : f0 ∉ used c A x) (hf0w0 : f0 ∉ used c A (ws 0))
    (hF0_12 : ∀ f : I, f ∉ used c A x → f ∈ used c A (ws 1) ∧ f ∈ used c A (ws 2))
    (hA0 : (({x, ws 0} : B), is 0) ∈ A) (hA1 : (({x, ws 1} : B), is 1) ∈ A) (hA2 : (({x, ws 2} : B), is 2) ∈ A)
    {B1 B2 T0 : ↑(Triples M)} (hT0 : T0.1 = {x, ws 3, ws 4}) (hT0c : c T0 = is 3)
    (hB1c : c B1 = is 1) (hB2c : c B2 = is 2)
    (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 1) (hpdx : pd M x = 9)
    (hT0_only_x : ∀ T : ↑(Triples M), x ∈ T.1 → T = T0)
    (hF4_sub_Y : ∀ y ∈ Y, a1a0_F4 M c A x p0 ⊆ used c A y)
    (hnoAY : ∀ q ∈ A, q.2 ∈ a1a0_F4 M c A x p0 → ¬ q.1 ⊆ Y)
    (hno_xY : ∀ y ∈ Y, ∀ q ∈ A, ¬ (x ∈ q.1 ∧ y ∈ q.1))
    (hcsz3_34 : csz c (is 3) = 1 → 3 ≤ td M (ws 3) ∧ 3 ≤ td M (ws 4) ∧ pd M (ws 3) + pd M (ws 4) ≤ 6 ∧
      ∀ f ∈ a1a0_F4 M c A x p0, csz c f ≤ 2)
    {m1 m2 ew forbE : Nat}
    (hm1_lt : m1 < 32) (hm2_lt : m2 < 32)
    (hm1_bit : ∀ k : Fin 5, bit m1 k.1 = decide (ws k ∈ B1.1))
    (hm2_bit : ∀ k : Fin 5, bit m2 k.1 = decide (ws k ∈ B2.1))
    (hm1_pop : pop5 m1 = (B1.1 ∩ W).card) (hm2_pop : pop5 m2 = (B2.1 ∩ W).card)
    (hew_bit : ∀ a b : Fin 5, a ≠ b → bit ew (edgeIdx a.1 b.1) = decide (({ws a, ws b} : B) ∈ remaining M A))
    (hew_deg : ∀ k : Fin 5, degW ew k.1 = (nb (remaining M A) (ws k) ∩ W).card)
    (hforbE : forbE = or10 (maskToForb m1) (maskToForb m2)) :
    checkEwV7 m1 m2 (csz c (is 3)) forbE ew = true := by
  let csz3 := csz c (is 3)
  let badE := or10 ew forbE
  let F4 := a1a0_F4 M c A x p0
  let U3 : Finset I := {is 1, is 2, is 3}
  let RF4 := (Triples M).attach.filter fun T => c T ∈ F4
  let RU3 := (Triples M).attach.filter fun T => c T ∈ U3
  have hFU := sa0_F4_eq_insert his_inj hp0_eq hux
  have hbadB := sa0_badE_bits hL hM hA hws_inj hm1_bit hm2_bit hew_bit hm1_lt hm2_lt
  dsimp only at hbadB; rw [← hforbE] at hbadB
  have hswap5 : ∀ k : Fin 5, 0 < (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card → 5 ≤ rdeg M A (ws k) := fun k hpos' => by
    obtain ⟨q, hq⟩ := card_pos.mp hpos'
    obtain ⟨hqA, hqF, hwkq, ⟨y, hy⟩⟩ := mem_filter.mp hq
    have hP := (hA.1 q hqA).1
    obtain ⟨z, _, hz⟩ := ends (pair2 hP) hwkq
    have hne_yk : y ≠ ws k := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (by rw [h, hWeq]; fin_cases k <;> simp)
    have hyz : y = z := (show y = ws k ∨ y = z by simpa [hz] using (mem_inter.mp hy).1).resolve_left hne_yk
    have hqeq : q = ({y, ws k}, q.2) := Prod.ext (by rw [hz, ← hyz, Finset.pair_comm]) rfl
    exact a1a0_swap_rdeg_ge hA hmin hrx (hp0_eq ▸ hA0) (by rw [hp0_eq]; simp) hf0x (by rw [hp0_eq]; simp)
      (fun h => hxW (h ▸ by rw [hWeq]; simp)) hf0w0 (hYeq ▸ (mem_inter.mp hy).2) (hqeq ▸ hqA) hqF
  have hcsz3_p34 : csz3 = 1 → (A.filter fun q => q.2 ∈ F4 ∧ ws 3 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = 0 ∧
      (A.filter fun q => q.2 ∈ F4 ∧ ws 4 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = 0 := fun h1 => by
    have htd3 := (hcsz3_34 h1).1; have htd4 := (hcsz3_34 h1).2.1
    have hdb3 := sa0_d_bound_quad hM (ws 3); have hdb4 := sa0_d_bound_quad hM (ws 4)
    have hsp3 := residual_split hA (ws 3); have hsp4 := residual_split hA (ws 4)
    constructor
    · by_contra hne; have hr5 := hswap5 3 (Nat.pos_of_ne_zero hne)
      have hac1 : 1 ≤ ac A (ws 3) := (Nat.pos_of_ne_zero hne).trans_le (card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1⟩)
      omega
    · by_contra hne; have hr5 := hswap5 4 (Nat.pos_of_ne_zero hne)
      have hac1 : 1 ≤ ac A (ws 4) := (Nat.pos_of_ne_zero hne).trans_le (card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1⟩)
      omega
  have hcsz3_4 : csz3 = 4 → ∀ k : Fin 5, k.1 < 3 → is 3 ∈ tc c (ws k) := fun h4 k _ => sa0_csz4_cover hc h4 (ws k)
  have hwp : ∀ k : Fin 5, _ := fun k =>
    subA0_w_props hL hM hc hA hws_inj his_inj hYeq hYcard hWeq hdisj_YW hxY hxW hun_V hp0_eq hux ⟨f0, hf0x, hf0w0⟩
      hF0_12 hA0 hA1 hA2 hT0 hT0c hB1c hB2c hm1_bit hm2_bit hm1_pop hm2_pop
      (fun h1 => ⟨(hcsz3_34 h1).1, (hcsz3_34 h1).2.1⟩) hcsz3_4
      (fun a b hab ⟨q, hqA, _, hq1⟩ => hbadB.2.2.1 a b hab ⟨q, hqA, hq1⟩) hew_deg hr6 hswap5 hcsz3_p34 k
  let mkO (k : Fin 5) : EOpt :=
    let pz := (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card
    let rd := if 0 < pz then rdeg M A (ws k) else degW ew k.1
    let ew_w := degW ew k.1
    let fdW := if k.1 == 1 || k.1 == 2 then freeDegW badE k.1 else 0
    let bp := pop3 (buW m1 m2 k.1)
    let td0 := td0W m1 m2 k.1
    let tdM := tdMinW m1 m2 csz3 k.1
    let qd := qdW m1 m2 k.1
    let uY := uYW m1 m2 k.1
    let ba := if Nat.blt k.1 3 then 1 else 0
    let cap := minN 9 (11 - 2 * tdM - qd)
    let maxF := if k.1 == 0 then 3 else 4
    let ma := minN (9 - rd) (cap - rd)
    let tde := if k.1 == 1 || k.1 == 2 then tdM + (3 - minN 3 (minN (pz + fdW) (ma - 1))) else tdM
    let ma2 := minN ma (11 - rd - 2 * tde - qd)
    let mf := mfW k.1 pz
    let uMin := bp + mf
    let na := maxN (ba + pz) (2 * uMin + rd + qd - 11)
    let uh := minN 7 (minN (10 - rd) (minN (maxF + 3) ((11 - rd - qd + ma2) / 2)))
    let nw := rd - ew_w
    let freeY := 6 - (nw + pz + uY)
    let cEx := canExtraV k.1 rd na pz ma2 td0 tdM qd fdW
    let pdT := rd + na + nw + pz
    let nv := nw + (if rd == 5 then pz else 0)
    EOpt.mk pz rd nw pdT (rd + uMin + nw) (rd + na + 2 * nw) (pdT + 16 - 4 * pz) (pdT + 12 - 3 * pz) (pdT + 24 - 6 * pz) uh mf ma2 na ((11 + rd + ma2 - qd) / 2) (rd + ma2) freeY cEx nv
  have hmkO_mem : ∀ k : Fin 5, mkO k ∈ buildEOpts k.1 csz3 (degW ew k.1) (if k.1 == 1 || k.1 == 2 then freeDegW badE k.1 else 0)
      (pop3 (buW m1 m2 k.1)) (td0W m1 m2 k.1) (tdMinW m1 m2 csz3 k.1) (qdW m1 m2 k.1) (uYW m1 m2 k.1) := fun k => by
    exact buildEOpts_mem_of_okW k.2 (hwp k).2.2.2.2.1
  let o0 := mkO 0; let o1 := mkO 1; let o2 := mkO 2; let o3 := mkO 3; let o4 := mkO 4
  have ho_p : ∀ k : Fin 5, (EOpt.p (p5 o0 o1 o2 o3 o4 k)) =
      (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card := fun k => by fin_cases k <;> rfl
  have ho_r : ∀ k : Fin 5, (EOpt.r (p5 o0 o1 o2 o3 o4 k)) ≤ rdeg M A (ws k) := fun k => by
    fin_cases k <;> exact (hwp _).1
  have ho_nw : ∀ k : Fin 5, (EOpt.nw (p5 o0 o1 o2 o3 o4 k)) ≤ (nb (remaining M A) (ws k) ∩ Y).card := fun k => by
    fin_cases k <;> exact (hwp _).2.2.1
  have hmkO_eq : ∀ k : Fin 5,
      (EOpt.ma (p5 o0 o1 o2 o3 o4 k)) = maxAc2W m1 m2 csz3 badE k.1 (EOpt.p (p5 o0 o1 o2 o3 o4 k)) (EOpt.r (p5 o0 o1 o2 o3 o4 k)) ∧
      (EOpt.acM (p5 o0 o1 o2 o3 o4 k)) = acMinW m1 m2 csz3 k.1 (EOpt.p (p5 o0 o1 o2 o3 o4 k)) (EOpt.r (p5 o0 o1 o2 o3 o4 k)) ∧
      (EOpt.uh (p5 o0 o1 o2 o3 o4 k)) = uHi0W m1 m2 csz3 badE k.1 (EOpt.p (p5 o0 o1 o2 o3 o4 k)) (EOpt.r (p5 o0 o1 o2 o3 o4 k)) := fun k => by
    fin_cases k <;> (unfold p5; dsimp only [o0, o1, o2, o3, o4, mkO]; unfold uHi0W maxAc2W maxAc1W capW tdEffW acMinW; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, minN_eq, maxN_eq, Nat.blt_eq, beq_self_eq_true, Bool.or_true, Bool.or_false, show (0 == 1) = false from rfl, show (0 == 2) = false from rfl, show (1 == 0) = false from rfl, show (1 == 2) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl, show (3 == 0) = false from rfl, show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, show (4 == 0) = false from rfl, show (4 == 1) = false from rfl, show (4 == 2) = false from rfl, show (0 < 3) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩, show (1 < 3) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩, show (2 < 3) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩, show (3 < 3) = False from propext ⟨by decide, False.elim⟩, show (4 < 3) = False from propext ⟨by decide, False.elim⟩, Bool.false_eq_true, ↓reduceIte, Nat.max_eq_right (Nat.le_add_right _ _)]; exact ⟨by first | trivial | rfl, by first | trivial | rfl, by first | trivial | rfl⟩)
  have ho_ma : ∀ k : Fin 5, ac A (ws k) ≤ (EOpt.ma (p5 o0 o1 o2 o3 o4 k)) := fun k => by
    rw [(hmkO_eq k).1]; fin_cases k; exact (hwp 0).2.2.2.2.2.1; exact (hwp 1).2.2.2.2.2.1; exact (hwp 2).2.2.2.2.2.1; exact (hwp 3).2.2.2.2.2.1; exact (hwp 4).2.2.2.2.2.1
  have ho_acM : ∀ k : Fin 5, (EOpt.acM (p5 o0 o1 o2 o3 o4 k)) ≤ ac A (ws k) := fun k => by
    rw [(hmkO_eq k).2.1]; fin_cases k; exact (hwp 0).2.2.2.2.2.2.1; exact (hwp 1).2.2.2.2.2.2.1; exact (hwp 2).2.2.2.2.2.2.1; exact (hwp 3).2.2.2.2.2.2.1; exact (hwp 4).2.2.2.2.2.2.1
  have ho_uh : ∀ k : Fin 5, (used c A (ws k)).card ≤ (EOpt.uh (p5 o0 o1 o2 o3 o4 k)) := fun k => by
    rw [(hmkO_eq k).2.2]; fin_cases k; exact (hwp 0).2.2.2.2.2.2.2.1; exact (hwp 1).2.2.2.2.2.2.2.1; exact (hwp 2).2.2.2.2.2.2.2.1; exact (hwp 3).2.2.2.2.2.2.2.1; exact (hwp 4).2.2.2.2.2.2.2.1
  have ho_pd_le : ∀ k : Fin 5, pd M (ws k) ≤ (EOpt.r (p5 o0 o1 o2 o3 o4 k)) +
      (EOpt.ma (p5 o0 o1 o2 o3 o4 k)) := fun k => by
    rw [(hmkO_eq k).1]; fin_cases k; exact (hwp 0).2.2.2.2.2.2.2.2.1; exact (hwp 1).2.2.2.2.2.2.2.2.1; exact (hwp 2).2.2.2.2.2.2.2.2.1; exact (hwp 3).2.2.2.2.2.2.2.2.1; exact (hwp 4).2.2.2.2.2.2.2.2.1
  have ho_mf : ∀ k : Fin 5, (EOpt.mf (p5 o0 o1 o2 o3 o4 k)) ≤ (used c A (ws k) ∩ F4).card := fun k => by
    have hpz_le : ∀ j : Fin 5, (A.filter fun q => q.2 ∈ F4 ∧ ws j ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card ≤ (used c A (ws j) ∩ F4).card := fun j =>
      card_le_card_of_injOn Prod.snd
        (fun q hq => by
          obtain ⟨hqA, hqF, hwk, _⟩ := mem_filter.mp hq
          exact Finset.mem_coe.mpr (mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨q, hqA, hwk, rfl⟩), hqF⟩))
        (fun q1 h1 q2 h2 heq => by
          by_contra hne
          exact disjoint_left.mp ((hA.2 q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne).2 heq)
            (mem_filter.mp h1).2.2.1 (mem_filter.mp h2).2.2.1)
    have h0 : is 0 ∈ used c A (ws 0) ∩ F4 := mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨({x, ws 0}, is 0), hA0, by simp, rfl⟩),
      by dsimp only [F4]; rw [hFU.2.2]; exact ⟨his_inj.ne (by decide), his_inj.ne (by decide), his_inj.ne (by decide)⟩⟩
    fin_cases k
    · let Qf0 := A.filter fun q => q.2 ∈ F4 ∧ ws 0 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty
      change 1 + Qf0.card ≤ (used c A (ws 0) ∩ F4).card
      have hnot0 : is 0 ∉ Qf0.image Prod.snd := by
        intro hmem; obtain ⟨q, hq, hq0⟩ := mem_image.mp hmem
        have hqne : q ≠ ({x, ws 0}, is 0) := fun he => by
          obtain ⟨y, hy⟩ := (mem_filter.mp hq).2.2.2
          have hyin : y ∈ ({x, ws 0} : B) := by have hq1 : q.1 = {x, ws 0} := congrArg Prod.fst he; rw [← hq1]; exact (mem_inter.mp hy).1
          rcases (show y = x ∨ y = ws 0 by simpa using hyin) with rfl | rfl
          · exact hxY (mem_inter.mp hy).2
          · exact disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (by rw [hWeq]; simp)
        exact disjoint_left.mp ((hA.2 q (mem_filter.mp hq).1 _ hA0 hqne).2 hq0) (mem_filter.mp hq).2.2.1 (by simp)
      have hinj : Set.InjOn Prod.snd (Qf0 : Set Entry) := fun q1 h1 q2 h2 heq => by
        by_contra hne
        exact disjoint_left.mp ((hA.2 q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne).2 heq)
          (mem_filter.mp h1).2.2.1 (mem_filter.mp h2).2.2.1
      have hsub : insert (is 0) (Qf0.image Prod.snd) ⊆ used c A (ws 0) ∩ F4 := insert_subset h0 fun col hc' => by
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hc'
        obtain ⟨hqA, hqF, hwk, _⟩ := mem_filter.mp hq
        exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨q, hqA, hwk, rfl⟩), hqF⟩
      have hcard := (card_insert_of_notMem hnot0).trans (congrArg (· + 1) (card_image_of_injOn hinj))
      have hle := card_le_card hsub; rw [hcard] at hle; omega
    · change maxN (0 + (A.filter fun q => q.2 ∈ F4 ∧ ws 1 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card) 3 ≤ (used c A (ws 1) ∩ F4).card
      rw [maxN_eq, Nat.zero_add]
      obtain ⟨f1, f2, f3, hf12, hf13, hf23, hF0_eq⟩ := sa0_F0_card3 his_inj hux
      have hsub : ((univ : Finset I) \ used c A x) ⊆ used c A (ws 1) ∩ F4 := fun f hf =>
        mem_inter.mpr ⟨(hF0_12 f (mem_sdiff.mp hf).2).1, by dsimp only [F4]; rw [hFU.2.2]; have hn := (mem_sdiff.mp hf).2; rw [hux] at hn; exact ⟨fun h => hn (h ▸ by simp), fun h => hn (h ▸ by simp), fun h => hn (h ▸ by simp)⟩⟩
      have h3 : ((univ : Finset I) \ used c A x).card = 3 := by
        rw [hF0_eq, card_insert_of_notMem (by simp [hf12, hf13]), card_pair hf23]
      exact max_le (hpz_le 1) (h3.symm.trans_le (card_le_card hsub))
    · change maxN (0 + (A.filter fun q => q.2 ∈ F4 ∧ ws 2 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card) 3 ≤ (used c A (ws 2) ∩ F4).card
      rw [maxN_eq, Nat.zero_add]
      obtain ⟨f1, f2, f3, hf12, hf13, hf23, hF0_eq⟩ := sa0_F0_card3 his_inj hux
      have hsub : ((univ : Finset I) \ used c A x) ⊆ used c A (ws 2) ∩ F4 := fun f hf =>
        mem_inter.mpr ⟨(hF0_12 f (mem_sdiff.mp hf).2).2, by dsimp only [F4]; rw [hFU.2.2]; have hn := (mem_sdiff.mp hf).2; rw [hux] at hn; exact ⟨fun h => hn (h ▸ by simp), fun h => hn (h ▸ by simp), fun h => hn (h ▸ by simp)⟩⟩
      have h3 : ((univ : Finset I) \ used c A x).card = 3 := by
        rw [hF0_eq, card_insert_of_notMem (by simp [hf12, hf13]), card_pair hf23]
      exact max_le (hpz_le 2) (h3.symm.trans_le (card_le_card hsub))
    · change 0 + (A.filter fun q => q.2 ∈ F4 ∧ ws 3 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card ≤ (used c A (ws 3) ∩ F4).card
      rw [Nat.zero_add]; exact hpz_le 3
    · change 0 + (A.filter fun q => q.2 ∈ F4 ∧ ws 4 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card ≤ (used c A (ws 4) ∩ F4).card
      rw [Nat.zero_add]; exact hpz_le 4
  have ho_tdM : ∀ k : Fin 5, tdMinW m1 m2 csz3 k.1 ≤ td M (ws k) := fun k => by
    have hte := (hwp k).2.2.2.2.2.2.2.2.2.2.2.1; unfold tdEffW at hte; dsimp only at hte
    by_cases h12 : (k.1 == 1 || k.1 == 2) = true
    · rw [if_pos h12] at hte; exact (le_max_left _ _).trans hte
    · rw [if_neg h12] at hte; exact hte
  have ho_qd : ∀ k : Fin 5, qdW m1 m2 k.1 ≤ (M.filter fun b => b.card = 4 ∧ ws k ∈ b).card := fun k => (hwp k).2.2.2.2.2.2.2.2.2.2.2.2.1
  have ho_qdL : ∀ k : Fin 5, qdW m1 m2 k.1 ≤ quadDegree L (ws k) := fun k =>
    (ho_qd k).trans (card_le_card (filter_subset_filter _ (QuadCore.subset hM)))
  let b0 := if 2 ≤ csz c (is 1) then 1 else 0
  let b1 := if 2 ≤ csz c (is 2) then 1 else 0
  let csz2 := b0 + b1 * 2 + (if Nat.ble 2 csz3 then 4 else 0)
  have hb0_01 : b0 = 0 ∨ b0 = 1 := by dsimp only [b0]; split_ifs <;> simp
  have hb1_01 : b1 = 0 ∨ b1 = 1 := by dsimp only [b1]; split_ifs <;> simp
  have hb0_iff : b0 = 1 ↔ 2 ≤ csz c (is 1) := by dsimp only [b0]; split_ifs with h <;> simp [h]
  have hb1_iff : b1 = 1 ↔ 2 ≤ csz c (is 2) := by dsimp only [b1]; split_ifs with h <;> simp [h]
  have hno_x_ne3 : ∀ col : I, col ≠ is 3 → ∀ T ∈ cblk c col, x ∉ T.1 := fun col hne T hT hxT =>
    hne ((mem_filter.mp hT).2.symm.trans ((congrArg c (hT0_only_x T hxT)).trans hT0c))
  have hul : ∀ k : Fin 5, _ := fun k =>
    subA0_u_local hL hM hc hpos hA hws_inj his_inj hYeq hYcard hWeq hdisj_YW hxY hxW hun_V hp0_eq hux ⟨f0, hf0x, hf0w0⟩
      hF0_12 hA0 hA1 hA2 hT0 hT0c hB1c hB2c hT0_only_x hm1_bit hm2_bit hm1_pop hm2_pop rfl hb0_01 hb1_01
      (fun h0 => by have hp := hpos (is 1); have hn : ¬ 2 ≤ csz c (is 1) := fun h => (by have := hb0_iff.mpr h; omega); omega)
      (fun h0 => by have hp := hpos (is 2); have hn : ¬ 2 ≤ csz c (is 2) := fun h => (by have := hb1_iff.mpr h; omega); omega)
      rfl (fun a b hab ⟨q, hqA, _, hq1⟩ => hbadB.2.2.1 a b hab ⟨q, hqA, hq1⟩)
      (fun a b hab ⟨q, hqA, _, hq1⟩ => hbadB.2.2.1 a b hab ⟨q, hqA, hq1⟩)
      hew_deg k (o := mkO k) rfl (by fin_cases k; exact ho_r 0; exact ho_r 1; exact ho_r 2; exact ho_r 3; exact ho_r 4)
      (by fin_cases k; exact ho_nw 0; exact ho_nw 1; exact ho_nw 2; exact ho_nw 3; exact ho_nw 4)
      rfl (by fin_cases k; exact ho_ma 0; exact ho_ma 1; exact ho_ma 2; exact ho_ma 3; exact ho_ma 4)
      rfl (ho_tdM k) (ho_qd k) (by fin_cases k; exact ho_mf 0; exact ho_mf 1; exact ho_mf 2; exact ho_mf 3; exact ho_mf 4)
      (by have huh := (hwp k).2.2.2.2.2.2.2.1; exact huh)
  let mkU (k : Fin 5) : UOpt :=
    let oV := mkO k
    let buV := buW m1 m2 k.1
    let u := b2n (decide (is 1 ∈ used c A (ws k))) + b2n (decide (is 2 ∈ used c A (ws k))) * 2 + b2n (decide (is 3 ∈ used c A (ws k))) * 4
    let ba := if Nat.blt k.1 3 then 1 else 0
    let maxF := if k.1 == 0 then 3 else 4
    let newB := diff3 u buV
    let forcedA := pop3 (diff3 newB csz2)
    let pu := pop3 u
    let na := maxN (ba + (EOpt.p oV) + forcedA) (2 * (pu + (EOpt.mf oV)) + (EOpt.r oV) + qdW m1 m2 k.1 - 11)
    let uh := minN 7 (minN (10 - (EOpt.r oV)) (minN (maxF + pu) ((11 - (EOpt.r oV) - qdW m1 m2 k.1 + (EOpt.ma oV)) / 2)))
    let remA := (EOpt.ma oV) - ba - (EOpt.p oV) - forcedA
    let fIn := if remA == 0 then and3 newB csz2 else 0
    UOpt.mk u uh na (na - (EOpt.acM oV)) (pu - pop3 buV) fIn
  let u0 := mkU 0; let u1 := mkU 1; let u2 := mkU 2; let u3 := mkU 3; let u4 := mkU 4
  have hYS8 := subA0_Y_and_S8_pairs hL hM hc hA hws_inj his_inj hYeq hYcard hWeq hdisj_YW hxY hxW hun_V hp0_eq hux hF4_sub_Y hnoAY hno_xY
  have hu_bit : ∀ k : Fin 5, ∀ j : Fin 3,
      bit (p5 (UOpt.u u0) (UOpt.u u1) (UOpt.u u2) (UOpt.u u3) (UOpt.u u4) k) j.1 =
      decide (is ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ∈ used c A (ws k)) := fun k j => by
    have hb := sa0_bit_mk3 (decide (is 1 ∈ used c A (ws k))) (decide (is 2 ∈ used c A (ws k))) (decide (is 3 ∈ used c A (ws k)))
    fin_cases k <;> fin_cases j <;> first | exact hb.2.1 | exact hb.2.2.1 | exact hb.2.2.2
  have hYU3 := subA0_Y_U3_counts hL hM hc hA hws_inj his_inj hYeq hYcard hWeq hdisj_YW hxY hxW hun_V hp0_eq hux hA0 hA1 hA2
    hT0 hT0c hB1c hB2c hrx hacx htdx hF4_sub_Y hnoAY hno_xY hm1_bit hm2_bit
    (fun k => by fin_cases k <;> exact (ho_p _).symm)
    (fun k => by fin_cases k <;> exact ho_nw _)
    (fun k => by fin_cases k <;> exact ho_ma _)
    (ho_r 3) (ho_r 4) (fun h1 => (hcsz3_34 h1).2.2.1) hu_bit
  have htsplit := sa0_triples_split his_inj hp0_eq hux
  let R_act := RF4.card
  let sp_act := ∑ v : V, pd M v
  let q4_act := ∑ T ∈ RF4, (T.1 ∩ Y).card.choose 2
  have hsp72 : sp_act ≤ 72 := E19H4Absorb7Pd9H1.sum_pd_le_72 hL hM
  have hsp126 : sp_act + 6 * (R_act + 3 + ((csz c (is 1) - 1) + (csz c (is 2) - 1) + (csz3 - 1))) ≤ 126 := by
    have h126 := sa0_sum_pd_126 hL hM; have hts := htsplit.2
    have h1 := hpos (is 1); have h2 := hpos (is 2); have h3 := hpos (is 3)
    dsimp only [sp_act, R_act, RF4, F4, csz3] at hts ⊢; omega
  have hR_13 : R_act + 3 + ((csz c (is 1) - 1) + (csz c (is 2) - 1) + (csz3 - 1)) ≤ 13 := by
    have hlc := large_count hL hM; have hts := htsplit.2
    have h1 := hpos (is 1); have h2 := hpos (is 2); have h3 := hpos (is 3)
    dsimp only [R_act, RF4, F4, csz3] at hts ⊢; omega
  have hF4c : F4.card = 4 := by
    have hu := card_union_of_disjoint hFU.1
    have hU3c : U3.card = 3 := by
      dsimp only [U3]; rw [card_insert_of_notMem (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
        card_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
    change (a1a0_F4 M c A x p0 ∪ {is 1, is 2, is 3}).card = F4.card + U3.card at hu
    rw [hFU.2.1, card_univ, Fintype.card_fin, hU3c] at hu; omega
  have hR4 : 4 ≤ R_act := by
    calc 4 = ∑ _f ∈ F4, 1 := by rw [sum_const, smul_eq_mul, mul_one, hF4c]
      _ ≤ ∑ f ∈ F4, csz c f := sum_le_sum fun f _ => hpos f
      _ = R_act := htsplit.1.symm
  have hR_csz1 : csz3 = 1 → R_act ≤ 8 := fun h1 => by
    calc R_act = ∑ f ∈ F4, csz c f := htsplit.1
      _ ≤ ∑ _f ∈ F4, 2 := sum_le_sum fun f hf => (hcsz3_34 h1).2.2.2 f hf
      _ = 8 := by rw [sum_const, smul_eq_mul, hF4c]
  have hF4_le3 : ∀ f ∈ F4, csz c f ≤ 3 := fun f hf =>
    sa0_csz_le3_of_no_x hc (hno_x_ne3 f (fun he => disjoint_left.mp hFU.1 hf (by rw [he]; simp)))
  have hT_freeY_eb : ∀ (T : ↑(Triples M)), T ≠ B1 → T ≠ B2 → T ≠ T0 → ∀ k : Fin 5, ws k ∈ T.1 →
      (T.1 ∩ Y).card ≤ (p5 (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4) k) := fun T h1 h2 h3 k hwkT => by
    let pzS := A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty
    let S_A := pzS.biUnion fun q => q.1 ∩ Y
    let S_B1 := if bit m1 k.1 then B1.1 ∩ Y else ∅
    let S_B2 := if bit m2 k.1 then B2.1 ∩ Y else ∅
    have ht1m : 3 - pop5 m1 ≤ (B1.1 ∩ Y).card := by
      have h3' : 3 ≤ B1.1.card := (mem_filter.mp B1.2).2
      have hxB1 : x ∉ B1.1 := hno_x_ne3 (is 1) (his_inj.ne (by decide)) B1 (mem_filter.mpr ⟨mem_attach _ _, hB1c⟩)
      have hsp : (B1.1 ∩ W).card + (B1.1 ∩ Y).card = B1.1.card := by
        have hd : Disjoint (B1.1 ∩ W) (B1.1 ∩ Y) := disjoint_left.mpr fun v a b => disjoint_left.mp hdisj_YW (mem_inter.mp b).2 (mem_inter.mp a).2
        rw [← card_union_of_disjoint hd, subset_antisymm (union_subset inter_subset_left inter_subset_left) (fun v hv => by
          rcases mem_union.mp (hun_V ▸ mem_univ v) with a | b
          · rcases mem_insert.mp a with rfl | hY'; exact (hxB1 hv).elim; exact mem_union_right _ (mem_inter.mpr ⟨hv, hY'⟩)
          · exact mem_union_left _ (mem_inter.mpr ⟨hv, b⟩))]
      rw [hm1_pop]; omega
    have ht2m : 3 - pop5 m2 ≤ (B2.1 ∩ Y).card := by
      have h3' : 3 ≤ B2.1.card := (mem_filter.mp B2.2).2
      have hxB2 : x ∉ B2.1 := hno_x_ne3 (is 2) (his_inj.ne (by decide)) B2 (mem_filter.mpr ⟨mem_attach _ _, hB2c⟩)
      have hsp : (B2.1 ∩ W).card + (B2.1 ∩ Y).card = B2.1.card := by
        have hd : Disjoint (B2.1 ∩ W) (B2.1 ∩ Y) := disjoint_left.mpr fun v a b => disjoint_left.mp hdisj_YW (mem_inter.mp b).2 (mem_inter.mp a).2
        rw [← card_union_of_disjoint hd, subset_antisymm (union_subset inter_subset_left inter_subset_left) (fun v hv => by
          rcases mem_union.mp (hun_V ▸ mem_univ v) with a | b
          · rcases mem_insert.mp a with rfl | hY'; exact (hxB2 hv).elim; exact mem_union_right _ (mem_inter.mpr ⟨hv, hY'⟩)
          · exact mem_union_left _ (mem_inter.mpr ⟨hv, b⟩))]
      rw [hm2_pop]; omega
    have hSA_card : S_A.card = pzS.card := by
      have hdisjA : (pzS : Set Entry).PairwiseDisjoint (fun q => q.1 ∩ Y) := fun q1 h1' q2 h2' hne => by
        change Disjoint _ _; rw [disjoint_left]; intro y hy1 hy2
        obtain ⟨z1, _, he1⟩ := ends (pair2 (hA.1 q1 (mem_filter.mp h1').1).1) (mem_filter.mp h1').2.2.1
        obtain ⟨z2, _, he2⟩ := ends (pair2 (hA.1 q2 (mem_filter.mp h2').1).1) (mem_filter.mp h2').2.2.1
        have hne_yk : y ≠ ws k := fun he => disjoint_left.mp hdisj_YW (mem_inter.mp hy1).2 (by rw [he, hWeq]; fin_cases k <;> simp)
        have h1y : z1 = y := ((show y = ws k ∨ y = z1 by simpa [he1] using (mem_inter.mp hy1).1).resolve_left hne_yk).symm
        have h2y : z2 = y := ((show y = ws k ∨ y = z2 by simpa [he2] using (mem_inter.mp hy2).1).resolve_left hne_yk).symm
        exact (hA.2 q1 (mem_filter.mp h1').1 q2 (mem_filter.mp h2').1 hne).1 (by rw [he1, he2, h1y, h2y])
      rw [card_biUnion hdisjA]
      calc ∑ q ∈ pzS, (q.1 ∩ Y).card = ∑ _q ∈ pzS, 1 := sum_congr rfl fun q hq => by
            obtain ⟨z, _, he⟩ := ends (pair2 (hA.1 q (mem_filter.mp hq).1).1) (mem_filter.mp hq).2.2.1
            obtain ⟨y, hy⟩ := (mem_filter.mp hq).2.2.2
            have hne_yk : y ≠ ws k := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (by rw [h, hWeq]; fin_cases k <;> simp)
            have hzy : z = y := ((show y = ws k ∨ y = z by simpa [he] using (mem_inter.mp hy).1).resolve_left hne_yk).symm
            have hqY : q.1 ∩ Y = {y} := by
              ext u; simp only [mem_inter, mem_singleton, he, hzy]
              exact ⟨fun ⟨hu, huY⟩ => (show u = ws k ∨ u = y by simpa using hu).resolve_left
                  (fun h => disjoint_left.mp hdisj_YW huY (by rw [h, hWeq]; fin_cases k <;> simp)),
                fun hu => by subst hu; exact ⟨by simp, (mem_inter.mp hy).2⟩⟩
            rw [hqY, card_singleton]
        _ = pzS.card := by rw [sum_const, smul_eq_mul, mul_one]
    have hdisj_sets :
        Disjoint (T.1 ∩ Y) (nb (remaining M A) (ws k) ∩ Y) ∧ Disjoint (T.1 ∩ Y) S_A ∧
        Disjoint (nb (remaining M A) (ws k) ∩ Y) S_A ∧ Disjoint (T.1 ∩ Y) S_B1 ∧ Disjoint (T.1 ∩ Y) S_B2 ∧
        Disjoint (nb (remaining M A) (ws k) ∩ Y) S_B1 ∧ Disjoint (nb (remaining M A) (ws k) ∩ Y) S_B2 ∧
        Disjoint S_A S_B1 ∧ Disjoint S_A S_B2 ∧ Disjoint S_B1 S_B2 := by
      have hne_yk : ∀ y ∈ Y, ws k ≠ y := fun y hy h => disjoint_left.mp hdisj_YW hy (by rw [← h, hWeq]; fin_cases k <;> simp)
      have hTP : ∀ (U : ↑(Triples M)), T ≠ U → ws k ∈ U.1 → Disjoint (T.1 ∩ Y) (U.1 ∩ Y) := fun U hne hwkU =>
        disjoint_left.mpr fun y a b => by
          have hlin := QuadFrame.linear hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1) U.1 (QuadCore.subset hM (mem_filter.mp U.2).1) (fun h => hne (Subtype.ext h))
          have hsub2 : ({ws k, y} : B) ⊆ T.1 ∩ U.1 := fun v hv => by
            rcases (show v = ws k ∨ v = y by simpa using hv) with rfl | rfl; exact mem_inter.mpr ⟨hwkT, hwkU⟩; exact mem_inter.mpr ⟨(mem_inter.mp a).1, (mem_inter.mp b).1⟩
          have hc' := card_le_card hsub2; rw [card_pair (hne_yk y (mem_inter.mp a).2)] at hc'; omega
      have hnbU : ∀ (U : ↑(Triples M)), ws k ∈ U.1 → Disjoint (nb (remaining M A) (ws k) ∩ Y) (U.1 ∩ Y) := fun U hwkU =>
        disjoint_left.mpr fun y a b => E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := U) (hne_yk y (mem_inter.mp a).2) hwkU (mem_inter.mp b).1 (mem_sdiff.mp (mem_nb.mp (mem_inter.mp a).1)).1
      have hAU : ∀ (U : ↑(Triples M)), ws k ∈ U.1 → Disjoint S_A (U.1 ∩ Y) := fun U hwkU =>
        disjoint_left.mpr fun y a b => by
          obtain ⟨q, hqF, hyq⟩ := mem_biUnion.mp a
          have hP := (hA.1 q (mem_filter.mp hqF).1).1
          obtain ⟨z, _, he⟩ := ends (pair2 hP) (mem_filter.mp hqF).2.2.1
          have hyz : y = z := (show y = ws k ∨ y = z by simpa [he] using (mem_inter.mp hyq).1).resolve_left (hne_yk y (mem_inter.mp hyq).2).symm
          exact E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := U) (hne_yk y (mem_inter.mp hyq).2) hwkU (mem_inter.mp b).1 (by rw [hyz, ← he]; exact hP)
      have hB12 : ws k ∈ B1.1 → ws k ∈ B2.1 → Disjoint (B1.1 ∩ Y) (B2.1 ∩ Y) := fun a b =>
        disjoint_left.mpr fun y hy1 hy2 => by
          have hne12 : B1 ≠ B2 := fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 2) (hB1c.symm.trans (h ▸ hB2c))
          have hlin := QuadFrame.linear hL B1.1 (QuadCore.subset hM (mem_filter.mp B1.2).1) B2.1 (QuadCore.subset hM (mem_filter.mp B2.2).1) (fun h => hne12 (Subtype.ext h))
          have hsub2 : ({ws k, y} : B) ⊆ B1.1 ∩ B2.1 := fun v hv => by
            rcases (show v = ws k ∨ v = y by simpa using hv) with rfl | rfl; exact mem_inter.mpr ⟨a, b⟩; exact mem_inter.mpr ⟨(mem_inter.mp hy1).1, (mem_inter.mp hy2).1⟩
          have hc' := card_le_card hsub2; rw [card_pair (hne_yk y (mem_inter.mp hy1).2)] at hc'; omega
      refine ⟨(hnbU T hwkT).symm, (hAU T hwkT).symm, disjoint_left.mpr fun y a b => ?_, ?_⟩
      · obtain ⟨q, hqF, hyq⟩ := mem_biUnion.mp b
        have hP := (hA.1 q (mem_filter.mp hqF).1).1
        obtain ⟨z, _, he⟩ := ends (pair2 hP) (mem_filter.mp hqF).2.2.1
        have hyz : y = z := (show y = ws k ∨ y = z by simpa [he] using (mem_inter.mp hyq).1).resolve_left (hne_yk y (mem_inter.mp hyq).2).symm
        exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp a).1)).2 (mem_image.mpr ⟨q, (mem_filter.mp hqF).1, by rw [he, hyz]⟩)
      · dsimp only [S_B1, S_B2]
        cases hb1' : bit m1 k.1 <;> cases hb2' : bit m2 k.1 <;> simp only [Bool.false_eq_true, ↓reduceIte, disjoint_empty_right, disjoint_empty_left, true_and, and_true]
        · have hwk2 := of_decide_eq_true ((hm2_bit k).symm.trans hb2'); exact ⟨hTP B2 h2 hwk2, hnbU B2 hwk2, hAU B2 hwk2⟩
        · have hwk1 := of_decide_eq_true ((hm1_bit k).symm.trans hb1'); exact ⟨hTP B1 h1 hwk1, hnbU B1 hwk1, hAU B1 hwk1⟩
        · have hwk1 := of_decide_eq_true ((hm1_bit k).symm.trans hb1'); have hwk2 := of_decide_eq_true ((hm2_bit k).symm.trans hb2')
          exact ⟨hTP B1 h1 hwk1, hTP B2 h2 hwk2, hnbU B1 hwk1, hnbU B2 hwk2, hAU B1 hwk1, hAU B2 hwk2, hB12 hwk1 hwk2⟩
    have hsubY : (T.1 ∩ Y) ∪ (nb (remaining M A) (ws k) ∩ Y) ∪ S_A ∪ S_B1 ∪ S_B2 ⊆ Y :=
      union_subset (union_subset (union_subset (union_subset inter_subset_right inter_subset_right)
        (biUnion_subset.mpr fun _ _ => inter_subset_right))
        (by dsimp only [S_B1]; split_ifs; exact inter_subset_right; exact empty_subset _))
        (by dsimp only [S_B2]; split_ifs; exact inter_subset_right; exact empty_subset _)
    have hcard := card_le_card hsubY
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_sets.2.2.2.2.1, hdisj_sets.2.2.2.2.2.2.1⟩, hdisj_sets.2.2.2.2.2.2.2.2.1⟩, hdisj_sets.2.2.2.2.2.2.2.2.2⟩),
        card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_sets.2.2.2.1, hdisj_sets.2.2.2.2.2.1⟩, hdisj_sets.2.2.2.2.2.2.2.1⟩),
        card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_sets.2.1, hdisj_sets.2.2.1⟩),
        card_union_of_disjoint hdisj_sets.1, hSA_card, hYcard] at hcard
    have hSB_ge : uYW m1 m2 k.1 ≤ S_B1.card + S_B2.card := by
      unfold uYW; dsimp only [S_B1, S_B2]
      have hs1 : (if bit m1 k.1 = true then B1.1 ∩ Y else ∅).card = if bit m1 k.1 = true then (B1.1 ∩ Y).card else 0 := by split_ifs <;> simp
      have hs2 : (if bit m2 k.1 = true then B2.1 ∩ Y else ∅).card = if bit m2 k.1 = true then (B2.1 ∩ Y).card else 0 := by split_ifs <;> simp
      rw [hs1, hs2]; split_ifs <;> omega
    have hnw := ho_nw k; have hp := ho_p k
    dsimp only [pzS, F4] at hcard; dsimp only [F4] at hp
    fin_cases k
    · change (EOpt.nw o0) ≤ _ at hnw; change (EOpt.p o0) = _ at hp; change uYW m1 m2 0 ≤ _ at hSB_ge; change _ ≤ 6 - ((EOpt.nw o0) + (EOpt.p o0) + uYW m1 m2 0); clear * - hcard hSB_ge hnw hp; omega
    · change (EOpt.nw o1) ≤ _ at hnw; change (EOpt.p o1) = _ at hp; change uYW m1 m2 1 ≤ _ at hSB_ge; change _ ≤ 6 - ((EOpt.nw o1) + (EOpt.p o1) + uYW m1 m2 1); clear * - hcard hSB_ge hnw hp; omega
    · change (EOpt.nw o2) ≤ _ at hnw; change (EOpt.p o2) = _ at hp; change uYW m1 m2 2 ≤ _ at hSB_ge; change _ ≤ 6 - ((EOpt.nw o2) + (EOpt.p o2) + uYW m1 m2 2); clear * - hcard hSB_ge hnw hp; omega
    · change (EOpt.nw o3) ≤ _ at hnw; change (EOpt.p o3) = _ at hp; change uYW m1 m2 3 ≤ _ at hSB_ge; change _ ≤ 6 - ((EOpt.nw o3) + (EOpt.p o3) + uYW m1 m2 3); clear * - hcard hSB_ge hnw hp; omega
    · change (EOpt.nw o4) ≤ _ at hnw; change (EOpt.p o4) = _ at hp; change uYW m1 m2 4 ≤ _ at hSB_ge; change _ ≤ 6 - ((EOpt.nw o4) + (EOpt.p o4) + uYW m1 m2 4); clear * - hcard hSB_ge hnw hp; omega
  have heb_ok : ∀ (j : Fin 3),
      ∀ T ∈ cblk c (is ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩), T ≠ (p3 B1 B2 T0 j) →
        x ∉ T.1 ∧ (∀ (a b : Fin 5), a ≠ b → ws a ∈ T.1 → ws b ∈ T.1 → bit badE (edgeIdx a.1 b.1) = false) ∧
        (∀ k : Fin 5, ws k ∈ T.1 → (T.1 ∩ Y).card ≤ match k.1 with | 0 => (EOpt.freeY o0) | 1 => (EOpt.freeY o1) | 2 => (EOpt.freeY o2) | 3 => (EOpt.freeY o3) | _ => (EOpt.freeY o4)) := fun j T hT hTne => by
    have hTc := (mem_filter.mp hT).2
    have hT_ne_all : T ≠ B1 ∧ T ≠ B2 ∧ T ≠ T0 := by
      fin_cases j
      · exact ⟨hTne, fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 2) (hTc.symm.trans (h ▸ hB2c)),
                     fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 3) (hTc.symm.trans (h ▸ hT0c))⟩
      · exact ⟨fun h => his_inj.ne (by decide : (2 : Fin 4) ≠ 1) (hTc.symm.trans (h ▸ hB1c)), hTne,
               fun h => his_inj.ne (by decide : (2 : Fin 4) ≠ 3) (hTc.symm.trans (h ▸ hT0c))⟩
      · exact ⟨fun h => his_inj.ne (by decide : (3 : Fin 4) ≠ 1) (hTc.symm.trans (h ▸ hB1c)),
               fun h => his_inj.ne (by decide : (3 : Fin 4) ≠ 2) (hTc.symm.trans (h ▸ hB2c)), hTne⟩
    exact ⟨fun hx => hT_ne_all.2.2 (hT0_only_x T hx),
      fun a b hab ha hb => hbadB.2.2.2 T hT_ne_all.1 hT_ne_all.2.1 a b hab ha hb,
      hT_freeY_eb T hT_ne_all.1 hT_ne_all.2.1 hT_ne_all.2.2⟩
  have heb0 := subA0_eb_bounds hL hM hc hws_inj hYcard hWeq hdisj_YW hxY hxW hun_V hB1c (sa0_csz_le4 hc (is 1)) (hpos (is 1)) (heb_ok 0)
  have heb1 := subA0_eb_bounds hL hM hc hws_inj hYcard hWeq hdisj_YW hxY hxW hun_V hB2c (sa0_csz_le4 hc (is 2)) (hpos (is 2)) (heb_ok 1)
  have heb2 := subA0_eb_bounds hL hM hc hws_inj hYcard hWeq hdisj_YW hxY hxW hun_V hT0c (sa0_csz_le4 hc (is 3)) (hpos (is 3)) (heb_ok 2)
  have heb2b := heb2.2 hT0
  have hcanEx_T : ∀ (T : ↑(Triples M)), T ≠ B1 → T ≠ B2 → T ≠ T0 → (c T = is 1 ∨ c T = is 2 ∨ c T = is 3) →
      ∀ k : Fin 5, ws k ∈ T.1 → (EOpt.canEx (p5 o0 o1 o2 o3 o4 k)) = true := fun T h1 h2 h3 hTU3 k hwkT => by
    have hbase := subA0_canExtraV_of_extra hM hc hA hws_inj hWeq hdisj_YW hxW hun_V his_inj hux hF0_12 hA0 hA1 hA2
      hT0 hT0c hB1c hB2c hm1_bit hm2_bit (fun a b hab ⟨q, hqA, _, hq1⟩ => hbadB.2.2.1 a b hab ⟨q, hqA, hq1⟩)
      (csz3 := csz3) (k := k) (rd := (EOpt.r (mkO k))) (acv := (EOpt.acM (mkO k))) (pz := (EOpt.p (mkO k))) (ma := (EOpt.ma (mkO k)))
      (by fin_cases k; exact ho_r 0; exact ho_r 1; exact ho_r 2; exact ho_r 3; exact ho_r 4) (by fin_cases k; exact ho_acM 0; exact ho_acM 1; exact ho_acM 2; exact ho_acM 3; exact ho_acM 4) (by fin_cases k; exact ho_ma 0; exact ho_ma 1; exact ho_ma 2; exact ho_ma 3; exact ho_ma 4)
      (by rw [← hp0_eq]) (ho_tdM k) (ho_qd k) hwkT hTU3 ⟨h1, h2, h3⟩
    fin_cases k <;> exact hbase
  apply checkEwV7_sound (o0 := o0) (o1 := o1) (o2 := o2) (o3 := o3) (o4 := o4)
  dsimp only
  have heOk_pair : ∀ (a b : Fin 5), a ≠ b →
      (!bit ew (edgeIdx a.1 b.1) ||
        (Nat.ble 7 ((EOpt.uh (match a.1 with | 0 => o0 | 1 => o1 | 2 => o2 | 3 => o3 | _ => o4)) +
                    (EOpt.uh (match b.1 with | 0 => o0 | 1 => o1 | 2 => o2 | 3 => o3 | _ => o4))) &&
         Nat.ble 14 ((EOpt.pt (match a.1 with | 0 => o0 | 1 => o1 | 2 => o2 | 3 => o3 | _ => o4)) +
                     (EOpt.pt (match b.1 with | 0 => o0 | 1 => o1 | 2 => o2 | 3 => o3 | _ => o4))) &&
         Nat.ble (6 + qdW m1 m2 a.1 + qdW m1 m2 b.1)
           ((EOpt.rm (match a.1 with | 0 => o0 | 1 => o1 | 2 => o2 | 3 => o3 | _ => o4)) +
            (EOpt.rm (match b.1 with | 0 => o0 | 1 => o1 | 2 => o2 | 3 => o3 | _ => o4))))) = true ∧
      (!bit ew (edgeIdx a.1 b.1) ||
        (or3 (UOpt.u (match a.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4))
             (UOpt.u (match b.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4)) == 7 &&
         Nat.ble (7 + pop3 (and3 (UOpt.u (match a.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4))
                                 (UOpt.u (match b.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4))))
           ((UOpt.uh (match a.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4)) +
            (UOpt.uh (match b.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4))))) = true := fun a b hab =>
    subA0_eOk_uEdge hM hA hmin hws_inj his_inj a b hab (hew_bit a b hab) (ho_uh a) (ho_uh b)
      (ho_qdL a) (ho_qdL b) (by fin_cases a <;> rfl) (by fin_cases b <;> rfl)
      (by fin_cases a <;> rfl) (by fin_cases b <;> rfl) (ho_pd_le a) (ho_pd_le b)
      (by fin_cases a <;> rfl) (by fin_cases b <;> rfl)
      (by fin_cases a <;> exact (hul _).2.2.2.2.1) (by fin_cases b <;> exact (hul _).2.2.2.2.1)
  have hpt34 : 5 ≤ (EOpt.pt o3) + (EOpt.pt o4) :=
    subA0_pt34_ge5 hL hM hT0 hpdx (ho_qdL 3) (ho_qdL 4) rfl rfl (ho_pd_le 3) (ho_pd_le 4)
  have hminExRu : minExRu ew (buW m1 m2 0) (buW m1 m2 1) (buW m1 m2 2) (buW m1 m2 3) (buW m1 m2 4) ≤
      (UOpt.dRu u0) + (UOpt.dRu u1) + (UOpt.dRu u2) + (UOpt.dRu u3) + (UOpt.dRu u4) :=
    subA0_minExRu hA hmin hew_bit hu_bit (fun k => by fin_cases k <;> exact (hul _).2.1)
      ⟨(hul 0).1, (hul 1).1, (hul 2).1, (hul 3).1, (hul 4).1⟩
  let t1 := (B1.1 ∩ Y).card; let t2 := (B2.1 ∩ Y).card
  let yEx0 := ∑ T ∈ (cblk c (is 1)).erase B1, (T.1 ∩ Y).card
  let yEx1 := ∑ T ∈ (cblk c (is 2)).erase B2, (T.1 ∩ Y).card
  let yEx2 := ∑ T ∈ (cblk c (is 3)).erase T0, (T.1 ∩ Y).card
  let c2Ex0_act := ∑ T ∈ (cblk c (is 1)).erase B1, (T.1 ∩ Y).card.choose 2
  let c2Ex1_act := ∑ T ∈ (cblk c (is 2)).erase B2, (T.1 ∩ Y).card.choose 2
  let c2Ex2_act := ∑ T ∈ (cblk c (is 3)).erase T0, (T.1 ∩ Y).card.choose 2
  let s8Ex0_act := ∑ T ∈ (cblk c (is 1)).erase B1, (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2
  let s8Ex1_act := ∑ T ∈ (cblk c (is 2)).erase B2, (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2
  let s8Ex2_act := ∑ T ∈ (cblk c (is 3)).erase T0, (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2
  have hRU3_c2 : ∑ T ∈ RU3, (T.1 ∩ Y).card.choose 2 = c2 t1 + c2 t2 + c2Ex0_act + c2Ex1_act + c2Ex2_act := by
    have hb : RU3 = cblk c (is 1) ∪ cblk c (is 2) ∪ cblk c (is 3) := by
      ext T; simp only [RU3, U3, cblk, mem_filter, mem_attach, true_and, mem_union, mem_insert, mem_singleton, or_assoc]
    have hd12 : Disjoint (cblk c (is 1)) (cblk c (is 2)) := disjoint_left.mpr fun T h1 h2 =>
      his_inj.ne (by decide : (1 : Fin 4) ≠ 2) ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hd123 : Disjoint (cblk c (is 1) ∪ cblk c (is 2)) (cblk c (is 3)) := disjoint_union_left.mpr
      ⟨disjoint_left.mpr fun T h1 h2 => his_inj.ne (by decide : (1 : Fin 4) ≠ 3) ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2),
       disjoint_left.mpr fun T h1 h2 => his_inj.ne (by decide : (2 : Fin 4) ≠ 3) ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)⟩
    rw [hb, sum_union hd123, sum_union hd12]
    rw [← add_sum_erase (cblk c (is 1)) _ (mem_filter.mpr ⟨mem_attach _ _, hB1c⟩ : B1 ∈ cblk c (is 1)),
        ← add_sum_erase (cblk c (is 2)) _ (mem_filter.mpr ⟨mem_attach _ _, hB2c⟩ : B2 ∈ cblk c (is 2)),
        ← add_sum_erase (cblk c (is 3)) _ (mem_filter.mpr ⟨mem_attach _ _, hT0c⟩ : T0 ∈ cblk c (is 3))]
    have hT0Y : (T0.1 ∩ Y).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
      rw [mem_inter, hT0] at hv; rcases (show v = x ∨ v = ws 3 ∨ v = ws 4 by simpa using hv.1) with rfl | rfl | rfl
      · exact hxY hv.2
      · exact disjoint_left.mp hdisj_YW hv.2 (by rw [hWeq]; simp)
      · exact disjoint_left.mp hdisj_YW hv.2 (by rw [hWeq]; simp))
    rw [hT0Y, show (0 : Nat).choose 2 = 0 by decide, Nat.zero_add, ← sa0_c2_eq_choose t1, ← sa0_c2_eq_choose t2]
    dsimp only [c2Ex0_act, c2Ex1_act, c2Ex2_act]; ac_rfl
  have hRU3_s8 : ∑ T ∈ RU3, (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2 =
      c2 (t1 + pop5 (and5 m1 6)) + c2 (t2 + pop5 (and5 m2 6)) + s8Ex0_act + s8Ex1_act + s8Ex2_act := by
    have hb : RU3 = cblk c (is 1) ∪ cblk c (is 2) ∪ cblk c (is 3) := by
      ext T; simp only [RU3, U3, cblk, mem_filter, mem_attach, true_and, mem_union, mem_insert, mem_singleton, or_assoc]
    have hd12 : Disjoint (cblk c (is 1)) (cblk c (is 2)) := disjoint_left.mpr fun T h1 h2 =>
      his_inj.ne (by decide : (1 : Fin 4) ≠ 2) ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hd123 : Disjoint (cblk c (is 1) ∪ cblk c (is 2)) (cblk c (is 3)) := disjoint_union_left.mpr
      ⟨disjoint_left.mpr fun T h1 h2 => his_inj.ne (by decide : (1 : Fin 4) ≠ 3) ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2),
       disjoint_left.mpr fun T h1 h2 => his_inj.ne (by decide : (2 : Fin 4) ≠ 3) ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)⟩
    rw [hb, sum_union hd123, sum_union hd12]
    rw [← add_sum_erase (cblk c (is 1)) _ (mem_filter.mpr ⟨mem_attach _ _, hB1c⟩ : B1 ∈ cblk c (is 1)),
        ← add_sum_erase (cblk c (is 2)) _ (mem_filter.mpr ⟨mem_attach _ _, hB2c⟩ : B2 ∈ cblk c (is 2)),
        ← add_sum_erase (cblk c (is 3)) _ (mem_filter.mpr ⟨mem_attach _ _, hT0c⟩ : T0 ∈ cblk c (is 3))]
    have hT0S8 : (T0.1 ∩ (Y ∪ {ws 1, ws 2})).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
      rw [mem_inter, hT0] at hv; rcases (show v = x ∨ v = ws 3 ∨ v = ws 4 by simpa using hv.1) with rfl | rfl | rfl
      · rcases mem_union.mp hv.2 with hY' | h12; exact hxY hY'
        rcases (show v = ws 1 ∨ v = ws 2 by simpa using h12) with h | h <;> exact hxW (h ▸ by rw [hWeq]; simp)
      · rcases mem_union.mp hv.2 with hY' | h12; exact disjoint_left.mp hdisj_YW hY' (by rw [hWeq]; simp)
        rcases (show ws 3 = ws 1 ∨ ws 3 = ws 2 by simpa using h12) with h | h
        · exact hws_inj.ne (by decide : (3 : Fin 5) ≠ 1) h
        · exact hws_inj.ne (by decide : (3 : Fin 5) ≠ 2) h
      · rcases mem_union.mp hv.2 with hY' | h12; exact disjoint_left.mp hdisj_YW hY' (by rw [hWeq]; simp)
        rcases (show ws 4 = ws 1 ∨ ws 4 = ws 2 by simpa using h12) with h | h
        · exact hws_inj.ne (by decide : (4 : Fin 5) ≠ 1) h
        · exact hws_inj.ne (by decide : (4 : Fin 5) ≠ 2) h)
    have hpop6 : ∀ (B0 : ↑(Triples M)) (m : Nat), (∀ k : Fin 5, bit m k.1 = decide (ws k ∈ B0.1)) →
        (B0.1 ∩ (Y ∪ {ws 1, ws 2})).card = (B0.1 ∩ Y).card + pop5 (and5 m 6) := fun B0 m hm => by
      have hd : Disjoint (B0.1 ∩ Y) (B0.1 ∩ {ws 1, ws 2}) := disjoint_left.mpr fun v a b =>
        disjoint_left.mp hdisj_YW (mem_inter.mp a).2 (by rw [hWeq]; rcases (show v = ws 1 ∨ v = ws 2 by simpa using (mem_inter.mp b).2) with rfl | rfl <;> simp)
      rw [inter_union_distrib_left, card_union_of_disjoint hd]; congr 1
      have h12 : ({ws 1, ws 2} : B).filter (· ∈ B0.1) = B0.1 ∩ {ws 1, ws 2} := by ext v; simp [and_comm]
      rw [← h12, card_filter, sum_pair (hws_inj.ne (by decide : (1 : Fin 5) ≠ 2))]
      have hb6 : ∀ j' : Fin 5, bit (and5 m 6) j'.1 = (bit m j'.1 && bit 6 j'.1) := fun j' => by
        unfold and5; have h := sa0_bit_mk5 (bit m 0 && bit 6 0) (bit m 1 && bit 6 1) (bit m 2 && bit 6 2) (bit m 3 && bit 6 3) (bit m 4 && bit 6 4)
        fin_cases j'; exact h.2.1; exact h.2.2.1; exact h.2.2.2.1; exact h.2.2.2.2.1; exact h.2.2.2.2.2
      unfold pop5
      rw [show bit (and5 m 6) 0 = (bit m 0 && bit 6 0) from hb6 0, show bit (and5 m 6) 1 = (bit m 1 && bit 6 1) from hb6 1,
          show bit (and5 m 6) 2 = (bit m 2 && bit 6 2) from hb6 2, show bit (and5 m 6) 3 = (bit m 3 && bit 6 3) from hb6 3,
          show bit (and5 m 6) 4 = (bit m 4 && bit 6 4) from hb6 4, show bit m 1 = _ from hm 1, show bit m 2 = _ from hm 2]
      by_cases h1 : ws 1 ∈ B0.1 <;> by_cases h2 : ws 2 ∈ B0.1 <;> simp [h1, h2, b2n, bit, pow2]
    rw [hT0S8, show (0 : Nat).choose 2 = 0 by decide, Nat.zero_add,
        hpop6 B1 m1 hm1_bit, hpop6 B2 m2 hm2_bit, ← sa0_c2_eq_choose, ← sa0_c2_eq_choose]
    dsimp only [s8Ex0_act, s8Ex1_act, s8Ex2_act, t1, t2]; ac_rfl
  have ht1m_le : 3 - pop5 m1 ≤ t1 := by
    have h3' : 3 ≤ B1.1.card := (mem_filter.mp B1.2).2
    have hxB1 : x ∉ B1.1 := hno_x_ne3 (is 1) (his_inj.ne (by decide)) B1 (mem_filter.mpr ⟨mem_attach _ _, hB1c⟩)
    have hsp : (B1.1 ∩ W).card + (B1.1 ∩ Y).card = B1.1.card := by
      have hd : Disjoint (B1.1 ∩ W) (B1.1 ∩ Y) := disjoint_left.mpr fun v a b => disjoint_left.mp hdisj_YW (mem_inter.mp b).2 (mem_inter.mp a).2
      rw [← card_union_of_disjoint hd, subset_antisymm (union_subset inter_subset_left inter_subset_left) (fun v hv => by
        rcases mem_union.mp (hun_V ▸ mem_univ v) with a | b
        · rcases mem_insert.mp a with rfl | hY'; exact (hxB1 hv).elim; exact mem_union_right _ (mem_inter.mpr ⟨hv, hY'⟩)
        · exact mem_union_left _ (mem_inter.mpr ⟨hv, b⟩))]
    dsimp only [t1]; rw [hm1_pop]; omega
  have ht2m_le : 3 - pop5 m2 ≤ t2 := by
    have h3' : 3 ≤ B2.1.card := (mem_filter.mp B2.2).2
    have hxB2 : x ∉ B2.1 := hno_x_ne3 (is 2) (his_inj.ne (by decide)) B2 (mem_filter.mpr ⟨mem_attach _ _, hB2c⟩)
    have hsp : (B2.1 ∩ W).card + (B2.1 ∩ Y).card = B2.1.card := by
      have hd : Disjoint (B2.1 ∩ W) (B2.1 ∩ Y) := disjoint_left.mpr fun v a b => disjoint_left.mp hdisj_YW (mem_inter.mp b).2 (mem_inter.mp a).2
      rw [← card_union_of_disjoint hd, subset_antisymm (union_subset inter_subset_left inter_subset_left) (fun v hv => by
        rcases mem_union.mp (hun_V ▸ mem_univ v) with a | b
        · rcases mem_insert.mp a with rfl | hY'; exact (hxB2 hv).elim; exact mem_union_right _ (mem_inter.mpr ⟨hv, hY'⟩)
        · exact mem_union_left _ (mem_inter.mpr ⟨hv, b⟩))]
    dsimp only [t2]; rw [hm2_pop]; omega
  have hsp_split : sp_act = 9 + (∑ y ∈ Y, pd M y) + (pd M (ws 0) + pd M (ws 1) + pd M (ws 2) + pd M (ws 3) + pd M (ws 4)) := by
    have hdisj_xYW : Disjoint (insert x Y) W := disjoint_insert_left.mpr ⟨hxW, hdisj_YW⟩
    have h1 : ∑ v : V, pd M v = (∑ v ∈ insert x Y, pd M v) + ∑ w ∈ W, pd M w := by rw [← sum_union hdisj_xYW, hun_V]
    dsimp only [sp_act]; rw [h1, sum_insert hxY, hpdx, sa0_sum_W hws_inj hWeq]
  have hpdA_le : 15 + ((EOpt.pd o0) + (EOpt.pd o1) + (EOpt.pd o2) + (EOpt.pd o3) + (EOpt.pd o4)) ≤ sp_act := by
    have hspY := hYU3.2.2.2.2.1
    have h0 := residual_split hA (ws 0); have h1 := residual_split hA (ws 1); have h2 := residual_split hA (ws 2)
    have h3 := residual_split hA (ws 3); have h4 := residual_split hA (ws 4)
    have r0 := ho_r 0; have r1 := ho_r 1; have r2 := ho_r 2; have r3 := ho_r 3; have r4 := ho_r 4
    have a0 := ho_acM 0; have a1 := ho_acM 1; have a2 := ho_acM 2; have a3 := ho_acM 3; have a4 := ho_acM 4
    rw [hsp_split]; have nw0 := ho_nw 0; have nw1 := ho_nw 1; have nw2 := ho_nw 2; have nw3 := ho_nw 3; have nw4 := ho_nw 4
    change (EOpt.r o0) ≤ _ at r0; change (EOpt.r o1) ≤ _ at r1; change (EOpt.r o2) ≤ _ at r2; change (EOpt.r o3) ≤ _ at r3; change (EOpt.r o4) ≤ _ at r4
    change (EOpt.acM o0) ≤ _ at a0; change (EOpt.acM o1) ≤ _ at a1; change (EOpt.acM o2) ≤ _ at a2; change (EOpt.acM o3) ≤ _ at a3; change (EOpt.acM o4) ≤ _ at a4
    have e0 : (EOpt.pd o0) = (EOpt.r o0) + (EOpt.acM o0) + (EOpt.nw o0) + (EOpt.p o0) := rfl; have e1 : (EOpt.pd o1) = (EOpt.r o1) + (EOpt.acM o1) + (EOpt.nw o1) + (EOpt.p o1) := rfl
    have e2 : (EOpt.pd o2) = (EOpt.r o2) + (EOpt.acM o2) + (EOpt.nw o2) + (EOpt.p o2) := rfl; have e3 : (EOpt.pd o3) = (EOpt.r o3) + (EOpt.acM o3) + (EOpt.nw o3) + (EOpt.p o3) := rfl
    have e4 : (EOpt.pd o4) = (EOpt.r o4) + (EOpt.acM o4) + (EOpt.nw o4) + (EOpt.p o4) := rfl
    change 6 + ((EOpt.nw o0) + (EOpt.nw o1) + (EOpt.nw o2) + (EOpt.nw o3) + (EOpt.nw o4)) + ((EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4)) + _ ≤ ∑ y ∈ Y, pd M y at hspY
    clear * - hspY h0 h1 h2 h3 h4 r0 r1 r2 r3 r4 a0 a1 a2 a3 a4 e0 e1 e2 e3 e4; omega
  have hf2A_le : 3 + ((EOpt.f2 o0) + (EOpt.f2 o1) + (EOpt.f2 o2) + (EOpt.f2 o3) + (EOpt.f2 o4)) + 2 * (t1 + t2 + yEx0 + yEx1 + yEx2) ≤ sp_act := by
    have h66 := hYS8.2.2.2.2.2.2.2
    have h0 := residual_split hA (ws 0); have h1 := residual_split hA (ws 1); have h2 := residual_split hA (ws 2)
    have h3 := residual_split hA (ws 3); have h4 := residual_split hA (ws 4)
    have r0 := ho_r 0; have r1 := ho_r 1; have r2 := ho_r 2; have r3 := ho_r 3; have r4 := ho_r 4
    have a0 := ho_acM 0; have a1 := ho_acM 1; have a2 := ho_acM 2; have a3 := ho_acM 3; have a4 := ho_acM 4
    have nw0 := ho_nw 0; have nw1 := ho_nw 1; have nw2 := ho_nw 2; have nw3 := ho_nw 3; have nw4 := ho_nw 4
    have hcov0 := hYU3.1 0; have hcov1 := hYU3.1 1; have hcov2 := hYU3.1 2
    have heRYW : (EOpt.nw o0) + (EOpt.nw o1) + (EOpt.nw o2) + (EOpt.nw o3) + (EOpt.nw o4) ≤ ∑ k : Fin 5, (nb (remaining M A) (ws k) ∩ Y).card := by
      rw [sa0_sum_fin5]; change (EOpt.nw o0) ≤ _ at nw0; change (EOpt.nw o1) ≤ _ at nw1; change (EOpt.nw o2) ≤ _ at nw2; change (EOpt.nw o3) ≤ _ at nw3; change (EOpt.nw o4) ≤ _ at nw4; clear * - nw0 nw1 nw2 nw3 nw4; omega
    rw [hsp_split]; rw [sa0_sum_fin5] at h66 heRYW
    change (EOpt.r o0) ≤ _ at r0; change (EOpt.r o1) ≤ _ at r1; change (EOpt.r o2) ≤ _ at r2; change (EOpt.r o3) ≤ _ at r3; change (EOpt.r o4) ≤ _ at r4
    change (EOpt.acM o0) ≤ _ at a0; change (EOpt.acM o1) ≤ _ at a1; change (EOpt.acM o2) ≤ _ at a2; change (EOpt.acM o3) ≤ _ at a3; change (EOpt.acM o4) ≤ _ at a4
    have e0 : (EOpt.f2 o0) = (EOpt.r o0) + (EOpt.acM o0) + 2 * (EOpt.nw o0) := rfl; have e1 : (EOpt.f2 o1) = (EOpt.r o1) + (EOpt.acM o1) + 2 * (EOpt.nw o1) := rfl
    have e2 : (EOpt.f2 o2) = (EOpt.r o2) + (EOpt.acM o2) + 2 * (EOpt.nw o2) := rfl; have e3 : (EOpt.f2 o3) = (EOpt.r o3) + (EOpt.acM o3) + 2 * (EOpt.nw o3) := rfl
    have e4 : (EOpt.f2 o4) = (EOpt.r o4) + (EOpt.acM o4) + 2 * (EOpt.nw o4) := rfl
    change (Y.filter fun y => is 1 ∈ used c A y).card = t1 + yEx0 + (A.filter fun q => q.2 = is 1 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 1 ∧ q.1 ⊆ Y).card at hcov0
    change (Y.filter fun y => is 2 ∈ used c A y).card = t2 + yEx1 + (A.filter fun q => q.2 = is 2 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 2 ∧ q.1 ⊆ Y).card at hcov1
    change (Y.filter fun y => is 3 ∈ used c A y).card = 0 + yEx2 + (A.filter fun q => q.2 = is 3 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 3 ∧ q.1 ⊆ Y).card at hcov2
    clear * - h66 h0 h1 h2 h3 h4 r0 r1 r2 r3 r4 a0 a1 a2 a3 a4 e0 e1 e2 e3 e4 hcov0 hcov1 hcov2 heRYW; omega
  have hruA_le : 40 + ((EOpt.ru o0) + (EOpt.ru o1) + (EOpt.ru o2) + (EOpt.ru o3) + (EOpt.ru o4)) + ((UOpt.dRu u0) + (UOpt.dRu u1) + (UOpt.dRu u2) + (UOpt.dRu u3) + (UOpt.dRu u4)) +
      (t1 + t2 + yEx0 + yEx1 + yEx2) ≤ 100 := by
    have h100 := hYU3.2.2.2.2.2.2; rw [sa0_sum_fin5] at h100
    have hcov0 := hYU3.1 0; have hcov1 := hYU3.1 1; have hcov2 := hYU3.1 2
    have u0u := (hul 0).2.2.2.2.2.1; have u1u := (hul 1).2.2.2.2.2.1; have u2u := (hul 2).2.2.2.2.2.1
    have u3u := (hul 3).2.2.2.2.2.1; have u4u := (hul 4).2.2.2.2.2.1
    have sb0 : pop3 (buW m1 m2 0) ≤ pop3 (UOpt.u u0) := pop3_mono (buW_lt8 _ _ _) (hul 0).1 (hul 0).2.1
    have sb1 : pop3 (buW m1 m2 1) ≤ pop3 (UOpt.u u1) := pop3_mono (buW_lt8 _ _ _) (hul 1).1 (hul 1).2.1
    have sb2 : pop3 (buW m1 m2 2) ≤ pop3 (UOpt.u u2) := pop3_mono (buW_lt8 _ _ _) (hul 2).1 (hul 2).2.1
    have sb3 : pop3 (buW m1 m2 3) ≤ pop3 (UOpt.u u3) := pop3_mono (buW_lt8 _ _ _) (hul 3).1 (hul 3).2.1
    have sb4 : pop3 (buW m1 m2 4) ≤ pop3 (UOpt.u u4) := pop3_mono (buW_lt8 _ _ _) (hul 4).1 (hul 4).2.1
    have r0 := ho_r 0; have r1 := ho_r 1; have r2 := ho_r 2; have r3 := ho_r 3; have r4 := ho_r 4
    change (Y.filter fun y => is 1 ∈ used c A y).card = t1 + yEx0 + (A.filter fun q => q.2 = is 1 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 1 ∧ q.1 ⊆ Y).card at hcov0
    change (Y.filter fun y => is 2 ∈ used c A y).card = t2 + yEx1 + (A.filter fun q => q.2 = is 2 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 2 ∧ q.1 ⊆ Y).card at hcov1
    change (Y.filter fun y => is 3 ∈ used c A y).card = 0 + yEx2 + (A.filter fun q => q.2 = is 3 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 3 ∧ q.1 ⊆ Y).card at hcov2
    change (EOpt.r o0) ≤ _ at r0; change (EOpt.r o1) ≤ _ at r1; change (EOpt.r o2) ≤ _ at r2; change (EOpt.r o3) ≤ _ at r3; change (EOpt.r o4) ≤ _ at r4
    change pop3 (UOpt.u u0) + (EOpt.mf o0) ≤ _ at u0u; change pop3 (UOpt.u u1) + (EOpt.mf o1) ≤ _ at u1u; change pop3 (UOpt.u u2) + (EOpt.mf o2) ≤ _ at u2u
    change pop3 (UOpt.u u3) + (EOpt.mf o3) ≤ _ at u3u; change pop3 (UOpt.u u4) + (EOpt.mf o4) ≤ _ at u4u
    change 40 + ((EOpt.nw o0) + (EOpt.nw o1) + (EOpt.nw o2) + (EOpt.nw o3) + (EOpt.nw o4)) + _ + _ ≤ 100 at h100
    have e0 : (EOpt.ru o0) = (EOpt.r o0) + (pop3 (buW m1 m2 0) + (EOpt.mf o0)) + (EOpt.nw o0) := rfl; have e1 : (EOpt.ru o1) = (EOpt.r o1) + (pop3 (buW m1 m2 1) + (EOpt.mf o1)) + (EOpt.nw o1) := rfl
    have e2 : (EOpt.ru o2) = (EOpt.r o2) + (pop3 (buW m1 m2 2) + (EOpt.mf o2)) + (EOpt.nw o2) := rfl; have e3 : (EOpt.ru o3) = (EOpt.r o3) + (pop3 (buW m1 m2 3) + (EOpt.mf o3)) + (EOpt.nw o3) := rfl
    have e4 : (EOpt.ru o4) = (EOpt.r o4) + (pop3 (buW m1 m2 4) + (EOpt.mf o4)) + (EOpt.nw o4) := rfl
    have d0 : (UOpt.dRu u0) = pop3 (UOpt.u u0) - pop3 (buW m1 m2 0) := rfl; have d1 : (UOpt.dRu u1) = pop3 (UOpt.u u1) - pop3 (buW m1 m2 1) := rfl
    have d2 : (UOpt.dRu u2) = pop3 (UOpt.u u2) - pop3 (buW m1 m2 2) := rfl; have d3 : (UOpt.dRu u3) = pop3 (UOpt.u u3) - pop3 (buW m1 m2 3) := rfl
    have d4 : (UOpt.dRu u4) = pop3 (UOpt.u u4) - pop3 (buW m1 m2 4) := rfl
    clear * - h100 hcov0 hcov1 hcov2 u0u u1u u2u u3u u4u sb0 sb1 sb2 sb3 sb4 r0 r1 r2 r3 r4 e0 e1 e2 e3 e4 d0 d1 d2 d3 d4; omega
  have hf345_eq : (EOpt.f3 o0) + (EOpt.f3 o1) + (EOpt.f3 o2) + (EOpt.f3 o3) + (EOpt.f3 o4) = ((EOpt.pd o0) + (EOpt.pd o1) + (EOpt.pd o2) + (EOpt.pd o3) + (EOpt.pd o4)) + 80 - 4 * ((EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4)) ∧
      (EOpt.f4 o0) + (EOpt.f4 o1) + (EOpt.f4 o2) + (EOpt.f4 o3) + (EOpt.f4 o4) = ((EOpt.pd o0) + (EOpt.pd o1) + (EOpt.pd o2) + (EOpt.pd o3) + (EOpt.pd o4)) + 60 - 3 * ((EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4)) ∧
      (EOpt.f5 o0) + (EOpt.f5 o1) + (EOpt.f5 o2) + (EOpt.f5 o3) + (EOpt.f5 o4) = ((EOpt.pd o0) + (EOpt.pd o1) + (EOpt.pd o2) + (EOpt.pd o3) + (EOpt.pd o4)) + 120 - 6 * ((EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4)) := by
    have hp_le4 : ∀ k : Fin 5, (EOpt.p (mkO k)) ≤ 4 := fun k => by
      have hle : (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card ≤ (used c A (ws k) ∩ F4).card :=
        card_le_card_of_injOn Prod.snd
          (fun q hq => by obtain ⟨hqA, hqF, hwk, _⟩ := mem_filter.mp hq; exact Finset.mem_coe.mpr (mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨q, hqA, hwk, rfl⟩), hqF⟩))
          (fun q1 h1 q2 h2 heq => by by_contra hne; exact disjoint_left.mp ((hA.2 q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne).2 heq) (mem_filter.mp h1).2.2.1 (mem_filter.mp h2).2.2.1)
      exact hle.trans ((card_le_card inter_subset_right).trans_eq hF4c)
    have h0 := hp_le4 0; have h1 := hp_le4 1; have h2 := hp_le4 2; have h3 := hp_le4 3; have h4 := hp_le4 4
    have f30 : (EOpt.f3 o0) = (EOpt.pd o0) + 16 - 4 * (EOpt.p o0) := rfl; have f31 : (EOpt.f3 o1) = (EOpt.pd o1) + 16 - 4 * (EOpt.p o1) := rfl; have f32 : (EOpt.f3 o2) = (EOpt.pd o2) + 16 - 4 * (EOpt.p o2) := rfl; have f33 : (EOpt.f3 o3) = (EOpt.pd o3) + 16 - 4 * (EOpt.p o3) := rfl; have f34 : (EOpt.f3 o4) = (EOpt.pd o4) + 16 - 4 * (EOpt.p o4) := rfl
    have f40 : (EOpt.f4 o0) = (EOpt.pd o0) + 12 - 3 * (EOpt.p o0) := rfl; have f41 : (EOpt.f4 o1) = (EOpt.pd o1) + 12 - 3 * (EOpt.p o1) := rfl; have f42 : (EOpt.f4 o2) = (EOpt.pd o2) + 12 - 3 * (EOpt.p o2) := rfl; have f43 : (EOpt.f4 o3) = (EOpt.pd o3) + 12 - 3 * (EOpt.p o3) := rfl; have f44 : (EOpt.f4 o4) = (EOpt.pd o4) + 12 - 3 * (EOpt.p o4) := rfl
    have f50 : (EOpt.f5 o0) = (EOpt.pd o0) + 24 - 6 * (EOpt.p o0) := rfl; have f51 : (EOpt.f5 o1) = (EOpt.pd o1) + 24 - 6 * (EOpt.p o1) := rfl; have f52 : (EOpt.f5 o2) = (EOpt.pd o2) + 24 - 6 * (EOpt.p o2) := rfl; have f53 : (EOpt.f5 o3) = (EOpt.pd o3) + 24 - 6 * (EOpt.p o3) := rfl; have f54 : (EOpt.f5 o4) = (EOpt.pd o4) + 24 - 6 * (EOpt.p o4) := rfl
    change (EOpt.p o0) ≤ 4 at h0; change (EOpt.p o1) ≤ 4 at h1; change (EOpt.p o2) ≤ 4 at h2; change (EOpt.p o3) ≤ 4 at h3; change (EOpt.p o4) ≤ 4 at h4
    clear * - h0 h1 h2 h3 h4 f30 f31 f32 f33 f34 f40 f41 f42 f43 f44 f50 f51 f52 f53 f54; exact ⟨by omega, by omega, by omega⟩
  have hY24_P : ∑ T ∈ RF4, (T.1 ∩ Y).card = 24 - ((EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4)) := by
    have hPe : ∑ k : Fin 5, (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = (EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4) := by
      rw [sa0_sum_fin5]
    exact hPe ▸ hYS8.2.2.1
  have hY15_c2 : c2 (3 - pop5 m1) + c2 (3 - pop5 m2) + c2Ex2_act + q4_act ≤ 15 := by
    have h15 := hYS8.1; rw [hRU3_c2] at h15
    have m1c := c2_mono ht1m_le; have m2c := c2_mono ht2m_le; dsimp only [q4_act, RF4, F4, a1a0_F4]; clear * - h15 m1c m2c; omega
  have hb2_bd := heb2b.2.1 (b2n (EOpt.canEx o0) + b2n (EOpt.canEx o1) * 2 + b2n (EOpt.canEx o2) * 4) (fun T hT k hwk => by
    have hmk := sa0_bit_mk3 (EOpt.canEx o0) (EOpt.canEx o1) (EOpt.canEx o2)
    have hTne := (mem_erase.mp hT).1; have hTc := (mem_filter.mp (mem_erase.mp hT).2).2
    have hce := hcanEx_T T (fun h => his_inj.ne (by decide : (3 : Fin 4) ≠ 1) (hTc.symm.trans (h ▸ hB1c)))
      (fun h => his_inj.ne (by decide : (3 : Fin 4) ≠ 2) (hTc.symm.trans (h ▸ hB2c))) hTne (Or.inr (Or.inr hTc)) ⟨k.1, by omega⟩ hwk
    fin_cases k; rw [hmk.2.1]; exact hce; rw [hmk.2.2.1]; exact hce; rw [hmk.2.2.2]; exact hce)
  have ht2p_bd := heb2b.1
  let alpha012 := if disj10 (maskToForb 7) badE then 3 else if !bit badE 0 || !bit badE 1 || !bit badE 4 then 2 else 1
  let t2m2_pre := if csz3 == 1 then 0 else if csz3 == 4 then 6 else if csz3 == 2 then 3 - alpha012 else maxN (2 * (3 - alpha012)) (6 - minN (2 * alpha012) 3)
  have h345_pre := subA0_f345_bounds (P := (EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4)) (R_act := R_act) (exT := csz3 - 1)
    (pdA := (EOpt.pd o0) + (EOpt.pd o1) + (EOpt.pd o2) + (EOpt.pd o3) + (EOpt.pd o4)) (sp_act := sp_act)
    (c2U3 := c2 (3 - pop5 m1) + c2 (3 - pop5 m2) + (if csz3 == 1 then 0 else if csz3 == 4 then 3 else if csz3 == 2 then c2 t2m2_pre else minC2_2 t2m2_pre))
    rfl hY24_P (by have hc2p : (if csz3 == 1 then 0 else if csz3 == 4 then 3 else if csz3 == 2 then c2 t2m2_pre else minC2_2 t2m2_pre) ≤ c2Ex2_act := ht2p_bd.2; dsimp only [q4_act, RF4, F4, a1a0_F4] at hY15_c2 ⊢; clear * - hY15_c2 hc2p; omega) hpdA_le (by have h1 := hpos (is 1); have h2 := hpos (is 2); clear * - h1 h2 hsp126; omega)
  have h345_b2 := subA0_f345_bounds (P := (EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4)) (R_act := R_act) (exT := csz3 - 1)
    (pdA := (EOpt.pd o0) + (EOpt.pd o1) + (EOpt.pd o2) + (EOpt.pd o3) + (EOpt.pd o4)) (sp_act := sp_act)
    (c2U3 := c2 (3 - pop5 m1) + c2 (3 - pop5 m2) + (computeEB3 (buildIndep3 badE) (b2n (EOpt.canEx o0) + b2n (EOpt.canEx o1) * 2 + b2n (EOpt.canEx o2) * 4) csz3 (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2)).2.1)
    rfl hY24_P (by have hb2c := hb2_bd.2.1; dsimp only [q4_act, RF4, F4, a1a0_F4, csz3] at hY15_c2 ⊢; clear * - hY15_c2 hb2c; omega) hpdA_le (by have h1 := hpos (is 1); have h2 := hpos (is 2); clear * - h1 h2 hsp126; omega)
  have hs8_base_le : c2 (3 - pop5 m1 + pop5 (and5 m1 6)) + c2 (3 - pop5 m2 + pop5 (and5 m2 6)) +
      s8Ex0_act + s8Ex1_act + s8Ex2_act + b2n (bit ew 4) + (EOpt.nw o1) + (EOpt.nw o2) + (EOpt.p o1) + (EOpt.p o2) ≤ 28 := by
    have h28 := hYS8.2.1; rw [hRU3_s8] at h28
    have m1c := c2_mono (Nat.add_le_add_right ht1m_le (pop5 (and5 m1 6))); have m2c := c2_mono (Nat.add_le_add_right ht2m_le (pop5 (and5 m2 6)))
    have hew4 : b2n (bit ew 4) = if ({ws 1, ws 2} : B) ∈ remaining M A then 1 else 0 := by
      rw [show bit ew 4 = _ from hew_bit 1 2 (by decide)]
      by_cases h : ({ws 1, ws 2} : B) ∈ remaining M A <;> simp [h, b2n]
    have hnw1 := ho_nw 1; have hnw2 := ho_nw 2; have hp1 := ho_p 1; have hp2 := ho_p 2
    change (EOpt.nw o1) ≤ _ at hnw1; change (EOpt.nw o2) ≤ _ at hnw2; change (EOpt.p o1) = _ at hp1; change (EOpt.p o2) = _ at hp2
    rw [hew4]; dsimp only [F4, a1a0_F4] at hp1 hp2; clear * - h28 m1c m2c hnw1 hnw2 hp1 hp2; omega
  refine ⟨hmkO_mem 0, hmkO_mem 1, hmkO_mem 2, hmkO_mem 3, hmkO_mem 4,
    by rw [minN_eq]; have h1 := hpos (is 1); have h2 := hpos (is 2); exact le_min (by clear * - hpdA_le hsp72; omega) (by clear * - hpdA_le hsp126 hR4 h1 h2; omega),
    by have ht : t2m2_pre ≤ yEx2 := ht2p_bd.1; dsimp only [t2m2_pre, alpha012, csz3, badE] at ht ⊢; clear * - hruA_le hminExRu ht ht1m_le ht2m_le; omega,
    by have ht : t2m2_pre ≤ yEx2 := ht2p_bd.1; dsimp only [t2m2_pre, alpha012, csz3, badE] at ht ⊢; clear * - hf2A_le ht ht1m_le ht2m_le hsp72; omega,
    by rw [hf345_eq.1]; exact h345_pre.1, by rw [hf345_eq.2.1]; exact h345_pre.2.1, by rw [hf345_eq.2.2]; exact h345_pre.2.2,
    by have ht := hb2_bd.1; dsimp only [badE] at ht ⊢; clear * - hruA_le hminExRu ht ht1m_le ht2m_le; omega,
    by have ht := hb2_bd.1; dsimp only [badE] at ht ⊢; clear * - hf2A_le ht ht1m_le ht2m_le hsp72; omega,
    by rw [hf345_eq.1]; exact h345_b2.1, by rw [hf345_eq.2.1]; exact h345_b2.2.1, by rw [hf345_eq.2.2]; exact h345_b2.2.2,
    by have hs := hb2_bd.2.2; dsimp only [badE] at hs ⊢; clear * - hs8_base_le hs; omega,
    (heOk_pair 0 1 (by decide)).1, (heOk_pair 0 2 (by decide)).1, (heOk_pair 1 2 (by decide)).1,
    (heOk_pair 0 3 (by decide)).1, (heOk_pair 1 3 (by decide)).1, (heOk_pair 2 3 (by decide)).1,
    (heOk_pair 0 4 (by decide)).1, (heOk_pair 1 4 (by decide)).1, (heOk_pair 2 4 (by decide)).1,
    hpt34,
    fun h1 => by
      have h34 := (hcsz3_34 h1).2.2.1; have s3 := residual_split hA (ws 3); have s4 := residual_split hA (ws 4)
      have r3 := ho_r 3; have r4 := ho_r 4; have a3 := ho_acM 3; have a4 := ho_acM 4; change (EOpt.r o3) ≤ _ at r3; change (EOpt.r o4) ≤ _ at r4; change (EOpt.acM o3) ≤ _ at a3; change (EOpt.acM o4) ≤ _ at a4; clear * - h34 s3 s4 r3 r4 a3 a4; omega,
    ?_⟩
  have hP18 : (EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4) ≤ 18 := by
    have hok0 := (hwp 0).2.2.2.2.1; unfold okW at hok0; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok0
    have hp0_le2 : (EOpt.p o0) ≤ 2 := by have := hok0.1.1.1.1.1.1.1.1; simp at this; exact this
    have hp_le4 : ∀ k : Fin 5, (EOpt.p (mkO k)) ≤ 4 := fun k => by
      have hle : (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card ≤ (used c A (ws k) ∩ F4).card :=
        card_le_card_of_injOn Prod.snd
          (fun q hq => by obtain ⟨hqA, hqF, hwk, _⟩ := mem_filter.mp hq; exact Finset.mem_coe.mpr (mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨q, hqA, hwk, rfl⟩), hqF⟩))
          (fun q1 h1 q2 h2 heq => by by_contra hne; exact disjoint_left.mp ((hA.2 q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne).2 heq) (mem_filter.mp h1).2.2.1 (mem_filter.mp h2).2.2.1)
      exact hle.trans ((card_le_card inter_subset_right).trans_eq hF4c)
    have h1 := hp_le4 1; have h2 := hp_le4 2; have h3 := hp_le4 3; have h4 := hp_le4 4; change (EOpt.p o1) ≤ 4 at h1; change (EOpt.p o2) ≤ 4 at h2; change (EOpt.p o3) ≤ 4 at h3; change (EOpt.p o4) ≤ 4 at h4; clear * - hp0_le2 h1 h2 h3 h4; omega
  have hmpF5 : b2n (Nat.blt 0 (EOpt.p o0)) + b2n (Nat.blt 0 (EOpt.p o1)) + b2n (Nat.blt 0 (EOpt.p o2)) + b2n (Nat.blt 0 (EOpt.p o3)) + b2n (Nat.blt 0 (EOpt.p o4)) ≤ 5 := by
    have hb2n1 : ∀ b : Bool, b2n b ≤ 1 := fun b => by cases b <;> decide
    have h0 := hb2n1 (Nat.blt 0 (EOpt.p o0)); have h1 := hb2n1 (Nat.blt 0 (EOpt.p o1)); have h2 := hb2n1 (Nat.blt 0 (EOpt.p o2))
    have h3 := hb2n1 (Nat.blt 0 (EOpt.p o3)); have h4 := hb2n1 (Nat.blt 0 (EOpt.p o4))
    clear * - h0 h1 h2 h3 h4; omega
  have htbl_max : tbl4A0E0 (if csz3 == 1 then 2 else 3)
      (b2n (Nat.blt 0 (EOpt.p o0)) + b2n (Nat.blt 0 (EOpt.p o1)) + b2n (Nat.blt 0 (EOpt.p o2)) + b2n (Nat.blt 0 (EOpt.p o3)) + b2n (Nat.blt 0 (EOpt.p o4)))
      ((EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4)) R_act ≤ q4_act := by
    obtain ⟨f1, f2, f3, hf12, hf13, hf23, hF0_eq⟩ := sa0_F0_card3 his_inj hux
    have hF4_eq : F4 = {is 0, f1, f2, f3} := by ext f; rw [show (f ∈ F4) ↔ f ≠ is 1 ∧ f ≠ is 2 ∧ f ≠ is 3 from hFU.2.2 f]; have hm0 : f ∈ ({f1, f2, f3} : Finset I) ↔ f ∉ ({is 0, is 1, is 2, is 3} : Finset I) := (by rw [← hF0_eq, ← hux, mem_sdiff]; simp); simp only [mem_insert, mem_singleton] at hm0 ⊢; exact ⟨fun ⟨h1, h2, h3⟩ => if h0 : f = is 0 then Or.inl h0 else Or.inr (hm0.mpr fun h => by rcases h with rfl | rfl | rfl | rfl; exact h0 rfl; exact h1 rfl; exact h2 rfl; exact h3 rfl), fun h => by rcases h with rfl | hf'; exact ⟨his_inj.ne (by decide), his_inj.ne (by decide), his_inj.ne (by decide)⟩; have hn := hm0.mp hf'; exact ⟨fun h => hn (Or.inr (Or.inl h)), fun h => hn (Or.inr (Or.inr (Or.inl h))), fun h => hn (Or.inr (Or.inr (Or.inr h)))⟩⟩
    have hne01 : is 0 ≠ f1 := fun h => (mem_sdiff.mp (hF0_eq.symm ▸ by simp : f1 ∈ univ \ used c A x)).2 (h ▸ by rw [hux]; simp)
    have hne02 : is 0 ≠ f2 := fun h => (mem_sdiff.mp (hF0_eq.symm ▸ by simp : f2 ∈ univ \ used c A x)).2 (h ▸ by rw [hux]; simp)
    have hne03 : is 0 ≠ f3 := fun h => (mem_sdiff.mp (hF0_eq.symm ▸ by simp : f3 ∈ univ \ used c A x)).2 (h ▸ by rw [hux]; simp)
    let mpF := b2n (Nat.blt 0 (EOpt.p o0)) + b2n (Nat.blt 0 (EOpt.p o1)) + b2n (Nat.blt 0 (EOpt.p o2)) + b2n (Nat.blt 0 (EOpt.p o3)) + b2n (Nat.blt 0 (EOpt.p o4))
    have hcol_bd : ∀ f ∈ F4,
        let pf := (A.filter fun q => q.2 = f ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card
        pf ≤ mpF ∧ 1 ≤ csz c f ∧ csz c f ≤ (if csz3 == 1 then 2 else 3) ∧ 2 * pf + 3 * csz c f ≤ 11 ∧
        minC2F (6 - pf) (csz c f) (5 - pf) ≤ ∑ T ∈ cblk c f, (T.1 ∩ Y).card.choose 2 := fun f hf => by
      have hcs := subA0_col_c2_and_s8 hDp hL hM hc hpos hA hws_inj hYcard hWeq hdisj_YW hxY hxW hun_V
        (fun y hy => hF4_sub_Y y hy hf) (fun q hqA hqf => hnoAY q hqA (hqf ▸ hf)) hno_xY
        (hno_x_ne3 f (fun he => disjoint_left.mp hFU.1 hf (by rw [he]; simp))) (hF4_le3 f hf)
      have hpf_le_mp : (A.filter fun q => q.2 = f ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card ≤ mpF := by
        let Qf := A.filter fun q => q.2 = f ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty
        let Wpos := (univ : Finset (Fin 5)).filter fun k => 0 < (EOpt.p (mkO k))
        have hWpos_card : Wpos.card = mpF := by rw [card_filter, sa0_sum_fin5]; dsimp only [mpF]; unfold b2n; simp only [Nat.blt_eq]; rfl
        have hexW : ∀ q ∈ Qf, ∃ k : Fin 5, ws k ∈ q.1 ∧ k ∈ Wpos := fun q hq => by
          obtain ⟨hqA, hqf, ⟨w, hw⟩, hqY⟩ := mem_filter.mp hq
          have hwW := (mem_inter.mp hw).2; rw [hWeq] at hwW
          have hexk : ∃ k : Fin 5, ws k = w := by
            rcases (show w = ws 0 ∨ w = ws 1 ∨ w = ws 2 ∨ w = ws 3 ∨ w = ws 4 by simpa using hwW) with rfl | rfl | rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
            · exact ⟨4, rfl⟩
          obtain ⟨k, rfl⟩ := hexk
          exact ⟨k, (mem_inter.mp hw).1, mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨q, mem_filter.mpr ⟨hqA, hqf ▸ hf, (mem_inter.mp hw).1, hqY⟩⟩⟩⟩
        rw [← hWpos_card]
        exact card_le_card_of_injOn (fun q => if h : q ∈ Qf then (hexW q h).choose else 0)
          (fun q hq => by dsimp only; have hq' : q ∈ Qf := hq; rw [dif_pos hq']; exact Finset.mem_coe.mpr (hexW q hq').choose_spec.2)
          (fun q1 h1 q2 h2 heq => by
            dsimp only at heq; have h1' : q1 ∈ Qf := h1; have h2' : q2 ∈ Qf := h2; rw [dif_pos h1', dif_pos h2'] at heq
            by_contra hne
            have hw1 := (hexW q1 h1').choose_spec.1; have hw2 := (hexW q2 h2').choose_spec.1; rw [← heq] at hw2
            exact disjoint_left.mp ((hA.2 q1 (mem_filter.mp h1').1 q2 (mem_filter.mp h2').1 hne).2
              ((mem_filter.mp h1').2.1.trans (mem_filter.mp h2').2.1.symm)) hw1 hw2)
      exact ⟨hpf_le_mp, hpos f, by split_ifs with h1; exact (hcsz3_34 (beq_iff_eq.mp h1)).2.2.2 f hf; exact hF4_le3 f hf, hcs.2.2.1, hcs.2.2.2⟩
    have h0 := hcol_bd (is 0) (by rw [hF4_eq]; simp); have h1 := hcol_bd f1 (by rw [hF4_eq]; simp)
    have h2 := hcol_bd f2 (by rw [hF4_eq]; simp); have h3 := hcol_bd f3 (by rw [hF4_eq]; simp)
    have hpSum : (A.filter fun q => q.2 = is 0 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card +
        (A.filter fun q => q.2 = f1 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card +
        (A.filter fun q => q.2 = f2 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card +
        (A.filter fun q => q.2 = f3 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card = (EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4) := by
      let Qall := A.filter fun q => q.2 ∈ F4 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty
      have hbyF : Qall.card = ∑ f ∈ F4, (A.filter fun q => q.2 = f ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card := by
        have hb : Qall = F4.biUnion fun f => A.filter fun q => q.2 = f ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty := by
          ext q; simp only [Qall, mem_filter, mem_biUnion]
          exact ⟨fun ⟨a, b, c, d⟩ => ⟨q.2, b, a, rfl, c, d⟩, fun ⟨f, hf, a, hq, c, d⟩ => ⟨a, hq ▸ hf, c, d⟩⟩
        rw [hb, card_biUnion (fun a _ b _ hne => disjoint_left.mpr fun q ha hb => hne ((mem_filter.mp ha).2.1.symm.trans (mem_filter.mp hb).2.1))]
      have hbyW : Qall.card = ∑ k : Fin 5, (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card := by
        have hb : Qall = (univ : Finset (Fin 5)).biUnion fun k => A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty := by
          ext q; simp only [Qall, mem_filter, mem_biUnion, mem_univ, true_and]
          constructor
          · rintro ⟨a, b, ⟨w, hw⟩, d⟩; have hwW := (mem_inter.mp hw).2; rw [hWeq] at hwW
            rcases (show w = ws 0 ∨ w = ws 1 ∨ w = ws 2 ∨ w = ws 3 ∨ w = ws 4 by simpa using hwW) with rfl | rfl | rfl | rfl | rfl
            · exact ⟨0, a, b, (mem_inter.mp hw).1, d⟩
            · exact ⟨1, a, b, (mem_inter.mp hw).1, d⟩
            · exact ⟨2, a, b, (mem_inter.mp hw).1, d⟩
            · exact ⟨3, a, b, (mem_inter.mp hw).1, d⟩
            · exact ⟨4, a, b, (mem_inter.mp hw).1, d⟩
          · rintro ⟨k, a, b, hwk, d⟩; exact ⟨a, b, ⟨ws k, mem_inter.mpr ⟨hwk, by rw [hWeq]; fin_cases k <;> simp⟩⟩, d⟩
        rw [hb, card_biUnion (fun k1 _ k2 _ hne => disjoint_left.mpr fun q a b => by
          obtain ⟨y, hy⟩ := (mem_filter.mp a).2.2.2
          have hq2 := pair2 (hA.1 q (mem_filter.mp a).1).1
          have h3sub : ({ws k1, ws k2, y} : B) ⊆ q.1 := fun v hv => by
            rcases (show v = ws k1 ∨ v = ws k2 ∨ v = y by simpa using hv) with rfl | rfl | rfl
            · exact (mem_filter.mp a).2.2.1
            · exact (mem_filter.mp b).2.2.1
            · exact (mem_inter.mp hy).1
          have hne1y : ws k1 ≠ y := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (by rw [← h, hWeq]; fin_cases k1 <;> simp)
          have hne2y : ws k2 ≠ y := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (by rw [← h, hWeq]; fin_cases k2 <;> simp)
          have hc3 : ({ws k1, ws k2, y} : B).card = 3 := by rw [card_insert_of_notMem (by simp [hws_inj.ne hne, hne1y]), card_pair hne2y]
          have hle := card_le_card h3sub; omega)]
      rw [hF4_eq, sum_insert (by simp [hne01, hne02, hne03]), sum_insert (by simp [hf12, hf13]), sum_pair hf23] at hbyF
      rw [sa0_sum_fin5] at hbyW
      have p0 := ho_p 0; have p1 := ho_p 1; have p2 := ho_p 2; have p3 := ho_p 3; have p4 := ho_p 4
      change (EOpt.p o0) = _ at p0; change (EOpt.p o1) = _ at p1; change (EOpt.p o2) = _ at p2; change (EOpt.p o3) = _ at p3; change (EOpt.p o4) = _ at p4
      rw [← p0, ← p1, ← p2, ← p3, ← p4] at hbyW; have heq := hbyF.symm.trans hbyW; rw [← heq]; ac_rfl
    have hkSum : csz c (is 0) + csz c f1 + csz c f2 + csz c f3 = R_act := by
      have ht : R_act = ∑ f ∈ F4, csz c f := htsplit.1; rw [hF4_eq, sum_insert (by simp [hne01, hne02, hne03]), sum_insert (by simp [hf12, hf13]), sum_pair hf23] at ht
      rw [ht]; ac_rfl
    have hcSum : (∑ T ∈ cblk c (is 0), (T.1 ∩ Y).card.choose 2) + (∑ T ∈ cblk c f1, (T.1 ∩ Y).card.choose 2) +
        (∑ T ∈ cblk c f2, (T.1 ∩ Y).card.choose 2) + (∑ T ∈ cblk c f3, (T.1 ∩ Y).card.choose 2) = q4_act := by
      have hb : RF4 = F4.biUnion (cblk c) := by
        ext T; simp only [RF4, cblk, mem_filter, mem_attach, true_and, mem_biUnion]
        exact ⟨fun h => ⟨c T, h, rfl⟩, fun ⟨f, hf, hcf⟩ => hcf ▸ hf⟩
      have hq4e : q4_act = ∑ f ∈ F4, ∑ T ∈ cblk c f, (T.1 ∩ Y).card.choose 2 := by
        dsimp only [q4_act]; rw [hb, sum_biUnion (fun a _ b _ hne => disjoint_left.mpr fun T ha hb => hne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))]
      rw [hF4_eq, sum_insert (by simp [hne01, hne02, hne03]), sum_insert (by simp [hf12, hf13]), sum_pair hf23] at hq4e; rw [hq4e]; ac_rfl
    rw [← hcSum]
    exact subA0_tbl4_bound hDp (by split_ifs <;> simp) hmpF5 hP18 le_rfl (by clear * - hR_13; omega) hpSum hkSum
      h0.1 h1.1 h2.1 h3.1 ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1⟩ ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1⟩
      ⟨h2.2.1, h2.2.2.1, h2.2.2.2.1⟩ ⟨h3.2.1, h3.2.2.1, h3.2.2.2.1⟩
      h0.2.2.2.2 h1.2.2.2.2 h2.2.2.2.2 h3.2.2.2.2
  have hspCap_any : ∀ exT_lo c2Sum : Nat, exT_lo ≤ (csz c (is 1) - 1) + (csz c (is 2) - 1) + (csz3 - 1) →
      c2Sum + q4_act ≤ 15 →
      computeSpCap ((EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4))
        (b2n (Nat.blt 0 (EOpt.p o0)) + b2n (Nat.blt 0 (EOpt.p o1)) + b2n (Nat.blt 0 (EOpt.p o2)) + b2n (Nat.blt 0 (EOpt.p o3)) + b2n (Nat.blt 0 (EOpt.p o4)))
        (if csz3 == 1 then 2 else 3) csz3 exT_lo c2Sum ≠ 0 ∧
      sp_act ≤ computeSpCap ((EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4))
        (b2n (Nat.blt 0 (EOpt.p o0)) + b2n (Nat.blt 0 (EOpt.p o1)) + b2n (Nat.blt 0 (EOpt.p o2)) + b2n (Nat.blt 0 (EOpt.p o3)) + b2n (Nat.blt 0 (EOpt.p o4)))
        (if csz3 == 1 then 2 else 3) csz3 exT_lo c2Sum := fun exT_lo c2Sum hex hc2 =>
    computeSpCap_sound hDp (by split_ifs <;> simp) hmpF5 hP18 hR4
      (by split_ifs with h1; exact hR_csz1 (beq_iff_eq.mp h1); clear * - hR_13; omega)
      (by clear * - hc2 htbl_max; omega) (by have h1 := hpos (is 1); have h2 := hpos (is 2); have h3 := hpos (is 3); clear * - hR_13 hex h1 h2 h3; omega) hsp72 (by have h1 := hpos (is 1); have h2 := hpos (is 2); have h3 := hpos (is 3); clear * - hsp126 hex h1 h2 h3; omega)
  apply checkLeafV7_sound (b0 := b0) (b1 := b1) (u0 := u0) (u1 := u1) (u2 := u2) (u3 := u3) (u4 := u4)
    hb0_01 hb1_01
    (by have ht := hb2_bd.1; dsimp only [badE] at ht ⊢; clear * - hruA_le hminExRu ht ht1m_le ht2m_le; omega)
    (by have hs := hb2_bd.2.2; dsimp only [badE] at hs ⊢; clear * - hs8_base_le hs; omega)
  ·
    have hc0 := hspCap_any (csz3 - 1) (c2 (3 - pop5 m1) + c2 (3 - pop5 m2) + (computeEB3 (buildIndep3 badE) (b2n (EOpt.canEx o0) + b2n (EOpt.canEx o1) * 2 + b2n (EOpt.canEx o2) * 4) csz3 (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2)).2.1) (by clear * -; omega) (by have hc := hb2_bd.2.1; dsimp only [q4_act, RF4, F4, a1a0_F4, csz3] at hY15_c2 ⊢; clear * - hY15_c2 hc; omega)
    refine ⟨hc0.1, (roundUpEven_le (by rw [maxN_eq]; exact max_le hpdA_le (by have ht := hb2_bd.1; dsimp only [badE] at ht ⊢; clear * - hf2A_le ht ht1m_le ht2m_le; omega)) sa0_sum_pd_even).trans hc0.2⟩
  ·
    dsimp only
    have hb0B : (if b0 == 0 then (0, 0, 0) else computeEB5 (buildIndep5 badE)
        (b2n ((EOpt.canEx o0) && !bit (or5 m1 2) 0) + b2n ((EOpt.canEx o1) && !bit (or5 m1 2) 1) * 2 + b2n ((EOpt.canEx o2) && !bit (or5 m1 2) 2) * 4 +
         b2n ((EOpt.canEx o3) && !bit (or5 m1 2) 3) * 8 + b2n ((EOpt.canEx o4) && !bit (or5 m1 2) 4) * 16)
        2 (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4)) =
        let r := if b0 == 0 then (0, 0, 0) else computeEB5 (buildIndep5 badE)
          (b2n ((EOpt.canEx o0) && !bit (or5 m1 2) 0) + b2n ((EOpt.canEx o1) && !bit (or5 m1 2) 1) * 2 + b2n ((EOpt.canEx o2) && !bit (or5 m1 2) 2) * 4 +
           b2n ((EOpt.canEx o3) && !bit (or5 m1 2) 3) * 8 + b2n ((EOpt.canEx o4) && !bit (or5 m1 2) 4) * 16)
          2 (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4); r := rfl
    have h0B_le : (if b0 == 0 then (0, 0, 0) else computeEB5 (buildIndep5 badE)
        (b2n ((EOpt.canEx o0) && !bit (or5 m1 2) 0) + b2n ((EOpt.canEx o1) && !bit (or5 m1 2) 1) * 2 + b2n ((EOpt.canEx o2) && !bit (or5 m1 2) 2) * 4 +
         b2n ((EOpt.canEx o3) && !bit (or5 m1 2) 3) * 8 + b2n ((EOpt.canEx o4) && !bit (or5 m1 2) 4) * 16)
        2 (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4)).1 ≤ yEx0 ∧
        (if b0 == 0 then (0, 0, 0) else computeEB5 (buildIndep5 badE)
        (b2n ((EOpt.canEx o0) && !bit (or5 m1 2) 0) + b2n ((EOpt.canEx o1) && !bit (or5 m1 2) 1) * 2 + b2n ((EOpt.canEx o2) && !bit (or5 m1 2) 2) * 4 +
         b2n ((EOpt.canEx o3) && !bit (or5 m1 2) 3) * 8 + b2n ((EOpt.canEx o4) && !bit (or5 m1 2) 4) * 16)
        2 (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4)).2.1 ≤ c2Ex0_act ∧
        (if b0 == 0 then (0, 0, 0) else computeEB5 (buildIndep5 badE)
        (b2n ((EOpt.canEx o0) && !bit (or5 m1 2) 0) + b2n ((EOpt.canEx o1) && !bit (or5 m1 2) 1) * 2 + b2n ((EOpt.canEx o2) && !bit (or5 m1 2) 2) * 4 +
         b2n ((EOpt.canEx o3) && !bit (or5 m1 2) 3) * 8 + b2n ((EOpt.canEx o4) && !bit (or5 m1 2) 4) * 16)
        2 (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4)).2.2 ≤ s8Ex0_act := by
      split_ifs with h0
      · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      · have hb0_1 : b0 = 1 := hb0_01.resolve_left (beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr h0))
        exact heb0.1 _ (hb0_iff.mp hb0_1) (fun T hT k hwk => by
          have hmk := sa0_bit_mk5 ((EOpt.canEx o0) && !bit (or5 m1 2) 0) ((EOpt.canEx o1) && !bit (or5 m1 2) 1)
            ((EOpt.canEx o2) && !bit (or5 m1 2) 2) ((EOpt.canEx o3) && !bit (or5 m1 2) 3) ((EOpt.canEx o4) && !bit (or5 m1 2) 4)
          have hTne := (mem_erase.mp hT).1; have hTc := (mem_filter.mp (mem_erase.mp hT).2).2
          have hce := hcanEx_T T hTne (fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 2) (hTc.symm.trans (h ▸ hB2c)))
            (fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 3) (hTc.symm.trans (h ▸ hT0c))) (Or.inl hTc) k hwk
          have hnb1 : ws k ∉ B1.1 := fun h => hc T B1 hTne ⟨ws k, mem_inter.mpr ⟨hwk, h⟩⟩ (hTc.trans hB1c.symm)
          have hnk1 : k ≠ 1 := fun he => by subst he; exact disjoint_left.mp ((hA.1 _ hA1).2 T hTc) hwk (by simp)
          have hor5 : bit (or5 m1 2) k.1 = false := by
            unfold or5; have h5 := sa0_bit_mk5 (bit m1 0 || bit 2 0) (bit m1 1 || bit 2 1) (bit m1 2 || bit 2 2) (bit m1 3 || bit 2 3) (bit m1 4 || bit 2 4)
            have hmk1 := hm1_bit k; rw [decide_eq_false hnb1] at hmk1
            fin_cases k
            · rw [h5.2.1, show bit m1 0 = false from hmk1]; decide
            · exact (hnk1 rfl).elim
            · rw [h5.2.2.2.1, show bit m1 2 = false from hmk1]; decide
            · rw [h5.2.2.2.2.1, show bit m1 3 = false from hmk1]; decide
            · rw [h5.2.2.2.2.2, show bit m1 4 = false from hmk1]; decide
          fin_cases k
          · rw [hmk.2.1, show bit (or5 m1 2) 0 = false from hor5]; simp only [Bool.not_false, Bool.and_true]; exact hce
          · exact (hnk1 rfl).elim
          · rw [hmk.2.2.2.1, show bit (or5 m1 2) 2 = false from hor5]; simp only [Bool.not_false, Bool.and_true]; exact hce
          · rw [hmk.2.2.2.2.1, show bit (or5 m1 2) 3 = false from hor5]; simp only [Bool.not_false, Bool.and_true]; exact hce
          · rw [hmk.2.2.2.2.2, show bit (or5 m1 2) 4 = false from hor5]; simp only [Bool.not_false, Bool.and_true]; exact hce)
    have h1B_le : (if b1 == 0 then (0, 0, 0) else computeEB5 (buildIndep5 badE)
        (b2n ((EOpt.canEx o0) && !bit (or5 m2 4) 0) + b2n ((EOpt.canEx o1) && !bit (or5 m2 4) 1) * 2 + b2n ((EOpt.canEx o2) && !bit (or5 m2 4) 2) * 4 +
         b2n ((EOpt.canEx o3) && !bit (or5 m2 4) 3) * 8 + b2n ((EOpt.canEx o4) && !bit (or5 m2 4) 4) * 16)
        2 (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4)).1 ≤ yEx1 ∧
        (if b1 == 0 then (0, 0, 0) else computeEB5 (buildIndep5 badE)
        (b2n ((EOpt.canEx o0) && !bit (or5 m2 4) 0) + b2n ((EOpt.canEx o1) && !bit (or5 m2 4) 1) * 2 + b2n ((EOpt.canEx o2) && !bit (or5 m2 4) 2) * 4 +
         b2n ((EOpt.canEx o3) && !bit (or5 m2 4) 3) * 8 + b2n ((EOpt.canEx o4) && !bit (or5 m2 4) 4) * 16)
        2 (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4)).2.1 ≤ c2Ex1_act ∧
        (if b1 == 0 then (0, 0, 0) else computeEB5 (buildIndep5 badE)
        (b2n ((EOpt.canEx o0) && !bit (or5 m2 4) 0) + b2n ((EOpt.canEx o1) && !bit (or5 m2 4) 1) * 2 + b2n ((EOpt.canEx o2) && !bit (or5 m2 4) 2) * 4 +
         b2n ((EOpt.canEx o3) && !bit (or5 m2 4) 3) * 8 + b2n ((EOpt.canEx o4) && !bit (or5 m2 4) 4) * 16)
        2 (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4)).2.2 ≤ s8Ex1_act := by
      split_ifs with h0
      · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      · have hb1_1 : b1 = 1 := hb1_01.resolve_left (beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr h0))
        exact heb1.1 _ (hb1_iff.mp hb1_1) (fun T hT k hwk => by
          have hmk := sa0_bit_mk5 ((EOpt.canEx o0) && !bit (or5 m2 4) 0) ((EOpt.canEx o1) && !bit (or5 m2 4) 1)
            ((EOpt.canEx o2) && !bit (or5 m2 4) 2) ((EOpt.canEx o3) && !bit (or5 m2 4) 3) ((EOpt.canEx o4) && !bit (or5 m2 4) 4)
          have hTne := (mem_erase.mp hT).1; have hTc := (mem_filter.mp (mem_erase.mp hT).2).2
          have hce := hcanEx_T T (fun h => his_inj.ne (by decide : (2 : Fin 4) ≠ 1) (hTc.symm.trans (h ▸ hB1c)))
            hTne (fun h => his_inj.ne (by decide : (2 : Fin 4) ≠ 3) (hTc.symm.trans (h ▸ hT0c))) (Or.inr (Or.inl hTc)) k hwk
          have hnb2 : ws k ∉ B2.1 := fun h => hc T B2 hTne ⟨ws k, mem_inter.mpr ⟨hwk, h⟩⟩ (hTc.trans hB2c.symm)
          have hnk2 : k ≠ 2 := fun he => by subst he; exact disjoint_left.mp ((hA.1 _ hA2).2 T hTc) hwk (by simp)
          have hor5 : bit (or5 m2 4) k.1 = false := by
            unfold or5; have h5 := sa0_bit_mk5 (bit m2 0 || bit 4 0) (bit m2 1 || bit 4 1) (bit m2 2 || bit 4 2) (bit m2 3 || bit 4 3) (bit m2 4 || bit 4 4)
            have hmk2 := hm2_bit k; rw [decide_eq_false hnb2] at hmk2
            fin_cases k
            · rw [h5.2.1, show bit m2 0 = false from hmk2]; decide
            · rw [h5.2.2.1, show bit m2 1 = false from hmk2]; decide
            · exact (hnk2 rfl).elim
            · rw [h5.2.2.2.2.1, show bit m2 3 = false from hmk2]; decide
            · rw [h5.2.2.2.2.2, show bit m2 4 = false from hmk2]; decide
          fin_cases k
          · rw [hmk.2.1, show bit (or5 m2 4) 0 = false from hor5]; simp only [Bool.not_false, Bool.and_true]; exact hce
          · rw [hmk.2.2.1, show bit (or5 m2 4) 1 = false from hor5]; simp only [Bool.not_false, Bool.and_true]; exact hce
          · exact (hnk2 rfl).elim
          · rw [hmk.2.2.2.2.1, show bit (or5 m2 4) 3 = false from hor5]; simp only [Bool.not_false, Bool.and_true]; exact hce
          · rw [hmk.2.2.2.2.2, show bit (or5 m2 4) 4 = false from hor5]; simp only [Bool.not_false, Bool.and_true]; exact hce)
    have hexT_lo_le : b0 + b1 + (csz3 - 1) ≤ (csz c (is 1) - 1) + (csz c (is 2) - 1) + (csz3 - 1) := by
      have h0 : b0 ≤ csz c (is 1) - 1 := by rcases hb0_01 with h | h; clear * - h; omega; have h' := hb0_iff.mp h; clear * - h h'; omega
      have h1 : b1 ≤ csz c (is 2) - 1 := by rcases hb1_01 with h | h; clear * - h; omega; have h' := hb1_iff.mp h; clear * - h h'; omega
      clear * - h0 h1; omega
    let b0B_v := if b0 == 0 then (0, 0, 0) else computeEB5 (buildIndep5 badE)
      (b2n ((EOpt.canEx o0) && !bit (or5 m1 2) 0) + b2n ((EOpt.canEx o1) && !bit (or5 m1 2) 1) * 2 + b2n ((EOpt.canEx o2) && !bit (or5 m1 2) 2) * 4 +
       b2n ((EOpt.canEx o3) && !bit (or5 m1 2) 3) * 8 + b2n ((EOpt.canEx o4) && !bit (or5 m1 2) 4) * 16)
      2 (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4)
    let b1B_v := if b1 == 0 then (0, 0, 0) else computeEB5 (buildIndep5 badE)
      (b2n ((EOpt.canEx o0) && !bit (or5 m2 4) 0) + b2n ((EOpt.canEx o1) && !bit (or5 m2 4) 1) * 2 + b2n ((EOpt.canEx o2) && !bit (or5 m2 4) 2) * 4 +
       b2n ((EOpt.canEx o3) && !bit (or5 m2 4) 3) * 8 + b2n ((EOpt.canEx o4) && !bit (or5 m2 4) 4) * 16)
      2 (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2) (EOpt.freeY o3) (EOpt.freeY o4)
    let b2B_v := computeEB3 (buildIndep3 badE) (b2n (EOpt.canEx o0) + b2n (EOpt.canEx o1) * 2 + b2n (EOpt.canEx o2) * 4) csz3 (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2)
    let t2Hi_v := b0B_v.1 + b1B_v.1 + b2B_v.1
    let c2ExHi_v := b0B_v.2.1 + b1B_v.2.1 + b2B_v.2.1
    let P_v := (EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4)
    let mpF_v := b2n (Nat.blt 0 (EOpt.p o0)) + b2n (Nat.blt 0 (EOpt.p o1)) + b2n (Nat.blt 0 (EOpt.p o2)) + b2n (Nat.blt 0 (EOpt.p o3)) + b2n (Nat.blt 0 (EOpt.p o4))
    let maxCszF_v := if csz3 == 1 then 2 else 3
    let c2Base_v := c2 (3 - pop5 m1) + c2 (3 - pop5 m2)
    let spCap0_v := computeSpCap P_v mpF_v maxCszF_v csz3 (csz3 - 1) (c2Base_v + b2B_v.2.1)
    let spCapPre_v := if b0 == 0 && b1 == 0 then spCap0_v else computeSpCap P_v mpF_v maxCszF_v csz3 (b0 + b1 + (csz3 - 1)) (c2Base_v + b2B_v.2.1)
    let spCap_v := if b0B_v.2.1 == 0 && b1B_v.2.1 == 0 then spCapPre_v else computeSpCap P_v mpF_v maxCszF_v csz3 (b0 + b1 + (csz3 - 1)) (c2Base_v + c2ExHi_v)
    let maxExPd_v := minN (minN 57 (spCap_v - 15) - ((EOpt.pd o0) + (EOpt.pd o1) + (EOpt.pd o2) + (EOpt.pd o3) + (EOpt.pd o4))) (spCap_v - 3 - 2 * ((3 - pop5 m1) + (3 - pop5 m2) + t2Hi_v) - ((EOpt.f2 o0) + (EOpt.f2 o1) + (EOpt.f2 o2) + (EOpt.f2 o3) + (EOpt.f2 o4)))
    let maxExRu_v := (60 - ((3 - pop5 m1) + (3 - pop5 m2)) - t2Hi_v) - ((EOpt.ru o0) + (EOpt.ru o1) + (EOpt.ru o2) + (EOpt.ru o3) + (EOpt.ru o4))
    have hspPre := hspCap_any (b0 + b1 + (csz3 - 1)) (c2Base_v + b2B_v.2.1) hexT_lo_le (by have hc2 : b2B_v.2.1 ≤ c2Ex2_act := hb2_bd.2.1; dsimp only [c2Base_v]; clear * - hY15_c2 hc2; omega)
    have hspCap := hspCap_any (b0 + b1 + (csz3 - 1)) (c2Base_v + c2ExHi_v) hexT_lo_le (by have h15 := hYS8.1; rw [hRU3_c2] at h15; have m1c := c2_mono ht1m_le; have m2c := c2_mono ht2m_le; have hc0 : b0B_v.2.1 ≤ c2Ex0_act := h0B_le.2.1; have hc1 : b1B_v.2.1 ≤ c2Ex1_act := h1B_le.2.1; have hc2 : b2B_v.2.1 ≤ c2Ex2_act := hb2_bd.2.1; dsimp only [c2Base_v, c2ExHi_v, q4_act, RF4, F4, a1a0_F4]; clear * - h15 m1c m2c hc0 hc1 hc2; omega)
    have hcapPre_ne : spCapPre_v ≠ 0 := by
      dsimp only [spCapPre_v, spCap0_v]; split_ifs with h
      · rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h; rcases h with ⟨h0z, h1z⟩; have hp := hspPre.1; rw [h0z, h1z, Nat.zero_add] at hp; exact hp
      · exact hspPre.1
    have hcapPre : sp_act ≤ spCapPre_v := by
      dsimp only [spCapPre_v, spCap0_v]; split_ifs with h
      · rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h; rcases h with ⟨h0z, h1z⟩; have hp := hspPre.2; rw [h0z, h1z, Nat.zero_add] at hp; exact hp
      · exact hspPre.2
    have hcap_ne : spCap_v ≠ 0 := by dsimp only [spCap_v]; split_ifs; exact hcapPre_ne; exact hspCap.1
    have hcap_ge : sp_act ≤ spCap_v := by dsimp only [spCap_v]; split_ifs; exact hcapPre; exact hspCap.2
    have ge0_top : (EOpt.acM o0) ≤ (UOpt.na u0) := by have hs := pop3_mono (buW_lt8 _ _ _) (hul 0).1 (hul 0).2.1; dsimp only [o0, mkO, u0, mkU]; rw [maxN_eq, maxN_eq]; exact max_le_max (Nat.le_add_right _ _) (by clear * - hs; omega)
    have ge1_top : (EOpt.acM o1) ≤ (UOpt.na u1) := by have hs := pop3_mono (buW_lt8 _ _ _) (hul 1).1 (hul 1).2.1; dsimp only [o1, mkO, u1, mkU]; rw [maxN_eq, maxN_eq]; exact max_le_max (Nat.le_add_right _ _) (by clear * - hs; omega)
    have ge2_top : (EOpt.acM o2) ≤ (UOpt.na u2) := by have hs := pop3_mono (buW_lt8 _ _ _) (hul 2).1 (hul 2).2.1; dsimp only [o2, mkO, u2, mkU]; rw [maxN_eq, maxN_eq]; exact max_le_max (Nat.le_add_right _ _) (by clear * - hs; omega)
    have ge3_top : (EOpt.acM o3) ≤ (UOpt.na u3) := by have hs := pop3_mono (buW_lt8 _ _ _) (hul 3).1 (hul 3).2.1; dsimp only [o3, mkO, u3, mkU]; rw [maxN_eq, maxN_eq]; exact max_le_max (Nat.le_add_right _ _) (by clear * - hs; omega)
    have ge4_top : (EOpt.acM o4) ≤ (UOpt.na u4) := by have hs := pop3_mono (buW_lt8 _ _ _) (hul 4).1 (hul 4).2.1; dsimp only [o4, mkO, u4, mkU]; rw [maxN_eq, maxN_eq]; exact max_le_max (Nat.le_add_right _ _) (by clear * - hs; omega)
    have hpd4_le : ∀ a3 a4 : Nat, a3 ≤ ac A (ws 3) → a4 ≤ ac A (ws 4) → (UOpt.na u3) ≤ a3 → (UOpt.na u4) ≤ a4 →
        ((UOpt.dPd u0) + (UOpt.dPd u1) + (UOpt.dPd u2) + (UOpt.dPd u3) + (UOpt.dPd u4)) + (a3 - (UOpt.na u3)) + (a4 - (UOpt.na u4)) ≤ maxExPd_v := by
      intro a3 a4 ha3 ha4 hu3l hu4l
      have hspY := hYU3.2.2.2.2.1; have h66 := hYS8.2.2.2.2.2.2.2
      have h0 := residual_split hA (ws 0); have h1 := residual_split hA (ws 1); have h2 := residual_split hA (ws 2)
      have h3 := residual_split hA (ws 3); have h4 := residual_split hA (ws 4)
      have r0 := ho_r 0; have r1 := ho_r 1; have r2 := ho_r 2; have r3 := ho_r 3; have r4 := ho_r 4
      have na0 := (hul 0).2.2.2.1; have na1 := (hul 1).2.2.2.1; have na2 := (hul 2).2.2.2.1
      have ge0 : (EOpt.acM o0) ≤ (UOpt.na u0) := ge0_top
      have ge1 : (EOpt.acM o1) ≤ (UOpt.na u1) := ge1_top
      have ge2 : (EOpt.acM o2) ≤ (UOpt.na u2) := ge2_top
      have ge3 : (EOpt.acM o3) ≤ (UOpt.na u3) := ge3_top
      have ge4 : (EOpt.acM o4) ≤ (UOpt.na u4) := ge4_top
      have hcov0 := hYU3.1 0; have hcov1 := hYU3.1 1; have hcov2 := hYU3.1 2
      have heRYW : (EOpt.nw o0) + (EOpt.nw o1) + (EOpt.nw o2) + (EOpt.nw o3) + (EOpt.nw o4) ≤ ∑ k : Fin 5, (nb (remaining M A) (ws k) ∩ Y).card := by
        rw [sa0_sum_fin5]; have n0 := ho_nw 0; have n1 := ho_nw 1; have n2 := ho_nw 2; have n3 := ho_nw 3; have n4 := ho_nw 4; change (EOpt.nw o0) ≤ _ at n0; change (EOpt.nw o1) ≤ _ at n1; change (EOpt.nw o2) ≤ _ at n2; change (EOpt.nw o3) ≤ _ at n3; change (EOpt.nw o4) ≤ _ at n4; clear * - n0 n1 n2 n3 n4; omega
      change (Y.filter fun y => is 1 ∈ used c A y).card = t1 + yEx0 + (A.filter fun q => q.2 = is 1 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 1 ∧ q.1 ⊆ Y).card at hcov0
      change (Y.filter fun y => is 2 ∈ used c A y).card = t2 + yEx1 + (A.filter fun q => q.2 = is 2 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 2 ∧ q.1 ⊆ Y).card at hcov1
      change (Y.filter fun y => is 3 ∈ used c A y).card = 0 + yEx2 + (A.filter fun q => q.2 = is 3 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 3 ∧ q.1 ⊆ Y).card at hcov2
      dsimp only [maxExPd_v]; simp only [minN_eq]
      change (EOpt.r o0) ≤ _ at r0; change (EOpt.r o1) ≤ _ at r1; change (EOpt.r o2) ≤ _ at r2; change (EOpt.r o3) ≤ _ at r3; change (EOpt.r o4) ≤ _ at r4
      have ep0 : (EOpt.pd o0) = (EOpt.r o0) + (EOpt.acM o0) + (EOpt.nw o0) + (EOpt.p o0) := rfl; have ep1 : (EOpt.pd o1) = (EOpt.r o1) + (EOpt.acM o1) + (EOpt.nw o1) + (EOpt.p o1) := rfl
      have ep2 : (EOpt.pd o2) = (EOpt.r o2) + (EOpt.acM o2) + (EOpt.nw o2) + (EOpt.p o2) := rfl; have ep3 : (EOpt.pd o3) = (EOpt.r o3) + (EOpt.acM o3) + (EOpt.nw o3) + (EOpt.p o3) := rfl; have ep4 : (EOpt.pd o4) = (EOpt.r o4) + (EOpt.acM o4) + (EOpt.nw o4) + (EOpt.p o4) := rfl
      have ef0 : (EOpt.f2 o0) = (EOpt.r o0) + (EOpt.acM o0) + 2 * (EOpt.nw o0) := rfl; have ef1 : (EOpt.f2 o1) = (EOpt.r o1) + (EOpt.acM o1) + 2 * (EOpt.nw o1) := rfl
      have ef2 : (EOpt.f2 o2) = (EOpt.r o2) + (EOpt.acM o2) + 2 * (EOpt.nw o2) := rfl; have ef3 : (EOpt.f2 o3) = (EOpt.r o3) + (EOpt.acM o3) + 2 * (EOpt.nw o3) := rfl; have ef4 : (EOpt.f2 o4) = (EOpt.r o4) + (EOpt.acM o4) + 2 * (EOpt.nw o4) := rfl
      have dp0 : (UOpt.dPd u0) = (UOpt.na u0) - (EOpt.acM o0) := rfl; have dp1 : (UOpt.dPd u1) = (UOpt.na u1) - (EOpt.acM o1) := rfl; have dp2 : (UOpt.dPd u2) = (UOpt.na u2) - (EOpt.acM o2) := rfl; have dp3 : (UOpt.dPd u3) = (UOpt.na u3) - (EOpt.acM o3) := rfl; have dp4 : (UOpt.dPd u4) = (UOpt.na u4) - (EOpt.acM o4) := rfl
      change (UOpt.na u0) ≤ _ at na0; change (UOpt.na u1) ≤ _ at na1; change (UOpt.na u2) ≤ _ at na2
      have hsp72' : sp_act ≤ 72 := hsp72
      have hb0l : b0B_v.1 ≤ yEx0 := h0B_le.1; have hb1l : b1B_v.1 ≤ yEx1 := h1B_le.1; have hb2l : b2B_v.1 ≤ yEx2 := hb2_bd.1
      change 6 + ((EOpt.nw o0) + (EOpt.nw o1) + (EOpt.nw o2) + (EOpt.nw o3) + (EOpt.nw o4)) + ((EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4)) + _ ≤ ∑ y ∈ Y, pd M y at hspY
      rw [sa0_sum_fin5] at h66 heRYW
      generalize spCap_v = spC at hcap_ge ⊢
      exact le_min
        (by clear * - hsp_split hspY hsp72' hcap_ge h0 h1 h2 h3 h4 r0 r1 r2 r3 r4 na0 na1 na2 ha3 ha4 hu3l hu4l ge0 ge1 ge2 ge3 ge4 ep0 ep1 ep2 ep3 ep4 dp0 dp1 dp2 dp3 dp4; omega)
        (by dsimp only [t2Hi_v]; clear * - hsp_split h66 hcap_ge h0 h1 h2 h3 h4 r0 r1 r2 r3 r4 na0 na1 na2 ha3 ha4 hu3l hu4l ge0 ge1 ge2 ge3 ge4 ef0 ef1 ef2 ef3 ef4 dp0 dp1 dp2 dp3 dp4 hcov0 hcov1 hcov2 heRYW ht1m_le ht2m_le hb0l hb1l hb2l; omega)
    have hpd4_self := hpd4_le (UOpt.na u3) (UOpt.na u4) (hul 3).2.2.2.1 (hul 4).2.2.2.1 le_rfl le_rfl
    have hmkU_mem : ∀ k : Fin 5, mkU k ∈ buildUOpts k.1 csz2 maxExPd_v maxExRu_v (buW m1 m2 k.1) (pop3 (buW m1 m2 k.1))
        (td0W m1 m2 k.1) (tdMinW m1 m2 csz3 k.1) (qdW m1 m2 k.1) (if k.1 == 1 || k.1 == 2 then freeDegW badE k.1 else 0)
        (soloColMaskV badE (buW m1 m2 0) (buW m1 m2 1) (buW m1 m2 2) (buW m1 m2 3) (buW m1 m2 4) k.1) (mkO k) := fun k => by
      have huk := hul k
      exact buildUOpts_mem (buW_lt8 _ _ _) huk.1 huk.2.1 huk.2.2.1
        (huk.2.2.2.1.trans (by fin_cases k <;> exact ho_ma _))
        (by fin_cases k; exact (by change (UOpt.dPd u0) ≤ maxExPd_v; clear * - hpd4_self; omega); exact (by change (UOpt.dPd u1) ≤ maxExPd_v; clear * - hpd4_self; omega); exact (by change (UOpt.dPd u2) ≤ maxExPd_v; clear * - hpd4_self; omega); exact (by change (UOpt.dPd u3) ≤ maxExPd_v; clear * - hpd4_self; omega); exact (by change (UOpt.dPd u4) ≤ maxExPd_v; clear * - hpd4_self; omega))
        (by have h0 : b0B_v.1 ≤ yEx0 := h0B_le.1; have h1 : b1B_v.1 ≤ yEx1 := h1B_le.1; have h2 : b2B_v.1 ≤ yEx2 := hb2_bd.1; dsimp only [maxExRu_v, t2Hi_v]; fin_cases k; exact (by change (UOpt.dRu u0) ≤ _; clear * - hruA_le ht1m_le ht2m_le h0 h1 h2; omega); exact (by change (UOpt.dRu u1) ≤ _; clear * - hruA_le ht1m_le ht2m_le h0 h1 h2; omega); exact (by change (UOpt.dRu u2) ≤ _; clear * - hruA_le ht1m_le ht2m_le h0 h1 h2; omega); exact (by change (UOpt.dRu u3) ≤ _; clear * - hruA_le ht1m_le ht2m_le h0 h1 h2; omega); exact (by change (UOpt.dRu u4) ≤ _; clear * - hruA_le ht1m_le ht2m_le h0 h1 h2; omega))
        (huk.2.2.2.2.2.1.trans huk.2.2.2.2.1) huk.2.2.2.2.2.2.1
    have hnv_le : ∀ (k : Fin 5) (j : Fin 3), bit (UOpt.u (mkU k)) j.1 = false →
        (EOpt.nv (mkO k)) ≤ (Y.filter fun y => is ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ∈ used c A y).card := fun k j hbf => by
      have hnot : is ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ∉ used c A (ws k) := fun h => by
        have hbt := (hu_bit k j).trans (decide_eq_true h)
        have heq : (p5 (UOpt.u u0) (UOpt.u u1) (UOpt.u u2) (UOpt.u u3) (UOpt.u u4) k) = (UOpt.u (mkU k)) := by fin_cases k <;> rfl
        rw [heq, hbf] at hbt; exact Bool.false_ne_true hbt
      exact subA0_nv_bound hA hmin hYeq hWeq hdisj_YW hp0_eq hA0 hf0x hf0w0 hrx k rfl
        (fun hpos' => by dsimp only [mkO]; rw [if_pos hpos']) (by fin_cases k; exact ho_nw 0; exact ho_nw 1; exact ho_nw 2; exact ho_nw 3; exact ho_nw 4) rfl hnot
    let rj2 (j : Nat) : Nat :=
      let r0 := if !bit (UOpt.u u0) j then (EOpt.nv o0) else 0
      let r1 := if !bit (UOpt.u u1) j then maxN r0 (EOpt.nv o1) else r0
      if !bit (UOpt.u u2) j then maxN r1 (EOpt.nv o2) else r1
    let rj4 (j : Nat) : Nat :=
      let r3 := if !bit (UOpt.u u3) j then maxN (rj2 j) (EOpt.nv o3) else rj2 j
      if !bit (UOpt.u u4) j then maxN r3 (EOpt.nv o4) else r3
    have hrq2_le : ∀ j : Fin 3, rj2 j.1 ≤ (Y.filter fun y => is ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ∈ used c A y).card := fun j => by
      have hle1 : ∀ (b : Bool) (a m : Nat), (b = false → a ≤ m) → (if !b then a else 0) ≤ m := fun b a m h => by cases b; exact h rfl; exact Nat.zero_le _
      have hstep : ∀ (b : Bool) (r a m : Nat), r ≤ m → (b = false → a ≤ m) → (if !b then maxN r a else r) ≤ m := fun b r a m hr ha => by cases b; rw [maxN_eq]; exact max_le hr (ha rfl); exact hr
      exact hstep _ _ _ _ (hstep _ _ _ _ (hle1 _ _ _ (hnv_le 0 j)) (hnv_le 1 j)) (hnv_le 2 j)
    have hrq_le : ∀ j : Fin 3, p3 (rj4 0) (rj4 1) (rj4 2) j ≤ (Y.filter fun y => is ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ∈ used c A y).card := fun j => by
      have hstep : ∀ (b : Bool) (r a m : Nat), r ≤ m → (b = false → a ≤ m) → (if !b then maxN r a else r) ≤ m := fun b r a m hr ha => by cases b; rw [maxN_eq]; exact max_le hr (ha rfl); exact hr
      have h4 : rj4 j.1 ≤ _ := hstep _ _ _ _ (hstep _ _ _ _ (hrq2_le j) (hnv_le 3 j)) (hnv_le 4 j)
      fin_cases j; exact h4; exact h4; exact h4
    have hcov_card : ∀ j : Fin 3, (Y.filter fun y => is ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ ∈ used c A y).card ≤ 6 := fun j =>
      (card_le_card (filter_subset _ _)).trans_eq hYcard
    refine ⟨hcapPre_ne,
      (roundUpEven_le (by rw [maxN_eq]; exact max_le hpdA_le (by have ht : b2B_v.1 ≤ yEx2 := hb2_bd.1; change 3 + ((EOpt.f2 o0) + (EOpt.f2 o1) + (EOpt.f2 o2) + (EOpt.f2 o3) + (EOpt.f2 o4)) + 2 * (((3 - pop5 m1) + (3 - pop5 m2)) + b2B_v.1) ≤ sp_act; clear * - hf2A_le ht ht1m_le ht2m_le; omega)) sa0_sum_pd_even).trans hcapPre,
      by have h0 : b0B_v.2.2 ≤ s8Ex0_act := h0B_le.2.2; have h1 : b1B_v.2.2 ≤ s8Ex1_act := h1B_le.2.2; have h2 : b2B_v.2.2 ≤ s8Ex2_act := hb2_bd.2.2; change _ + b0B_v.2.2 + b1B_v.2.2 + b2B_v.2.2 ≤ 28; clear * - hs8_base_le h0 h1 h2; omega,
      hcap_ne,
      by rw [minN_eq]; change (EOpt.pd o0) + (EOpt.pd o1) + (EOpt.pd o2) + (EOpt.pd o3) + (EOpt.pd o4) ≤ min 57 (spCap_v - 15); generalize spCap_v = spC at hcap_ge ⊢; clear * - hpdA_le hsp72 hcap_ge; omega,
      by have h0 : b0B_v.1 ≤ yEx0 := h0B_le.1; have h1 : b1B_v.1 ≤ yEx1 := h1B_le.1; have h2 : b2B_v.1 ≤ yEx2 := hb2_bd.1; change 3 + ((EOpt.f2 o0) + (EOpt.f2 o1) + (EOpt.f2 o2) + (EOpt.f2 o3) + (EOpt.f2 o4)) + 2 * (((3 - pop5 m1) + (3 - pop5 m2)) + t2Hi_v) ≤ spCap_v; dsimp only [t2Hi_v]; generalize spCap_v = spC at hcap_ge ⊢; clear * - hf2A_le ht1m_le ht2m_le h0 h1 h2 hcap_ge; omega,
      by have h0 : b0B_v.1 ≤ yEx0 := h0B_le.1; have h1 : b1B_v.1 ≤ yEx1 := h1B_le.1; have h2 : b2B_v.1 ≤ yEx2 := hb2_bd.1; change (EOpt.ru o0) + (EOpt.ru o1) + (EOpt.ru o2) + (EOpt.ru o3) + (EOpt.ru o4) ≤ 60 - ((3 - pop5 m1) + (3 - pop5 m2)) - t2Hi_v; dsimp only [t2Hi_v]; clear * - hruA_le ht1m_le ht2m_le h0 h1 h2; omega,
      hmkU_mem 0, hmkU_mem 1, hmkU_mem 2, hmkU_mem 3, hmkU_mem 4,
      by change (UOpt.dPd u0) + (UOpt.dPd u1) + (UOpt.dPd u2) + (UOpt.dPd u3) + (UOpt.dPd u4) ≤ maxExPd_v; clear * - hpd4_self; omega,
      by have h0 : b0B_v.1 ≤ yEx0 := h0B_le.1; have h1 : b1B_v.1 ≤ yEx1 := h1B_le.1; have h2 : b2B_v.1 ≤ yEx2 := hb2_bd.1; change (UOpt.dRu u0) + (UOpt.dRu u1) + (UOpt.dRu u2) + (UOpt.dRu u3) + (UOpt.dRu u4) ≤ maxExRu_v; dsimp only [maxExRu_v, t2Hi_v]; clear * - hruA_le ht1m_le ht2m_le h0 h1 h2; omega,
      (hrq_le 0).trans (hcov_card 0), (hrq_le 1).trans (hcov_card 1), (hrq_le 2).trans (hcov_card 2),
      by have h100 := hYU3.2.2.2.2.2.2; rw [sa0_sum_fin5] at h100
         change 40 + ((EOpt.nw o0) + (EOpt.nw o1) + (EOpt.nw o2) + (EOpt.nw o3) + (EOpt.nw o4)) + _ + _ ≤ 100 at h100
         have h0 : rj4 0 ≤ (Y.filter fun y => is 1 ∈ used c A y).card := hrq_le 0; have h1 : rj4 1 ≤ (Y.filter fun y => is 2 ∈ used c A y).card := hrq_le 1; have h2 : rj4 2 ≤ (Y.filter fun y => is 3 ∈ used c A y).card := hrq_le 2
         have hc0 := hYU3.1 0; have hc1 := hYU3.1 1; have hc2 := hYU3.1 2
         change (Y.filter fun y => is 1 ∈ used c A y).card = t1 + yEx0 + _ + _ at hc0
         change (Y.filter fun y => is 2 ∈ used c A y).card = t2 + yEx1 + _ + _ at hc1
         change (Y.filter fun y => is 3 ∈ used c A y).card = 0 + yEx2 + _ + _ at hc2
         have u0u := (hul 0).2.2.2.2.2.1; have u1u := (hul 1).2.2.2.2.2.1; have u2u := (hul 2).2.2.2.2.2.1; have u3u := (hul 3).2.2.2.2.2.1; have u4u := (hul 4).2.2.2.2.2.1
         change pop3 (UOpt.u u0) + (EOpt.mf o0) ≤ _ at u0u; change pop3 (UOpt.u u1) + (EOpt.mf o1) ≤ _ at u1u; change pop3 (UOpt.u u2) + (EOpt.mf o2) ≤ _ at u2u; change pop3 (UOpt.u u3) + (EOpt.mf o3) ≤ _ at u3u; change pop3 (UOpt.u u4) + (EOpt.mf o4) ≤ _ at u4u
         have sb0 : pop3 (buW m1 m2 0) ≤ pop3 (UOpt.u u0) := pop3_mono (buW_lt8 _ _ _) (hul 0).1 (hul 0).2.1
         have sb1 : pop3 (buW m1 m2 1) ≤ pop3 (UOpt.u u1) := pop3_mono (buW_lt8 _ _ _) (hul 1).1 (hul 1).2.1
         have sb2 : pop3 (buW m1 m2 2) ≤ pop3 (UOpt.u u2) := pop3_mono (buW_lt8 _ _ _) (hul 2).1 (hul 2).2.1
         have sb3 : pop3 (buW m1 m2 3) ≤ pop3 (UOpt.u u3) := pop3_mono (buW_lt8 _ _ _) (hul 3).1 (hul 3).2.1
         have sb4 : pop3 (buW m1 m2 4) ≤ pop3 (UOpt.u u4) := pop3_mono (buW_lt8 _ _ _) (hul 4).1 (hul 4).2.1
         have r0 := ho_r 0; have r1 := ho_r 1; have r2 := ho_r 2; have r3 := ho_r 3; have r4 := ho_r 4
         change (EOpt.r o0) ≤ _ at r0; change (EOpt.r o1) ≤ _ at r1; change (EOpt.r o2) ≤ _ at r2; change (EOpt.r o3) ≤ _ at r3; change (EOpt.r o4) ≤ _ at r4
         have e0 : (EOpt.ru o0) = (EOpt.r o0) + (pop3 (buW m1 m2 0) + (EOpt.mf o0)) + (EOpt.nw o0) := rfl; have e1 : (EOpt.ru o1) = (EOpt.r o1) + (pop3 (buW m1 m2 1) + (EOpt.mf o1)) + (EOpt.nw o1) := rfl
         have e2 : (EOpt.ru o2) = (EOpt.r o2) + (pop3 (buW m1 m2 2) + (EOpt.mf o2)) + (EOpt.nw o2) := rfl; have e3 : (EOpt.ru o3) = (EOpt.r o3) + (pop3 (buW m1 m2 3) + (EOpt.mf o3)) + (EOpt.nw o3) := rfl; have e4 : (EOpt.ru o4) = (EOpt.r o4) + (pop3 (buW m1 m2 4) + (EOpt.mf o4)) + (EOpt.nw o4) := rfl
         have d0 : (UOpt.dRu u0) = pop3 (UOpt.u u0) - pop3 (buW m1 m2 0) := rfl; have d1 : (UOpt.dRu u1) = pop3 (UOpt.u u1) - pop3 (buW m1 m2 1) := rfl; have d2 : (UOpt.dRu u2) = pop3 (UOpt.u u2) - pop3 (buW m1 m2 2) := rfl; have d3 : (UOpt.dRu u3) = pop3 (UOpt.u u3) - pop3 (buW m1 m2 3) := rfl; have d4 : (UOpt.dRu u4) = pop3 (UOpt.u u4) - pop3 (buW m1 m2 4) := rfl
         have hb0l : b0B_v.1 ≤ yEx0 := h0B_le.1; have hb1l : b1B_v.1 ≤ yEx1 := h1B_le.1; have hb2l : b2B_v.1 ≤ yEx2 := hb2_bd.1
         have hm0 : maxN (rj4 0) (3 - pop5 m1 + b0B_v.1) ≤ (Y.filter fun y => is 1 ∈ used c A y).card := by rw [maxN_eq]; exact max_le h0 (by clear * - hc0 ht1m_le hb0l; omega)
         have hm1 : maxN (rj4 1) (3 - pop5 m2 + b1B_v.1) ≤ (Y.filter fun y => is 2 ∈ used c A y).card := by rw [maxN_eq]; exact max_le h1 (by clear * - hc1 ht2m_le hb1l; omega)
         have hm2 : maxN (rj4 2) b2B_v.1 ≤ (Y.filter fun y => is 3 ∈ used c A y).card := by rw [maxN_eq]; exact max_le h2 (by clear * - hc2 hb2l; omega)
         change 40 + ((EOpt.ru o0) + (EOpt.ru o1) + (EOpt.ru o2) + (EOpt.ru o3) + (EOpt.ru o4)) + ((UOpt.dRu u0) + (UOpt.dRu u1) + (UOpt.dRu u2) + (UOpt.dRu u3) + (UOpt.dRu u4)) + (maxN (rj4 0) (3 - pop5 m1 + b0B_v.1) + maxN (rj4 1) (3 - pop5 m2 + b1B_v.1) + maxN (rj4 2) b2B_v.1) ≤ 100
         clear * - h100 hm0 hm1 hm2 u0u u1u u2u u3u u4u sb0 sb1 sb2 sb3 sb4 r0 r1 r2 r3 r4 e0 e1 e2 e3 e4 d0 d1 d2 d3 d4; omega,
      by have h66 := hYS8.2.2.2.2.2.2.2; rw [sa0_sum_fin5] at h66
         have h0 : rj4 0 ≤ (Y.filter fun y => is 1 ∈ used c A y).card := hrq_le 0; have h1 : rj4 1 ≤ (Y.filter fun y => is 2 ∈ used c A y).card := hrq_le 1; have h2 : rj4 2 ≤ (Y.filter fun y => is 3 ∈ used c A y).card := hrq_le 2
         have hc0 := hYU3.1 0; have hc1 := hYU3.1 1; have hc2 := hYU3.1 2
         change (Y.filter fun y => is 1 ∈ used c A y).card = t1 + yEx0 + _ + _ at hc0
         change (Y.filter fun y => is 2 ∈ used c A y).card = t2 + yEx1 + _ + _ at hc1
         change (Y.filter fun y => is 3 ∈ used c A y).card = 0 + yEx2 + _ + _ at hc2
         have hs0 := residual_split hA (ws 0); have hs1 := residual_split hA (ws 1); have hs2 := residual_split hA (ws 2); have hs3 := residual_split hA (ws 3); have hs4 := residual_split hA (ws 4)
         have r0 := ho_r 0; have r1 := ho_r 1; have r2 := ho_r 2; have r3 := ho_r 3; have r4 := ho_r 4
         change (EOpt.r o0) ≤ _ at r0; change (EOpt.r o1) ≤ _ at r1; change (EOpt.r o2) ≤ _ at r2; change (EOpt.r o3) ≤ _ at r3; change (EOpt.r o4) ≤ _ at r4
         have na0 : (UOpt.na u0) ≤ _ := (hul 0).2.2.2.1; have na1 : (UOpt.na u1) ≤ _ := (hul 1).2.2.2.1; have na2 : (UOpt.na u2) ≤ _ := (hul 2).2.2.2.1; have na3 : (UOpt.na u3) ≤ _ := (hul 3).2.2.2.1; have na4 : (UOpt.na u4) ≤ _ := (hul 4).2.2.2.1
         have ef0 : (EOpt.f2 o0) = (EOpt.r o0) + (EOpt.acM o0) + 2 * (EOpt.nw o0) := rfl; have ef1 : (EOpt.f2 o1) = (EOpt.r o1) + (EOpt.acM o1) + 2 * (EOpt.nw o1) := rfl; have ef2 : (EOpt.f2 o2) = (EOpt.r o2) + (EOpt.acM o2) + 2 * (EOpt.nw o2) := rfl; have ef3 : (EOpt.f2 o3) = (EOpt.r o3) + (EOpt.acM o3) + 2 * (EOpt.nw o3) := rfl; have ef4 : (EOpt.f2 o4) = (EOpt.r o4) + (EOpt.acM o4) + 2 * (EOpt.nw o4) := rfl
         have dp0 : (UOpt.dPd u0) = (UOpt.na u0) - (EOpt.acM o0) := rfl; have dp1 : (UOpt.dPd u1) = (UOpt.na u1) - (EOpt.acM o1) := rfl; have dp2 : (UOpt.dPd u2) = (UOpt.na u2) - (EOpt.acM o2) := rfl; have dp3 : (UOpt.dPd u3) = (UOpt.na u3) - (EOpt.acM o3) := rfl; have dp4 : (UOpt.dPd u4) = (UOpt.na u4) - (EOpt.acM o4) := rfl
         have nw0 := ho_nw 0; have nw1 := ho_nw 1; have nw2 := ho_nw 2; have nw3 := ho_nw 3; have nw4 := ho_nw 4
         change (EOpt.nw o0) ≤ _ at nw0; change (EOpt.nw o1) ≤ _ at nw1; change (EOpt.nw o2) ≤ _ at nw2; change (EOpt.nw o3) ≤ _ at nw3; change (EOpt.nw o4) ≤ _ at nw4
         have hb0l : b0B_v.1 ≤ yEx0 := h0B_le.1; have hb1l : b1B_v.1 ≤ yEx1 := h1B_le.1; have hb2l : b2B_v.1 ≤ yEx2 := hb2_bd.1
         have hm0 : maxN (rj4 0) (3 - pop5 m1 + b0B_v.1) ≤ (Y.filter fun y => is 1 ∈ used c A y).card := by rw [maxN_eq]; exact max_le h0 (by clear * - hc0 ht1m_le hb0l; omega)
         have hm1 : maxN (rj4 1) (3 - pop5 m2 + b1B_v.1) ≤ (Y.filter fun y => is 2 ∈ used c A y).card := by rw [maxN_eq]; exact max_le h1 (by clear * - hc1 ht2m_le hb1l; omega)
         have hm2 : maxN (rj4 2) b2B_v.1 ≤ (Y.filter fun y => is 3 ∈ used c A y).card := by rw [maxN_eq]; exact max_le h2 (by clear * - hc2 hb2l; omega)
         change 3 + ((EOpt.f2 o0) + (EOpt.f2 o1) + (EOpt.f2 o2) + (EOpt.f2 o3) + (EOpt.f2 o4)) + ((UOpt.dPd u0) + (UOpt.dPd u1) + (UOpt.dPd u2) + (UOpt.dPd u3) + (UOpt.dPd u4)) + ((3 - pop5 m1) + (3 - pop5 m2)) + t2Hi_v + (maxN (rj4 0) (3 - pop5 m1 + b0B_v.1) + maxN (rj4 1) (3 - pop5 m2 + b1B_v.1) + maxN (rj4 2) b2B_v.1) ≤ spCap_v
         dsimp only [t2Hi_v]; generalize spCap_v = spC at hcap_ge ⊢
         clear * - hcap_ge hsp_split h66 hm0 hm1 hm2 hc0 hc1 hc2 hs0 hs1 hs2 hs3 hs4 r0 r1 r2 r3 r4 na0 na1 na2 na3 na4 ge0_top ge1_top ge2_top ge3_top ge4_top ef0 ef1 ef2 ef3 ef4 dp0 dp1 dp2 dp3 dp4 nw0 nw1 nw2 nw3 nw4 ht1m_le ht2m_le hb0l hb1l hb2l; omega,
      (heOk_pair 0 1 (by decide)).2, (heOk_pair 0 2 (by decide)).2, (heOk_pair 1 2 (by decide)).2,
      (heOk_pair 0 3 (by decide)).2, (heOk_pair 1 3 (by decide)).2, (heOk_pair 2 3 (by decide)).2,
      (heOk_pair 0 4 (by decide)).2, (heOk_pair 1 4 (by decide)).2, (heOk_pair 2 4 (by decide)).2,
      ?_, ?_⟩
    ·
      intro hne1
      have hcsz2' : 2 ≤ csz3 := by have h := hpos (is 3); clear * - h hne1; omega
      let fm2e_v := b2n (bit (UOpt.fIn u0) 2) + b2n (bit (UOpt.fIn u1) 2) * 2 + b2n (bit (UOpt.fIn u2) 2) * 4
      let wm2e_v := b2n (bit (UOpt.u u0) 2 && canExtraV 0 (EOpt.r o0) (UOpt.na u0) (EOpt.p o0) (EOpt.ma o0) (td0W m1 m2 0) (tdMinW m1 m2 csz3 0) (qdW m1 m2 0) 0) +
        b2n (bit (UOpt.u u1) 2 && canExtraV 1 (EOpt.r o1) (UOpt.na u1) (EOpt.p o1) (EOpt.ma o1) (td0W m1 m2 1) (tdMinW m1 m2 csz3 1) (qdW m1 m2 1) (freeDegW badE 1)) * 2 +
        b2n (bit (UOpt.u u2) 2 && canExtraV 2 (EOpt.r o2) (UOpt.na u2) (EOpt.p o2) (EOpt.ma o2) (td0W m1 m2 2) (tdMinW m1 m2 csz3 2) (qdW m1 m2 2) (freeDegW badE 2)) * 4
      let r2e_v := computeEB3F (buildIndep3 badE) wm2e_v fm2e_v csz3 (EOpt.freeY o0) (EOpt.freeY o1) (EOpt.freeY o2)
      have h2e := heb2b.2.2 wm2e_v fm2e_v hcsz2' (fun T hT k hwk => by
        have hmk := sa0_bit_mk3 (bit (UOpt.u u0) 2 && canExtraV 0 (EOpt.r o0) (UOpt.na u0) (EOpt.p o0) (EOpt.ma o0) (td0W m1 m2 0) (tdMinW m1 m2 csz3 0) (qdW m1 m2 0) 0)
          (bit (UOpt.u u1) 2 && canExtraV 1 (EOpt.r o1) (UOpt.na u1) (EOpt.p o1) (EOpt.ma o1) (td0W m1 m2 1) (tdMinW m1 m2 csz3 1) (qdW m1 m2 1) (freeDegW badE 1))
          (bit (UOpt.u u2) 2 && canExtraV 2 (EOpt.r o2) (UOpt.na u2) (EOpt.p o2) (EOpt.ma o2) (td0W m1 m2 2) (tdMinW m1 m2 csz3 2) (qdW m1 m2 2) (freeDegW badE 2))
        have hTne := (mem_erase.mp hT).1; have hTc := (mem_filter.mp (mem_erase.mp hT).2).2
        have hu_t : bit (UOpt.u (mkU ⟨k.1, by omega⟩)) 2 = true := by
          have := (hu_bit ⟨k.1, by omega⟩ 2).trans (decide_eq_true (mem_union_left _ (mem_tc.mpr ⟨T, hwk, hTc⟩)))
          fin_cases k <;> exact this
        have hce := subA0_canExtraV_of_extra hM hc hA hws_inj hWeq hdisj_YW hxW hun_V his_inj hux hF0_12 hA0 hA1 hA2
          hT0 hT0c hB1c hB2c hm1_bit hm2_bit (fun a b hab ⟨q, hqA, _, hq1⟩ => hbadB.2.2.1 a b hab ⟨q, hqA, hq1⟩)
          (csz3 := csz3) (k := ⟨k.1, by omega⟩) (rd := (EOpt.r (mkO ⟨k.1, by omega⟩))) (acv := (UOpt.na (mkU ⟨k.1, by omega⟩))) (pz := (EOpt.p (mkO ⟨k.1, by omega⟩)))
          (ma := (EOpt.ma (mkO ⟨k.1, by omega⟩))) (by fin_cases k; exact ho_r 0; exact ho_r 1; exact ho_r 2) (by fin_cases k; exact (hul 0).2.2.2.1; exact (hul 1).2.2.2.1; exact (hul 2).2.2.2.1)
          (by fin_cases k; exact ho_ma 0; exact ho_ma 1; exact ho_ma 2) (by rw [← hp0_eq]) (ho_tdM _) (ho_qd _) hwk (Or.inr (Or.inr hTc))
          ⟨fun h => his_inj.ne (by decide : (3 : Fin 4) ≠ 1) (hTc.symm.trans (h ▸ hB1c)),
           fun h => his_inj.ne (by decide : (3 : Fin 4) ≠ 2) (hTc.symm.trans (h ▸ hB2c)), hTne⟩
        fin_cases k
        · rw [hmk.2.1]; exact Bool.and_eq_true_iff.mpr ⟨hu_t, hce⟩
        · rw [hmk.2.2.1]; exact Bool.and_eq_true_iff.mpr ⟨hu_t, hce⟩
        · rw [hmk.2.2.2]; exact Bool.and_eq_true_iff.mpr ⟨hu_t, hce⟩)
        (fun k hfk => by
          have hmk := sa0_bit_mk3 (bit (UOpt.fIn u0) 2) (bit (UOpt.fIn u1) 2) (bit (UOpt.fIn u2) 2)
          have hbf : bit (UOpt.fIn (mkU ⟨k.1, by omega⟩)) 2 = true := by
            fin_cases k; rw [hmk.2.1] at hfk; exact hfk; rw [hmk.2.2.1] at hfk; exact hfk; rw [hmk.2.2.2] at hfk; exact hfk
          obtain ⟨T, hT, _, _, h3, hwk⟩ := (hul ⟨k.1, by omega⟩).2.2.2.2.2.2.2.1 2 hbf
          exact ⟨T, mem_erase.mpr ⟨h3, hT⟩, hwk⟩)
      let c2Ex3_v := b0B_v.2.1 + b1B_v.2.1 + r2e_v.2.2.1
      let spCap3_v := if c2Ex3_v == c2ExHi_v then spCap_v else computeSpCap P_v mpF_v maxCszF_v csz3 (b0 + b1 + (csz3 - 1)) (c2Base_v + c2Ex3_v)
      have hsp3 := hspCap_any (b0 + b1 + (csz3 - 1)) (c2Base_v + c2Ex3_v) hexT_lo_le
        (by have h15 := hYS8.1; rw [hRU3_c2] at h15; have m1c := c2_mono ht1m_le; have m2c := c2_mono ht2m_le; have hc0 : b0B_v.2.1 ≤ c2Ex0_act := h0B_le.2.1; have hc1 : b1B_v.2.1 ≤ c2Ex1_act := h1B_le.2.1; have hc2 : r2e_v.2.2.1 ≤ c2Ex2_act := h2e.2.2.1; dsimp only [c2Base_v, c2Ex3_v, q4_act, RF4, F4, a1a0_F4]; clear * - h15 m1c m2c hc0 hc1 hc2; omega)
      have hcap3_ne : spCap3_v ≠ 0 := by dsimp only [spCap3_v]; split_ifs; exact hcap_ne; exact hsp3.1
      have hcap3_ge : sp_act ≤ spCap3_v := by dsimp only [spCap3_v]; split_ifs; exact hcap_ge; exact hsp3.2
      have hcov_r2 := hrq2_le
      refine ⟨h2e.1, ?_, by have h0 : b0B_v.2.2 ≤ s8Ex0_act := h0B_le.2.2; have h1 : b1B_v.2.2 ≤ s8Ex1_act := h1B_le.2.2; have h2 : r2e_v.2.2.2 ≤ s8Ex2_act := h2e.2.2.2; change _ + b0B_v.2.2 + b1B_v.2.2 + r2e_v.2.2.2 ≤ 28; clear * - hs8_base_le h0 h1 h2; omega, hcap3_ne, ?_, ?_⟩
      · have h100 := hYU3.2.2.2.2.2.2; rw [sa0_sum_fin5] at h100
        change 40 + ((EOpt.nw o0) + (EOpt.nw o1) + (EOpt.nw o2) + (EOpt.nw o3) + (EOpt.nw o4)) + _ + _ ≤ 100 at h100
        have h0 : rj2 0 ≤ (Y.filter fun y => is 1 ∈ used c A y).card := hcov_r2 0; have h1 : rj2 1 ≤ (Y.filter fun y => is 2 ∈ used c A y).card := hcov_r2 1; have h2 : rj2 2 ≤ (Y.filter fun y => is 3 ∈ used c A y).card := hcov_r2 2
        have hc0 := hYU3.1 0; have hc1 := hYU3.1 1; have hc2 := hYU3.1 2
        change (Y.filter fun y => is 1 ∈ used c A y).card = t1 + yEx0 + _ + _ at hc0
        change (Y.filter fun y => is 2 ∈ used c A y).card = t2 + yEx1 + _ + _ at hc1
        change (Y.filter fun y => is 3 ∈ used c A y).card = 0 + yEx2 + _ + _ at hc2
        have u0u := (hul 0).2.2.2.2.2.1; have u1u := (hul 1).2.2.2.2.2.1; have u2u := (hul 2).2.2.2.2.2.1; have u3u := (hul 3).2.2.2.2.2.1; have u4u := (hul 4).2.2.2.2.2.1
        change pop3 (UOpt.u u0) + (EOpt.mf o0) ≤ _ at u0u; change pop3 (UOpt.u u1) + (EOpt.mf o1) ≤ _ at u1u; change pop3 (UOpt.u u2) + (EOpt.mf o2) ≤ _ at u2u; change pop3 (UOpt.u u3) + (EOpt.mf o3) ≤ _ at u3u; change pop3 (UOpt.u u4) + (EOpt.mf o4) ≤ _ at u4u
        have sb0 : pop3 (buW m1 m2 0) ≤ pop3 (UOpt.u u0) := pop3_mono (buW_lt8 _ _ _) (hul 0).1 (hul 0).2.1
        have sb1 : pop3 (buW m1 m2 1) ≤ pop3 (UOpt.u u1) := pop3_mono (buW_lt8 _ _ _) (hul 1).1 (hul 1).2.1
        have sb2 : pop3 (buW m1 m2 2) ≤ pop3 (UOpt.u u2) := pop3_mono (buW_lt8 _ _ _) (hul 2).1 (hul 2).2.1
        have sb3 : pop3 (buW m1 m2 3) ≤ pop3 (UOpt.u u3) := pop3_mono (buW_lt8 _ _ _) (hul 3).1 (hul 3).2.1
        have sb4 : pop3 (buW m1 m2 4) ≤ pop3 (UOpt.u u4) := pop3_mono (buW_lt8 _ _ _) (hul 4).1 (hul 4).2.1
        have r0 := ho_r 0; have r1 := ho_r 1; have r2 := ho_r 2; have r3 := ho_r 3; have r4 := ho_r 4
        change (EOpt.r o0) ≤ _ at r0; change (EOpt.r o1) ≤ _ at r1; change (EOpt.r o2) ≤ _ at r2; change (EOpt.r o3) ≤ _ at r3; change (EOpt.r o4) ≤ _ at r4
        have e0 : (EOpt.ru o0) = (EOpt.r o0) + (pop3 (buW m1 m2 0) + (EOpt.mf o0)) + (EOpt.nw o0) := rfl; have e1 : (EOpt.ru o1) = (EOpt.r o1) + (pop3 (buW m1 m2 1) + (EOpt.mf o1)) + (EOpt.nw o1) := rfl
        have e2 : (EOpt.ru o2) = (EOpt.r o2) + (pop3 (buW m1 m2 2) + (EOpt.mf o2)) + (EOpt.nw o2) := rfl; have e3 : (EOpt.ru o3) = (EOpt.r o3) + (pop3 (buW m1 m2 3) + (EOpt.mf o3)) + (EOpt.nw o3) := rfl; have e4 : (EOpt.ru o4) = (EOpt.r o4) + (pop3 (buW m1 m2 4) + (EOpt.mf o4)) + (EOpt.nw o4) := rfl
        have d0 : (UOpt.dRu u0) = pop3 (UOpt.u u0) - pop3 (buW m1 m2 0) := rfl; have d1 : (UOpt.dRu u1) = pop3 (UOpt.u u1) - pop3 (buW m1 m2 1) := rfl; have d2 : (UOpt.dRu u2) = pop3 (UOpt.u u2) - pop3 (buW m1 m2 2) := rfl; have d3 : (UOpt.dRu u3) = pop3 (UOpt.u u3) - pop3 (buW m1 m2 3) := rfl; have d4 : (UOpt.dRu u4) = pop3 (UOpt.u u4) - pop3 (buW m1 m2 4) := rfl
        have hb0l : b0B_v.1 ≤ yEx0 := h0B_le.1; have hb1l : b1B_v.1 ≤ yEx1 := h1B_le.1; have hb2e : r2e_v.2.1 ≤ yEx2 := h2e.2.1
        have hm0 : maxN (rj2 0) (3 - pop5 m1 + b0B_v.1) ≤ (Y.filter fun y => is 1 ∈ used c A y).card := by rw [maxN_eq]; exact max_le h0 (by clear * - hc0 ht1m_le hb0l; omega)
        have hm1 : maxN (rj2 1) (3 - pop5 m2 + b1B_v.1) ≤ (Y.filter fun y => is 2 ∈ used c A y).card := by rw [maxN_eq]; exact max_le h1 (by clear * - hc1 ht2m_le hb1l; omega)
        have hm2 : maxN (rj2 2) r2e_v.2.1 ≤ (Y.filter fun y => is 3 ∈ used c A y).card := by rw [maxN_eq]; exact max_le h2 (by clear * - hc2 hb2e; omega)
        change 40 + ((EOpt.ru o0) + (EOpt.ru o1) + (EOpt.ru o2) + (EOpt.ru o3) + (EOpt.ru o4)) + ((UOpt.dRu u0) + (UOpt.dRu u1) + (UOpt.dRu u2)) + ((UOpt.dRu u3) + (UOpt.dRu u4)) + (maxN (rj2 0) (3 - pop5 m1 + b0B_v.1) + maxN (rj2 1) (3 - pop5 m2 + b1B_v.1) + maxN (rj2 2) r2e_v.2.1) ≤ 100
        clear * - h100 hm0 hm1 hm2 u0u u1u u2u u3u u4u sb0 sb1 sb2 sb3 sb4 r0 r1 r2 r3 r4 e0 e1 e2 e3 e4 d0 d1 d2 d3 d4; omega
      · have hspY := hYU3.2.2.2.2.1; change 6 + ((EOpt.nw o0) + (EOpt.nw o1) + (EOpt.nw o2) + (EOpt.nw o3) + (EOpt.nw o4)) + ((EOpt.p o0) + (EOpt.p o1) + (EOpt.p o2) + (EOpt.p o3) + (EOpt.p o4)) + _ ≤ ∑ y ∈ Y, pd M y at hspY
        have hs0 := residual_split hA (ws 0); have hs1 := residual_split hA (ws 1); have hs2 := residual_split hA (ws 2); have hs3 := residual_split hA (ws 3); have hs4 := residual_split hA (ws 4)
        have r0 := ho_r 0; have r1 := ho_r 1; have r2 := ho_r 2; have r3 := ho_r 3; have r4 := ho_r 4
        change (EOpt.r o0) ≤ _ at r0; change (EOpt.r o1) ≤ _ at r1; change (EOpt.r o2) ≤ _ at r2; change (EOpt.r o3) ≤ _ at r3; change (EOpt.r o4) ≤ _ at r4
        have na0 : (UOpt.na u0) ≤ _ := (hul 0).2.2.2.1; have na1 : (UOpt.na u1) ≤ _ := (hul 1).2.2.2.1; have na2 : (UOpt.na u2) ≤ _ := (hul 2).2.2.2.1; have na3 : (UOpt.na u3) ≤ _ := (hul 3).2.2.2.1; have na4 : (UOpt.na u4) ≤ _ := (hul 4).2.2.2.1
        have ep0 : (EOpt.pd o0) = (EOpt.r o0) + (EOpt.acM o0) + (EOpt.nw o0) + (EOpt.p o0) := rfl; have ep1 : (EOpt.pd o1) = (EOpt.r o1) + (EOpt.acM o1) + (EOpt.nw o1) + (EOpt.p o1) := rfl; have ep2 : (EOpt.pd o2) = (EOpt.r o2) + (EOpt.acM o2) + (EOpt.nw o2) + (EOpt.p o2) := rfl; have ep3 : (EOpt.pd o3) = (EOpt.r o3) + (EOpt.acM o3) + (EOpt.nw o3) + (EOpt.p o3) := rfl; have ep4 : (EOpt.pd o4) = (EOpt.r o4) + (EOpt.acM o4) + (EOpt.nw o4) + (EOpt.p o4) := rfl
        have dp0 : (UOpt.dPd u0) = (UOpt.na u0) - (EOpt.acM o0) := rfl; have dp1 : (UOpt.dPd u1) = (UOpt.na u1) - (EOpt.acM o1) := rfl; have dp2 : (UOpt.dPd u2) = (UOpt.na u2) - (EOpt.acM o2) := rfl; have dp3 : (UOpt.dPd u3) = (UOpt.na u3) - (EOpt.acM o3) := rfl; have dp4 : (UOpt.dPd u4) = (UOpt.na u4) - (EOpt.acM o4) := rfl
        change 15 + ((EOpt.pd o0) + (EOpt.pd o1) + (EOpt.pd o2) + (EOpt.pd o3) + (EOpt.pd o4)) + ((UOpt.dPd u0) + (UOpt.dPd u1) + (UOpt.dPd u2) + (UOpt.dPd u3) + (UOpt.dPd u4)) ≤ spCap3_v
        generalize spCap3_v = spC3 at hcap3_ge ⊢
        clear * - hcap3_ge hsp_split hspY hs0 hs1 hs2 hs3 hs4 r0 r1 r2 r3 r4 na0 na1 na2 na3 na4 ge0_top ge1_top ge2_top ge3_top ge4_top ep0 ep1 ep2 ep3 ep4 dp0 dp1 dp2 dp3 dp4; omega
      · have h66 := hYS8.2.2.2.2.2.2.2; rw [sa0_sum_fin5] at h66
        have h0 : rj2 0 ≤ (Y.filter fun y => is 1 ∈ used c A y).card := hcov_r2 0; have h1 : rj2 1 ≤ (Y.filter fun y => is 2 ∈ used c A y).card := hcov_r2 1; have h2 : rj2 2 ≤ (Y.filter fun y => is 3 ∈ used c A y).card := hcov_r2 2
        have hc0 := hYU3.1 0; have hc1 := hYU3.1 1; have hc2 := hYU3.1 2
        change (Y.filter fun y => is 1 ∈ used c A y).card = t1 + yEx0 + _ + _ at hc0
        change (Y.filter fun y => is 2 ∈ used c A y).card = t2 + yEx1 + _ + _ at hc1
        change (Y.filter fun y => is 3 ∈ used c A y).card = 0 + yEx2 + _ + _ at hc2
        have hs0 := residual_split hA (ws 0); have hs1 := residual_split hA (ws 1); have hs2 := residual_split hA (ws 2); have hs3 := residual_split hA (ws 3); have hs4 := residual_split hA (ws 4)
        have r0 := ho_r 0; have r1 := ho_r 1; have r2 := ho_r 2; have r3 := ho_r 3; have r4 := ho_r 4
        change (EOpt.r o0) ≤ _ at r0; change (EOpt.r o1) ≤ _ at r1; change (EOpt.r o2) ≤ _ at r2; change (EOpt.r o3) ≤ _ at r3; change (EOpt.r o4) ≤ _ at r4
        have na0 : (UOpt.na u0) ≤ _ := (hul 0).2.2.2.1; have na1 : (UOpt.na u1) ≤ _ := (hul 1).2.2.2.1; have na2 : (UOpt.na u2) ≤ _ := (hul 2).2.2.2.1; have na3 : (UOpt.na u3) ≤ _ := (hul 3).2.2.2.1; have na4 : (UOpt.na u4) ≤ _ := (hul 4).2.2.2.1
        have ef0 : (EOpt.f2 o0) = (EOpt.r o0) + (EOpt.acM o0) + 2 * (EOpt.nw o0) := rfl; have ef1 : (EOpt.f2 o1) = (EOpt.r o1) + (EOpt.acM o1) + 2 * (EOpt.nw o1) := rfl; have ef2 : (EOpt.f2 o2) = (EOpt.r o2) + (EOpt.acM o2) + 2 * (EOpt.nw o2) := rfl; have ef3 : (EOpt.f2 o3) = (EOpt.r o3) + (EOpt.acM o3) + 2 * (EOpt.nw o3) := rfl; have ef4 : (EOpt.f2 o4) = (EOpt.r o4) + (EOpt.acM o4) + 2 * (EOpt.nw o4) := rfl
        have dp0 : (UOpt.dPd u0) = (UOpt.na u0) - (EOpt.acM o0) := rfl; have dp1 : (UOpt.dPd u1) = (UOpt.na u1) - (EOpt.acM o1) := rfl; have dp2 : (UOpt.dPd u2) = (UOpt.na u2) - (EOpt.acM o2) := rfl; have dp3 : (UOpt.dPd u3) = (UOpt.na u3) - (EOpt.acM o3) := rfl; have dp4 : (UOpt.dPd u4) = (UOpt.na u4) - (EOpt.acM o4) := rfl
        have nw0 := ho_nw 0; have nw1 := ho_nw 1; have nw2 := ho_nw 2; have nw3 := ho_nw 3; have nw4 := ho_nw 4
        change (EOpt.nw o0) ≤ _ at nw0; change (EOpt.nw o1) ≤ _ at nw1; change (EOpt.nw o2) ≤ _ at nw2; change (EOpt.nw o3) ≤ _ at nw3; change (EOpt.nw o4) ≤ _ at nw4
        have hb0l : b0B_v.1 ≤ yEx0 := h0B_le.1; have hb1l : b1B_v.1 ≤ yEx1 := h1B_le.1; have hb2e : r2e_v.2.1 ≤ yEx2 := h2e.2.1
        have hm0 : maxN (rj2 0) (3 - pop5 m1 + b0B_v.1) ≤ (Y.filter fun y => is 1 ∈ used c A y).card := by rw [maxN_eq]; exact max_le h0 (by clear * - hc0 ht1m_le hb0l; omega)
        have hm1 : maxN (rj2 1) (3 - pop5 m2 + b1B_v.1) ≤ (Y.filter fun y => is 2 ∈ used c A y).card := by rw [maxN_eq]; exact max_le h1 (by clear * - hc1 ht2m_le hb1l; omega)
        have hm2 : maxN (rj2 2) r2e_v.2.1 ≤ (Y.filter fun y => is 3 ∈ used c A y).card := by rw [maxN_eq]; exact max_le h2 (by clear * - hc2 hb2e; omega)
        change 3 + ((EOpt.f2 o0) + (EOpt.f2 o1) + (EOpt.f2 o2) + (EOpt.f2 o3) + (EOpt.f2 o4)) + ((UOpt.dPd u0) + (UOpt.dPd u1) + (UOpt.dPd u2) + (UOpt.dPd u3) + (UOpt.dPd u4)) + (((3 - pop5 m1) + (3 - pop5 m2)) + b0B_v.1 + b1B_v.1 + r2e_v.2.1) + (maxN (rj2 0) (3 - pop5 m1 + b0B_v.1) + maxN (rj2 1) (3 - pop5 m2 + b1B_v.1) + maxN (rj2 2) r2e_v.2.1) ≤ spCap3_v
        generalize spCap3_v = spC3 at hcap3_ge ⊢
        clear * - hcap3_ge hsp_split h66 hm0 hm1 hm2 hc0 hc1 hc2 hs0 hs1 hs2 hs3 hs4 r0 r1 r2 r3 r4 na0 na1 na2 na3 na4 ge0_top ge1_top ge2_top ge3_top ge4_top ef0 ef1 ef2 ef3 ef4 dp0 dp1 dp2 dp3 dp4 nw0 nw1 nw2 nw3 nw4 ht1m_le ht2m_le hb0l hb1l hb2e; omega
    ·
      exact subA0_checkULeaf_true hDp hL hM hno6 hc hbal hpos hA hmin hws_inj his_inj hYeq hYcard hWeq hdisj_YW hxY hxW hun_V
        hp0_eq hux hf0x hf0w0 hF0_12 hA0 hA1 hA2 hT0 hT0c hB1c hB2c hrx hacx htdx hpdx hT0_only_x hF4_sub_Y hnoAY hno_xY
        hcsz3_34 hm1_lt hm2_lt hm1_bit hm2_bit hm1_pop hm2_pop hew_bit hforbE rfl hb0_01 hb1_01 hb0_iff hb1_iff rfl
        ho_p ho_r ho_nw ho_ma ho_mf (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl)
        (fun k => by fin_cases k <;> rfl) ho_tdM ho_qd (fun k => by fin_cases k <;> rfl)
        (fun k => by fin_cases k <;> exact (hul _).2.2.2.1)
        (fun k => by fin_cases k; exact ge0_top; exact ge1_top; exact ge2_top; exact ge3_top; exact ge4_top)
        (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl)
        (fun k => by fin_cases k <;> exact (hul _).2.2.2.2.1)
        (fun k j hj => by fin_cases k <;> exact (hul _).2.2.2.2.2.2.2.1 j hj)
        (fun k j hj => by fin_cases k <;> exact (hul _).2.2.2.2.2.2.2.2 j hj)
        (fun k => by fin_cases k <;> exact (hul _).2.1)
        hpd4_le hrq_le
end E19H4Absorb7Pd9H3_H2_H1_Bridge
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  open Finset E19H4Absorb7Pd9 E19H4Absorb7Pd9H3_H2 E19H4Absorb7Pd9H3_H2_H1 E19H4Absorb7Pd9H3_H2_H1_Bridge SubA0E0Decide in
  intro hDp hG1 hG2 hG3 hG4 L M hL hM _ _ hno6 c hc hbal hpos hr6 _ A hA hmin x hrx hacx htdx p0 hp0A hxp0 hrec0 hnonrec hY5
  let Y := nb (remaining M A) x
  let W := (univ : B) \ insert x Y
  obtain ⟨ws, is, B1, B2, T0, f0, hws_inj, his_inj, _, hWeq, hux, hp0_eq, hf0x, hf0w0, hF0_12,
    hA0, hA1, hA2, hT0, hT0c, hno34, hB1c, hB2c, hB12_le, hw4_B1⟩ :=
    a1a0_setup hL hM hc hpos hA hrx hacx htdx hp0A hxp0 hrec0 hnonrec
  have hE2 : ∀ e ∈ remaining M A, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hYcard : Y.card = 6 := (nb_card hE2 x).trans hrx
  have hxY : x ∉ Y := fun h => not_self_nb x (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
  have hxW : x ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hdisj_YW : Disjoint Y W := disjoint_left.mpr fun v hY' hW' => (mem_sdiff.mp hW').2 (mem_insert_of_mem hY')
  have hun_V : insert x Y ∪ W = univ := union_sdiff_of_subset (subset_univ _)
  have hpdx : pd M x = 9 := by have := residual_split hA x; omega
  have hT0_only_x : ∀ T : ↑(Triples M), x ∈ T.1 → T = T0 := fun T hxT => by
    obtain ⟨Z, hZ⟩ := card_eq_one.mp ((ti_card (M := M) x).trans htdx)
    have h1 : T ∈ ti (M := M) x := mem_filter.mpr ⟨mem_attach _ _, hxT⟩
    have h2 : T0 ∈ ti (M := M) x := mem_filter.mpr ⟨mem_attach _ _, by rw [hT0]; simp⟩
    exact (mem_singleton.mp (hZ ▸ h1)).trans (mem_singleton.mp (hZ ▸ h2)).symm
  have hF4_sub_Y : ∀ y ∈ Y, a1a0_F4 M c A x p0 ⊆ used c A y := fun y hy =>
    a1a0_F4_sub_Y hA hmin hp0A hxp0 hf0x (by rw [hp0_eq]; simp) (fun h => hxW (h ▸ by dsimp only [W]; rw [hWeq]; simp)) hf0w0 hy
  have hnoAY : ∀ q ∈ A, q.2 ∈ a1a0_F4 M c A x p0 → ¬ q.1 ⊆ Y := fun q hqA hqF hqY => by
    obtain ⟨y, hyq⟩ := card_pos.mp (by rw [pair2 (hA.1 q hqA).1]; decide : 0 < q.1.card)
    have hyY : y ∈ Y := hqY hyq
    have hym : y ∈ a1a0_Y5 M c A x p0 := mem_filter.mpr ⟨hyY, q, mem_filter.mpr ⟨hqA, hqF, hqY⟩, hyq⟩
    have hpos' : 0 < (a1a0_Y5 M c A x p0).card := card_pos.mpr ⟨y, hym⟩
    exact absurd hY5 (Nat.ne_of_gt hpos')
  have hno_xY : ∀ y ∈ Y, ∀ q ∈ A, ¬ (x ∈ q.1 ∧ y ∈ q.1) := fun y hy q hqA ⟨hxq, hyq⟩ => by
    have hne : x ≠ y := fun h => hxY (h ▸ hy)
    obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 q hqA).1) hxq
    have hyz : y = z := (show y = x ∨ y = z by simpa [hz] using hyq).resolve_left hne.symm
    exact (mem_sdiff.mp (mem_nb.mp hy)).2 (mem_image.mpr ⟨q, hqA, by rw [hz, hyz]⟩)
  have hcsz3_34 : csz c (is 3) = 1 → 3 ≤ td M (ws 3) ∧ 3 ≤ td M (ws 4) ∧ pd M (ws 3) + pd M (ws 4) ≤ 6 ∧
      ∀ f ∈ a1a0_F4 M c A x p0, csz c f ≤ 2 := fun h1 => by
    have h := a1a0_csz3_eq1 hM hno6 hc hbal htdx hT0 (hT0c.symm ▸ h1)
    refine ⟨h.1, h.2.1, h.2.2.1, fun f hf => h.2.2.2 f ?_ ?_⟩
    · intro he; have hFU := sa0_F4_eq_insert his_inj hp0_eq hux
      exact disjoint_left.mp hFU.1 hf (by rw [he, hT0c]; simp)
    · intro T hT hxT; have hFU := sa0_F4_eq_insert his_inj hp0_eq hux
      exact disjoint_left.mp hFU.1 hf (by rw [← (mem_filter.mp hT).2, hT0_only_x T hxT, hT0c]; simp)
  let m1 := b2n (decide (ws 0 ∈ B1.1)) + b2n (decide (ws 1 ∈ B1.1)) * 2 + b2n (decide (ws 2 ∈ B1.1)) * 4 +
            b2n (decide (ws 3 ∈ B1.1)) * 8 + b2n (decide (ws 4 ∈ B1.1)) * 16
  let m2 := b2n (decide (ws 0 ∈ B2.1)) + b2n (decide (ws 1 ∈ B2.1)) * 2 + b2n (decide (ws 2 ∈ B2.1)) * 4 +
            b2n (decide (ws 3 ∈ B2.1)) * 8 + b2n (decide (ws 4 ∈ B2.1)) * 16
  have hm1_b := sa0_bit_mk5 (decide (ws 0 ∈ B1.1)) (decide (ws 1 ∈ B1.1)) (decide (ws 2 ∈ B1.1)) (decide (ws 3 ∈ B1.1)) (decide (ws 4 ∈ B1.1))
  have hm2_b := sa0_bit_mk5 (decide (ws 0 ∈ B2.1)) (decide (ws 1 ∈ B2.1)) (decide (ws 2 ∈ B2.1)) (decide (ws 3 ∈ B2.1)) (decide (ws 4 ∈ B2.1))
  have hm1_bit : ∀ k : Fin 5, bit m1 k.1 = decide (ws k ∈ B1.1) := fun k => by
    fin_cases k; exact hm1_b.2.1; exact hm1_b.2.2.1; exact hm1_b.2.2.2.1; exact hm1_b.2.2.2.2.1; exact hm1_b.2.2.2.2.2
  have hm2_bit : ∀ k : Fin 5, bit m2 k.1 = decide (ws k ∈ B2.1) := fun k => by
    fin_cases k; exact hm2_b.2.1; exact hm2_b.2.2.1; exact hm2_b.2.2.2.1; exact hm2_b.2.2.2.2.1; exact hm2_b.2.2.2.2.2
  have hm1_pop : pop5 m1 = (B1.1 ∩ W).card := by
    have heq : B1.1 ∩ W = W.filter (· ∈ B1.1) := by ext v; simp [and_comm]
    rw [heq, sa0_filter_W hws_inj hWeq]; unfold pop5
    rw [show bit m1 0 = _ from hm1_bit 0, show bit m1 1 = _ from hm1_bit 1, show bit m1 2 = _ from hm1_bit 2,
        show bit m1 3 = _ from hm1_bit 3, show bit m1 4 = _ from hm1_bit 4]
  have hm2_pop : pop5 m2 = (B2.1 ∩ W).card := by
    have heq : B2.1 ∩ W = W.filter (· ∈ B2.1) := by ext v; simp [and_comm]
    rw [heq, sa0_filter_W hws_inj hWeq]; unfold pop5
    rw [show bit m2 0 = _ from hm2_bit 0, show bit m2 1 = _ from hm2_bit 1, show bit m2 2 = _ from hm2_bit 2,
        show bit m2 3 = _ from hm2_bit 3, show bit m2 4 = _ from hm2_bit 4]
  let eOf (a b : Fin 5) : Bool := decide (({ws a, ws b} : B) ∈ remaining M A)
  let ew := b2n (eOf 0 1) + b2n (eOf 0 2) * 2 + b2n (eOf 0 3) * 4 + b2n (eOf 0 4) * 8 +
            b2n (eOf 1 2) * 16 + b2n (eOf 1 3) * 32 + b2n (eOf 1 4) * 64 + b2n (eOf 2 3) * 128 + b2n (eOf 2 4) * 256
  have hew_b := sa0_bit_mk10 (eOf 0 1) (eOf 0 2) (eOf 0 3) (eOf 0 4) (eOf 1 2) (eOf 1 3) (eOf 1 4) (eOf 2 3) (eOf 2 4) false
  have hew_eq : ew = b2n (eOf 0 1) + b2n (eOf 0 2) * 2 + b2n (eOf 0 3) * 4 + b2n (eOf 0 4) * 8 +
            b2n (eOf 1 2) * 16 + b2n (eOf 1 3) * 32 + b2n (eOf 1 4) * 64 + b2n (eOf 2 3) * 128 + b2n (eOf 2 4) * 256 + b2n false * 512 := by
    simp [ew, b2n]
  have hb2n1 : ∀ b : Bool, b2n b ≤ 1 := fun b => by cases b <;> decide
  have hew_lt512 : ew < 512 := by
    have h0 := hb2n1 (eOf 0 1); have h1 := hb2n1 (eOf 0 2); have h2 := hb2n1 (eOf 0 3)
    have h3 := hb2n1 (eOf 0 4); have h4 := hb2n1 (eOf 1 2); have h5 := hb2n1 (eOf 1 3)
    have h6 := hb2n1 (eOf 1 4); have h7 := hb2n1 (eOf 2 3); have h8 := hb2n1 (eOf 2 4)
    dsimp only [ew]; omega
  have hew_bit : ∀ a b : Fin 5, a ≠ b → bit ew (edgeIdx a.1 b.1) = decide (({ws a, ws b} : B) ∈ remaining M A) := fun a b hab => by
    rw [hew_eq]
    have hno34r : ({ws 3, ws 4} : B) ∉ remaining M A := fun hr => hno34 (mem_sdiff.mp hr).1
    have hno43r : ({ws 4, ws 3} : B) ∉ remaining M A := fun hr => hno34 (by rw [Finset.pair_comm]; exact (mem_sdiff.mp hr).1)
    fin_cases a <;> fin_cases b
    all_goals first
      | exact (hab rfl).elim
      | exact hew_b.2.1 | exact hew_b.2.2.1 | exact hew_b.2.2.2.1 | exact hew_b.2.2.2.2.1
      | exact hew_b.2.2.2.2.2.1 | exact hew_b.2.2.2.2.2.2.1 | exact hew_b.2.2.2.2.2.2.2.1
      | exact hew_b.2.2.2.2.2.2.2.2.1 | exact hew_b.2.2.2.2.2.2.2.2.2.1
      | (rw [Finset.pair_comm]; exact hew_b.2.1) | (rw [Finset.pair_comm]; exact hew_b.2.2.1)
      | (rw [Finset.pair_comm]; exact hew_b.2.2.2.1) | (rw [Finset.pair_comm]; exact hew_b.2.2.2.2.1)
      | (rw [Finset.pair_comm]; exact hew_b.2.2.2.2.2.1) | (rw [Finset.pair_comm]; exact hew_b.2.2.2.2.2.2.1)
      | (rw [Finset.pair_comm]; exact hew_b.2.2.2.2.2.2.2.1) | (rw [Finset.pair_comm]; exact hew_b.2.2.2.2.2.2.2.2.1)
      | (rw [Finset.pair_comm]; exact hew_b.2.2.2.2.2.2.2.2.2.1)
      | (change bit _ 9 = _; rw [hew_b.2.2.2.2.2.2.2.2.2.2]; exact (decide_eq_false hno34r).symm)
      | (change bit _ 9 = _; rw [hew_b.2.2.2.2.2.2.2.2.2.2]; exact (decide_eq_false hno43r).symm)
  have hew_deg : ∀ k : Fin 5, degW ew k.1 = (nb (remaining M A) (ws k) ∩ W).card := fun k => by
    have heq : nb (remaining M A) (ws k) ∩ W = W.filter (· ∈ nb (remaining M A) (ws k)) := by ext v; simp [and_comm]
    rw [heq, sa0_filter_W hws_inj hWeq]
    have hns : ∀ a : Fin 5, ws a ∉ nb (remaining M A) (ws a) := fun a h => not_self_nb (ws a) (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp h)).1)
    unfold degW
    have hnb_eq : ∀ a b : Fin 5, b2n (decide (({ws a, ws b} : B) ∈ remaining M A)) = b2n (decide (ws b ∈ nb (remaining M A) (ws a))) :=
      fun a b => by simp only [mem_nb]
    have hz : ∀ a : Fin 5, b2n (decide (ws a ∈ nb (remaining M A) (ws a))) = 0 := fun a => by rw [decide_eq_false (hns a)]; rfl
    fin_cases k
    · change b2n (bit ew 0) + b2n (bit ew 1) + b2n (bit ew 2) + b2n (bit ew 3) = _
      rw [show bit ew 0 = _ from hew_bit 0 1 (by decide), show bit ew 1 = _ from hew_bit 0 2 (by decide),
          show bit ew 2 = _ from hew_bit 0 3 (by decide), show bit ew 3 = _ from hew_bit 0 4 (by decide),
          hnb_eq 0 1, hnb_eq 0 2, hnb_eq 0 3, hnb_eq 0 4, show (⟨0, by decide⟩ : Fin 5) = 0 from rfl, hz 0]
      simp only [Nat.zero_add]
    · change b2n (bit ew 0) + b2n (bit ew 4) + b2n (bit ew 5) + b2n (bit ew 6) = _
      rw [show bit ew 0 = _ from hew_bit 1 0 (by decide), show bit ew 4 = _ from hew_bit 1 2 (by decide),
          show bit ew 5 = _ from hew_bit 1 3 (by decide), show bit ew 6 = _ from hew_bit 1 4 (by decide),
          hnb_eq 1 0, hnb_eq 1 2, hnb_eq 1 3, hnb_eq 1 4, show (⟨1, by decide⟩ : Fin 5) = 1 from rfl, hz 1]
      simp only [Nat.add_zero]
    · change b2n (bit ew 1) + b2n (bit ew 4) + b2n (bit ew 7) + b2n (bit ew 8) = _
      rw [show bit ew 1 = _ from hew_bit 2 0 (by decide), show bit ew 4 = _ from hew_bit 2 1 (by decide),
          show bit ew 7 = _ from hew_bit 2 3 (by decide), show bit ew 8 = _ from hew_bit 2 4 (by decide),
          hnb_eq 2 0, hnb_eq 2 1, hnb_eq 2 3, hnb_eq 2 4, show (⟨2, by decide⟩ : Fin 5) = 2 from rfl, hz 2]
      simp only [Nat.add_zero]
    · change b2n (bit ew 2) + b2n (bit ew 5) + b2n (bit ew 7) + b2n (bit ew 9) = _
      rw [show bit ew 2 = _ from hew_bit 3 0 (by decide), show bit ew 5 = _ from hew_bit 3 1 (by decide),
          show bit ew 7 = _ from hew_bit 3 2 (by decide), show bit ew 9 = _ from hew_bit 3 4 (by decide),
          hnb_eq 3 0, hnb_eq 3 1, hnb_eq 3 2, hnb_eq 3 4, show (⟨3, by decide⟩ : Fin 5) = 3 from rfl, hz 3]
      simp only [Nat.add_zero]
    · change b2n (bit ew 3) + b2n (bit ew 6) + b2n (bit ew 8) + b2n (bit ew 9) = _
      rw [show bit ew 3 = _ from hew_bit 4 0 (by decide), show bit ew 6 = _ from hew_bit 4 1 (by decide),
          show bit ew 8 = _ from hew_bit 4 2 (by decide), show bit ew 9 = _ from hew_bit 4 3 (by decide),
          hnb_eq 4 0, hnb_eq 4 1, hnb_eq 4 2, hnb_eq 4 3, show (⟨4, by decide⟩ : Fin 5) = 4 from rfl, hz 4]
      simp only [Nat.add_zero]
  have hb1_f : bit m1 1 = false := by
    rw [show bit m1 1 = _ from hm1_bit 1, decide_eq_false_iff_not]; intro h
    exact disjoint_left.mp ((hA.1 _ hA1).2 B1 hB1c) h (by simp)
  have hb2_f : bit m2 2 = false := by
    rw [show bit m2 2 = _ from hm2_bit 2, decide_eq_false_iff_not]; intro h
    exact disjoint_left.mp ((hA.1 _ hA2).2 B2 hB2c) h (by simp)
  have hpop_inter : ∀ (U1 U2 : ↑(Triples M)) (mu1 mu2 : Nat), U1 ≠ U2 →
      (∀ k : Fin 5, bit mu1 k.1 = decide (ws k ∈ U1.1)) →
      (∀ k : Fin 5, bit mu2 k.1 = decide (ws k ∈ U2.1)) →
      pop5 (and5 mu1 mu2) ≤ 1 := fun U1 U2 mu1 mu2 hne h1 h2 => by
    have hlin := QuadFrame.linear hL U1.1 (QuadCore.subset hM (mem_filter.mp U1.2).1) U2.1 (QuadCore.subset hM (mem_filter.mp U2.2).1) (fun h => hne (Subtype.ext h))
    have hpe : pop5 (and5 mu1 mu2) = (W.filter fun v => v ∈ U1.1 ∩ U2.1).card := by
      rw [sa0_filter_W hws_inj hWeq]
      have ha : ∀ j : Fin 5, bit (and5 mu1 mu2) j.1 = (bit mu1 j.1 && bit mu2 j.1) := fun j => by
        unfold and5; have h := sa0_bit_mk5 (bit mu1 0 && bit mu2 0) (bit mu1 1 && bit mu2 1) (bit mu1 2 && bit mu2 2) (bit mu1 3 && bit mu2 3) (bit mu1 4 && bit mu2 4)
        fin_cases j; exact h.2.1; exact h.2.2.1; exact h.2.2.2.1; exact h.2.2.2.2.1; exact h.2.2.2.2.2
      unfold pop5
      rw [show bit (and5 mu1 mu2) 0 = _ from ha 0, show bit (and5 mu1 mu2) 1 = _ from ha 1,
          show bit (and5 mu1 mu2) 2 = _ from ha 2, show bit (and5 mu1 mu2) 3 = _ from ha 3,
          show bit (and5 mu1 mu2) 4 = _ from ha 4,
          h1 0, h1 1, h1 2, h1 3, h1 4, h2 0, h2 1, h2 2, h2 3, h2 4]
      simp only [mem_inter, Bool.decide_and]
    rw [hpe]; exact (card_le_card fun v hv => (mem_filter.mp hv).2).trans hlin
  have hT0_m24 : ∀ k : Fin 5, bit 24 k.1 = decide (ws k ∈ T0.1) := fun k => by
    rw [hT0]; fin_cases k
    · have h0x : ws 0 ≠ x := fun h => hxW (h ▸ by dsimp only [W]; rw [hWeq]; simp)
      simp [h0x, hws_inj.ne (by decide : (0 : Fin 5) ≠ 3), hws_inj.ne (by decide : (0 : Fin 5) ≠ 4)]; decide
    · have h1x : ws 1 ≠ x := fun h => hxW (h ▸ by dsimp only [W]; rw [hWeq]; simp)
      simp [h1x, hws_inj.ne (by decide : (1 : Fin 5) ≠ 3), hws_inj.ne (by decide : (1 : Fin 5) ≠ 4)]; decide
    · have h2x : ws 2 ≠ x := fun h => hxW (h ▸ by dsimp only [W]; rw [hWeq]; simp)
      simp [h2x, hws_inj.ne (by decide : (2 : Fin 5) ≠ 3), hws_inj.ne (by decide : (2 : Fin 5) ≠ 4)]; decide
    · simp; decide
    · simp; decide
  have hcp_false : checkPairV7 m1 m2 = false :=
    subA0_e0_canon hDp hG1 hG2 hG3 hG4 hm1_b.1 hm2_b.1 hb1_f hb2_f
      (hpop_inter B1 T0 m1 24 (fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 3) (hB1c.symm.trans (h ▸ hT0c))) hm1_bit hT0_m24)
      (hpop_inter B2 T0 m2 24 (fun h => his_inj.ne (by decide : (2 : Fin 4) ≠ 3) (hB2c.symm.trans (h ▸ hT0c))) hm2_bit hT0_m24)
      (by rw [hm1_pop]; exact (card_le_card inter_subset_left).trans (QuadFrame.maxSize hL B1.1 (QuadCore.subset hM (mem_filter.mp B1.2).1)))
      (by rw [hm2_pop]; exact (card_le_card inter_subset_left).trans (QuadFrame.maxSize hL B2.1 (QuadCore.subset hM (mem_filter.mp B2.2).1)))
      (hpop_inter B1 B2 m1 m2 (fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 2) (hB1c.symm.trans (h ▸ hB2c))) hm1_bit hm2_bit)
      (by rw [hm1_pop, hm2_pop]; exact hB12_le)
      (by rw [show bit m1 4 = _ from hm1_bit 4, decide_eq_false hw4_B1])
  have hdisj_ef : disj10 ew (or10 (maskToForb m1) (maskToForb m2)) = true := by
    have hbadB := sa0_badE_bits hL hM hA hws_inj hm1_bit hm2_bit hew_bit hm1_b.1 hm2_b.1
    have hpair : ∀ (a b : Fin 5) (i : Nat), a ≠ b → i = edgeIdx a.1 b.1 →
        (bit ew i && bit (or10 (maskToForb m1) (maskToForb m2)) i) = false := fun a b i hab he => by
      rw [he, hew_bit a b hab, hbadB.1 a b hab]
      cases hrem : decide (({ws a, ws b} : B) ∈ remaining M A); rfl
      have hP : ({ws a, ws b} : B) ∈ Pairs M := (mem_sdiff.mp (of_decide_eq_true hrem)).1
      have nb1 : ¬ (ws a ∈ B1.1 ∧ ws b ∈ B1.1) := fun ⟨ha, hb⟩ => E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := B1) (hws_inj.ne hab) ha hb hP
      have nb2 : ¬ (ws a ∈ B2.1 ∧ ws b ∈ B2.1) := fun ⟨ha, hb⟩ => E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := B2) (hws_inj.ne hab) ha hb hP
      simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact ⟨not_and_or.mp nb1, not_and_or.mp nb2⟩
    exact sa0_disj10_of (hpair 0 1 0 (by decide) rfl) (hpair 0 2 1 (by decide) rfl)
      (hpair 0 3 2 (by decide) rfl) (hpair 0 4 3 (by decide) rfl) (hpair 1 2 4 (by decide) rfl)
      (hpair 1 3 5 (by decide) rfl) (hpair 1 4 6 (by decide) rfl) (hpair 2 3 7 (by decide) rfl)
      (hpair 2 4 8 (by decide) rfl) (hpair 3 4 9 (by decide) rfl)
  have htree_false : checkEwTree m1 m2 (csz c (is 3)) (or10 (maskToForb m1) (maskToForb m2)) 9 0 = false := by
    unfold checkPairV7 at hcp_false
    simp only [Bool.or_eq_false_iff] at hcp_false
    have h1 := hpos (is 3); have h4 := sa0_csz_le4 hc (is 3)
    rcases (by omega : csz c (is 3) = 1 ∨ csz c (is 3) = 2 ∨ csz c (is 3) = 3 ∨ csz c (is 3) = 4) with h | h | h | h <;> rw [h]
    · exact hcp_false.1.1.1
    · exact hcp_false.1.1.2
    · exact hcp_false.1.2
    · exact hcp_false.2
  have hew_false := checkEwTree_false_of_disj htree_false ew hew_lt512 hdisj_ef
  have hew_true := subA0_checkEw_true hDp hL hM hno6 hc hbal hpos hA (hr6 A hA hmin) hmin hws_inj his_inj
    rfl hYcard hWeq hdisj_YW hxY hxW hun_V hp0_eq hux hf0x hf0w0 hF0_12 hA0 hA1 hA2 hT0 hT0c hB1c hB2c
    hrx hacx htdx hpdx hT0_only_x hF4_sub_Y hnoAY hno_xY hcsz3_34 hm1_b.1 hm2_b.1 hm1_bit hm2_bit hm1_pop hm2_pop
    hew_bit hew_deg rfl
  exact Bool.false_ne_true (hew_false.symm.trans hew_true)
